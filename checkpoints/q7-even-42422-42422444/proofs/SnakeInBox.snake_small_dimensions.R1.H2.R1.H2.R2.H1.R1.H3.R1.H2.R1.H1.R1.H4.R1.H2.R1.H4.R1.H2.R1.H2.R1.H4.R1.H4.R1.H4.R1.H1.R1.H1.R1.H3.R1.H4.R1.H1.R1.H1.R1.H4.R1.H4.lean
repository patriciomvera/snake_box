import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s42618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8191327236412815376420) (lf 57349)) (node (lf 10773348927598900822020) (lf 10470015034) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 125352782102586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15168258218) (lf 828739306377019400) (lf 15168258218) (lf 15168258218))) (node (node (lf 9887652990688889487364) (lf 1116992771199516683) (lf 972891881070067792) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 819749698637578284) (lf 103915460059301) (lf 103915460059301)) (node (lf 13960298636) (lf 1026930674659786824) (lf 13960298636) (lf 13960298636)) (node (lf 1117028512710705334) (lf 7674728314962298044424) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777027746147745798) (lf 1080949682677350424) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 8412580087702768582708) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 1103466580228128776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 828750302298767380) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638235) (lf 8412679151501408124952) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956091) (lf 9150485880549023481910) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214162190496) (lf 1103473179177041956) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3408193) (lf 7674701301061115166742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 1026904284635267083) (lf 8781650069469870669862) (lf 1335443)) (node (lf 30239724199971) (lf 1117002669220626504) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964805) (lf 1008923977160769600) (lf 48933166964805) (lf 48933166964805)) (node (lf 7583965233) (lf 6272586614173472079880) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731789) (lf 1080969471201902599) (lf 7969885260326791331908) (lf 2214731789)) (node (lf 3154468903) (lf 8855337969871575646252) (lf 3154468903) (lf 3154468903)) (node (lf 1513271052884099088) (lf 123159664640086) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1720444884563640414) (lf 7231790286609372577804) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 13745439023113) (lf 7379508360984463310872) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 8486466143189543338036) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 1103464381473275916) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 882806691967041556) (lf 3277089) (lf 3277089))) (node (node (lf 1269911) (lf 8855464059666025971736) (lf 1269911) (lf 1269911)) (node (lf 106115691421873) (lf 1117015865104990262) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603336999258325028) (lf 1103492970520854566) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 828752502127362080) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 131951865233419) (lf 8191327239711350259754) (lf 10000343173)) (node (lf 11879637129) (lf 131956428996720) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852041) (lf 123158188245056) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 7453223270889304653832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 125358956118023) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 123156846067756) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1080989269525135460) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7010501415318493364236) (lf 3260675) (lf 3260675))) (node (node (lf 88520954929289) (lf 8486322012608304431128) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719513) (lf 9150611980239078457396) (lf 106115288719513) (lf 106115288719513)) (node (lf 1117015867454455960) (lf 1103478675661520916) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3309867) (lf 8781587009179482718228) (lf 3309867) (lf 3309867))) (node (node (lf 12953329817) (lf 1035922482765021228) (lf 12953329817) (lf 12953329817)) (node (lf 4765294659) (lf 1026926274868150330) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1103496269726875696) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 7674701306558673305632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 963869282075574283) (lf 8781623053369664536624) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 7896017206044386557996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936859236700815496) (lf 9150548940839411433544) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523817079) (lf 7231916385199915925512) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 125352782102539) (lf 99516071190675) (lf 99516071190675)) (node (lf 819754100241744018) (lf 8412535051706494795828) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215151126) (lf 1117024664016584816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 7231979437793722482700) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576596) (lf 981890282084106264) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576050203) (lf 100064014319670) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070935) (lf 1103496267982045206) (lf 14967070935) (lf 14967070935)) (node (lf 3506485) (lf 6494019608349008805910) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 900819991501799478) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 1117010363385823290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 1103496271069052996) (lf 7584145481) (lf 7584145481)) (node (lf 3309935) (lf 7969786163542802956324) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 882806693175001126) (lf 548869)) (node (lf 15369281699) (lf 123158188490816) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 1117024657037197370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 7305577260705321746440) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11610988677) (lf 14630207499) (lf 7305793463174249873470) (lf 11610988677)) (node (lf 97318390243469) (lf 1026915279751823404) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 9150666034429723279432) (lf 5436465223) (lf 5436465223)) (node (lf 141303956054201) (lf 7969885227341442498568) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 100615582834835) (lf 7084324427007554584600) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 864790092957876276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1103475376321282056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 963853891597418520) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638576148527) (lf 8855401025763917086774) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1103486373316771876) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7969930271034297679894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 98966515908619) (lf 855785095679164458) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1026938373254447190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416071) (lf 9150548936441364922432) (lf 5436416071) (lf 5436416071)) (node (lf 141303419117745) (lf 7674539163777948139528) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473609) (lf 963880277192015883) (lf 7969930297422576746566) (lf 3288473609)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 16174948553) (lf 1026938371241181270) (lf 16174948553) (lf 16174948553)) (node (lf 14093884494345342271550) (lf 7969660049559096819724) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 48929945346057) (lf 8412526029114077249560) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 1026940573888315444) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 1103478675124649996) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227941) (lf 999900282278887444) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 9150620972045170425880) (lf 1826967) (lf 1826967)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 134155788124324) (lf 1103512761730449446) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211601) (lf 828755800662294560) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 94561892663307) (lf 972878686393663536) (lf 11074117765)) (node (lf 12416491657) (lf 1080989265364385892) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 1026926276613275712) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 7305658325498614562824) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 125359358771207) (lf 10403111059) (lf 10403111059)) (node (lf 131954281685164) (lf 8855473077860397006892) (lf 131954281685164) (lf 131954281685164)) (node (lf 729157) (lf 1117019166055792742) (lf 729157) (lf 729157)) (node (lf 3449251) (lf 6494019602851450667020) (lf 3449251) (lf 3449251))) (node (node (lf 88520954912905) (lf 864774695634288664) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 1035926878798266420) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 1103490770289606676) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440941) (lf 7010483406417541988374) (lf 3440941) (lf 3440941))) (node (node (lf 123705863938201) (lf 98966515957812) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 963880277192015930) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 134702926594110) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 7231871364596804927524) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143287027277830) (lf 1035926877187244043) (lf 936853188446388286) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 9150395803058917769260) (lf 26941055131685) (lf 26941055131685)) (node (lf 181424653688842) (lf 1035947774485250120) (lf 181424653688842) (lf 181424653688842)) (node (lf 8523800679) (lf 882806691161735176) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190661) (lf 1117024657037197323) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 819754096684089396) (lf 169328347856916) (lf 169328347856916)) (node (lf 119311441748119) (lf 9150621013826612281444) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1008911881861595190) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 1103478676064174106) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 8191120063133374562326) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 1026920781068402742) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 126458467762234) (lf 15369576645) (lf 15369576645)) (node (lf 8121000009) (lf 1103500669249847366) (lf 8121000009) (lf 8121000009)) (node (lf 3391859) (lf 7231979450987862016036) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 85772107710471) (lf 972878685722574886) (lf 548875)) (node (lf 15369347237) (lf 1116998271174115392) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 981894682815037504) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143398363182) (lf 6272568599774962565128) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 139271) (lf 125351036928011) (lf 7674737351848366751806) (lf 139271)) (node (lf 792728653582860428) (lf 1008911881190506540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1026940576170016854) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 5682263784414951669772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782161559) (lf 1008900884731887640) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 8412616116499787612212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 1103489669972656136) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228692) (lf 1117012564556840984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732696719070832541742) (lf 1026940574022533174) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892579) (lf 1103496268921569316) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 828753601236353050) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 117658213859339) (lf 999900283755282474) (lf 4630585349)) (node (lf 12282290339) (lf 15034171548) (lf 12282290339) (lf 12282290339)) (node (lf 4899528713) (lf 1035947773948379200) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011731607728) (lf 7231844327605877866504) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5436219409) (lf 1080973869248479239) (lf 8191291228506517274698) (lf 5436219409)) (node (lf 62126769446959) (lf 1035947772606201900) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 6493929530858903093260) (lf 17248952545) (lf 17248952545))) (node (node (lf 48930482233353) (lf 810731504266543128) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 119858848055348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 1103490769752735756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227943) (lf 7674701299961603538964) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 1116976278928293912) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 1035927978309894198) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927751) (lf 1103490771766001706) (lf 7449927751) (lf 7449927751)) (node (lf 3342673) (lf 7674638256163890004000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 1035922479140667403) (lf 7674701315354766327856) (lf 13221798021)) (node (lf 96768164659336) (lf 1117019161895043174) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614601) (lf 9150666030031676768320) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 136354475212807) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 1080958477025542188) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257321074708) (lf 136354072608888) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3178761) (lf 828759097855049740) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 123155503333400) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 900819985864540214) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1103469879702585366) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 6493992586751244533782) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 123157383184436) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1035937872303685690) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 134704134553680) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375461) (lf 7010528450110397169700) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109961364447364) (lf 98964502642699) (lf 936856486981271620) (lf 109961364447364)) (node (lf 11068262641749675245580) (lf 7379517379178834346028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794251) (lf 1026943873765376072) (lf 1794251) (lf 1794251)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647))) (node (node (lf 810733705035423890) (lf 819740904289386520) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740197) (lf 1026919677798334516) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1117018060370149476) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293455) (lf 7010438369321756573716) (lf 3293455) (lf 3293455))) (node (node (lf 1270046982567772170) (lf 981894680130682904) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12953559197) (lf 9150449851752004452406) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 1103475377931894816) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440955) (lf 7969786155846221561878) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 100066028142646) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 125359358771258) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361844068057160) (lf 1103500669920936016) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3375481) (lf 7453367401470543560740) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634010123) (lf 7305766428382346068006) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 123158725361736) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200129735) (lf 8855337980866691924032) (lf 126458200129735) (lf 126458200129735)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 647179) (lf 8456192011) (lf 7969930293024530235454) (lf 647179)) (node (lf 3288719403) (lf 7896107278036934131756) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1026943874704900182) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 6272559594774731063308) (lf 2007229) (lf 2007229))) (node (node (lf 14429905047) (lf 9150359763266782461976) (lf 14429905047) (lf 14429905047)) (node (lf 11437512784544503480342) (lf 900818889976905780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882073) (lf 1103500665089097736) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326235) (lf 7010528441314304147476) (lf 3326235) (lf 3326235))) (node (node (lf 1319067) (lf 1080987066072694808) (lf 1319067) (lf 1319067)) (node (lf 35738356162593) (lf 119858982273078) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 134702523793446) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 7674638252865355120666) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 15033663499) (lf 7453367404769078444074) (lf 2483200005)) (node (lf 11879637157) (lf 136354072854648) (lf 11879637157) (lf 11879637157)) (node (lf 5973286981) (lf 1026943873228505152) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 6125057697579801018376) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 123159664312331) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 1026943871886327852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 131956429504624) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 88520954929301) (lf 7896026202248525037592) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 1117015864970772532) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454570696) (lf 1103464382010146836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 1297071879269580816) (lf 864785696924631084) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9445602264933595480224) (lf 900825483422728250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 1103486374122078256) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 972878685319921696) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 819754091852234763) (lf 7674755358550294872112) (lf 319495)) (node (lf 1400875) (lf 136349911859320) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1008923977697640520) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040053) (lf 7674611221371986198536) (lf 2040053) (lf 2040053))) (node (node (lf 3556974613) (lf 1080989262411497479) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 7379517383576880857140) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 125359358984292) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 855785093665898508) (lf 3293449) (lf 3293449))) (node (node (lf 119309428072601) (lf 1116976278525132824) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 1576329145188270158) (lf 1103478675795738646) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3375413) (lf 7674584207470803320854) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 1116991674104348724) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 123159664312378) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584145509) (lf 1103489673596534846) (lf 7584145509) (lf 7584145509)) (node (lf 3228009) (lf 828759099465662500) (lf 3228009) (lf 3228009)))) (node (node (node (lf 614411) (lf 123157516566539) (lf 972886383511928902) (lf 614411)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13624713357) (lf 123158725115976) (lf 13624713357) (lf 13624713357)) (node (lf 16712130743) (lf 7453340364479616499720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 119857237655576) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7379562419573154644020) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1117024657439916144) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 828747003763834900) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 8855337958876459368472) (lf 14698111123) (lf 14698111123)) (node (lf 864795044384964764) (lf 1008916279908171830) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564909264) (lf 1103489671583268896) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244351) (lf 936849887629803542) (lf 3244351) (lf 3244351))) (node (node (lf 55528894341157) (lf 15033663546) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 15033417786) (lf 56630151028807) (lf 56630151028807)) (node (lf 15235375275) (lf 5460866824533992112136) (lf 15235375275) (lf 15235375275)) (node (lf 3473785) (lf 7969903257133114802212) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 828755801064947750) (lf 90117)) (node (lf 88255274414894044026257412) (lf 900825489059938368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 1080990361923141690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857051963562) (lf 6493920521460625080328) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1206988890464952330) (lf 105557411708939) (lf 999913478834339920) (lf 1206988890464952330)) (node (lf 95119232770189) (lf 864785690750566444) (lf 95119232770189) (lf 95119232770189)) (node (lf 13557596300) (lf 8855473093253559795784) (lf 13557596300) (lf 13557596300)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238889312262) (lf 1116978479696379928) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 8486367063997741006900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1103469878763061256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 7231844334202947633172) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 8486466127796380549144) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 900819989488533558) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 1103475378200330276) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 7969849206241004863510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 1080947480969019399) (lf 828759099868315690) (lf 1597587)) (node (lf 56628540137507) (lf 109961632792648) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 8412679173491640680512) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363537) (lf 6493947543058389352456) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473613) (lf 1116998268757737483) (lf 7969930296323065118788) (lf 3288473613)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 8486529212276024311894) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563640382) (lf 7305577262904345001996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 8855401024664405458996) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495359512) (lf 1103472078054785036) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326241) (lf 891813891221798932) (lf 3326241) (lf 3326241))) (node (node (lf 1564827) (lf 9150611964845915668504) (lf 1564827) (lf 1564827)) (node (lf 106115691389105) (lf 123157517156406) (lf 106115691389105) (lf 106115691389105)) (node (lf 134155788370116) (lf 1103496269055787046) (lf 134155788370116) (lf 134155788370116)) (node (lf 3260747) (lf 7453223284083444187168) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 136349911810059) (lf 855785096081817648) (lf 11074084997)) (node (lf 12416508041) (lf 136354475507832) (lf 12416508041) (lf 12416508041)) (node (lf 5436416009) (lf 8486529200181396406336) (lf 5436416009) (lf 5436416009)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 125358956118027) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 8486529189186280128556) (lf 16174686381) (lf 16174686381)) (node (lf 729171) (lf 1117018066544164964) (lf 729171) (lf 729171)) (node (lf 3293443) (lf 7969732107153134878732) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 8855256894083166552088) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184567) (lf 1026919679543509044) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 134702523645972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 6272586621870053474326) (lf 3326251) (lf 3326251))) (node (node (lf 15100813465) (lf 1116987276057837612) (lf 15100813465) (lf 15100813465)) (node (lf 5033730115) (lf 1035933474257109050) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1103500667773452336) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 7969849211738563002400) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760533807327459983364) (lf 119858847449099) (lf 882809992917844030) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 981883686356418604) (lf 11611234467) (lf 11611234467)) (node (lf 972888033719779464) (lf 963880279876485192) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626131) (lf 1117019159478976523) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 8486322028001467220020) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 131956428750960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 7305766414088694906892) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 1008911879848329240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414164371814629418) (lf 7379562420672666271798) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373654) (lf 1103500666028621846) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522869) (lf 7010528442413815775254) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 963870386285101110) (lf 15235063971) (lf 15235063971)) (node (lf 13490495683) (lf 117656200593466) (lf 13490495683) (lf 13490495683)) (node (lf 8121016393) (lf 1103500669115629636) (lf 8121016393) (lf 8121016393)) (node (lf 3342703) (lf 855785095276511268) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 891813892429758502) (lf 286727)) (node (lf 125906229436579) (lf 1026926278626541632) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497987) (lf 131949851967546) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574767) (lf 7674512142180183867400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11611119757) (lf 15032860679) (lf 7674728344649111994430) (lf 11611119757)) (node (lf 103915728511117) (lf 1116987273641410604) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1080973870188331080) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315284696) (lf 8781541966586139164680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118207768879251) (lf 7379472332187444281368) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7896107282434980642868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1103478674856214536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638221) (lf 123159933288472) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705591) (lf 9150548930943806783542) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 1103489671851704356) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 6272613645666841002010) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 100066027552779) (lf 891813892698193962) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1035945572509204566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 963875881829974080) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753663541456) (lf 6493974564656153624584) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957257) (lf 123158724673543) (lf 8191291226307494019142) (lf 5435957257)) (node (lf 7449600047) (lf 963864886713696300) (lf 7449600047) (lf 7449600047)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 17249018097) (lf 8191020978444014092300) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619751945) (lf 8486313005409049673752) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 1035947773143072820) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043081) (lf 134702523580428) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309861) (lf 1071957876316946452) (lf 3309861) (lf 3309861))) (node (node (lf 1827007) (lf 1035911485635477528) (lf 1827007) (lf 1827007)) (node (lf 106115557105825) (lf 1026920779055136822) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 1103478677137915946) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7453250305681208459296) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 900814488306286603) (lf 1071957878195994672) (lf 13221601413)) (node (lf 12416589961) (lf 1117018062383415396) (lf 12416589961) (lf 12416589961)) (node (lf 119310502125765) (lf 8855473088855513284672) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 125359358771211) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 729109) (lf 126458467958886) (lf 729109) (lf 729109)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349909) (lf 900803493190123544) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 9150666023434607001652) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 1103496267847827476) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457325) (lf 7231844335302459260950) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454621) (lf 900818891990171700) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 119860189790266) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 134703329247300) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 1080962874132037639) (lf 972881985465417790) (lf 10268778629)) (node (lf 26941055131661) (lf 810742499382820908) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486230763019452426) (lf 1080983770759037000) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800663) (lf 891813890416492552) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 136347898544139) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 864790088797077556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 1035953267077333092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211535) (lf 7674737324360576057356) (lf 3211535) (lf 3211535))) (node (node (lf 1270046982567772170) (lf 9150449835259330035736) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11584834533905444192282) (lf 8412580088802280210486) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345490641) (lf 1103489671180615706) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522871) (lf 828759098526138390) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 1035927980323160118) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 131956025983034) (lf 13490495621) (lf 13490495621)) (node (lf 8121098313) (lf 1103512763877933126) (lf 8121098313) (lf 8121098313)) (node (lf 3424627) (lf 7453340379872779288612) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 85772107710475) (lf 999900283486847014) (lf 286739)) (node (lf 12148056197) (lf 105563586281536) (lf 12148056197) (lf 12148056197)) (node (lf 117661167575234) (lf 1008916280579260480) (lf 117661167575234) (lf 117661167575234)) (node (lf 110621361578709332299202606) (lf 6493929528659879837704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385041) (lf 126450682773515) (lf 7969885257028256448574) (lf 385041)) (node (lf 846773498580123788) (lf 8412580083304722071596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 1035947775424774230) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410180837560) (lf 5903624713299868942348) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12282159251) (lf 8412490000317058220056) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 8486403092794760036404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401625) (lf 1103490769484300296) (lf 5973401625) (lf 5973401625)) (node (lf 3244315) (lf 7010510426915794632724) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413228684) (lf 119856969007128) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575607) (lf 1035947773277290550) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 1103500666968145956) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7453250302382673575962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 14631010311) (lf 7231979454286396899370) (lf 1409392645)) (node (lf 15503515811) (lf 125358956576868) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 1080983770222166080) (lf 48933703852101) (lf 48933703852101)) (node (lf 140753663295664) (lf 7305631303900850290696) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1204243) (lf 1080973869248479243) (lf 8781623070961850581072) (lf 1204243)) (node (lf 35737416605713) (lf 1080983768879988780) (lf 35737416605713) (lf 35737416605713)) (node (lf 712787) (lf 1080981566769725526) (lf 712787) (lf 712787)) (node (lf 17248952513) (lf 828744804203675660) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573015638421454868) (lf 819738698957897752) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 1026943872423198772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 1103492968776024076) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260711) (lf 7969849205141493235732) (lf 3260711) (lf 3260711))) (node (node (lf 1297071879269580816) (lf 810742501396086828) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 7121298999747529801888) (lf 9150666024534118629430) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927719) (lf 1103496269324222506) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 855785095008075808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085460999) (lf 7969849220534656024624) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 126454307209318) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502125705) (lf 1080969472141819968) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 7010528434717234380808) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 136354475212811) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1116987274044571692) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 1035953273654001764) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7010555458514021908492) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 1026904284635545624) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622837) (lf 963870381587251254) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 1103472078725873686) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 828752501456273430) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 1026919681556774964) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1080973869248479290) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 134704671424600) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457381) (lf 7453250307880231714852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 100059450884107) (lf 972885284000301124) (lf 106507)) (node (lf 1351106279510458404) (lf 7896026213243641315372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698504387) (lf 1035951073020133448) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 1071957875511640072) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 864776900563173400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 1035926877187293236) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 10537361555) (lf 1008916277894905880) (lf 10537361555) (lf 10537361555)) (node (lf 12685058221) (lf 864791192469504054) (lf 12685058221) (lf 12685058221)) (node (lf 123709622460577) (lf 1103478676466827296) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 855785094336987158) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338083) (lf 105563585773626) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 126458870415418) (lf 1630279) (lf 1630279)) (node (lf 16040878283) (lf 1103512764549021776) (lf 16040878283) (lf 16040878283)) (node (lf 3408249) (lf 7674728330355460833316) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 900803493189844999) (lf 7674701309857208188966) (lf 1204357)) (node (lf 125906229436549) (lf 1026930676673052744) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121538) (lf 9150485886046581620800) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584211025) (lf 7453160220494521352200) (lf 7584211025) (lf 7584211025))) (node (node (lf 647215) (lf 1026926274868150279) (lf 8191327250706466537534) (lf 647215)) (node (lf 3288719399) (lf 1008916279237083180) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1035951073959657558) (lf 1712209) (lf 1712209)) (node (lf 17181868220) (lf 6493920523659648335884) (lf 17181868220) (lf 17181868220))) (node (node (lf 963870386017198226) (lf 774702707247513624) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107957927) (lf 981902378591240244) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 1103503963624030216) (lf 8120901705) (lf 8120901705)) (node (lf 3178785) (lf 7010555462912068419604) (lf 3178785) (lf 3178785))) (node (node (lf 1319063) (lf 1117015863091724312) (lf 1319063) (lf 1319063)) (node (lf 175926223028272) (lf 1026943872557416502) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103486373450989606) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7969786158045244817434) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 125354795368459) (lf 8191264189316566958122) (lf 4630683653)) (node (lf 12416508069) (lf 14631010430) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 1035951072483262528) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 6272631650169745866760) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1026938369496236043) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1035951071141085228) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 136354476015736) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 981884784525885464) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 123157382938676) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905540248) (lf 1103469879568367636) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179))) (node (node (lf 10805813401) (lf 119858311430188) (lf 10805813401) (lf 10805813401)) (node (lf 9445602264933327044768) (lf 963875879145439290) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 1103489672657010736) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 999900283084193824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 98959939239947) (lf 8191264192615101841456) (lf 581639)) (node (lf 32438747504683) (lf 6715425585324827770924) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 8412679177889687191624) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007269) (lf 7969759126551875895304) (lf 2007269) (lf 2007269))) (node (node (lf 3556941829) (lf 1080989262411497483) (lf 3556941829) (lf 3556941829)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 1080990369439416422) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326217) (lf 891813890684928012) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007049) (lf 83571339903000) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184537) (lf 1035927976698921014) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195735) (lf 134702523662358) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 98966516514868) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 1026938369496236090) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 1103496270666399806) (lf 8121016421) (lf 8121016421)) (node (lf 3309929) (lf 7010555471708161441828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1155085) (lf 1026920777309929483) (lf 1071965575314260038) (lf 1155085)) (node (lf 97318390292645) (lf 8486322023603420708908) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 8486529204579442917448) (lf 14027366541) (lf 14027366541)) (node (lf 16577781975) (lf 7674701293364533772296) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238247673875) (lf 123155772538904) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447589) (lf 7896071253637961613364) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 1103458883646619656) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277077) (lf 7010456383720266088468) (lf 3277077) (lf 3277077))) (node (node (lf 119857237680274) (lf 9150485864056349065240) (lf 119857237680274) (lf 119857237680274)) (node (lf 1564735) (lf 8412616117599299239990) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 1103490771094913056) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309887) (lf 972878684648833046) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275589) (lf 125354795368506) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 1035953265466703930) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973761226) (lf 6051162634893771505672) (lf 15973761226) (lf 15973761226)) (node (lf 3506553) (lf 8191264186018032074788) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 828759099599880230) (lf 155653)) (node (lf 11611185315) (lf 963875883843240000) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 1117019159478976570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 109955995090951) (lf 1071971072872398928) (lf 95118293049477)) (node (lf 103915460059277) (lf 900814488306401324) (lf 103915460059277) (lf 103915460059277)) (node (lf 13960249484) (lf 9150620998433449492552) (lf 13960249484) (lf 13960249484)) (node (lf 206716307161176) (lf 7453376393276635529224) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044238822162438) (lf 85772108546072) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 8855301945472603127860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1103472077786349576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293463) (lf 7674566191972782178324) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 8855401009271242670104) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 8412679167994082541622) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1103478676735262756) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 1080947480969019403) (lf 7674638261661448142890) (lf 1597603)) (node (lf 56628540203047) (lf 119861130002518) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 8486466149786613104704) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 7305604282303086018568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957261) (lf 105561572507655) (lf 7674755370644922777670) (lf 5435957261)) (node (lf 7449468971) (lf 900814491930394668) (lf 7449468971) (lf 7449468971)) (node (lf 1513271052884049936) (lf 8855464093750886432854) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1720444884563509310) (lf 7453151215494289850380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619768329) (lf 981883685014241304) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669463) (lf 963869284760207412) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 1103473177566429196) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178789) (lf 936849887495585812) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 1026904286380720152) (lf 1826971) (lf 1826971)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 134155788370084) (lf 1103500667102363686) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342667) (lf 828753601639006240) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 10470014987) (lf 891813893100847152) (lf 13221568645)) (node (lf 12416589989) (lf 15033663614) (lf 12416589989) (lf 12416589989)) (node (lf 5973286921) (lf 8855464081656258527296) (lf 5973286921) (lf 5973286921)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 126458467762187) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 680005) (lf 125358956331108) (lf 680005) (lf 680005)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 9150404799263056248856) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 8855473082258443518004) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1103486372243030036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 6493974572352735019030) (lf 3375405) (lf 3375405))) (node (node (lf 15101075617) (lf 94568470003756) (lf 15101075617) (lf 15101075617)) (node (lf 5033746499) (lf 1080969471201902650) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1103503966308384816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 7674737335355692335136) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285319) (lf 891817192172601406) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 1008905284120641580) (lf 11544125602) (lf 11544125602)) (node (lf 972891882211819656) (lf 123159933681736) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121147479) (lf 7674638242969750470664) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657349) (lf 126452293746699) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140480991253) (lf 8855256909476329340980) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110882003) (lf 136354475262072) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293453) (lf 7453340366678639755276) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161576584) (lf 8412580072309605793816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414164371814629402) (lf 7896071254737473241142) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025179345) (lf 1103503964563554326) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 7453250300183650320406) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 119858982518838) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 15034171450) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098341) (lf 1103512763743715396) (lf 8121098341) (lf 8121098341)) (node (lf 3482023) (lf 936849888569327652) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 909828290939273254) (lf 155659)) (node (lf 12148121765) (lf 1035933477881299008) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520195) (lf 136347898544186) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291535) (lf 7969660047360073564168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 94568470126724) (lf 15032860683) (lf 7969876249829001691198) (lf 94568470126724)) (node (lf 103915460010125) (lf 94566456180780) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1117002667207360584) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 7969930263337716285448) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282175639) (lf 7895981166252251250712) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 981894682009731124) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 134702523547656) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 7010501419716539875348) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 1026940572009267224) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216672815) (lf 963870384271835190) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 1103490771363348516) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453223280784909303834) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 10469457931) (lf 936849888971980842) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1080981568782991446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973286983) (lf 123159933616192) (lf 5973286983) (lf 5973286983)) (node (lf 140753663541424) (lf 828750301493461000) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 3288604689) (lf 1026930672914726923) (lf 8781587036667273412678) (lf 3288604689)) (node (lf 1450033) (lf 123159933452332) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 9150621006130030886998) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 8855247886883911794712) (lf 48930482233365) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 1080983769416859700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 1103486371706159116) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619568790) (lf 9150666008041444212760) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115288670369) (lf 8855473083357955145782) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927779) (lf 134702523826218) (lf 7449927779) (lf 7449927779)) (node (lf 3260753) (lf 828759099197227040) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074183301) (lf 119858310512647) (lf 7231979457584931782704) (lf 11074183301)) (node (lf 828759099600830600) (lf 125354795581540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 9150620994035402981440) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 126458870415367) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1035922480751755308) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 1117024663613931632) (lf 5973254165) (lf 5973254165)) (node (lf 3547567) (lf 7674611223571009454092) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394325) (lf 963853888912834584) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288703129) (lf 1080962875072053300) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489179290) (lf 1103500665894404116) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 7674566193072293806102) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454617) (lf 963869286773473332) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 123158724673594) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 134703463465030) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342687) (lf 6494019616045590200356) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490004101) (lf 1080962874132037643) (lf 999903583229689918) (lf 13490004101)) (node (lf 24741897609229) (lf 819749694074175532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1117012567778066504) (lf 14698504387) (lf 14698504387)) (node (lf 8523800631) (lf 936849886690279432) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641530511650192507012) (lf 774704908015599640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 900818886352912436) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653084887) (lf 9150666049822886068324) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 155032951603210) (lf 864774699795087384) (lf 155032951603210) (lf 155032951603210)) (node (lf 12953559221) (lf 8486367065097252634678) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 1103472079396962336) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7453277321781414592534) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 1080963976596946998) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 136354072559674) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621357445350457416) (lf 1103496271471706186) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539315) (lf 7674701308757696561188) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 774702701744422923) (lf 1071957877524906022) (lf 548883)) (node (lf 15369412773) (lf 963880281889751112) (lf 15369412773) (lf 15369412773)) (node (lf 126457260597442) (lf 8412616123096857378880) (lf 126457260597442) (lf 126457260597442)) (node (lf 16175194343) (lf 828744803935240200) (lf 16175194343) (lf 16175194343))) (node (node (lf 647185) (lf 131948912001035) (lf 7674755366246876266558) (lf 647185)) (node (lf 846771849111306380) (lf 8855301941074556616748) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 1080983771698561110) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 6051198665889813790732) (lf 2105589) (lf 2105589))) (node (node (lf 14429642899) (lf 8486276976612030644248) (lf 14429642899) (lf 14429642899)) (node (lf 11437512784544503578646) (lf 8855337974269622157364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1103492968507588616) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 7674593213570546450452) (lf 3277083) (lf 3277083))) (node (node (lf 846763051944411276) (lf 1026943870544150552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12886466742) (lf 1080983769551077430) (lf 12886466742) (lf 12886466742)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7969759136447480545306) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 14631010315) (lf 7674701312056231444522) (lf 2483134469)) (node (lf 15503646887) (lf 126458468204646) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 1117012567241195584) (lf 5436416069) (lf 5436416069)) (node (lf 974947) (lf 7674566185375712411656) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1117002666804314119) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 1117012565899018284) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 125359359737956) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 7674521151578461880332) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573011789929414664) (lf 7084369463003828371480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 1035951071677956148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 1103496267310956556) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309863) (lf 8781505944386189901844) (lf 3309863) (lf 3309863))) (node (node (lf 158331889188880) (lf 819749700650844204) (lf 158331889188880) (lf 158331889188880)) (node (lf 9445602264933595545776) (lf 1080963974583681078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 1103500667370799146) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 891813892027105312) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 1080958476085461003) (lf 7453367408067613327408) (lf 73735)) (node (lf 101166882275464) (lf 1117024659453182064) (lf 101166882275464) (lf 101166882275464)) (node (lf 119311039013061) (lf 1116998269160849472) (lf 119311039013061) (lf 119311039013061)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691))) (node (node (lf 29138736029715) (lf 1035953265466703879) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 819754092120686644) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1080989269927788644) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 1035911484024504344) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 119858981716022) (lf 136901614280857) (lf 136901614280857)) (node (lf 192420910907470) (lf 1103473178237517846) (lf 192420910907470) (lf 192420910907470)) (node (lf 3309873) (lf 7010501420816051503126) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 1035926880811532340) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1117002666804314170) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 134705074077790) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 7674611236765148987428) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 864791188308672523) (lf 999906881764573252) (lf 221195)) (node (lf 1351106279510458380) (lf 981884785868062764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027415749) (lf 1080987069293920328) (lf 14027415749) (lf 14027415749)) (node (lf 16712130791) (lf 7231979435594699227144) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 900805697582202904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996995749) (lf 1080962874132086836) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 1080990362862747750) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178773) (lf 7969669061156398088212) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 8412616101106624823320) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 7896107283534492270646) (lf 12685058205) (lf 12685058205)) (node (lf 141302345441441) (lf 134702523744288) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522875) (lf 882806692101259286) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275619) (lf 109961632350266) (lf 55528894275619) (lf 55528894275619)) (node (lf 47833655337027) (lf 131956428636218) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040878251) (lf 1103503968992739416) (lf 16040878251) (lf 16040878251)) (node (lf 3424633) (lf 7674737337554715590692) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 900803493189845003) (lf 7969849215037097885734) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1035937875927810120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 900825487046672448) (lf 1646665) (lf 1646665)) (node (lf 7584210993) (lf 7674521149379438624776) (lf 7584210993) (lf 7584210993))) (node (node (lf 9961593105863934033926) (lf 1026926274868150283) (lf 8781623061066245931070) (lf 9961593105863934033926)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 1080987070233444438) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 69826975096895) (lf 828743704692031500) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1008923976355463220) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1103512759717183496) (lf 5973286937) (lf 5973286937)) (node (lf 3211553) (lf 7674638249566820237332) (lf 3211553) (lf 3211553))) (node (node (lf 1564833) (lf 123155503890456) (lf 1564833) (lf 1564833)) (node (lf 175926223028256) (lf 1035951071812173878) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806309) (lf 1103489671985922086) (lf 6778806309) (lf 6778806309)) (node (lf 3162443) (lf 936849887898239002) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 126454307012619) (lf 7969930282029413957674) (lf 4630814725)) (node (lf 11208532105) (lf 125359359230052) (lf 11208532105) (lf 11208532105)) (node (lf 4899512329) (lf 1080987068757049408) (lf 4899512329) (lf 4899512329)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 1035945568885194759) (lf 3422740499) (lf 3422740499)) (node (lf 11216124835161333678096) (lf 1080987067414872108) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 15034171518) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 828750301761896460) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 1008906382290108440) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117015867454570648) (lf 1103472078591655956) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244331) (lf 7969930269934786052116) (lf 3244331) (lf 3244331))) (node (node (lf 12953329821) (lf 123156846313516) (lf 12953329821) (lf 12953329821)) (node (lf 9445602263833815416992) (lf 119859652853818) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563297027211302) (lf 1103490772168654896) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408215) (lf 7231979448788838760480) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 864790088797028363) (lf 7969930285327948841008) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 810742494819418156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819716) (lf 8486466154184659615816) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007221) (lf 8191120055436793167880) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 1117018059967332359) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 981884786404933684) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1117019166458445926) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 936849886958714892) (lf 3178765) (lf 3178765))) (node (node (lf 6789122479188201341064) (lf 7379562404179991855128) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 1080963973643714614) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1103489670912180246) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 100066027585590) (lf 11208532131) (lf 11208532131)) (node (lf 4899512387) (lf 1035945568885194810) (lf 4899512387) (lf 4899512387)) (node (lf 6913040457) (lf 1103500668712976446) (lf 6913040457) (lf 6913040457)) (node (lf 3342697) (lf 7453277329477995986980) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887652990688889487364) (lf 1035927976698888203) (lf 936859785516154954) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 8855256905078282829868) (lf 103915728511147) (lf 103915728511147)) (node (lf 13960298692) (lf 8855464086054305038408) (lf 13960298692) (lf 13960298692)) (node (lf 16577781943) (lf 7969849198544423469064) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1026906487148806168) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 981890283963154484) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 1103463281693196296) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 7674539170375017906196) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 900803496814116888) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 8486403093894271664182) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909216) (lf 1103496268653133856) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 7231979443291280621590) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 131951865233466) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 1080989262411497530) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973761194) (lf 6272523563778688778248) (lf 15973761194) (lf 15973761194)) (node (lf 3539321) (lf 7969930278730879074340) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 855785095410728998) (lf 286725)) (node (lf 12148056227) (lf 119859653607488) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 126452293746746) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574823) (lf 7010429355525432049672) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537246853) (lf 109955995090955) (lf 1071975470918910040) (lf 10537246853)) (node (lf 103915728511141) (lf 123156845510700) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1035937873914544200) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 7674737322161552801800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893331) (lf 6715389545532692463640) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 9150449850652492824628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1103473177297993736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 7969714097152671875092) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 9150548914451132366872) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956079) (lf 8486466144289054965814) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024067) (lf 134702523777060) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 8781541974282720559126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106663500726404) (lf 94568469331979) (lf 7969786166841337839658) (lf 106663500726404)) (node (lf 10846928735012479320070) (lf 123159664885846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 8855401031261475225664) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 7453178234893030866952) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731785) (lf 963880277192015879) (lf 8191264204709729747014) (lf 2214731785)) (node (lf 4228243495) (lf 981902378054369324) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 9150611998930776129622) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884026638398) (lf 7674512144379207122956) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48930482233367) (lf 1008905282778464280) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 123159933517876) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 1103475376589717516) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195173) (lf 972878684514615316) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 8855473066865280729112) (lf 1564823) (lf 1564823)) (node (lf 141300197744817) (lf 8855464076158700388406) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099004218327990436) (lf 1103503965637296166) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 7305658338692754096160) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 810742494416699403) (lf 936849889374634032) (lf 10000375941)) (node (lf 11879620745) (lf 1035953269090599012) (lf 11879620745) (lf 11879620745)) (node (lf 99135164195684672269221896) (lf 9150611986836148224064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007251) (lf 828753600028393480) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 136354072559627) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 1026915281496997932) (lf 16174817457) (lf 16174817457)) (node (lf 679957) (lf 1080990369036763238) (lf 679957) (lf 679957)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 819738703521300504) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622839) (lf 9150620987438333214772) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 828750302432985110) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893785) (lf 819754098697355316) (lf 106113677893785) (lf 106113677893785)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 1103512762401538096) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211615) (lf 828753601907441700) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143286557491204) (lf 1026919677798285323) (lf 909831590682116158) (lf 9740205143286557491204)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 1026940575230492744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339658901) (lf 1117024657037197319) (lf 99516339658901) (lf 99516339658901)) (node (lf 169328347856932) (lf 9150404814656219037748) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441748167) (lf 8855473108646722584676) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 7969849200743446724620) (lf 3326221) (lf 3326221))) (node (node (lf 7969822190145161560200) (lf 8486367048604578218008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1414164371814563866) (lf 981890284097372214) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490649) (lf 1103512760656707606) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408183) (lf 7674611229068567592982) (lf 3408183) (lf 3408183))) (node (node (lf 12013854883) (lf 123157517402166) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 125358956118074) (lf 15369543875) (lf 15369543875)) (node (lf 7584129097) (lf 1103496271203270726) (lf 7584129097) (lf 7584129097)) (node (lf 3359091) (lf 972878685588357156) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 936849888703545382) (lf 286731)) (node (lf 11611185285) (lf 1080969474155085888) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 6051207670890045292552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139275) (lf 125351036928007) (lf 8191237178713918963774) (lf 139275)) (node (lf 846773498580123812) (lf 7896071249239915102252) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 123159933796438) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812229816) (lf 5534689831825006821388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429659287) (lf 981879286967664664) (lf 14429659287) (lf 14429659287)) (node (lf 34638307581975) (lf 1008916279773954100) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1103486371437723656) (lf 5973401673) (lf 5973401673)) (node (lf 3162395) (lf 7674584206371291693076) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 1080983767537811480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893935570990) (lf 123159933534262) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15369789603) (lf 1103492970386636836) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7674584209669826576410) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 105563585773579) (lf 972878685991010346) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 117658214187094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1026940574693621824) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124760752) (lf 7010483398720960593928) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436088337) (lf 1035937872303685639) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 35737416622125) (lf 1026940573351444524) (lf 35737416622125) (lf 35737416622125)) (node (lf 131956429430984) (lf 1035945570495938646) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249018049) (lf 6051207673089068548108) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 9150395792063801491480) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 1117012566435889204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043033) (lf 1103489670241091596) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211559) (lf 7305766418486741418004) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1080947481909264408) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 9150620988537844842550) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024039) (lf 1103489672254357546) (lf 6913024039) (lf 6913024039)) (node (lf 3293521) (lf 7453277327278972731424) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221666949) (lf 1035922479140667399) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 101166882275492) (lf 1080990364876013670) (lf 101166882275492) (lf 101166882275492)) (node (lf 119311039013063) (lf 1035933475868033088) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023603) (lf 6494019600652427411464) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 126458870415371) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 565269) (lf 131956026097776) (lf 565269) (lf 565269)) (node (lf 3383707) (lf 7969759128750899150860) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 119856968450072) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184565) (lf 864791188308705334) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 1103512760522489876) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 7969714098252183502870) (lf 3211569) (lf 3211569))) (node (node (lf 1008911880453062808) (lf 119858848301108) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13624729795) (lf 1026930672914726970) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 134703731900490) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 828755800930730020) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490135177) (lf 1116991671687872523) (lf 891820490707484740) (lf 13490135177)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 119860190232648) (lf 1663171) (lf 1663171)) (node (lf 7986798679) (lf 972878683709308936) (lf 7986798679) (lf 7986798679))) (node (node (lf 702645114753925252) (lf 810733705034629144) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916265447603) (lf 123157382381620) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881943) (lf 1080989263351119972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 155035032051722) (lf 7896107267041817853976) (lf 155035032051722) (lf 155035032051722)) (node (lf 12953559213) (lf 8855301946572114755638) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 1103473178908606496) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391803) (lf 7674638250666331865110) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 1116992773615976502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 14630764602) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068073544) (lf 1103500669518282826) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3252619) (lf 7969849213937586257956) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 83566776221707) (lf 7231979452087373643814) (lf 548899)) (node (lf 15369281669) (lf 119860190478408) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575462789314) (lf 8486403099391829803072) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16108085478) (lf 7010438362724686807048) (lf 16108085478) (lf 16108085478))) (node (node (lf 385035) (lf 136347495383051) (lf 7969903271426765963326) (lf 385035)) (node (lf 846773498580074636) (lf 864785694911365164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 119861129756758) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 6124985642184786214924) (lf 2105533) (lf 2105533))) (node (node (lf 118209782145171) (lf 8855211858086892765208) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 9150485879449511854132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 1103496267042521096) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293467) (lf 828755799856988180) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413179532) (lf 1035951069798907928) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 1117012566570106934) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 1103478676869480486) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 7453277323980437848090) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 15033663495) (lf 7969849217236121141290) (lf 4630618117)) (node (lf 126456052375714) (lf 131956026343536) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120437257) (lf 119859653361728) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 7969714090555602108424) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1117002666804314123) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 119858311184428) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 126458871365734) (lf 5839151123) (lf 5839151123)) (node (lf 1157561459784024256) (lf 6051225687487578062860) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10330573015638421438472) (lf 7379517368183718068248) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 1080987067951743028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903761928345) (lf 1103500665357533196) (lf 136903761928345) (lf 136903761928345)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247))) (node (node (lf 158333969637392) (lf 94568469446700) (lf 158333969637392) (lf 158333969637392)) (node (lf 9445602264933595545760) (lf 1116992771602710582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365607) (lf 134702523875376) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 936849888300892192) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 1116987273641295883) (lf 7674728336952530599984) (lf 188423)) (node (lf 101166882259080) (lf 131951865348208) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455598217) (lf 981902379933417544) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108019663920054450) (lf 7453250292487068925960) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3556941843) (lf 1035953265466703883) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1117018066946818148) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 7969786150348663422988) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394313) (lf 1080947480969297944) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 123157516599350) (lf 12953526425) (lf 12953526425)) (node (lf 192422991355982) (lf 1103475377260806166) (lf 192422991355982) (lf 192422991355982)) (node (lf 3326257) (lf 7453223278585886048278) (lf 3326257) (lf 3326257))) (node (node (lf 2886000675) (lf 1080962877085319220) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 109959619084346) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178857) (lf 7969759141945038684196) (lf 3178857) (lf 3178857)))) (node (node (node (lf 352267) (lf 123157516566535) (lf 936857586492899398) (lf 352267)) (node (lf 1351104630041640972) (lf 1008906383632285740) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027415693) (lf 1117015866312949832) (lf 14027415693) (lf 14027415693)) (node (lf 16712130775) (lf 7305766411889671651336) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733705035423876) (lf 963856092365504536) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103915996995733) (lf 98964502691892) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 1117019159881777254) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 6272586620770541846548) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 8486403077401597247512) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 981894682143948854) (lf 12684992669) (lf 12684992669)) (node (lf 141302345375905) (lf 1103486373048336416) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211583) (lf 891813891356016662) (lf 3211583) (lf 3211583))) (node (node (lf 29140078338053) (lf 14631010362) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 136354475212858) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040681643) (lf 1103512765085892696) (lf 16040681643) (lf 16040681643)) (node (lf 3449251) (lf 7674755351953225105444) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 1026904284635267079) (lf 8191246172719034187814) (lf 1597573)) (node (lf 1368103) (lf 1080973872201597000) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 981902379396546624) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856716849) (lf 7969669054559328321544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 1035933474257109003) (lf 7674737355146901635140) (lf 1140957193)) (node (lf 7449485359) (lf 8486403088396713525292) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 1117015867252473942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768341) (lf 7084360455804573614104) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 8412679166894570913844) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 1103463281961631756) (lf 8120901657) (lf 8120901657)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321))) (node (node (lf 1826977) (lf 8486529178191163850776) (lf 1826977) (lf 1826977)) (node (lf 175926222913568) (lf 1080987068085960758) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778560549) (lf 1103490771497566246) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 7674701303260138422298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 131951865233415) (lf 8191291210914331230250) (lf 9463472261)) (node (lf 12416589991) (lf 126458870857830) (lf 12416589991) (lf 12416589991)) (node (lf 5973352521) (lf 1117015865776078912) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 1035945568885194763) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333661712) (lf 1117015864433901612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569923) (lf 1035953273251348580) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 828752500785184780) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 8412535036313332006936) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526455) (lf 8855464075059188760628) (lf 12953526455) (lf 12953526455)) (node (lf 1117012018962432152) (lf 1103473178103300116) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260715) (lf 8191291198819703324692) (lf 3260715) (lf 3260715))) (node (node (lf 15100813469) (lf 1026915283510263852) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 123158187737146) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1103492971191943216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7305766425083811184672) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 900818886352863243) (lf 8191291214212866113584) (lf 40133852274697)) (node (lf 10994466657705893576714) (lf 7379508371979579588652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7969930299079227113608) (lf 8855401035659521736776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023543) (lf 7010555456314998652936) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 1117018059967332363) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 1008906384169156660) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 126458870612070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 972878683977744396) (lf 3195149) (lf 3195149))) (node (node (lf 7969714099905612644488) (lf 7896071238244798824472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9150449853405433594008) (lf 1116992771199549494) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321431) (lf 1103490770423824406) (lf 15101321431) (lf 15101321431)) (node (lf 3473717) (lf 7674593214670058078230) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 864791194482769974) (lf 11476967587) (lf 11476967587)) (node (lf 6778593349) (lf 1080981565829988410) (lf 6778593349) (lf 6778593349)) (node (lf 8121098343) (lf 1103490773510832196) (lf 8121098343) (lf 8121098343)) (node (lf 3285391) (lf 7674638258362913259556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1206973497100812292) (lf 1080963973643681803) (lf 972888582535184458) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 9150404810258172526636) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362766885004) (lf 9150611991234194735176) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632912558071889926) (lf 1035913686403563544) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 1008911881727377460) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1103464381204840456) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 6493974571253223391252) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 1008923974476415000) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 8855337975369133785142) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564843680) (lf 1103500666699710496) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 7305766419586253045782) (lf 3375425) (lf 3375425))) (node (node (lf 10773348923200854310916) (lf 136349911810106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 1117018059967332410) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973564586) (lf 6493884492663606050824) (lf 15973564586) (lf 15973564586)) (node (lf 3187075) (lf 8191291207615796346916) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p42618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1648fe91570e621fbc3bc43b387761a5c1d947a58efa1e92387c7ff0e1d48f603980a304de00d403e51bf8bb20aea39ac019237e1cd291dc0b5023e03fa91cc3c707e148de20785068e771cec13050d5808a435291ac62122a548ce67785db19e948c65c98b950bb22e42377c59f19cd08a602c8228813b1bbc04e522f8a521494038522d878e48ae2798412a45301641879182a44f14cc2c04081a3360202912c9dd070a27ca37dc7df0df5488e3c786d0a4430d1419746eb813a1e7c375521fa39606e290ec00700c1460e8c1809ca4370a848ab51858f221e7e400879e8dd3015404e86e90ffe1b44032800722b51e4e04e918502011bb604e86e90dda1ffc3f786d10f26018c0048400a43310dc24e5217895618ca908c075242148561cc8a02a427134c8d65169861e45a2908c0bb061e46b2907c02b0101483636a873ca417015421584028de71bcc04e5209813a1ba43ff86d100c9481e025808ca40b01540928100a4071b543d552018dd202728ffc42b0939456e8ad82288fd3200c3f48640a3e301548f851fd86c20e3a8fdc6d50ea147e62258412a3ef0f1c20951f5824a47ce053806980aa01a28f8c02f00c147be09280a7053645a28f6c05522a147ae02a8031087a018a8f4c399057945a602a918f0f961cd41138013000e45a28c7c0550db21c148c75183a30608b28f3c7010e2545b600c809d22da1af28f2c7cb0e81478e0d3832e8f1b1fbc3c647998efa1e628cdd19b01394786375809ca2df0d8404e916f02d5438604e90e10939477e04e84a321c3438437451dda3820e7a8edd1af0365476602a809f00fa018c8ebc6d50dc1475605d80fe84bb0d8412e51d380ee09728e8c199032d473e1c0839aa39b20243b7c8030edd472e380871e8e7f1f7c39f51c98f621df437351c78e821f2c37251c58512468a8e1c1cd0b0147063fa87828d8b1b143d851bf8f961b0a365c6cb0f6d1fd63fb87f48de31bc404e51bd8f821f3c40647b390061eca896c11f05d1441616782e88e731ce488282b88edb0e6c896876ca27b44f417351bb895618c28dcc2cf05cd46de16a838b06c92016403880522851bde37b88010da546d60ce83bca3570b3c8d5473b813a45b439d51b38ffe1ce28d8c7ef0e6146be38f86d58fde1b528d6c057013a461408251ab85ce44941b251a9900e1db28d3c07304de02028d2c3450729462639d9189057543fe02090fe8dbf200436f5153a2a60aea8d1c0490119464603b805903ae464412f872f2343200439d5183a3061cc28cfc1cb0779467602c9190a3371ba43ff86dca2ff028c13782ba938300fc046472d938227540fc8a468d8f1e64362c09d0d8e1bca35dc72d0e6a1aec36286d10f2e45fa8ccc6ed013945fe8bf8064a32f1fbc3c951958e6a1f2c3cb51938eaa0aea8c8c1d70451463e030800501fd463603e82b923171b7c8c4c8010e9d461e8c2809ca303460404e47018fde1c028c2c70123071fbc37651818dde43ec07f47558d8a1d528bfc009080545f60c3914ea2f71ffc37e517980ae45aa8a8c061013a454436851778c3a0af28bac7df0e2945968b2872ca2e71ffc396471190021c423c7c7ff0f1d45c604e916f8e2245b640086eaa2d7027437486bb0e3606d2381c7030fbe1cca8b4c0ff00c2459e37e91658ffe1b428b1c8010ded45862288500a2bf1b1439a515d839615fa8adc735013a1b14378515986420e941ca515783ae089a8aac2b922a702743a691518ffe1ba28a7c047011945362a8857ea2170854885476b894e18aa366c6cd0ed54496892876ca297079c0f48656a293087c18946cb8d961fea8a3d12b0d9f1b3c402514582220cca8a1c6610d49447e88f876ca2830b3c89fc68505d244f63f9875b90061d6a89bc65d226d44ee3c1839a8f771eec367c6cf0fe21a1289cc3750d3544de16b8304a26b1964355868ca2671964355868aa2631984342512f83c6009a896c6cf0efd44ae33686a4a2530e7418a87658efe1d7640387648d931d741ce86c90f05449e4029125900e1d62891c2cd05d1448607e83148fd71fac320470b8d961c2a88fc8070fe1447632c868aa237072c2c051198d921da418a5117900e1eea88ac7f70eb9444e07e84e0a223191486442b7856e06c41cf510f88e211f2886c66d070a0c4a140c1df05020992871c4890c42438a885c65d06960db41815109a2123a342148e888d271ab43495109887e10b4743510785761cb4882c7ff0e99440e1b7869aa203105433d8412a1ff052403850fd8f2a43ee3ef870283c707840f186568a0719ec20a8502a1f319dc2b150f782b2150287ac15708b601c2879c64b0ca21412871c009000210a420090e3093d43c63578692a1df19d434847c582ae1164038414d829a15022acc48b094215643d387ff0f8904e609c90ed818203ba875c5310d2543a632c8692a1cf15b425750e587560b22871c78f21c31ffc3d345098a12193428150df8aee1a6a2b5c56b0d35437632e82150b51436e22490d9878e105286bc4510829435622b8070a1a7114420950d188a212ba867c4bb097a195432383030417086c1058026a19b0ddc34d50cb8c8e43261b8869aa18f079413250c58b9242d2861c6a321831fc485fc807100942f633285190d0942ee2888c9ca173199c34250b785aa0df41b150b583ca08da139c2b504e5) (q (ReplayFast.packedGroup 6 0x4cd60cf8578a6671ac434d533180de059a997c6b1095a1602996c6050aa21a82995c2cd070a0c52994c36d0d354c9e16b8306a64b0db4182487d90fa224a991c4710a9d4c862a89142a63f07242bd531d8ee24454882531b8cfe044419853198aa2152a44fc58b0bf521f6472807500ee0da48db8367059e21f41bd838110d2227c19c83750d6a4c5e0e583b6a62b11c42a453138b1e009a988c6970c554c3e35982c707794c363f98684a617196c34d53098d661a6a983c20d06114c162c7858d004d4c0e0df857ea60347041ce52ff856a09d297ec15303214bee2c585a4a5f30b3c1b452f785820ed297ac7f50d090dae16a838b06d54bce02c8797232e457c8cc800f045147e61e391f887230d841c852f18dbe1e4276ac0ab013e02a476a52ef878a10c4976c40325d7488c03252e9a2f61b721c7c29d07320e3a973c03101524b9621e8064a5c716442fd52d381464b4a970d22300c54b7e25c8548a5bb14cc2bd52db8732476a96cc30f01fd4b5e25c855b0a914b561e384fd08254b4e01b807ca5a309a40ea9188a58f45f40c3804705164b1a967c4d702090c96279844f02360c9420952cd8116064a965c02f00c9490e9428616a14f166492150a5a14e122c24a90a4a14f42c424490a6a593008c06280c70836486e2df85c50cad1cf60eb82a106c2098439e91b124350eae1d583ad22fa061c02392c785124a5a90dc30f24350c9618e8325258b0f4c1e88656a58701dc151873b0de6005c3cc8400a2df01dc151916ea5830dd4181473b80ee0a8c1b0873aa57f45941145157861e455c3818226a57b0c3c05a921b0e0603fa95dc3b107561a6a95cc45b095d4ade2278418a56b030409d80eea567192c3465195a32a08aa958c2d706054abe229807087530ea434d52ad805610dc955d18300c54aa63d884a2a54f0b24312869aa54b1d941cd52a38b16168a950c2c1138118a6314869aa53f16142d0529d813e00ac030529b86c20a8c38791b32532004c130529986c205c28ecc1d504be47640ff529781de03dc0628302a52b185c2c88600a5270f0420052918efa1cda947c1b500fe1b7c38e528da4220fc2945c229002e100a944c29b0b66187430852878b1618028cad195080d4a162c885d2a507480c24e5281a35e06d2926c26d249949fe8c18060a4fb0b3c1b14ee98b6a3ba293dc2e70eb61e041cd5279820243ec3605277851a1a6a93ac4eb0825472e26b81b523960402883d107045149ce26e8104a4e3008410e526f81c6081c013526d8202479c0b6526b8c02162c2cc821ca4d30e5c1ca5267878e106a932c06522ca486a931c6d500c9498632e865906bd497e3618758a4bb16d492dc3c1080547f625391fca4b312a431951898532462412f525780920a3492ac18b0119494e01080cb060a0872928c6d500d1493e3668640a49b00d40ea807d238e097a39cc07704d2075439c520da41a019290cc785073948461e683cb0cad483e03091672495482e18992018eba1d628f4c6ab21d14766394873c900f028c01a826f100d464617f918d809a03ca8c1c6d322b71b7c03f50eb8dc201fa19ac12524950cb6196864f0669438e116919508051ce614c87388ef7007c3bd480780e64632040c0730101200e02c915a900301648c146bb80b61aea281c5030a091cfe151873e84bb01dc12e47ff815648623fbc48b09451fbe14e91e88fdb0a9c90847eb80e647623f3c0b121c51f96244920a8fc701cc90747e1854246423efc65921d5019602a806480c30154030406780aa019a031c05500c5089e02c822684bf01dc12f416d80ea05b20b8c07502e1101602d84048807016c201407d80e601f2200c05b0801102602d8408880f016c203416f80ea05ba115c059045508be02c822e845b0164116410580ae0412080c0570201040e02b810288d301e4234407f80e601fa041c0730105098603b826088d701e4235468b8cb21a2a3ecc7f70fd51efe3fb87be8ed31fdc3b4474790061d1a35fc7ef0d7d1f3e3f787d88e531fbc39446f98fde1be23cec7ff24011ae63ff86b88f0f1ffc3ce47858f0e1e123bac7870ee91d8e3c387628e1b1e1c38647c18f9e1f023dbc7cf0f6d1f563f287d48f371f943cd47d38fca1f4a361c8070d851df63be87e28fbb1df43ee47cd8efa1f323d8c77d0f611f2e3e587e08fb71f2c3ed472b8f961caa3e4c7df0f911f0e3ef87c28e431f7c39046bd90021af23c5c8010f151c9e40087268c831fb432046c38fce190200cc6c300311b0636080188d7f1afc00c46bd8d7a006235cc6b90031476e053805523b5486e02c921aa49702ec07fc05701fd1a4e32c8692a1df196487750f18cb243c22d2c65b0b490c1e32e83068613197418445a38cb6168a2d4c65b0b51169e32d85a6860b1974182430b8cba0c2a181c65d06051a3632c868c8d231964348468f8cb21a3a924c6752265491e1e784128f8b01143e247398e72097a922c0c101e5476e8ed806082d701d405b816aa487165c01352418d6e1a6a91fc277243b1d7c3a5c7e50e9547f635886328d1714ac33b868aa3ab0a74056839905711cfe03b83610e7e05aa8abc059061e47523bdc02301e91d062b981ce8dfb02a402a8361053a475437e87ff0da2015403b918f0f961d0490e82608ef3113c257473f84c21c5639f87148e631f2c3bd43bb854e) (ReplayFast.packedGroup 6 0x51422d93fea92b074c1538226a56b010495a54938b2a009a822d1f7208952461e1846aa91f027c9b58060a91b00f421a859f07c150461b99410a917165c23785faa9130ddc9995369805a4da29fcc01f27f2521e16b80f2a90b077411b5483853a02c431091dea903007c209547f8dc21ca40ff547d8c8e190c28546cf8d9e1a82a3dc033251d51e63978228a8ef02b43c95461814e00b4a304221806601cc05a946701421b8436e87010d7e1e7411080fea8eb1cac0ff547389ba0402a38c26f03a60a6c40391a7072e1b8439491b1272a089c171830d06bd517e21e945ea8df062c34d47bb8cca1eec26f546d814e5182a35c43d1bbd51a603b81d70d79519e050807e881316d414d80ad25e610240088017280d5196a1f8e7f086a3a1aa31c5710d3550fe214943ea8c304949408060a8bf110c84f545d8aaa1f3438343af8f6613421d4c3af07511b1636284a0a8b7074c11354598c0e0e149c547b98f721d8c17654578cca1a12a2ad1d723e1514e21e8445214151460eb8802a89f16cca01519d85424672a26c7270e9d510ea218e8887f30a6c0e9826f010201f41fc86e1236208a2a25c42d087239faa24cd19085a344aa23c26b04de38eaa22c43120ed510e2118e82a8831fcc3ad912283b7110c22290a883b3076c0ec86c2a87f108c740543d8b121692a1dc6510c96141aa1cc2a722d117563ad82ec8ba3175432585d0a86f109483846298c520952a1ac4431cd5151e2a38479031d50ce33086a0a86311c42fd542f81161212a16c1d3280d50ae1c09142a8530f142355427a84a39aa976c017000e4bb2a12c42b086e41ba978d2f100fd0d0e33c8343279d49ee166927aa84747ec15d54219cde049c70a541f823e3852780cf01024a04ac7774f019e0204847a3541d845e1c0c08253739c3a047c7055021a6e605b280fd41d203e16c4810541d8b6a16cc857541b870a44aca0cc39b282f1e1440748e386ee238aa0ac75b05d1504e092812b1de51bde37b8060a8230864a07c8c5060550362c485d2a8171b5c3ca842b0802002403154098bee17e42e654078536200a35dc6bb045150161e084210801500e0e982a90451500624e9263a4c61eaa9ffc03f00e147963c687a0a3a702dc0b6471786c209ac38b8171000a004c8e947178e2e45d48f286e304ba001c03e51d38532474a9fec0bb02094fee02b86f0a7f312ec1ebc3d70cad49b605d811f24d94fde4e980d911f94fd635893f3895616029f8c9410bb624fa9dcc67f0cad440e35a9102a69319e41a3868e8f6b0f7c3da84d10c7618fc2d093b905d11ed63da87b90fa61d8c9a453ef867a4d429f6c359279d4fae1409286a7d311c424153e78b12168a9f2c67f0a014f8e1bb808b05254f861f283ed004d4f7e1c2839ca7bb391c804842520154f6e33a93cea7b3083418552bfa57e01927b5cf6b200a0c3c82153d780de095a9eac36d06054f4e1378ecaa7a319d434653cf8d5e1a329e6c52727454f2e0e683bca79301bc0b253c7858e18ca9e2c6050d454f0e30a862ca78308542d253bf8a5a14129dec75b22094eee28f80d9227d4ee63e9875ea76f184c3e586f09da709b41348ed2a76b1fcc3ad91b89d833b041358fdaa76719cc89053b180564bbe24792eea75f199c9d75119a232202a9d6d3ad06294ebe18a8685275b1b343fe53298cba4ca29d5c1d70d714ea625c854ea6c700ac9b18062a74f199c16a82e924020c5289cc65d22714e962538580a253199c16a837d22514e8e33b868ea7431f64405539fa3d6459c07f539d83d607b432b45bb8b76101a9cdc0bb0f254e6603c84910f394e5e1539198a72b074c0fe539381d20c2a9c8c4f907a2106a9c7c0a901563f7a9c6c12902054e2e33486a2a0e741cc21b908084f709ec9c4c1df04c94e1e0218070a70b1ac431653838bd2179464153818bbe178c2ed8c7c900b20143f8537f8816009a980d30121714d7e33b935ea5c34b84200537d9d5204a47474f8781ba1bdc03146399f0e16cc7ae4319891210ac975840686230c4431c8318a3a709ac8e947438efa1d0a8e9c07d238e474a9bdc48b23bd4de68c18064a6ef172411b5375878e11fa9b9d17526e31b8c03f536f817605c29afc52726bd4d5601a9354a6db00ac03f536ba3ae01f29b4c0a900c14d9e05a80bb1d214d9635e86d2a6c71b4c36f87e28f27015c3c951e782e2479c080536180a2009a9afc6ad22394d760ab8070a6b7164c33e8656a6b30a640ea826904bd4d5e24b85b108054d56137918b80fa462c15d535389d610628c3d18702054d4616b837506094d2e88a8782a28f0e2c8a348e38116065a1aac3550609235e29a8692919f14d42be489386b243c243ec0e7060921a61068302907b1abc34d40f78972152a078c0f7003603c21b4c83d10fa238c32c8369119e1a6a428c65926950da603a807300ee0ddc1ba885110d2224c16783690ee61d2c13b81f103f24bec46b48cf8d5a233a9a7c3cf08294d360458296a6971aac34d534985d618f42d05347a23a192c2d248c58ca6169a45fc1af0af921f646788c510fa239428888be91cb11c496b487d91ca21f43f9913090fb1dbc467887d10794d161c08366a6870d34185532d8cc2162c2388549265a17ea9a0c111267f19fc285533d8cfe0cc299dc6b3058e18b299cc36d042a0c2a99bc6b50af1))) (q (ReplayFast.packedGroup 6 0x58f63568531274958ee2539226ac7319ec32b94938b26524aaebc1c706ae4f222cac5952bad58deac48026ac6b19ac07e94bf2c6746f427048058cc22012b18c4a9278d559e3599566a4bf07e4166925eab7f0b34adf562f840e084c013562d8cfa08d42c9840d0ba558ae166866d0fb158a61ab930eabab19fcaea562789521212b12c4bb26b5588e8e4849cac4301bc231561f8f0e1b72b0ec18308fd586e1098308a61b199c98656198a3e14444bf559185d256442705617813a1f242aa556f81b255ba92fc67324be0f5ab0ac087032d584e15a8f70ac230b3406c82e8ac1f05a40c8560d869e4f3a938c04d24e1582e1ac93daa26719dc29591328d2314ac348560986a61a42b03c35d0d2158161ed85a0ac0752fc89383d695b719ac3368adaab7f07e4adf54f983f253e413b5601a6960ba2affc2c904a157f600e802101e557ee06c81f90f6957e61238460abef06440c995f5808e03ca861d0c30d0957ce066811aabe312ec20583d890fb0d4443e55ef869a21f2af6c2150b4d57ae25d8656abd303ac10d8308abcf1a3487486770a7557961ac930eabc70d7434655e1868e1a42aefc66918b94bf60ac92fcabbb0acc157809cabb712e4acc55c98cf65722aecc40f08c9575e11985d2abab0d148a255d38ba608f423155d18b12169aae7c40f2a5157361668314ab9719f4ae4c40f0ba5571e1ab8166ab8b011412855c3842e16a2adcd5b91335570628d851f12e556fe91f82e6ab7b0fa42d155bb8cda1a8a365c6cb09a156e628e8c76ab6f087cadac2cd0cce0c4aad9cb390a362c3aad8c51b16f156b6ad685110a363162ad7c4130ba156b663b850f193d56ae33086670cc62ec2ad4c2150611569e0ce8190ab4b569428c852118b156964b9851512fd568e333866516c9568615a839aab3f08ec346559d8cfa08d42c485ceaa9319f4aa4559b86f65066a0c86a2ab33104c2e95597aa160e14a0c54f9a9f21d22acac53721dd564e4e08460ab231d6c3de558f856a56360fc927aab171ff485c55898cfa165432b558793821212ac2c0d32245560e2c782090b49560633d8656aaff07e4560557d815a50b2abdc359058e093a9e3c6b3278d55e60fc9577870a49eaa89d5130a015556156955484430164110557580a20fc2986c2cd0fd24c32ab9c6430c8a1732ab8c4dd1d5555be28e87b4aadb1f6c3cb556b859a19c436153138b5216941f79312aad31acc92c5567858e0ed2ab2c67d0665558e29786772239558633e952caabf036447a555d83f244f689e90b8aab71aacaa555598cfe04442825557895615faaaac1af073d554e2558578aaa312ac315554f8a3642e2aa6c4a90c55552e33c83470d19552611a9220aa8f14c48995545855a18baaa1c1cd0af955060fc83d7859a0b9a1eac3d507ad54fe355862aaa7b50f42e882390c5d54ee0f8943caa73144464c55378d1a54d611f862caa67181499d41fd8e5207f2a95c2cd2a5554c6161828eaa5f0ab4147552d846a174aa95c1f105cd54a633d85cca433486440755278cc219b45d0513d859a44f2a92d10505d20b345ac54e386de538a2eac5d50d09548e2f285e9162954862f285e9143d4bd63b8866125e9547e19f832caa3b0dbca7343f981460fe2a8dc37d260154661c29300aa2f008c00f80f285d70b3417555158cb21ab434d55138ca21732a88c4bb004d47768ee8684aa1f1ac42bc550d85860a5aa85c66d070a1a8aa84c0d302d20652892d12524f907b60f681df0b49541e25e8026aa0b146c63a5503a24e1a8aa80c3e927cd53fe253857ea9fb19a430386a0a9f719d42e654f9a22a0bb2a7bcaf9070a2b62a7ac0d9120917562ea87f2a9e712f432b54f1897a045c99f54efa6960e7aa76c0b123bd41ce8398e6ea9d71ac42bf54e98c861a6aa73c6591079539697c912523712016402868497bf0e045ef54e385820a5aa20c3eb09093caea2090b89e533c7c795869f1e515386303938aa9bf178c669518780ae461aa6ec0d911f5536e3b790b6a9b30e048d554d7842216a2a6aca210bca287aa69c2110b4953461c591aaa99f058422c815ca99b01bc0af54cb818603d2a64c35d0a75531e2268250a98b0e2c8db947ba39a1a8aa00c0ab28011c5e14e8716a28f19b48a3526f842649ba192c1470649494e0609252a34f02b48d3540b814251ea769c0ab28153b067698ec0a72f01649cb431981560c621c8c2a30721455e1539156a9471994a51546980b251a2a1fc431287d514e2189452919f07244675395805e4e522ddc4970b754e0e2ed9382a987029403f51e78176479a956c0a525590976151825ca98302bc3fb47ef815a1fba3f5c02b0fd55246243949090fb0dd443e54678066519aa5fc38522554ce61a59338a477015c91d47e3813e1f8a3efc6ad0fbd4f3635693cca7df039c9f754bd80920872a5dd4b7112152e6125862ea96f01d403b92f8a96b13ac8fc54b383f209daa58c35d21d11bb6376800300224b82a57c01b00460fc2a56c6530ba552ae0929438a953195419954a7a2ce018a96dc12b005a4b6a976c26923a91aee97686baa94b013407a4bfb8bca177c5fd54a38a2212cc27154a191ea146c481549f8cde19943358cf6a93b179c2f085eb19d1442614482c883b7442421881daa93717642f385e51909526663f938118f5523e015948ea92f) (q (ReplayFast.packedGroup 6 0x494776577b8b1617f2bb6d76d0f015de6808830f20d55dde0548064aeeb027c97757738cca4502bb8d12722095dbe0f88250aedb1dbcbb5c2cf06c95da625984dea35f029c0d991af00c55d9e0b491b6aecb1dbc1b1576386ae0592bb0c11f07395d7e2c595bcaebb0b3c361575b805e50029b2d36500c95d6616a837d06251cd60e987352929469e01991a6aeaf047c71b50a58aa24292baac08b09055ade1ba96b6acc30db4b30515d8d6a4572ba9c6ab24b1233e35688ce869319e435683492e9551c604f947087f3016c1fc518180ae46028bcc07522f14b8621b803100c53b4e0928ed3085643ec9028015000a4b829cdc075273553bea779104aea30104038486986e621a2ba7c5a32b064f82ba6c3730d355d2e29a868eac035804b7c53c18b124f02b9ec06f022214b40b155e99e4e39bc0908f7a9797012c027818e8baf17f486385d68b1f2f2c1ba82150b4a194caf4858e97972f2c1bb808b042254325e5cbcb25455b461c0941897972f2c255973d2e7e560c1f380272e965b4429f574bad8a11e40f6573d8d6206fc2c056d1837e5b425e5cbcb2545510ea2994429797162c5e55703822e5c0a5e5d5832e7e0f9c0138bcb2e7713040bb9322ae3b19f411a811706654f4e198823b066d2f2e2d281f12b065cfcb9d973d07ce009c32d93d32dee4d3c5e595ad2d5e56e4330971d2e935b3cb704bcba69e169423a81f10a824e1c0ed8cbd179631b2ba3c10906655d1612581daaab30444aac865526795d0e326864f01a15d060d180d0ae7f0fbcae1573dab06162c2d185a507de5bdc23c96c51c3d5cee32d973986e24c22b9bc67d046a5662b9ac37103964c3a38bc0a30e2d5cce095811f1c255cc611f8336ae5f194c3258330ae5b08c40f7572b80e2094ab94c7110da55c9e2e38656ae4b0dc40e58196ae4715442be572182a6054412a571f870224cab8ed5b32d625abcad896032dde154407c96faae371524b8cc1a50a9d5c5e0878164ab6356c45d05687833a068c0c955eb832e064c061918c98ab013c0794c0d981a3152a4fc67f2bd5086ea4f96868417086c105535b85ae4d6aa81c3812a0646e20c0c55b2e2a06042be57158ab603daa0fc5510d493c067808e2d283e3812b89c26907355c46294855b0af95c3e30a85fcae1b09a493e54f38cf653ca9e9c58b287a1854b7b85fd2047431cb824fe18d2e065a7e7d02327a63f3a7ebc4b318ad3b5e34b862c9d873b0c8138ed704da3f82761cec304d209bc7674ec39d8609ac7eb570b870a0e04536570987020d929dcd6cf27715c1e1be8ae8abb71934aed57058ba2261c923568982ee5a229dcc4b9277156be4c395aea9874d049f24f4fa0863b641378fe29e0f01442d14ef5806e530a70fc3c9004d383670f8f071c1a049477a4e37816a040270fce371c3e04ac7a74e37823e048471b50a589224292b81c4150a0d1b2636482e684170dd4105570182320ccab7fc66d26555bf626e939a981b30341be8bb6adf7143428495acadf30e041ce56f78b165bd630081df2db95bce16b93b8ade302eca3b56ef87ae480499556a582ea152a9d6c661275a44c2105c20b2db25bba5e5d131161e4ed45e54bc7ad4a2f1ab77c0e306095bb61c08b50add700b403156e9878e5b62b73d0291fc609a482156e58666033432b56e3a0923f9c134902ea86b10a4a1a41e389ca13b40f156e18cfe53cab6fc5a50ca60c0a0f6c58b0c0207b4b6ec2650c01163e2d286530b1a163c18496db81c6009ab6cc2d905b6009ab67c2dd2d9d5b5e0d48164adab043c0ae56d382160572b68c55f29d55b3e16f8026a187198486156cd8d421a9c3348c0507023132367c6610d9d2f1e5e3838b16e1478e8f18332ad9705cc0c856c982ee153ab63c3810d4a47341b35685a10a1a7c834567fad0a59fab62c17301be06ec0c756c38cfe12f416f8656ad5f5abc67256c1a7163322b5fc1bb03595af633f9144ad77022c24056b982220cb2b5bc0e706155ad632a832ea68315049a08538a8f70e04a3d8366ad670e041c28b52ad6330fc28d8c12ad5f146c63c56a3aa165a8c35156ada0d641241cc8fb8ad570e041b156a986fa256ab53ce671e3e04ac7d946ed80b61bb2b52c3852d470e045af56a182ea153ab4fc119267d5a761c08363239a1a9ab4dc76910155a6606280c70cad59263309648ad2f0b7c1975695833e0642b49d1b907024492b48c58b29a55a3e0618192ad1b41441b08f98ad170e04a7056898982152ab43c663195d2bae56b838b15d55a16288851f12bd4f260e48111068a4f22b41c1af0b01143e287851d0a263182b40c9ad0a2632c2b3fcc290a2625aab3ec5110a3e24324c3c67b0b9d143e4bd850f130d2aa65548513123159ee28381a90a0159e62128134acef19843328cb2aceb19843338bb4ace706840c856718bb617945a2566f85920932b36cacb03f22d1a362c4870d8959ae1e38416acd32d2c2f38b16accf09549c3824eaccb1774679566389663252b30c34b261d597e07e8f7aa29b06bc8a6565dac5e0c0ab2dc385073559662598c1eacaf14cc99753a58a4a4e92b2ac80b2a15594e56781f916955946298932eaa8f19e4aa3564f894e5936037853308cd592e33596330d415926335866d1715591ea0b86a2ac8b0e1490c950aac871e7c3d456418cea58fe35685312239) (ReplayFast.packedGroup 6 0x8a2c28d23d1a69613e244849cb09b122ca00584b88c611ec232584987b6120aab5c5852ad54bc605292f12f01611e32d86591495611611b824ca5c302ac97058438d2a61060e19816b07f07249f9583d8bb62872c1dc695307315e4c1bc19f0b0160d60229238b067196c91c58318a3e25e42f28974b05f01b4c16c3eb08cd60ae3218647033e066c28258298d2a605e2af857cb01f143432d851f304a603cc0b899f304f177c4d058258a3e607c2ed8994b04724bc0fc89a2b04308fc92c581f8a3e265ac0ec90301b22762c0bc5e50bb6605ac0dc51f133160662ec89a2b02f147c4d35815838e571ab9ec3452e79604e25498118c2a18aac07c695265f12b499a932eb01b147c4c0580b81b226b2c04c67d066d601e2c885fcb00b0d2cab3552f86fa42dc1cd82592a5d600e2759246b0035a6401357ff834a1522bfec0a923e15d26ba48026aff7093c128806f06bd5fe676a802b24115fd602a97f4afef02a405680b11c695fd602b805b1c313ec605580a71f615fce1cc8807853a201a8fdd1fb23e15fc62f28a46ac6719acb1986a4a3cb0f0c23591e507c15fbe1c582d506c55c3e2c8970eafdb1cbc36f923cafd7030c063854aa5630cec95857e9895611f2bf3c61525c55f9634c8190afc741942da9006afc332b428989a8afbf0a9c11657dd88da0f62b5ac64d2d695f6e14d85b5106d438e2da82a721c55f6633d85952f16009abebcc4f17860e2c5b657d5813e0192be9d0b706fa1db2be8c7690f7e0c5431f84e2a8ff505c9ef4bdf984e2f7c659472b806a09bca3f923c8dcb1cac37257cf805e018a3a9c1b70e421d4aa10d421026204947bd57cd81760402be5c0bb02d95f261b88192a3b70e5c8ed57c78f6212728d7c125235d5f16015946ca73b4e7413251fba3f60ae2be1ce0708623cba35dc5b50d755f06153879caf7f11248fb57bd878a123c20157bb8056018ab99c6670cca2dd2776c2d506c9380e77697331c055ee615094688e733a6c74a87391d315ede012802305c2484290fd21f01fd5ed608f8e9caf67402c1879064af63011486a807108b21602af0c6792bc15ebe1bb9514af5b1ab42c048fb815e06d206ac8fb13ce274452280d513f15eae0cd8190a8070104079532b8236006c03852f3879e106a8b8c5b328061cdc3ee85ec906f4bcc2018011002e200a06ac2d50cda20e441b97af05d25eb406a97ab14121dfcb7c839b0362047c99591190ece1b343b7880f2ed60d8c351816d053212648b857afaf561d62bd6c39707c95eae1c582cd0cda42fc3ae91a90d461a9418a976b093203f407d87c6af53109c24e547980ae016418b5469a8d251e2bd3c7010d7e12d471b413d827a5e96060811aa82b0364a0a57a382220592a11c0a928460192986c4b3261a167489e5629838e0dc4b1457a1af165b3cb5e579f890e127abcec05104391a4633b8690a5670d4c10a979b06061a5c95985a4af37194c2d2567d86a259f2bcbd6d9004e0384182578b8b2610442e9567d842a560c86e85a5060e0f3402780e1004d4e869d086a4aaf7195432785049223147c4884aa9acfa2aa29adc65d26b51f1e2aa816d0e221f1aa95cbf107162e6a8dac5a308ea5b72815c2350cfa289e2c885ce8ff3154c04e47d583821e6e1c983b28b7b0db4bc54447843e093a1f2ca0907ca1fcc3fc875b0faa1e6cb058a3f0cd254ac51e8585088e16f42ec8a408b7b582c51f86af06b20b1cabd86330c5a4f3c10f902b0c0a19dc2de8a1907f6289a223c3e50fe61d6ca958a3d2c1628fc2ec8a41058e111c1b791b4aa570d641a193cf13ce193c325910b0b4a54ac4e8579586da0854bc5479b8f362822bc9c4730a911e6e521879b147a55a62ed85e5147e2904822c6b3058e4f0a3cdc3e50fe61d6c97d81f1042a5e6a1f2c3e50f3629048228a430bbe179451f943d14794116b058359279e28fc32585a52f391e6e1f292fb147a0b1c35986330f3628648158a430bb65e5451f502b86b243c422d82568f3717742f48a3f2c16290a1f2d56907ca28fcbcb8a410d660b1c2238a430bc65e4a223c2c70d6628fc0f889bd06b2556c9e790f10c6618b44f3864b0cee143424d8605144e5e7c51e82150b4627441ed845508f6436c1668a1905ce0fec3af90451db61e6c13584472056017485a8254af3f19a42c291b506da27e44e882cf071646e43ac90bf0eba1b0c35484db06295e5e1f28a3f0bbe290cbcb979d8bb228f2bcdc9f923722742bcbc1f1042a27441a1979713ce2024a709799871627e21f2d60b148644c42869799148217ac2f28a19147a4f9c1f28209042e009c28f851111f6289c085840f0cf612f42835799ac16290c33081f10d660b1c31686052f2a28f410a89d12f2e2024351837b13f20e2c4f3833f046a0cb40cd83b2af2f1d6c8dc89f8af2b0b1c359960b148617a4bc9d259143155a61b782c12d2228f48da9569148546d61ac86af236a0ed2ab4c5e50bd22904ab48a18af231724231578f8a664c7abc6c339226d5e2e19c92b0a2ab02c42459154af13014470f4e29815202c471457878cda5bba88cc66d223244aa360c3c3007a1b02904c05524111d5e05882bb093e1ec43ab5729805a02dc053816d2e52018abc2c4d71c6d501624a9404af07122426c9404af03123c1e28400aeff112496a577da8ce4ba491d4eed8256)))) (q (q (ReplayFast.packedGroup 6 0x1e40ea8e1300ae1b0470e81992076397c7158e65054602bc24391de9c3b388c71492d09c27384cabf8e1c8e773fec73181991eaa00f439d8e571c3639e471381d50e7f02ec39f473b80aa3e5c032873b0da23d947c9917b27f93e5e05480ab20b11cee0ea92d120b23e5c827848b0e753d567208f8d1fee3f4c7ab8feb271e0154245988a9cc73d5401e8fab20763ebc7b68e62a0775fdc9684fab9f563db472b4ffba0b640ec7fd90b12aff02c49684fa38b92180432983d303d2105411b811930424cf27aacfa31c8200c47aa4f6d814e019436891b322f653d47b693591ec954d60548129241d3d5605380650da21b648bd875529ea3d443f78f54a9eb04940814e619cc253d471846c180f2015c05d93fd21f61b02a7ac0ad25a153461e09356a9931364081545f830e4ea2a2ac4f30242356a9d4c04701e9472602780f4a1f30aa43744ff5a2ea05b2775cde9099635226cfcd9f0b6616d46f54d9f9b5216c46cf4e55a392127a725c04b30652bfe21484431a2524d61e483f08f6b19d4272c615144d0f9600a8400873f070c2bd435b91fe03644ea4287ae3e24d206ac6590d56035434d41e3a9ea276a06ac35b0d560e7c88e82870aca1a341ae83530a1a03540f1435b850e4bec2c59583042246d20f1ccd9167631e40f18a450f6a0ddcabf41e3933a036459d40d58d560e7c88e82870aca1a341ae819f06b6035486a93ff27d206940c78a3081ab1aac1cf911d050e1594346835d0a760d4c9f6955b0a1a154406a82ad048a0b0c97d85611c963954548896315fe57ec61c40d58d560e7c88e82870aca1a341ae853b09d60d4c9f6955b09ca067c1ad85510cb218b412886050356078c0f88eeb02d23fd41bb83e501aa0e044fc4ff586f2063c23d92a329793bae7758fd70d4e20243b78ff5236e5dac56f4ff592a22f3457780d92f853f5e1c0838516ad3bae5b48aff29a22efa272c6ab073e1a34a9a82870d5644742b2868d0c2a3bac27294c89dd719648a5955b046d0d6e355954b0d560e7c88e868d02a65d4417e865906b6013c62a97b72d32162c1f8435ba5461aac1cf911d0d1a054c1ad82fd01e20ddc14385650a76139432c8fd7003a006c02682e11dd6195a7ebd2a30d560e7c88e868d02a60d6c17e80f106ee0a1c2b2853b0cb203cc0109699043a3bae2c885510ac208dc12882ad1c963bac1ca8c3915fe31045b48a91177e0f7c0fc838b1fd13bae72a8cd917462fe45608b3b1d0b0df4ac64e55a8362e3a725cc791826506c5bc4c2b870a5bb239ecbe3171a0df4615435b86b60ea21cfc287095619341cf42878d560a1c88e819f0c9a5eb41cfd0f9034a4c8a143c2870d5618ac30a86050a1a0e7c951873d26be14d47258e251d0a552c2a886a1101239544bb8975126e12cc2c287e905aa252a742d10f18ad39562a884b32c9603f48878b769c97443c6374e258cd6577a39ec28718ca0e7c88746c581a2009a1cfc1a50e7a1aac3158633033e0f6c14386150c0a15443628e2526be15740d489710d560e7c63743a9a6520dc4078439f8a1a0e7c3468f010cbe034c35088090f663f5c268439f855a143432c83a91c961a84404880f0f661e1462b8c1109660e7cb25811f09a138961438e2518c9392e3348c689c4b1aac7fa46c58d561b1423885351dd51cf63558e4b0c650a1e355862b0c2a1cf43198e251d0a0a1c725c04500e2069472a86c4850f1aac31586150e7a0a1c21484310c66389472586871cd9392e355862b0c2a1cf414381ab275210c42148e7b0c663a14c4a8e4b0b6a0c3c32c868d2ab62ec4a1f83a916d950fe1c08b5aa75306a4355862b0c2a1cf4143843108523872742c6ab0c56185439e8287287e1aac319862b0c2a1cf4143824b084610a48384e25ae8a43a239ed353083213ec88e42878d5618cc14381a50e7a389472ac24b0d1a19349914e258d8a52c239ec07104960114837843520ed1b1629a852f0ac50a1e355862b0c66067c30a8619050e3a1c7198435015e39fcc4a81ab035206947248e772fea386471282a700ea1b1439e8e550bee1202362c4790d8a3a127fac4711dd7153c9d4864d2bc614ea143c6ab0cb21a6c221945f0d5618cc0cf8fc5312e0a1c7fa8eeb07e20f341e48481004a1804142989a9dd7029c027804b1e723bac095945528cd626ec4d83f0850f014414383f1004a626e1e6989987925b72c4bc6ab0c664bec1229076b12b08e497d954b046e007401283f0a48b013c92258938892168ac48c1c92cad623e11a8254b11b0cf4993511fa172447c85b547fa8fe52fac45c0bb22dd3c26136826b1e116226161862ca44700ac91197d4b10f193c32985ccb10b3ecc0928f72b107048478f58818d2e1a32b00c2cf2c0161fe218945e9d17518c3194dff8b6a3a2a6fdd87f1bf609a46ff587f84d609b471e587d8486174aa56c64f295961ee3ee8736b0f33a542cf8ea0b0ef1acc99458758f3e11aa97bc36f25ed61ce11a85d30ca60cbac38d1a92ed561be012802305c161b610696b6b0d712fcb8d586986e6083414756478702591cb7c586784fe2702c05c6590cba602c5a5552d8c8a190c207952cb0cb1a5431958638bb6269ac30c65b0cba617eb388b3d0bbe2cfac2ec0ab01523702c2dd2232f0161661619258b05360acc145857839615f21f2c3e5148961560e998538536) (q (ReplayFast.packedGroup 6 0x74408c939109fe452c9bb41d18b9217cc979934f079e384c0e8831b09e25b841188243305a009a0e8c5c91c2608ec979860526ee00740e881e70486098427d81ad02d21cfc54bca971baa301c2ed8c0c980f5f5c603837d176137565d58c4906fa300254bcbc7151b1f8c2ed8a8394de2dac1c58bc094df0e141c08b588fc75f5c1c2943e8e7f1f8ca93873e8fc7339466c85db19bd1cfe35188090ede1cfc8db8bf117ee176c5f9473f97362e842ed8b9c89e313c427386568ab315645378a8307162a5a2acd70b15020df454644fb89ee13ec8a54261851e4bcc269934f083a06bc0cf819901ee1cfc08e96bf029602341308a911582384490c8e0e84c309842ac8ed51baa01a4368917b1c6e040405d8ef684c338046fd8ec11daa098471b81011e124d9a39fc28f083a0d7c0e78309030e1214225873f1d861f8c7008dfb1d8204a471d47e39c421f8c766826f1fa938867648e4f013e38823f1c0b10fc638866ea812900d21b44369917b0dbe040400280bb00fe3ae239fc7f70e7e40f481390371cb63b3c820829d00e638fa39fc73f231238840548e8c8e7f3dc4829873f1f35388605891889c271724979934f079e38840cf8e13290a37f4037828f08a638a43fb904921023f9cabf902e9c535b8cb738e111c46147c6724e239c520a1a709c67f267a384c711865503ce0b5c1f593bf090a073c12b8085297938862e4934f083a4bcc1e78e211c7a384c711982d09d6095c0248e2d1f523ecc7db8fbb1d7a01dc1518e3f89165fe271ec5c9290a37f4037828f08a63ea47d08fb91f5a09a43fb4e218b924bcc9a783cf1c42114c2268e2326ee521401081e700de0c0ca018e3d1c7e3c9c08f8f7a9c7f04b40938eee9c7b0a3cac395f702ea243cb738e3b850e3844714d6a912d9388e0368e129c431724979934f079e37f4709982d04ae112c02484849bfb521412b4287850e251a34ecfb91c5a04a47a340818b921b0497980810d3a007411b833b02320b5c99e469d8b921b041e7934f25e617cc04096d90d3a4ddca4280211bfa4b0418380ef0a5a043c0378165033e06640e180f7146138765e38c0c9c3742e45d54e119fae2da41c58bbe9c1f5b04ad586a29bfb17243609821269d1a761e796d90cba0464b7993b9267a5b8427384f7067a0ce489c9553039e05ec0d643ed8b4a168c1f694850476386a2acce591ca638446fe8e211cba02942ac91e714121a74b234e019c0209b41348eb09c033abc1358f5084c30a8c37f90fb23421b5c13097cf2f760d8475b4dd580aa37547b18f431ece3da47b0829d00ea4dea6eac0a901563dba488cd0b0732343a040c5c90d824bcc9a783cf010206a40cf84eb09ee13ec2549259047e09040b2846707d6384c9bb8021229631543c9cd430996374a040c6c10b924d3c3c9808124b11fde4888abe8fc7511c6fe40818a1a172436092f3047e020408c957b2679020612086c10a1a17249a7862708ce08fc11c92f30be64ddc00e802103ce11e4040810f02ca383c0dd80f48103134c20e80f30fee02049c884ff0cad02060408f251d3a38147858f171dde02ac136812926c502060408ecb205a40c47288033309902063f18e6d1cce38fc70a8e011ce20a8c01c805704da029424580808fc700b409780670da21b4c8bd86df1c6e3acc7a9826d0fc51fde2658d428f271b041e785c925e6134c9a78619095258c4c2c9259047208fc12087f7089613c4273852d09e638749bb801d0042452c0798dc91b5a37446a18d0d1ab637541518077015602d4090848b0f25387699e86492d9e121404383790d351fde20e846708f20fac3fb82371c370464709d6cf26791fde01087f718aa03d408781bb02c91fde76f902f0fee3c9a707c10f02c51fde0198e6f013e5f5436986db0dbe1ec403e826d1ffa1fdc80049b3823223b633f85048e7723b406c89b28d831724360841b0dfb0f4c30046c58c4e11f2360c5c90c323e8c34b86250c46180432886530c960f4c0f48415046e0c3408c933d27a6090c14786c10d8a1cec7cb8e0f1fa63d5c7f88feb1fba112c2828ff9034a04a437e8f8c9c1f1074269802f00ca3db436891b322f6383c9ac8f6520723eac9c693fd089606647ca4e0f9f5e41540cf8e128e77395c70d8e1d1c811b1620e83d30c96194c32884d300f21cec3628e0f00ae38747278e591ca6121ca414e1d89a607547118e1d27fa1bfc8d093591cbe0a8c713c36104c1388e0cc81a51cc2384e22590f29c1f384c70846c5805e389c70780a91daa415c7d8917d009606643624e0f805e019471192d11c1e0a8c8284e238db21d54368917b1c52409481a8f67033e06943f793fd1f15383e01780650da246cc0ea8e6325a209840d2968c8e77107439d938f1c46383c7ac8fd51fda3f7c7f9844b0a0a3ff40d281290dfa3e3a707c079090e383a711ce231f9a0a747e84e2385320a8c7ed4e0f80aa477a39dc0791c7a38ec7078e430532015c24394ec8d83107426983db08ce13ac39d80790d82388c71e8e451c76383c72182990922015ca764e2380f200c4713938f1ffe38a47f6849105464822360c03d1c46389c71481d51cc602a47d88f6f03321b047cc4e6380aa019496886d120be414415193989c5301e4812903f206a02a4248829d2411389e05592632f3d388e01e8e231cb2167c24391e49c47) (ReplayFast.packedGroup 6 0xae405680a9071f3a4c3cb8df885733ae474e8243047637e474a80550f2a1df436c8eab0eaa393c74f829d27323a9415c8e8f03363a4c1cc92ed1d6e3a642fb8eac85733a741218e4f1d3e0a746fc87950db21d543be8eab09fe08ec74a8eb90e1e45ec376838f1d5a3a4c0cc8ec126ce0ae4a3982691d46431474c4e4f9d7245ec27f81a703463af474793671d461bb40808ead1c9e4dda760c19b033206747008e8f1d224d9c74f837d02e13af60d381a303563a3c9b394731d553ae636887951c853ade14f91768f2b1cc427f80a925ce01a48f88ea1088a10c474a8ea91d4652142e491f91d5a13cc3768e8e89ff13fc3ca4eb380c2019c055843d08623a9c75090db1d451e5674a87950e6138060cd81991d1e492c74847958f2a37e4017830d01520184368917b066a3a741918e8f241e0e3c7008e90866b06740d381a31d260cd47474e61888602ac72fc48b24111df60d481ab033e3a3c1c78e928ef33aa439c8df90f2e3a4c0938e8f1d3a0684121824b1d223a5c74d807500b20e640568e5b0e3606da39ccea926fa04c40cd8e928c27184c24c84931d5606a49be46139cbe3a5c15485b30e723a3c9be81251d2606640cf819d1d224d9c7558e9f00ea1a7c187822d10021ccc39b80ab21f61df475392730c2615cc75186190ef11ce6154819b1d26029c09886fd0e723aa272fc05500ba1bb47308eb31d1e3a7c0d0819b1d223a4c03a80a70f3a3a743a68eb68927125c24c848d09263a8c7558ea71d4a113cc014739883a10c421e8ea3245a3a82376c739033a3a4c37681251c871e546fc47398f2a37e439c80751d2206647498125071d1ce66fc8e9f05561ce40928e9d1d2608fc11d819f1d363a5475580a90c3a00bc24c869f27f648243e58431087a110c3098ea31d423a9c2d590da8e7337e474f82ab071e3a4c0cc819f1d223aac24c8739005e3a5411c8e4301523a6a39cc19f1d561264155805722a202a4398ceb91d351bb63ca81ab1d5612640d18e9100ea37e40538e611cbd0e3e75c838e866b0cd4748438f9d7a3ab46fc80a71d3e3a6c14e83991d820c348c787310eaa0e3c8ea82bd04ce186486386171d3217241b08ea30e723a4437681a51d553b066fc8e9f07320a7405384ff1d2a00bc8fd82691d32431485a8ea30b5617dc9778ea49d7b37e40538e9f1d723a6c30e87ef0ea213fc36a91f11d293ae611f8e9c8ddb029c21884dd092a1bb414e82391d353ade11f8e9b073245da721c0751c8647b2759c19d034e068c0d58e931d1e3a4475580a7024a01d472fd6fd1cbe3a8a730cdf901260a94155829f1d323a7c74d81e5033a069c0d181ab1d263a3c74893671d56049411c8e95005e018490786d10db20c348bd87db046e4814a39823f0b56134c26b8ea302ba3aa42e191f91d42169cc3c843d12ea17b4227861b1d4d397e03a939b23da134c26b80311d5247e47504e4f9cbe17247274e5f89a6009420d8e4f9c9e3a8a721c02f1cc138863d887068f2f00443cac2431d39004674b8e5f0022390a115c6212f3d004674b85b500223aa43e28ea108460f040cf8eab092a100c3cb915f0f2a43ec115830f033a3a7a115c22b002649ca008ce9700223a8421c8e211d460f040ce8e9f033e066c7558e8f092a0c3c8714e5f9cbe3a8a758c1d705423a8474a9879007a09a4709944d03fd388672f8e96802338843e28ea9008a01c486a844d1d4e00447514eaf8d06150273cc3c32919397e0ce8e9f03360a9c0cf81991d1e3aac748830f26ce39e4382915f28b6397a73cd3fd259e134c754845329024d72117c057061e39e48cc91ad2362004c1174e79801a003ca0e4e71861e08bc38193fc9ccb187ca764e63a2ca0192730ce9d04763a52081c73321f6040c080830f26ce068c74f4e5f8d8a3a5272ec015002e040438182289cb70a743ce4e5980ee0a8c8cc4e57a2ca08b2729d21126c139460178e409c9f06acab84e458026089a720c0ab00c9383e70784029c43055474e40119c42122402d8e410022067474f94831c7d390671084891c82100426c8e4383363a3a720ce210912465c3d58e3d1c5a3a6a71fce9b1c7b092c74e4e2d816218842514e298b6a08a2710c42b084e107c6fc8ea90f8a3a82709c2690575383eab685ec8e870a9412f87430c2138060cc8e929bf701dca284c0d82b63a723a9c2690fc11cfe23a8ea08dfb16cc36090f88d8b092474e46c18006003c95f46259d1e4df48b44623a52208a227fc23b1d3913ee98e976a87db4754195c3990ea509861308e830856428a130c41f084a3a320e8d5c12b7102062e4808108364bcc37e408184c202040d5819d03a21494256857a84c317249a786fd0829074620581d104c2139c25e832b0462009a195c4a9305d0c9e1819137063701340774261810206ac0e883271366112c2278261047261941f64261810206ac0d181d101ee26cc229831f04ae02040e881ab1366112c22784530656069c9df832703460674130801b06360fb627885f308f90c6e32e86992bee28c2130c081063e0c9c195830d0346069c0ce82610cae197434c82c3090a0234afb80b31ba234346ad8dcb1aea02ac092939e84c317cc36241e7858661a20e8c4a90102074431982c70729074635983948103172430c86c1079e4d3c97991330be60fb404086950d2e1acc35886250c46))) (q (ReplayFast.packedGroup 6 0xae474b844b1d421bf40188ead241208a603b80790dda3a62081c031241102560098ea702063a3c0cd8e93015e12240d08e9100ea0ae474b8059034e3a7c153879d0f4e02548ff8df8812b0ae474b805900263a9c0818e8f03363a4c057848903423a4403a81a71d3e0a9c8cc91b1232e10141148145012a01c4186804526563a8426985bb883e4a4a114c0131d4e040c747819b03523aac754857b0452109c26a8973021e3162202c0131d4e12240818e8f03423a4403a82b91d2e01640cd8e93015e069c74f82a72332465c0d48eab083a4dec30c85f91d52135420385bb0b56185c756422982063a3c0d38e9f00263a9c24487788207004c753848905723a5c02c81031d52101474980af0452137475581ab034a3a7c7489367054e0c3c03a91992302465c8d8811d024a37e404a85f9883a116492e8ea0812b0ae474b9387012908a60098ea7080a3a4c057848905723a5c02c85f91d3e068c74880750c2608a48cc91970852101a114c2b91d2e0a6c74d80131d4e10147498489015e3b4c1144613857216d474b45f980263a9c2028e93091202bc15c8e97054e16d4117440580263a9c24482b91d2e00440cc819f033a37e47488eab1d3e02ac26e87ec8207004c753848905723a5c26c81031d2600440cc819d1bf23a4474f80ab0fd9040e0098ea7084e122405781032f8e1c1a081c12705723a5ca648ebd0ef9004e0818e9b002608a671e8df88207004c6fc87971d260ae474b829b015a040c20e845b08a2115c7548ea31d4216d41e088370f2a125439b8eab0f3206a420284d91d1d040e0098df90c2617e468f861d1d5a040c11446c5861e5252114c2b91d2e0a6c74e82b91d2e092474a81d3045216ac30b4103823a1e5c74980ad05723a5c3998721181a06e475483991d3a3a7c0a181ab1d1e3aac26b81028bf3184c15c8e970536004c6fc90d500e24e1cc3c85a9003e00a474a81d30d8a08a4397872703fe09a474c84830bee17e475695af0c3a339a362c5ab0b6a393a309c0131bf21e5c74980ad05723a5c14d80590c321b1474a861303a6347c86a807130f216a400f88ad1c021d443a691b10f3a08a43ca85ab1c9f435c7514e019d261fbc74f81a3031e286a68fc2b91d2e004c6fc86c51d2a074c156824f0f2e3a4c056829b00b204740ad81431d523a3c68f87510fde3a7c0d181ab1d223aac03a84d72332040c3ca849104523a8c75285ab269d347e15c8e9705361c048d8822704520c3c2d585b51d3e3a8c0d1841926ce134c08046138c320ab40098df90572093c30990d51a3e056ca1e8ea921b610b47514613b0f2184a68fd0d5008a056c754842d24723a8a309c2b91d2e3a540e982ad049e004c6fc87971d2602b414d8ea11d6200f421184391d323a8c754815b00e2007400f90d70b5608a4397872703fe099c1324095a92a3a52009c2b91d2e004c0538e93033606640ce8e8f1d223a7c18780951c02455c38290fb000e457c36b8eb30b565f7a04ac2b91d2e025400980a71d26066c747819f1d56067474f8d1f1d4602a474d86130e723ab422785731c87189c2574d1f861e16d421884dd21c6005c8ca4013812a0ae474b80131d4616d42188837054e3a7c72f8ebd09ff459c034401385723a5c04a8d1f09fe3a9403c8e431c9e1ce472f8e9f272e46c40098e8f09e6104c01183251d39004e153830f1002089c2d580132426106272fc19d034e3a4c0928e8e9c9f13fc752807905723a5c3988eab012a393c8f591f100c23a8474a800721b616ac401940705423a6c13d8e989c9f01e415c8e9700b21b4436b86d522f61c3c9cc8721272e0a8414d8e9f033a069c0d183351d263a3c748936702e25f4c0dc4e2785723a5c3988eab088a389a721c4ff1d4a01e415c8e970e623aac04a841d089e3aa439c8e2780d21b4436a917b272e3a7c0d381a31d1e135c9b3810089ff0ae474b809509fe107422784491d4200c437e8ead0c4a1cfe15085f71d31189639c82b91d2e01648a880751d2206840d186248dfb0aa437e44ff879e0ae474b934f220216ac23a8ea1006210f403286d122e6467474c84938b2217dc2e74095812a1cc475584911d4a124c21e873e8927124c75680950e623aac24a8ea309fe1b442488ea500ca00c439f473185723a5c0d481ab033e3a3c3988e9e8927025404d82b91d2e12642498eab035206ac312c6251d3d1e5604d82b91d2e16d424a822d1d5606a40d58e8f0efb0c3c74f44ffa2e645ec04d82b91d2e13fc2d5919d045208b474c80130efa3a3c1878e9f033a06ac7498eab240a124426984d71d4a491c2278ea88efb06a475584910ddb17dc75244ffa2f646cc04a82b91d2e1bb474f84ff1d5606a40cf8e8f0e6352ac74946ed833a069c0d181ab1d263a3c9b38eab240a124426992f31d4913fe04a809b05723a5c2488ea5269e113c31281a11d2217dc74c81d71c4d0ae615c84ff1d261e5c0cd8199033e06746fc937d1d223aac74f861300ea3ab474e823f04763a6c74a80a9053a00bc3768ea70e62482424a84911d463a942e4844f269d1cc621e84311d423a8c2e490da8ddb110c72f44ff9c860ae409286130e72029c7478ead1d3a069c0d081a9047608fc74f8e911d563a5474d829d00ea00bc27f8ea70dda3a8c218849524111bb62e4844f09e6106227fc0550886122ca4142b98e62) (q (ReplayFast.packedGroup 6 0x125c3634ebd806e02848104eb982a25d4275bc6ab29613ace1a896b69d634c142d34ead8a5a5882755c20f2a193aa6ba79583260a4f84ae14ea787ae449ca854ea586e65b6418448c5918a442a751c36d26853a861b685bd009a5e3219ec2d7067a03a41834e9f85ae0cf498d4e9b86ee064274ace950cc2198c66586671732199464b8e9b081e08d42e84e9b8cc23a6c66285e918dd3a7634b98409d3719843338b990cc656746654e9985ae0cf4b5e4e958cc6198466586151d293a5e16192169d2b198466786631996199c5cc82350cc2198c6658665192e197c2f285eb198a31bc207940c9d270cec16b823523c53a461b9820d25613a3e06c89d69d1303644e74c9f8a3e144c64f4e63894e121272fcf791e4a04847364e4f889e12124cdd61913353856af48e4f1dde04bc70a4e4f8252048c7024e3f8c9a19541984e3d8d6a0dc498b42c5858a0ed2711c261086e3a226fdc2a11bf51a76a10869c84e309c4671d21d05cd22e632e974c90fb034c9d347ed8c9a19f433d87ed19c621f445c8e231c7a144489887f1217e4cb271ecbf12a5654e489888050fe615443b797670a95388e43e8cb50cf619d471195012b59388e3f6913119c6197c5f287f1217e1fcc3b7838b0d462c76bf7860504b25dea45cc87d0cf6326497d81f119c61fb445c8c21070a19d432f864b042a2c7416696ef2c061b24abb913d024e02b4ad691cb01665d3a45cc67b17b2338c3f6838b05aa21f433d8c990cea197c327910b163a22e43ad91b9191f07c497d48b98ece1fcc18a868501f21434ad695d72c3121f667187ed0cf6197c32785ab191e1d9c3c087f310121a142f290bb1c4622e4b0c887d163a0b345ec838b06261a8c89582a9093238f4b148c209c7b473cb7c80ad285a37ecb494e27815a454a711c65f0a221a12709c31509ae44aa700d7ef236e097c38ac71502d937e61c582d501fa14649d64c8f991e1fb4288876f19c6192c6068be52fde0e2c12c90c30c0a17f2647c67b181a323a68fd131070a1ff486187850c0a55141cd4ce38cfa2e3c606c64d02ea4c8a4a4d67302b91fb64a48b3b06ea1fb433d8ca10a2219f45d1865f0c9e1a143f987f10ff61ecc88b870b2b52034c073899d01fa12cca51813509a21094a808c78929319ec33e8ba3059a197c65085110fda1a143f9875b2a760b9a456c2cd282a1fcc85e47ed99b232f43f688378bca338a3f6c4712fcd1e5e23886008f2b0234241477d842250f23bcc48b0f391cfe08e80f11e0110160568404850f0a1c71183850716252239cc0b5061e1cd239bc30f24761c0cbef473186e20ee237ec041255d1bb631382c88dd30db4bc64625a9324e0ca4d8c88880f16ac2034613806210dc72045c18532384a27fc02f1cc5101614f9198866b0a6c24484290b6a38b43d5919723624a2a15cc489083e496a117c345076508a62189356844f5ddc003822682070c3c11340958b825c9a009c6db0f621ffa008c4892f510036053813100c5000e15c8e9700263a9c11480111bf21e5c74981031d5606a40d581a51d1e3a7c9b3830f001a040c75581a91d1e00446fc87971d26000c20e80951d46047409380711d52007c93a4103802237e4001841d00263a9c081811d00e2011421a8ea08207004c75380111bf21e5c749848b04520ae474b805902063a3c0d381a11d3e3a441538075013a1c8419a81b88207004c753848b002237e4001841d0452025475182b91d2e040c0d18e9f054e0c3c11785ab08324d3c2698ea500f2461a081c0111bf20ae474b8103053638fa081ce9100263a9c24580111bf2000c20e8229012a3a8c9cd84d309ae104c7548e9d003e056c03840118006004c2218ea68007004c75382290006122c75580110e6237e2008c0131d4e000c2438ea509163aac04a8ea300223aa4229980280230ae474b80131d4e000c2458eab03563a7c0d48e8f061e067c74981a526ce08a4093800d866a487a001c0131d4e08a408180111d26000c6fc86131d3e069c0d181ab1d1e4d9c7558625001a472c754400d800637e460680031bf20254751845300263a9c1148103001a0ae474b938700e23a5402281d31d42200c1548ead09fe1012312c00d00263a9c11480951d460ae474b811d024e5ed47548453270e092c74a942d1d35184e0098ea70452040c0018df9001a004474980951d460ae474b8059054e0274390822f1d1e0cd40dc811d0ef2114c27985f988260e3e00f8070866b0e6471f422f85723a5c0098ea7045200341539228801b004c7538229012a3a8c15c8e9700f201d404b8ea51d220f3c0d081a3034a3a3c74f8eab045e134c26b841308a63aa2001c0111d26004c753822905723a5c19a80750006003474881a103463a3c74f8125294e4b6219ac0131d4e08a408182b91d2e1ba41538e9f034e068c72f8e8f1d224d9c0348ff50dad00460098ea70452040c15c8e97002206640ce8df91d223a7c03a82a70dd108a605580af071d040e2d580951d460ae474b81031bf20cd42268ea10b663ab411480131d4e0ae474b8059080a438427fc2b90e7e3a5a202c0131d4e3a941e1849d30ea1ea219ac0951d46004c20a934f26e9040e2d580951d460cd42028415269e0f1c7528ea100f2040a19ac2b91d2e0a9c1128e9f1cbe13fc19a4405880a3aa439c8e2700061892202c0951d46) (ReplayFast.packedGroup 6 0x46a43c090b71dda52dc668866d2c025a8ca5f96ff239e126415281272de1276e957938326fe0df416a93170d2e3a24286935f09a60ddc1b982670cce1c148c989db274e06bcb7c9647261e44a43c1855101f21da42bc850921e60c4c256840f312616ccb388b3ca74f1434c0b519384ce134c7449383255e4dfc38291930cce0df416a86970a1a0dcc9d385210bd24edc9dc942b0aa215f40d796f922521e043c1876f0ed21c0c18953b996861df45a453b785aa2024405876f0ed20c4c3818314a74f099c2698e8927064abc9bf870506ee0dcc4e5519386e6176c2f1969116211c161be82d5274e0ba43ac875b0eba46a43c095b51dda0e741cd829b0176049c05681010e061c142ef9192a55f4e0c1b98efb06ee4c5c744935f16aa2e649db855115ba132c95789eea76f1a5c286857d035e132cb008adca76b06bca3f539f8abe26ca9cdc6970c653bee74e8efaa61f0e04b00839d0efe42fc8a18b2e9df73a241bb930f1df6241428f8a589df70dcc1bb93171d124e0c9bf930f1df660749cd85510702450c40787852df204b447c539b86ee0dccc0e867f1d12143434b857d02320674abd90f3066e08d4a69935d86b6176c9fb4efba6fe4e0c1c0837306ee4c5c744930f01e219fc186850d0d2e4e6c2a8857d26ba04640ce89b32af64cf477d8ef1066e12f425d8243047e08c40138e071e3600a4a9a539ba7362cbc28f88eea7374abc51c530f8d2e3a24286930ea7330964c035391a77a1e029c7c41528754e360cd857ca7070dbc98b8377140d3a2674e8e88a6ff4c5c1bb89f6a44b4c649124e9d8a523a729bec205041e009a98cd31914260e2c4ef537588ee17ea9b3c5c9082a12b430b5363883a0192744d31706ee0dcc4e7931706ee0dcc51d88f91d124d7c51c5361835e5c8a744c9f70cc21a143f9875b1d1244129aec697033215f29adc38515ab0e0456a5357ae0e2bda9aac08900a54d0e1be8eeca653548cb34531987020df44f853178972158498a530f868e4e8a97ad2f524d9400680091309f2f0df416a8f97297d4bb62ad90b0a5d7181496cc2ad0c594b3e1218336a5873c7c7d9811f1ee50a8e15382a320054afe25c80f70342140a957d77128554a460f894d8a5170e044025275ae2a156c0cc857e9bab13bc0d080f695072a0c6ea527382d24c62936c3812ed5498ea908a488e073bb41b197cd0e06467292ec0cf02f5496e1c5912aa4a7199c3308b8ca497548450d4ecd8cf63b32462c2151189040e1538102a46f11b4c35522d815201a28c5c651231548a624794289ca3110c7284ed58c8a3b5290fc6b530ad16ee24485ba8dfb054437e521d86a261b2909c5293085483e04f97baa40b00acbea51ff8cf65e2a8fdc1232f0947c626a94048fab0d043ea421b8d06086a8f3c45b1d71472e33f93f8a38350ccb6651a180b64b0a8cac2df2dc9088608f8220a31f028c9aa518b897e576a0c0c6970301462605492ee92df006c929421b8cc2086a287c96f0a1d461e16e9588a3031aacaa65177a8ba38da6fecdfd04a944be026912ea2d302840da5165853638a28afc1c10765455e24894912c861ffa8a8c14f2ea1391638091b11c8a4b628a2c37704c90e861d083a70d35449e051918aa1c7108ca6850a18c9a52a2711c69f276d09867118261085e109c2108e809c47388c850843b08663a1a850d09f088239fa711ce2321414386a1390769dab192c3298ed4a1af129c1f4847ca1631ac4aa950a986fa414282fc7690625416e1ae9594a0b319d4a1e823b2819415e233926708c941560b4854ea0a30b549d9504f8cd60e048e794170d4941260d58e3ca083129c23e503f81a6583a81ec67b081e544a81dc3e929ad40e611a951ea06b19d42c4943d2b3e56620fec1fd0dc140c633a911ca05f14d41ae8692a04f07242bf50258a32597a810d7590fc242da800d1c12df13ffe3589556865702b41954e239c4642a2162c36f0d660b127fec3f1009612027fdd8851ccd3fe633d85069fef1584b524ff381960b827f8c53d095a14fa7f6c36f2ace06749874feb8b1656f42c74fdf88e25c6c26080ef009e011c9f44fdd8a3e26227edc6170bf53f5e35a932892df146c28f851112dd3f5602783f09fa70d1419d80f09fa31624ac04fcdb0de4b1218bc0fd062d3eee10f910c9f633e947ad81251c8d3ebe1b6834f0606193cb064fad83ae5ee27d5c3030c9e1a3a7d4c76506252a2e1c58a8a9f470b543f44fa18912127a7cdd5630d16252a31ac5830c6a4f142fe4f998f2e19449914f97a2322024407875b0ede1e1488296f924da5c227cad3b522611b1e02d86c69f27429c300432b86561fba7c7c5e70bca32327c6c12b2e513e2e32982df05ba4f842d14f718d5662227b6c4712e353da61f485a891db23b49f2811726fd3d9ebff817a9ecb0dd4a8a4f63809e545c1f84f6180f609ac7e74f57a58a104a7aac01d004203ba7a9c021004a4c4c1f84f51809e4a327a3c34d27a93d0e1be838b18393c26248846a9def4bacbc04eef818e5442767c3451d9d3b7e16b935b2c6d3b5696284169da71974b6c86569d9f19ec11a91452d72044432a81ab0a093b36296923696cb5acc5b24bc7978e2eda765c60108f20a52312c625293a3b0c2f485e319cd3b0ea4e8ec319d93b262ae96a49d87166ca4e96649d83009413246c7a9a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f41669590a95345cc3689776a94f122420054a5859a19b41c2950b1012202cb22875b0ed244b418a549f842a4beaa4ec37d2e2642daa4dc377051d52663589216a92b0ab49a6c377269952460a988e2a903029c05491dca8d35de47bd545d8d6222e2a28d7b31efd5136a1886512629511e9ce8600a85303f4bc350618a5e19dcb034e6580464f9493792b093b71a54316439f8a520e7a2e1c5c3082526de30d862120c1170e0358233004e172c2e182430482042c11a823d285257444ed84eb0356067c0b083b3136e3e1a4edc5c300d608cc2e489db004e39942fe90c7011612f40858503245e28c24dbcd871b9626dc6e449db8482170c2e4823d0826276c2fe46038b92180aa1fc6470c920342051c0a31dba02c476840a3814602948235433aa0a3382a14c44d078e50a420a4ebf84d23afaa14c44d008a0f1c11e942693b7431c4ed8296a84f50f41f84ebb80e601e475d54218cfe141ca1d86552719494e3329252a7b30e2c5e253ab8eba5d629c6d49f2e91266e64f899a8eef1034c43439187220d843bb871102dd4da632b935189824d42766cecd0976541a9a8c4bf004d4c661a683b2a57b031ca5252998d5a12e433b855b271a1412934cbfd188a50ac6774e45a176338212fc30f23aa0a74722875083af075c150825ea4bb166413185fca4af620c733522580ca48140168002a3470dcc9ec422b816210d411550f3a1e6261a875c0750f3938a60e98e28a183135cbe64a01a44a4c6450050b3a1724304a85505d8a362a6a7c3c041300139960bc856101ed26e606f818e928b03f44e649399d1e240237cc6f9128a144449c46f98a26147c5c546f5891a399235fd0b30c3a417235cccf719f21764678417195962b3c2ec8ac481bb3c9417186f903423e7405b86bf06e605c499391a31dba00cc06e81a11f3a066c7db812b1cda091c82381a7137241a20b8c6bf06da1a5c37c86b90352069c0cd857f20d2489452240dd81ba1bd438781a7271205c4834836120591afe79286b90df206847ce830b060a0b6c7c39047238a09ec11c8edd205a403c01981d700b21afc1df962e8d7f02dc03a86bf0e264a648754f878df23e1c875c1a720d13e1e18586f903423e749ec91a31dba26e638b938920591be637c89b9061608348d149b99372411c37c8f871ef21ae41b9836d24ae27047f293271cda397c0cc8f9d21d6458e1ca9068a1d75ff436891b3015250e480790c7205a0754134825c93731be47c386b9238a3f941858307264e0dcc1b692550ca6012c83885a7033a41a44dbc59f15051be67c386b91dba1be47f2830b060e4c9c1b9836d05b20994816826d136a26dc4dc837d033a41a237cc20d1e4a3e1c7bc86f9208e09ec11c902d201e43ac0ce92bd20d143ae1238e5e8df34e2476e82e3205a09ac0518f2500663de405a807d0dc21be48d880dd023a397c0919387047a4204229900f20ee075c8b24f879e4a3de405a82e31f6e047c7c390eb1db93e1e8b1837323460c1c3298fb70d72270473680a702ba3c947bc811f011a012c83885a71e4a39b401686b905c623f41ef8f86a3471ae48d151639e4a3de47db86b905c60c2c8b18edd009208340465163823e02d4875c0330142037437c90eaa1fb497491b96d88def43f4be646b986ea0c1416d830b1e4a0b8c10682130d721bd48b186f7033608f41238f79201e411c05a829b2c5e0efc760902d03ae49a4838803b01ba51a408e8123270e420422985b520ed49a68078f790c9e19543e296e907c6420483b8507295a10b426c85b518b9458e35c871b0da20dd4185820d060a0b6c9a88f251f6e1bec736823d048e403c82380ad2c5e3b040c8902d03423de408f92bd036649a483446fb805a029c09580608d733c9417186fb1f6e1ae4736802d014e04ac03086d322c6037405a80b71ef206847ce46b98df645cc1ba830b0426083418282db1e4a08f4123900f208e016414d962f1d820efc0c8902d00ee075c71490772dd241c401d86b9016a06847bc46fba2e60dd41858213041a0c1416d8f250dee066c11e8247284e3de4807904702fe015c05a829b2c5e3b047ce83bf205a01d40eb86b91c5200eca1046f786ea0c1416d830b1e4a0b8c7368055005a1bdc7bc8e5f016a037437a86fb0dae01849b4808f208e09ec11c902d201e4eacb1746f783423c94a0e8f251f3a02dc03a802d00aa0dd418282db0616078417180dd0dea1bdc04f80a91dba411c024823904f6009c807902d27570efc9d546f79e4a0b8c0168f9d016e1bdc06e4f879cda3c947bc8e5f016a3e1aa13c375060a0c2c171943328523c9476e864f0caa06647db811f284e091c823543386ea0652a14cf790336065aa13c0b5014600cc6e880dd0df21b8403e826b273a40b2a10d0772dd241c2a0ec12b282f066c7db540580ee0a648cc53fba4524614bc053f989564ef29f2c33b26a14f161a59734a4334864a7053bf8c9e194c2e753bd8902481c23e53b9838658ea9dbc6970a6612b499a9656a76b07c48dc53a784c61664b96538384c607ba9bfc47125c53a260b48e889f533ea41ce531798562f5a744d76d0739276e4ed931706ee28c24edce890996276a987c697255f15e42c085512769464e3808efb8e3e06d24edd2af27064dfc1be82d51d123bec9af931709a60dcc4ed8b2f05d21d643ad90bf0eba) (q (ReplayFast.packedGroup 6 0x522455195db24f63a9c15786f492e712ac58b86b118362e041af81c9204e4fd42a881532c06238caed48ad81ee288432e87050a070dd499940fb858e485a07bc70501f603dc281850d1432147c4b994a08a0703dc28188ad22621fcc4fa876f236e5fbc0b482591f32285a4b9c1cd27e91c0e1b6980481f703dc38280fb0a0628647a189f50a1a286c501851f0a221c0c0d793f48e070b54333839d22523ea43c085db0ede1c0a456c0f71445140e07b89e081f703dc4f08f43144627d407d8a0281ef22b43828a9b2afe1c1454d88ad0a0631e45879629228e15444b980f718c925ce4b98df918b12c3e4568bcc8a0722b45bc40f781ee12e428192de915b2a6c3828b0f115a304cb148f970a1a143c2af921e9f2f072cb344c1398263e5c28f95709f2f072c9d68804915b2f5cb14897d18260b549e28b19115a03646318c6f05d25c543ac816930e12c3e54d8705161e2d42609c37b058e3f0a587cb832c52198498b93c515b12a6e9e58f43072a1c14a6a964b1f2e31c460980fb0a1a0744ad6924b161e2a6c4049321275d2a6e3ad876f2a8246e4bf78a9b03e209641bb9530a49703ec073924aa75f0b54333876710125d6418a85db0d46087c07c962118e5492e1a8965e81f70b5485c914721664ebc92587f3093237e407d876f0f8e5c227cbd64b0e0a3d0c9e594d50cce1ac47cb93992d1a2be48a0895d039259a428693f2ad1b1ac416a86672d1a04740e4924b0a1a14442be85510d4a44642ed880910161dbc3b487032eb1492e16a90b9228e42cc80093af0fe61ff424c876f0f0a5fbcb8491cf0532492ab54c75b2a815a36b46850d0a3e143c9768970ad1b451ca9a90009f2f199c60a9399162245044ba81c90d6259a428685110afa15447cb5669a75a451ab25c7051e864f2ca6a964b1799140e2a081a10a12140c208934eac972ee435895530a1a147cc1f894aaaa754644029535835e4eb2a6acbd71902535463c550586ee4b32a6ac6b127322c64333914112fa072463794d52e22318aa6ac5112ee6557406988e31549450628f9140a7971c145c18b510cc22d8c5bc939915b24c5c0e48661262e1ac45bb93cb2e222dd29e5c51125164eb62a88ffea62f4c5c8a08936a7330dd4adc5381a73249f2925c0ad22f13f0e35a81cb0e61319e1a591a28e0b1c146448bd5170232341c5866d2cd231b2382c70529a921f635a93ca8e0b55347e18f8f10fa319c1c5924b26524e042f293ad0a1a60c428895050392317c0c097150ab64b5c0b4921f263e46ac60c8477032e07e40698704a75b0e2c16a86610d0a44fc9d687f30fe203643b7875d261a1c0cada524baaa621f2633d53510fb3f0caa68f8f18fa2dec588838b0bbe31ec633924b0a1a60c42888c7118b6072425c81810ab64b5c33d857b0a0a11dc07c887d032d492eb2590c29f873f0c9258c8d19122e045ea866d071659a6b3487752cc959a640786a329c218149bf8c84accb46dcbf7964382d258de12c8f98a497492ca6ad4d5143558662c88796a4973f0caa68f8f2c3219841c596373062147c07383512cbe0e54b21924b0bca5412b2fc4cb1e3d58de7c796192c6e1892925d24b07160dd463e8a9d12ea071c0738eb3032e06440f8807b02d246dc3b987750e96203c13c861d0d45595e1c582d50cc242cc85c951b0fe61fc43fe91470ede1d743c284992fde0c4c8e780ad1bf5592e302937eac871434824921f069a156c287524b869648748d1820d058203ac03882569f87285c7e186252a9a3e3cb0c834b249631b4b1bc66d07160b542d58685275e1fcc3f8876f0eba3bb41b183130176467439794338e2205b298bc51f126d492e1b6850d209207440e380e724954126824921e9f87285c7e1963718da14341ba983101ce4c5ca1985e518e158de1a8983118d9588630290f2ac3354d45bd4fc39f1e55347e184d31e8631b4898880521861fcc24c876f16ee0b549d691b701761f1a7c7cc811f1e322a98bc1c9249706440d08160a2a30ad4b2d4fc39f86492c6364f4398563d0c5b14fc39f863acc1038213243a0d441ba9797271211bc94a948a9f87143c29f8b771e860dd432e954d05aa31b49d79241072a2ddc7a1906b06ea19740df869b262e3fbc7e1906b2c1e39f49ff91511fc1583e017946ca62f3f0c1ba82ff049206447998e7d034200b4a368f829e8730ac7a18bb898574c5c1be8c2b1705583695290a8a60f0dcc98351d1a3a20652b03cbd52bb646aaaaac3d7224607c40699554a95719cca55555591c655549a655dbabb62c5aaa2c3772a8957ee0228070abd30684bd5554daa9a2f52aefd86f1ead576e0fc8aa2ab4f068cad355d788f61602ae8cf55061142c62559837216156e632e9332ab5f11bc7ea55a983320652acfc39b04b20ab49f15591aab629c2ac6d55b16a156263b393b2aaff58a40e85571ac52252a2ebc5910bad55b61b894e6aaaf0df493d55538bca31aaaa6cbcf0bca2f4a92ac04b24a955160458294aa6b2dfc2f28b80aa5711c43cb85ff0b22185aa93c47103461532a91d3512f26009aa89d0a70cad5446103962f0b2e4da28e3c18701e1097601a826d03aa01f48e3825caa1b03acb6d476b8d621daaa83c64f0d19535e10c96dea9a30d341b686b5039a0edaa64c6b30c65467e35a8371233d450606c9140a963049408f8cfca957) (ReplayFast.packedGroup 6 0x19841d7967130c20b5c19d837527ca4b04732926f23964b5c663486b856e0b7c41bc5db0bca336a16fc68305a60adc2f482df1d9e17946328f8f12f21984341851f075e31e499442df856e17942f48c7518ca0b4e15b85db0bca0b7c527868305be0adc4dc967106760b5c2f285db195621ac4d390bd0fe61ecc28c8625106e0dd49f292c11cca597406980eb040e12cc66384d126a20b4a4dcc2b70bca0b7c2ed8cab10d6269c28c8a2690d70b7c15b85e50bb6300c15b85db0bca0b7c65596770b3a59c49f78a4e8b3b12cc28894570b3a1fca1a0c0c302f50b7e11a867d106e0adc2f282df067e21ac1a093cb24c6275cb168b0e90d74f2c516434186820b7c19f8837056e1794435850d0a324124480486b86820b7c15b85e5106e4f2c513890086830d0416fc837056e17942f482df145a317c9d689850a3e17944c28c79164659dc1d7c0d90d0a175489f87f30b3e18fc1d742df85be0adc2f28c7913722c1457a82b718f217945a685e5125a42f43fe87850fe242fc28c886d10d619942ed900125160e048e781b10aa61a8c14f86f10f9618424dcc2b70a2226e22cec75b059e46e42ce87e8944f12cc06c866528ae1fcc3d98a2696f35a24afb49b9a8ae1fcc3d9875b0fe219942f284b31372289c06c8956944f2f7c2ea42df906e0adc34182df275a31e42888a2726510b7e15b85e505be498a513c837275a515c3f9875b0fe20adc2f486830cca12ccaa689b9a3721674bae4837856e176c2f28cdb056e17942f48c75056e20dc5bc89b90bca0cfc33e82352c5a2c3c3308999966e26648a08bf493732de441b8235056e179461e82b70bca19f44dc8605144d2f7e2cf84d0937326e4861838117e92de641b82b70bca31e4b3b8b4d135e450460549b9993a14644cc4837856e179452082b70bca0d0441b86831c8a44c43f89117068a08d433e89b9244261cc19693bf07e603e430294a317be430a41bc837056f2fec52482b716f21a0c96f862517f6339c97a89a10cc619fc63e8b3f05ae0dd49f280e3256203ac74952f58a4a4f2296fcbfb14922fec15b8b7918f22cfc96f89a119de198463e52df868a07249be5273864e3d5408b942097f7177c15b8b790d064b7c3128a470a4a2fec19f904897f74b7c2ef8b79056e1a0c939899f1886177c6758bfb0a3e522296fc68316f20adc2f585df24e64b7c7c789750cc231e45889141179d4b7e63282b6a4e714a40888ecf0c4a291c1a2806f03920592767c5291d9d462e037834505a2094c7298027258a118a1fed2430ba10ade1fe82b714910ff62ef83fd056e291a1fec67d0bd60ff48c58c5b195208d419f962d068219845ed8b0f1302450458f518b87fa17ac15b918b14360cfc33e82352c5a2c3c33289d311fa49a68a089faa3170d041fec3fd056e28a21fec2b707fa17ac50d43fd856e28cc15b8b7905be462c1fe89d2a31708d433e82d706760ccc0d3931687fb12cc28882e328ae4fdc3f987b309a20f6c253910e85bf58b411a867d068a01bcc47825325be0b4616f9746859746e49a591ce856f0adc341862516f2086c1658ca519ce4f2c5bc8cc1188a33bc16889a10a3242f43f987b318fa2cfc16b837527ca399419d965d01a612fc25984d105a70f6c253846d2c3a153a168c8d911b610749f781c9068a14cc0378b3f02ce059406980f90a2244c42ea913f1cde1fc416982d1290200bc9b2911707fa528a165c5df194633ac9e585df18860b2c4cf851929122fea165c5df27de07241a2853300de2cf40b380d30a225dcc5fd42b796f24f2c15b8ca50596268463c8b3f0cca31f68a08bfc85970adc6528b79275a31f428a94570fe242fc6608c79167e08d48c58c4519de2ff4934927325e90ade5bc93c52796147c63c82b71602308c06c977317810ade63c82350cfa4fcc28f948922621ff43c287fb0e161fc488b87f30f6619842f5889115e22f6c06c94150966492c15b85d509a20b2c1bd8387007a0cdc07c84e1026a154c90454898702492a9f9c51f168632a406c977318014f165bc93c527970cfc1c98e3ca78b17ac5bc93c5182a4eb44b253c5a78a26944c0851124960e044a953c58bd62de434193ad1f1e316c288924b07022f3a9d6c345039208d433e962d0a6601bc0b380e52d9e26e49104b7999aa177c6698b7918ca33542ef8cd318f22ccc64c866516f254e4a2b87f30eb64eb49d7c99522822fc29d6c235068a01bc12993b517e13a4e32e9511198131e633e8e9298cb164463c4341868231929bec2350cfa0444bd080e500d60572990cbc1160245044b25317846a19f419796972c5a5b3c036988f04a64b7e9be82c8a2130e0486149b9846a58b4037988f04a606740d182c9221226e49be524ba2621ff43c290c3225318741cd5027846a19f47cbc2d723c52c3e16b86e9161e03041994c79846a572a632c2350726304e086832c867b084c19e4b7998e217ac66a4b0fac5e16f254dceef2b01280e25d963892e7030c07748b786ae21f245ac1f129291c1607b8a2101ee31dc456870501ee31fc45a8c8d17aa5cd49e28b1703960dc43598b81071622dc55196072a8205a43ac971503221d7463084ab20a216040a9897a916f52243238ec8916b03dc63648ad81ee31dc07b8a2101ee22b458b8c8d18362f541ca8b81071631fc45a88b70e0a12ac4b98dc920d2))) (q (ReplayFast.packedGroup 6 0x320c2f18cf507d2322a67ac2b725460fa415b92fb03e216747ca8bd2990740048c582b725464bec0f888cd0b3a59dc17189a7068a175452780d30392320ca6781091d51320e2ce8cf51905400615b92a3231640042f1859d07d231d28c5c2b725464bec10b95830b1623342ce865b0cfa08d4a0691f9078e5b3cb9b93692316263a8a6c6b5219140062ce8cda9fe317ac2ef82b7190e2c4cbca8c1729122f427c5c2152561233615b867f0cb6162c97d92a3119a534cac18e0d2f120f2ca234cf58bc62d1467a8c030a363e52757d43d1c1b560c10b80269933463462a85a698fb073463e83b68b3b0adc2ce8c9923fa12b475480231f163834466841b07d257e42d44e0d9d5219f4a1e8235048a383274bc55d0afd326615b9691056e1674341858f19313836089833299331ac432d9217058e4bec999821506f116762ce975f056d23fe037834504ad233632d858b2d851f569f093050b451a8633f97028b3b167434182b70b1e1a843ea88cd2b4a560cb9f8e97039e319464c8fd311fe01c40898e0c9933167446682b72b065cfc63286830b1e1a843ea8e97039e569475780c11fe223fc9c38c989fe34bec15b4eaf856e1a0c2c786a10b3a3a5c0e78eaf042a03c447f93871e0123fe47a85e311fd3abe34182b70b1e1a843ea8e97039e5cfc2d286512e5e06ac0d180710a961a744c54e97ab060cfc1638fed1ccb5324669c58b236932667378f2702563ee2466c7d50b3a0adcac1973f119a045c632c027260a2fce1f385a2919b5cfcac1865b0e06508486c85a290d716a41f393128fab3abc350c683056e1a8429c87d507ce0fbcb679583068a009c08488cd10d6058c0b0823d03324284068486b8d060adc2c788cd042221ac465c8cb146121ae15b88cd0d061f541f783e70b1e5b3cb3e94cb257a21aa466c2b70faa0fbc1f39583004e04241a286830d4214e42d2972f119a06740b048cd8d06163c0d597eb146121ae23a854f14611f5634186a1056e14e42d485a30ca6192cae18345260a0b44084823d02ca067419846a1856e1674088865b0d421c0c2d183e707de560c20a94208e0716349c746a1856e1674341870307ce0fbcb679583068a009c98d84bd0d411c0e088867f0b3a0adc34185a90b461944329858d27a61a8620a81ab268116762ce83b5056d167615b93e7287a01441f396cf00a2162432d820927190ed69f3858907ce5cda1d7c6b11d2d0ea689887fd0f0a1fcc3b783811f2a5c348e742b790d60adc1da83af0faa1c0c10d98910d420ea49cc93210b3a31923eac6a1056e0ed41d78c0b075221ac3ea88cc944f1444c0648cd84361ac47678f8f242e4fe4302850d055a11c46178bf314991a8615b886b076a0ebc350870331221ac446691391f1e143410d85db193232bc4d58a27169132663589217055a3b3c3028bf3a3ba54d436748cd856e0ed47c7850d0d6221ac1d786a10e0662442ed83a912ce3094513913916051a8615b83b5075e302c43588cd0d4126e628f8511130523362ed8ecf1f1e4fe4302850d08e2332c861838113ed1f5615b83b5075e1c0e2928f8e8d43176c1d4886b14190ebe1d786a10bc632041da886b075211b415b859d8b3a14347c746a190d60ea41d7846d076a0adc6758c7b0a36167689887f1217e19843588ecf242e12ac30282ad0d4245348ee446d9886178c60a43af856e0ed443586830bb617a46438661075e317450e846d16264fbc29f8f8e88db17a42ed859d17a10ebe2f4886b0bb6321c33083b50e060ebc589833b05ae0dd4732965d18d211b496b43af90d60ed415b8f8f0bd2176c2868529075e25da381c5e910d660f2331c5e929bd0ed63ea83b507521c0c66c8c392a72233451e8cb50cc62fc49d7928b1666154419d82d727ca4b04b4480eb040e548a466c3b50e063264259953919b20ea461c87d50cc62fc41c088cd27de2ccca2b82cf21861fc42d686c2919b0ed451e48cb88e24ef2381c7d50bc60ed4465851f18e21c0c4ca48cb89a61f542f183b507522fc466c88c9119630e463883810e062654800928b218606c4307860d2c2d1f561da886b19a50ed63ea83b50bb60ea443582b717e630ec66f981f0cc20e0486186850c0a1ff43c289b9239d1f562ed886b19be0ed438185db10d61f542888c9a8fab0ed415b870310d6176c1b486190faa3fc489887f30ffa1dbc3c28bf3119a326c1c0900125163e5493e91cf2186154c0fc82a51c4d3fc62ed886b1fe24fbc59a4ff18bb621ac51f47d58752176c4358c3a8e0701bc1a2852d2f4606740cf9558876b21ac2f485db18e50ea615b86b301f60e4c3ea9317056e1acc4358703067e0b1cab392f707660ed40cf819b2a3e38fc86380812d3e0dc4359868307523fc44cd935d1e4d1f563ea82b6a62f4cec15b52f58bc633aa7fbc4b91fed4b7e0de83b6876b1acc9cd83b4a4c73de40928e6ca397144462d50bd8d625a0c1ce4fdd8a3e146c4904f8f8d6242c245fc8bf07393b3e35895509d270144ae24c9d82320cb263ec1ab0af931e611a867d277e173c2e886451ead31969f989a498170b0c8fe4bfb8d6260e25fac5111fb92f7e0d381648fab0b1c3ea49b9855a26e2587c393065d26e6254862e90d70adc16fc2350cfa1392169c75105750ade34182b705a60b7c312886b0bb6179452785e50bb64bd44d38cf50a3e) (q (ReplayFast.packedGroup 6 0x2f7e1a1960b2de10e9e0e096e71cd208e410682151d460d2c0b394a305f22f7c35a83a72dfa429c25787052712076c9238600adfb0854b7e862497bf0d2cb73836d17be0edab73ce69260b3f5c29c4e69adce2864b73836d1d4654c4b93834b2c1639a4b359304ae4f390ca455723a01610ac807571f8c2e17f2b89c90111fa17944815711a14e17f2851d0ff06153a0e85184431d055c360278f94869b0d34359836d048e07041de5535869a0db4a9a83b69bff16cc6ff570b9f8e3b141369002a1e34f3c327938706050d561a6836d21e24f3c0a8864f06a90d3e1a790f0addb0ce4b765709878e076ab83c023003e03bab81d29706154c661a6836d10fa4c6429c8bdea81f0f9ca0756fd8cfa4882587c2d70cfa2c3ab76c36d0cba5bb2b79c02d0056000ab78c23704a906e605381b8a86f06ac2bf541184765662734d411088610d47345425999a179c66150e1a1c25094a1b8e6caddf074cbf69852addb1ba4193867d2d315b9e1b6834d10fa1ad429a8fab048e5342a12d425083e39a2876c303060a0134876431b881e19ec9a0850706060c1425e831aadcb013c7ea802301dd5046736843d20e10866a0882192bb7576c18556e38cea0d4c3464bfb895a2feab70c5e1133d5b7e0f88276adb729e45d583a916b15b361c594e0ad87144455556bd8a2232a28e5c51b2395546e0d7951aad735af4434941101d25ae2b60d2f308bd59f6b3e82152f355af61a891a2857f1b643aa82bead730f9cb6c5697856a534ab46c2592fdd5a0ea6f8192acf31504b3d567782363c02b38d42f1c3e5aea8aac29d22a959a689696feacbf193c9a0840b2db15976b2e84e2aabf557c4e5565dacf213429f8c2b727e11c0e2c48702a533149c94c46c1811e1b02008c0af0021592e2558484873f157c1cf4ebb80ea3aea709c66b1c2502fe05f97a68e73016439c50f98b6643e239ac0590e694c36288930ca8e300aca384edf8cba3b7a193c2d7064d3fd605d8ff48deb0a7c37a562d8ce65f421fcc03507f11aee21886ba9ec30ab47b04f53803a3d4a113c29b044d1b0604b86c09cb702b472d43ed815a0fb2b12c525305158764dc97e0a0bb417455f420b84164ca2b03d7a52bd157e61a58589042a57b499c95db809e4a5a992d7a502360b6c992494d8a22147c4a655d1a8c61212ae5c08700a5571e1f183eb1da525260378948ab8b146c2888c62ab870b5c33e833b046a0ccc32e81172c4a58baad2c213009e0c2aacec4112681564e28685811335560603780e7129155fe15a91ceaae348dc518528380d2121c9415559b0fa1182a98c3512db254c24dbc2110582095a35fc9b70d7d5546119954d8592093a601cc030bb62ff24a4c37106ae071c4a454cf8b2610341f184bf2fb94cc61a89330a8af515c75694ceaa6b069c0ae5531af2e0084b2e53e1894e415a754c21527c20d4418380e11d51531e11994c70b2954461a59048a7c3194c16c82db27c257b2a6fc0c301e5312e62285db189532ae65285db1955535ec3189a0a9a30734a6881a72ec53a8e10980e91d45293e52785df2fe1470e35a91c2a9ab1ad40e6963aa9a7144428f8984a99f33542ed8cda949f293c2ed8a48975b0adc5d385db17593b360e695c6916f0dbc16088b69d5b19ec2078ead0b2a0f8c1f5802702163b32a65c5111949532633286671711528e0b380c102c952561668b5ca903269449f838512c951967b981291ccd515e85d85e52a7151161ca81cf035951062cf9170a86b176c3f15421881e5f629f9d1b907ae2d629f7c1a1030605729e9c28720d52a3654690c2a7970dcca6b4c078fb617b23f1c7e3180d4f2608594cca78b147c49e4a8d856e2a329ddc2b71756176c5d853af890a4bccac953ad8a3e26529c7c2c71bf94c869948213040e4c829bec1750a994d960439440a6bb06ac285534b858e06ac7e153418caa59ea994c37525820c2c07596d8a6430dd4a8696d906093a5e0d581a70a11388e0e28e9697b31264711451997b214644a8531b85b2574285ec4ad21794c5e108934c9d6708547595313b0fe5192982d435288a39b295fd765101103ee35980faa57b1984351528b8ab64afa90bc3a916b9446e88d847b2e4947763ac875d221946d69a881790a9d462e3028ecea21342e43fe878521661264a8c8e272cb5400633382cd27753fc634185e90e091cc60de873081ef1a0c07b4fbb859a07e4aa08ea72c065e1c3ac86050aa203e43ae8fbb21e52fce2c68bf29f2b5a640774a2d819a0cc2024c049009a065a466c589281a0f1cacc431f84ae0c7c128459d95ea2d348848b04856f0adc9518f95145a147c2ce88cd07d23fc22cecf950a3e0adc95192fb042a16745168b4d20022d142f183e91629400615b92fb042e4a8c33e82352b3a503430283c721863abcb67837b022660227cac8cd200217ac2ef82b7254628b41f48f94a0030adc95192fb042a1674516918b168a178c1f490009f2b25dc7ca8b12a0032c544bc8f95842a0cf4c4685a501c24c12516ca2d119a0adc951858b29a60fa497d858b0bd6177c63493890f2d233615b858b2546233433e8235281a0f1ca80973699eb0fa4b274a2d919a167415b967725f607c45168c8381b2147c2ea4a2d856e23342ce900119061434288851b18be2614754834500de04240b281c91459320e15b92a30b3a) (ReplayFast.packedGroup 6 0x95c1a593d505b20b04132826126520d3e329834d88de1802130c34b06da0c2c0a6cfdf1461039e0a680e704c20db41a5820b10fa14a4123904906164f5495a855f2af5082e9c3807100820c2a0a6c34b01ce09840a685bd1d4208f474c8070829b082c0a6820b01ce0984990834d06aa5adc759823d24e50d36990801f00e2039a105d66101ce0db487f834f069a0c2a0a6c14d01ce09841b6865d2216085499c90cf0c9e194c10581510276141c87885a6841701047ca414d829a039c130836d0cba083443482c118ce193c32982d921fe3e1c1d9824f052e08dc9ff841102a23a5a0a6c0e7029a08f41238043138209841b6820b060a195432796d923fe1ba48af90a321a21e52851c10f26b91ba69c380e684170984374820b0cf61892105c0e7029a010c13082071dde0be41b6865d04160544bcb813b258a141a105c0e7270e05369ea80e706da0c2c02096d905b2193c32a90ff04c2053412783b3046e069c208935c829b4f54073836d06160104b6c864f0caa2704130824100e247fc0a8813b0a0e12bc3ca40e7b0ee039cbca80e704c216f4ae183430c49039e0a680e70cba4532073c14d0696039c105836d042a503a073d877029a0db41a580e7060a03acaf782610dd2150438284af1d07428c76f40e7829a0d2c1308e83038e039cb6a4e838c9e19541a5826106da1ba47415257a4ae3dca741c70503a21504b3c84af21e23a0a939d1ff0c49459e0879762829b3f5c0a64f8b958a179c5674795a69e43c423f414d869609840a686e98cee4f3a280c3df20c505360a68e910a0205341a582610cfe0b5c1b68f8b0cba3a8494687950dd13d962cb86512a62429c2a086a08f2b1e549a7907b22cd14060a685bd2b8609820a6d8770a0205341a59273040e5bc20a6c14d069609841b684111eca0c2c18282db2c5d14060a6834b06da12bc280830b060a471416d90f108fe0f3cb174501829a3d949a782c1229e140410a8213247212bc23f4f65895e0534130867b06960db432e93c10e0a3d941818f51040e084ca508ede9ecb09849e08705029a10441a5836d21e25b647518f64829b61dc0a6951122161892a88c2610c9e1954b3c8ea306da510eab895308a030d2ca21414db0ee09841a5836d27821c140a6820d040e084c28083050ca60b6cb6c8ec1095e2f7c98945018cf6197417c8eef2c720384b3c414da782098433d834b06da0c2c9ea86550ca60b6c16c814d2cf203a428084af2a6a0b041328bdf2a2154d60d583b2aa234c4c38254d19ef241a4187900ea94319742a084f107a65e5aa29d2972897007c20a45018a02142aa21d3d5264b094c16c8236a4e70d2c12b414d829a066c2834501827e14028b3c2d70cba150493950f1ab4a5ba2851d70907e13d962a08edf9d06111421c843f1d013a36a21945328952c3e58794d1084a10dc8484e69a2ce38da587d08b1cea10ac8444a038a3a5282462c59106710ef633d859109e2174a19cd4f31406009a130c36d06720d2c130835521e10d3e9c390a284c30d2c19c8261069e41248cf82472d6e14fa1a7c33904c214e41a780e701d601c21a7c34b067209841b6830b048e0d3c1de83b31fc2069c372c16127fd0d3e0e393868673098419c834f0d5e54d47b2853a869f0ce413085390d6a54d429f4339869e098419c834b0dca0f9c10546e586722314028987707e2008c1e586e51dbe1892372c34b04c23a3499286e5161e3852372c339118a0144130834b07e20f1c746904930ee1b947344b0f918a0ce4130834b1d1a4124992805107e20f241e598770d3a05f42a78705284a17ac65c48c584c20db41a5830b01c621ac1b683390696569413085bd209261dc1f88705078e1b9625781da840700d4137923d0dca080a19cc8c5161e1ad4ad683389d1b039cc0a4b0f84c2544413095350a1e0ce6c3b8e8d1d061c143128339161d3a36c3b84ae9d073a0c21a843d1d1954d60e380e72a6957e65fe8cef13422e9c6fc8ca4a9a339dc20f8e7aa6335c8c7234b0f846a2c3a982c9ad0bce268a7a3d24708fd0986130834b06da3d1c185865d27aa194c32782d91f0e11bc9825309848252b2982d30506963d1c32e93d50ca6193c32a9446a60b0d2c1b68f470616098432e93d50ca601043278f9521fe195416088b70766068c943d32314613d1e13093871e8e098283dc46f2a613d1e1a6821506aa3d1c312507387e20f242404f4786da083410380432a621644301c46f2db909861b6865d2612180c1a58257042a09841b694e70c49393680881291eb50e9e2cb96dc84c3180c1a58257074e582c2c896ed06da57e41098207041a393413080f7144139362c8989907e10986726820d040e0e9cb05853f04c2491c2c896dc8c070d2c1d3836d0c0616f498d95db061616a494b801f08263d1c7d7c23704a53d1e163960b0a7e1c141308e4d9fae12ba301c3a71c9a180c10a82c706963f5c287853f095e1c140ed8413078e41ca734c0f712f539361a583a70d5e3f5caf34e499c9216cc2da907a9c93402c2d890149bff37fc72485b11c99180e11c8215058e0d2c1a18b0f0c490e9e1d3834b04ae3a8c1d385bd1e8e5b6416c82db0ca60d2c16082651cd22f7c1298faf046e1c1498294d12e4e098492386029cd316a470f928697bf387c30043a786da1974984820706960e9c5ef81c12631)))) (q (q (ReplayFast.packedGroup 6 0x3eae2d985b1203115c62b89089086a42421e6c0dd1f564314ad29321004a008c1e683e32dba0834b388e4326994316baa907ba6423b062cb834d9d820d3282fc53d26093eae06e846f26411cf65fc8c4106fa2e8a236c46d0e792eee54b906a96cb19b4351905f101511b65b2838b2d662eea1eccc87191a176c640430b8bc617a42368ceb21662e9206ec0dd25ae5ae406e92d7041a0c2c1ec94430a6a3eaa29bc5372c11419e12093be87b3037418592d721e221a432e93330ca641ec7ed826101ba4b5c32e90f110d24ccc185953107b22804a458653069a41ec87e8261072a468c43481c3115a0c2c10695310cba194c32a9067027606b42b590c5247248ca833c5ab20ce09fc12b5067872a120c91c8ed91cce3f8c8329067006a5dd21ecc3e30ca6195483d83d9081a3f6a862c3d908fe431413f824ea79f3fbc2cf908ca78349bc9c9c6150ed54b5e06e814d861641ec0a69531040e0e9a943c30b20f616440a682072db948de16493d6a1e30374a21830b84264e4a181c06f2b2a14dc75b92d6829b0c2c18180e90caa193c329814c860b431c2e8414d8cba41eca2340dd829a03743ef8305041a468caed97032087011c7314f6bafa6253218dc57511710c1606e95b9060a085418d97129d5723f42f2890092df26b4c0c89a886370c1413083950636280410a896f04c203740a68eab1d422704123823d2086129c7318481089a11c47c389e514aa2aa4b3f82b51ed5410e835904315525a5cb3f4eab842a25bc06e814d1d56091c11e845b08a6410c8039069066a4192755c65d1d561a6a4b7c96f02353e1e829901d21320cd48494eaba78215d47504bf5a6a23db23cad67f0df20e145fa431b860a0854109820704c20e5406e814d0a4a48dc18d8a971d422704731844d287616f235cc7950d713a86a32906a860b09840a6970300da3a8a06eceab0426081c06e830505b63a822b0ca3d1482176451f40dd81ba053413090f081bb1584130814d1d56083410980dd1f0e0a1c1ca9287260b266c8355287acbe0c144b993ce8ac309840a68eab041a084c7c3853d0ac251144b983050caa193cb6c840b0a1515862b0853c9f0f0db487640dd9f0e3aac1068261072a053410a8213040e073c50093c1048e08f406e9287260a6094521528784c20e540a681cf1d56083410a8a01040e084c9e0824701ba4a1c18280ef0186098429e93cf8ac2511206ed3c1047a270495a896f023606a491b84f308b6099406e80a32052401c83697e3091637ea9e0cffb21da0be4b534f879f0e3aac1068207219d4ce6c0f93ad0bb2606a98dc5d913594c16a3496ad13bd4a1e17c92c2a46f43b44b7965f02353e1e13086b7246d3aae130814d06160c0c98d95db2e06011c7c38eab250e43c63488fdf2f4a0d042b194449f0f01b432995ed04c20e5432781cf04ae094c11b8e152f4a3e1c34e9609050e266c7f7908d0b3e28f27c3c06d04ae0984327853d226a0b2270ac40f2a521bb42304a039f66049c7b9414d841605322b8c4290846422a10cd33926090536130814d0ae2385410682191f5622b41ca8a01140641aa70ac571029a3e1c182864f1c2a1ab43474e159f0e0c2c18282132db215c40a6865d2666098410a839521e2385414393c10a1e41aa9e0d3090c4943c616d826102360b249848dfc9f0f4f3cb838571029a3f54349814d0cba43c486f8571029a4fd47c35297a11a10f473e4f878ae23e1c34e9712a1e309844568edf0ae343c48d1820d2bb6053445c9297008e15c424252d7859237f2878c14d21e215d491bc65d0d3543c60a693c106160c14103821305b6009c87893cd02363c0491b88f8a1e34f0418282db0616081c1098027042a0534130865d0a7e22b496b989b21e14b5e182864f0caa3c0447c855b25ae0f3c28550f189e6518c87853c1a7824f3e10a95db0b514f06b72814d26bb1974a31914f09094ce62f585e913413eae3568faaa6534d4c2bf53098c9e5672943c2610d6e22e2750cea114613e1e13090ed05f23a8a0a6cf87029a468a939c53b0a8219dc89a4f879f0e084c1b6830501de031c061928686db5b64760836ca4df5c3c2c897e70c2a408a919d065085241a2908c7e30bba2a0a878c39514022c3a7c3c261039e197418583030caa193c32982d9072a4a5caed80410b523e1ca239135115a15040e890f12f4a491c34e8287211a442e73e8425212543c689a967928a6433e132970ea1470994b878fae9f0f0c2c94b804104c23a8a759c2c930893a8e164825686db194c1a696d884c309841b694d501cd3a8691b802686db0984751836d2a6248dc1308a312b02039a3cad2330bbe1794675434f88e65c6a130cfd704c10d2e227857e84c30db41a58795060a098410682132db2081c132834e9d2f069c9ae4c678c965c7a43ec6172e211e56073963104c2084c103814d01c6429c3ca820d0b791e56073814d06964f6c32e82610426081c17c80e324de231429e9493041a1e5443e97892de921f6326840d08de0f623cac40d2422574a374c45d25921afa1d8c3b12f9115862b08a3086ab56ac3424261b0ee1ba41aa834b06da0c2c13080e700da4d3494b46e984c20d2c32e836d06164f54327865305b2180c7c3435581ce0d2c9ea82610cba0db4185864f0ca60b647c38355058216f6132971e86ab103498442618696) (q (ReplayFast.packedGroup 6 0x2a6e2c8839506ea197417b804f1eaa2a6c82f4ea184c20dd4500424d819a03741ba869721ba09343ef8561adc61582501c261060e3d54501424d849a033406e837306ea3a8406e80cd21ba0984755824d06ea593c2804eab84c203741b980cd049a0dd41808ea31d432704731450194020f341ca92572e250f3634b81a9033653fa126c0dd04c20dd4280824d14020e548358f1f099a418a126c0cd01ba09342808373079a14f403785c7040e084c70ace1502ba43946fe4e158a7a16f408390a6879b033406e90dd049a14041b98375079a25be13080dd06ea03342968a01072a25bc92b8dd5146125be755896e8b8f03741b98ee08a0303741ba80cd0a0201bc7aa826106e609341808a028a03098406e8373049a0c04280801d1d65140606e8301049a0dcc1ba8261218a038428085991d41140685385bc87ab431c127424d849a033406e8261072a0dcc1ba865d0a020f54103821305ea231470a806f0b8d385632e80dd06e60984066824d0a020f5410382f5042623141ba8e1526623dae0cd81629c2b0e542e3c99b1ed50f5613083d48a03164406e80cd04c20dcc1ba865d0a02081c10982f5118a14f403782c904aa431c2fe809526a228c2280c0dd049a0334130837307ab0c1c751806d06d90f364e0845b0909093606e830105ee033486e837306ea098432e85912aa20934751806f256a073c164806d1536266c812424d81ba0dcc1808261019a0bdc2c895510cba0934036806f153614f2126c59104c2197412b82531c2a099429e85fd0c02038407485c707aa009a066c0dd049a03341e691a325660dcc32e8fe9060e084c80c43cd819a098428088ad042a3fea066c26101ba140412683cd06e60dd434b90f124660c0410380cd0d1e192c2de40cda79a14d49c388f51e860e5492b81a1023606a4066854b142d3a8630b921c8a0303748da8215049a1a5c312850121d10fe694683f9221514068da824d042a0f343128535270e098406e8395236a0dcc12682f90cba085410982f520320dd41e68625279a28042b885650a6a14047508213011a4fa447c450194020e540d0811b019a152c2808a32a36b037434b91b525ae541c1834e1f9c3e120296bc3cd236a48cc95980dd06ea1a5c7ea97070a6a43a28d1d2b306e6468a946d0891cea10bc8465233849a03741b992331dc33b841835233a36a093413080dd06e60dd434b92332b0e479c8745287869a009a919c617243a1664759521d8bfa431cb3751b5a1e23fee97d824d01ba0dcc7fd830723473b047ea50f1849a43743124ffb81ba3fa61b98ee18ca60b642de4ea19d4215cc7fd424d81ba0dcc2c8949f049a084c1a683f11fd2098406e837514023b827f4c26101ba0e541e69233293e22b4126865d05ea081c10988c506e6262c92383751402108c83243f98876108473b424da93e098406e83cd24660dcc1ba824d060e195432782d906da0fe40358ea287f328041fc8ee1008a3a8a770c39520c50fe64568a010b220e5475189c12a9a431c12085fd0c0a4ddc1fc967b0a1e2716211909287f314344e290c307f127161ef8a4a87f33d3c4e2424da93e098406e83cd246622b42c8839506e60dd4500834d1faa43c407080e9004e08cc164824d13820544241906b1d3a491c83284211fd23b8480b83f9209943c6ba88ea293171644b7a43cd81ba0f3417a8213042a0dcc1ba865d1316406694683f10c960d324c5c08d10d34fa4518469d88e246d21e6c0dd06ea0dcc1e683070cba193c32a86532082511a1e6d01901ba09841b983750d3a038407490a7079a2704434834d004e560c7ea43cd81ba0f34130837506e6406434e80e910fb038443e966e8d3b073cbd2853b1fbe262cba8869ca0330f3406e837306ea1a5c13090192ac65d44862cf551d65406697d9018a0cf3f6c820c471146121f685a887ca03318941e6c26101ba0dd434b96e3079a0e54ad685391ed7280483543cd84c2037434b96e305ee0e541b98375140219ec32e943d1ea2098445683cd0bae03a44628233059209344e08869895e12122ebc1d120d50f362c8867b287a3d442a084f102a2175c5878e4304ad0be69a7841507a63f6a06ec3cd0cba4ccc06e420ba6a2152a0a6c43d0886422a06ec3cd2a2a037499083cd0c0603740a692c1042a0be4312414d81ba082c90e814c84170374990801f10d203741e682f926420b64301820a94070b2411b824e90d308341b6420b84163eba301c3e308de410217cc0dd2642164c06e82f910d24b0410386028f2b399c7d98f732f8a3b6217cc0dd05f2487494342f981ba4c8417c91a321e10be600f82db218a046c16c8653079a48cc06e826105f21e541e3840d2bda22b4287853f2e5608649bb81bf204a419c34e4795a95a0be406e82db218a046c32a8261072a0f3491992fb037e3dac1208ec9203240943ca8a03132243f6a6985e5144d1e563ca8e1ca04b0e54b5693d3072a41ac70e8a8308da17948128b6e9ed70984862865505b6037417c83cd2466621c0df90fd02360e5412b82ad2032118c34e83c9050e3b2494a8259132224ec8358f6b2cfd406606e9019079948ce35696e2a1fb4bec08d88ad0a7e0864105869ca1e3007c1b650c581ba197486292c1040e084c46250c581ba4c8406e83cd2612406600f865d06da11bca3196ba879b037499083cd2915) (ReplayFast.packedGroup 6 0x19742c888ad074e518c74682f52a1a4b141e785c50bf50bd62c8823327050bbe13d80cd06a20d4c130865d115a0bbc1ca82f5040e084c17888c509da158470e42f586ea0c24ae5836c85df0984066835304f622b41a8865d05e60bbc17a853f0ae23a341e883cf07990bd617982ff0b22098432e867b0cae12ec17a82332a190bd612886ed130d0bbe06682f304c20d4c456859106a219741d342958b22431c04a85fc84f7098406683530a02164414a827b08f611d4300825905de08341b98297055a27fc4f797d314210bbe2c896dd13163d4a13dc2950b2209841ca80cd06a60d442808a21140203442eb84ed0822440451082190cba09ec177851d28c64a5a13dc27b09d90a562c885c704c203341a983510a022884500839501a20bd432a864f05b20bbc17884f705ee0a54b6c834f0d031a045254295803e012c7fe8295052e08fc24942f78bae13b476f821909e60c6c17b887d087a10d49b944f7adba11c451c42f58b8e4c1c32e80cd06a60d442808a210b220e9c06885c720320d341098ffd06121a5c27b82f50a7d13de0ed8579248e440427b86568b8f0984066835306a2140432e82f30b8d1a062f38ccc8b8f28841ca8a012dca13b433d859104f515c629f84131d19140606683530e0a0d4428085618bd617a4afc4501819a0d4c38280d111ca13c62f585e9198113b629f850f252d0fe612886ed0ba10f3690d92e2874f3b7c98984f10a7d0c2e1de853e8503159414042f79e5a39d40958fbc85eb49d451c42818ae606b213dc657097228e2126cfdf14710346066835304c2034435b913881a309840668353115a28f406885eb0bd2335206ec37506da012c8e840d18bce3382066c0dd01a2093406693b701ba0344066837306ea085625488ca81a30934b3e80cd049a034406e837306ea08544e0806b0956121449a93bc842b033412680d111ae171c10a868104c203741ba8373140222b41ca84190bae15841d3865d05ee3d4210ac0dd049a3a740684107a48e5fa2068c0cd01a244d43278107060e084c103826101ba0dd41b986972dc64acc1268a010c9647a41ca865d0606406414082370bfa28642b8808d0c4e37f40ab8145042a108c83142159e5e3efc7bf8ee328a25df2083c26101ba0dd434b80d12dc60934ab18a01019a47a41ca830102a23ebc0128f530826175c50c40d184c203741ba8373019a09ec10a8a01115a09341ca86970cba49bc18183a7040e084c17a9019011a120c9f4846f004e0344123823d0c5a18142fb85f3020e0c2c0b0819f2df62714846430b915a0e54286853902ae12f476984ed0616330c1ef904d211e40cc8448fbd202e177405684951bf503461fc8539021612f4b69819901a10e9e183865305b20b6c1a6802700d6428a13dc24d2cfa0374126827b06e60dd44e080e905ee197480c886884f7037418085c704f6560c7d7427b8b8e098406e837506e6280412680e901c20bdc1ca865d115a0c0c80c83f904f614e2181d34f082a00941d3427ba14e13c42eb424d819a098406e837306ea1a5c1818501049a12a492c83eb07c602349de96d9060e11c4123827b0fbe28c213dc4a9262211c4302839506ea28045188bfb0a1a0f3492b890321861e544ad89472a3625b2126c501060609ec06680dd06e60dd434b824d2bce57ec2b08a02849b033418182150a0203741b98375049a12ac54d89c1008a41ca54dc0cd0606085412684ab01ba0dcc2808a9b24aa12041e483f1003a084c8514a9ba7ea3ffc2af853e849b098413d80cd0606085445692110499085610a85a50ca60c1a501d325060d140613d80cd01ba0dcc1ba86970a0212a492c848513824714046801d1f5d25be979841b004a0f4cb6e4501819a437418180dd06ea1a5c28091350c9e0c1caf384ab090a4714a4c45d78bae39d421890888baf10f42118e768a03098406e837304f60dd406685d70a0222b4908839509565fa49a78b0e8baf0e549398a010bad0c0e06e837506061a5c0668301153609ec13083951eaa3ebc92c844d1406090450097e3147d0c0e06e80cd06e60dd4181896e953703741ba8f55060209ecba88fae92df03741ba8f55060203342d4827b04c20dcc4b78faf1382589a4b7d707072a49cc8f48a01115a1054ba883f890fb3ef421e8e2e84f70374066887d06e61854b8790cf1dae09ec16c830690fb0374066837306ea3d5486745c781ba03341b9926e8ac3085410983f107924fe2280c9c12c950c0e8a7964a849b0e5493985d6819b033428083030a6601bc54d80dd019a1404037856104c209341b98301009e21f2181c0dd019a140403785c706020c0c7b581668607098406e8373019a140475483030ac201bc2e38213040e0c044b78e148b8f03741ba85610a0209342e3804f01c2429c8334561819a1404037826101ba0dcc2b08533246e0c0454dc1c302cd158606e837506e61584820898a8ac30334130850101ba0dcc91b450184c2037434b8375019a09342b08a030fbe0dcc7518301042a1402501c45921aa60e22b0c0dd06ea1a5c50192b30ac1280e54d826101ba0e541ba949f1402280c83593391485280e50180cd293e2a6c126845912de14f2501c0dd06ea0c0417b837314062a6e06e8ea104c20e5432e8a9b040e084c17a88c520bd2a6e13080dd049a3a8454d8591019a0c1c32a864f2b8d))) (q (q (ReplayFast.packedGroup 6 0xa56066805304c20e5410a83530cc622b210ac35106a616acb8797e70c2a164493790c708e2573c20e84a90ac652e44cd853d213239f480e909d2136122c05586c121f108360298215019a0d4c5218261019a0d4c45685e91479014ea4f8052812b11c47ed405380a6025413080cd06a60a5410682d905de0bc46688a5905b63392178ce1d06e622e435b82f1199a0b6c52a42f1a9c22024407876f0f0a0bdc178952f0bb22ea217bc5d9188d0bd6306915285e317645ff42ef94a2337466482db88e2129cb5d4295819a0d4c029809504c20d4414a82d90d72387416d866905de26b46768bb3181233342c282d519c2239465893b30966493a177d4e1101e1e142ec8bff158a55fc62342db989a33cc5d78acb180a0ad4be9941b19ba332412c8551094e5a24887879707d6429a16cc0cd06a6014c13083510d720b6c17782d90bb6177cafc88e519a90b6617894d7175a312c16c8c0285e317944cf8c430a3e492a177d43515050b6e54b82db0bb6177c66042db9862331c2f2924b0a3e267a16cc51f2cad0a565278a39148611c425393bc83df1544302944c81bb013c8214053812a03340f7805306ea037410683090caa193c1068591269a551404595c7047e124c24140dd80a603341a983510cba037410382f103de0dd410988c5052a14f42c8834d0d3658bc2ba96ca852b197406e8207019a07bc0298375049209842c8809506a65b7434d86b7094e119c23c82f681bb025402981ef0b220dd418482db05b20d3406e802700db01b4ae5405380a6025410681ef06e60c2432786550b2203341a983510cba0bbc14a830b0a7a518c17a82430b92571c230430b85de014c04a837304c203341a9865d0a4a4902177c053041a0254066829505ea08fc12185c930960bba17ac053041a07bc1b9830905b6025416c8591295a1034013806d06e60c2432786552b8e4d5214ac0cd00a608340f7837306120b6c16c864f0b2202542e78777047e009c04482ee84f716442fe90c70b9d014e14a850d04f6181413080cd06a61644029938914021e5c51c90c31475014e04a8295019a0d4c1a881ef00a614f417a85910a1a09ec30282610592094410f90c70f2e280451c925321861a145f78a0713ca4eac3f842f59382116473140538b2219ec20785950ba65b7411d824305ea0fac230847700a50bd632e836d11890a5613d8261072a07bc2c885ab012a1074066835106a60d3417a830b052a0924122938914021e5c1a0901d1e66414c73e9037005a52a48ce430b8b2208cc12185c92dba118c23a8464852b02540f782610616129c14a83f91382115c434430b819a16441a682f504c20e541a98351305e5b6418486972bfe092c4e09839090a266c2268a0106150bd632e867b081e4d04a7985950ba658bc013824307d6612c029427b8b2217f486385d127120254130827b052b1144aff427babfe2704226848483df09ec07180eb019a0bf417982ff0b2202541a8835304c2197434d86b70c06543411981ef05ea0e54164829528425e9418d84592ba215d42b3834f830606b218dc4a701a6164418d83db089a174c326865f037e3b242bd8551069e0e547c38e1d08da1a1425986ca8637129c20e845d08fa398c88783f30bee061c2bd855106360d3e55486f92cfe43f4b4082b52836334218dc3950d7e0c6c70e846d2cc61eea18dd09d1fde40749e79170861716ac84990991dce3fbc829901d091201cc052942c84f7025413d806d019a0d4432e85911f2a19344b993230616129c518430b8cba03341a88591012a09ec0368f950c9a25cc991867b0486092c130835306161164226839514020d047c3430b8cba03341a88591012a09ec0368f950c9a25cc991867b01de090c12582ff06a60984185986906820c6c37e85d10bee11f21a0d0fd14710c6e3748ccd072a57e450093ce861703bc0468e630a7a266c3748cb8852b08ccaff427b819a0d4c14a826105fa025432e827a852b09841ca80cd05fa0bfc2c8809506a60d4432e830b009e5c3407789730cf6030414a8ecb04b228041a0853d06360d3c45c43418cf60e5420e84650b8a172c12882ad06821be4b3f97d3129a240c2898be0868339f484c8fef213a1234bad4295819a0d4432e85912e1a193417982ff04c20a54aff430b819a0d441a98261072a02542308467081e14f4bd2830b0636443c45c8341069f159c0d6430b819a0d4c1a8809508c2103c233853d05fa4d7213dc4a724810346a699680812b03341a9862501a203341a8809527fe09ec1ba975105ef06fc0cb427b819a0254121824904960d44068835304c24ffc13d82ef86e60a5a13dc2ef0c9e164413d834d2b3109ee472827b11590bbe9ff865d05de22b41ca830b1402143c8298ee71fde15841378f8a85df22b41de91ff251609ee2788680812b025413d82ef01a206fc47142ef812a0bbc068827b06ea03341a8835304c2197417980eb01c63f5401283cb0b2659c419c856b262a22b42b09424812b0bbc04a827b06ea16441a680dd2c360fc204ac0cd06a20d4c13d865d01d60bcc17f82ef1ea63f54462853f079648e413088ad29163a0c04a83f885df09ec06880cd06a20d4c13082ef041a0bdc45683750cba0d3c86f88e2869f0dd476f93130a7e0c6c2088197010a3a9217bc2ef04f6034406682f3041a0dd41a8835304c2) (ReplayFast.packedGroup 6 0x2eb4aae8ac885e30adc178434d95a255745da433d96462b94889892c86771a0c1ec85e925e90c2e35a8e228613014cbfd40bf80ae02fa17ec2ab17b10bee21186c685f300e439c42a1815e4dea130c17f27dd093635a911a845f0d5c8af42138ede49f2103c4ad3021079e20785251ff1058e35a85292a85044e07a81668223073411741098eb65612075c46d1e860fec3f140e385424762070c1d30e5503361318eca818f031c5c5866f175d031e33886731959020623893ea80a7079c040902700a5023692790a8810302041a980e3018e014c066808d1d320384088408d81d6014c16b80cd0102031c33b83531d2244d410980ef097a0232075c08100a60b5c0638353279a4ac42068a3081d31a5caa540c781020d4c06380e381c6014a066c08101d2014a063c08106a6033407580c7146103ae06680531d22020433c955b06a603ac084833d01c2429c1fc8f96821314ecaf040eb810203a633c8353310244da066c053010219e41a980cc81c73a4483d408181020dd40298e9127ca4ac407580e3040e0e9a040c05301d2098419d8e9106e602041b640e98212014c16b833b0612197408980e101d20c2c51c411382120c24126410984c2014c19d8e9106124c9c103821302260e9c17c8109047208f40b142f98a7e3e3c34e8cba811b3d54b83867f01de0d44060833103560234b4f82f90896393a130c26100a63a4419d830905f6093407080e9214e0fe41a6962f2a990bee029833b1d224c9c103849305f611c4b6e864b05f9124e1848a3888d357ec128445d8f7a138a193c679019b1ab434640c7819a0b5c33c954b0a6e1a5c8768327226e0cc40638366881b12e434b934906ce375499e43f9846216f21e6d41326e50f2ea6d87668603009c77780c10a090b467018eff1c5604847a241118462044208bc04701dd044633f82d70cba0cf474f811103564e34777802707a6142a040c117047241ec863865d04260b5c103938d0b2e19441e5830101de020418182d08797045c11c94990cba084c16b8207271a1944089830324e6530c0d4943a822712a4109820705ae44dc9cd8239074e044c85097410659045e109820705ae197433f938d0666165c08b962e85a344dc32e82d7271a165c1a894f11eca159c7454081a26e19fc16b832721da0d4499e81ab0a16113c040862e82130e9c08482d12e86068c1964163a93244dc34b92590a7204340b1437385ae3a7c088837301c212f4ba0436d85ae4b04958932704c219747aa8265079a0db47aa867f079617cc9c6970d008e12121e6c5fd262212a4255830324e60464a1d43cba29e12021b6c4a92ea20db21dec1a90a950e9e853928686e70cf416b865d1d3208c4853938c86db1bb412b430ba14e0c2c326971b08e6009c1188c1306cf068c0d5854a86a3006c06381170d4223b41a0c1ab26790c2e9b483078462478a17dc2d70cba3f7c2388307040e5b74328864b05f50c2615b805285fb081c19e865d26a20bee9ce952a85ef5b0423e42f1974e177c5d2420da686590c85b41e78676014ea4f8261041a014c0f39399140108360f3805328ba0bc402981e7041a4e64066835314b108360f38053273203341a982f113de0bdc10680cd05e2014c0f38261072a0d4c32e89ff13864ccc17d82fd05aa0c240d78fff0aa252fc88c8809101e047c3b78785293a3c32184c66d28fe591c2a88605289a28e217bc1e700a6197428180cd06a20d4c48182f180a6079c35888b900a6079c9cc93c105e229342ed8a5285e3014c0f393c127320bc44f485db13d50bc602981e7041a197499984ab261e1434aa9420d83ce014c9cc820d04c203341a98a10841b079c02982612732284c02981e704c24e644ef8261019a0d4402981e7041a0d4c9cc88f305e23bb40b497ef04b23e6450342f18cc21dc43ba87f5101e1a1435185210c0a1dac456420da73227ca0f3c26105de014c10681e704b2099c066835304c218641788ce517ee2e844688c3f11a619b485b97d30ee21dd43b78769101e1e04bac912b2a160e7415484991c4d0bc6029820d03ce0964066826106a20bc417b8bf9133a2e8c3338341223d0bde13080cd06a2014c10681e704b20bc413386190cc20bdc184830b278a0d0685b82d50ee21dbc3b48781062a0c6e093839c861714343308995127a42dc16a87710eea1da440785db2eb20c548a1950b1c26265c10f80f90aa21814879897e861303341a8851f12a10bde40290c3226212643f987fd0ede1e141ce839b015a0a7c15d874d05ee447c1b3887721d50bde5ab888b111a4422178cc3918822efc5b489630cc237e416a97ef18421dc43ba87f50ed2203c34285db062a0c4c8a186a30a1a30ec07c821f0aa25882177ce110e790a5630a82158b22573a106c20d019a0d4c1a88295042a266c7fb8cba842b0984066835306a20a540298395041a387410a8cbb0952107430c847105de426484b848708d21e1c3d3849f015602c473e824b20a50bbe7fb853c842b03340298261072a0d4c14a8e1d042a22b466b85dd19b90a56130829515060834a1a805305b35c3cbf390c70fda124a14ac0cd04c20e540298351042a609416c80cd00a609841ca8215052a12a4ad586850ffa1e142ed8c3b07360ab431786052186337a16dc1691f310b66066805304c20d445cd829509524eb461c8d1f19b1)) (q (ReplayFast.packedGroup 6 0x98414a83511fee2cd413a860519be1a841858e1117d21a8c40482d98eb61dbc28142758d422e74066862f2e220ab412c8be92fa630ea130c50d04c20c2a10ac30b0376166c7f880cd061601bc10a8261052a176c7fb8cb684c30b6482b42158d421a0c066859b0a5a494c34287fd0f0a085434b93112736604c30282ad0bb62a5c546839b09ed085635080cd0a5a494c34287f30ede1d1c18580530bb608540a992fd032e05a403d82612e1e185412c862f055a09d454392f914c909860ba8cb6842b14b403782150b221854a188563069a0984242844b06090d360c8813f072a5afa10ad3650b3608542388cb6842b014c1a782531f5e42d42cc8600819b0c2c1ea82150b3603342378053285e06fc072c08b06ee238c2e88192819b085418583d506ee0d342cd81c901ca238c06f90a7019a129c28d80f687ab085435b84a7042a0c2c0df821507aa0d34286859b0af6157c87e43d58b36085423783d4894b028494743d58b363fc41858215069a14340e485810d2e4c7c07280530b360f541a7964d08f213c21eac34d0a1a0854350830b0392160434b80e50c064c7c03783d5004e429cb2684a509e306940c944a5859211e412882331fb50f5606f967302bd0d361ea830b069a014c10a86a10d0612941af81bf01160ddc47181932bd63ee4061940303423f9c737960f1ef51296185834d01160ddc10a859b0392039447181930186429c066846f894e3fc2066c377285e0334b3843d586160d34045837700a6085435086830b3606fc4718193018606841ea835f28063154a1781a328c637246ba8d5b1a1a049414343d581160ddc133811d0a661afc36083d528c634aca478d0c87ab120424295af032d0d3635b86a10d06014c237835f042a166c253834d08e2443c1f5834f0a6e16443cb82c907a90d3e10e81df24d50d3610a86a10d06014c237835f061614dc1a781bf0bca085425390810b5610742bd8fb90aa202bc25287af0f961a841ca834d20d612341558610869f085418581bf042a14dc350859100a6129c341834f0d2e15fc2a882c90bca0d3430285fd218e4e24184434d8d421674367834c869f14dc350830b0d06014c237835f0b360d3c02983eb08b213c4b41819689e3014c16486e904ad0d3e350805308de1a0c18582150a4a494c342839506be129c36585670ffa1e143f9876f1cc617941a7819102d230cc5ca93430cfe13c2365c6a1042a15fc34d8d75059217940d58db70656372229bc0530a6d1ade2cd8ff088df166c7f882150616014c253978f0aba1794b3a86850fe61d6c5598b2d03f21b2a1a8c0df279108562cd85e901ee179410a94573035085618583510116166c34186a100a617a407b85db08de0d7c10a847127d25aec22a844920f241fc91491852f7908563508053106e11bc2cd85e901ee179435b81f10df208543028b8f227a167237cc05329921a143f98b370eb61b2a35bc6a10d060c2c029883706be0d442cd85e901ee551437c840f0cf6502435b96bb2eaa433422a8dd28df3014c2f294c9133111be2cd830b00a617a407b83510bca20dc75694c90d0a1fcc3ad8b3708de07c4365446f81165514131846f2eaa0f8c1f586f888df022c1bb846f0376039437cd6c5004d0d462f286f930360d4237cc59b0bd203dc2f2945706a3166c34186a100a617a407b83510b221be423887971316431c16483088df3179465c46e9859252f411982548d970f6417346c7a3ae4812360c15102ae238a2e5c6610b951afe0ac94908d43014c19e4681ad12548a331c6b51171165e23783e30b2e57c229bc59b06a10cf618586810a6e0c2c340850b06161a0435a81cb0cc617a42f2859b01ee59d425393a522ba43f42a886a116461a1425987f1222e0cf2350c681061617a42cd80f7094e45742a8866306e21ad40e593a521fa1794a74911106a20d3440286cf06f6181471e8fc3047e173a340c66306161a0434ec08b29c60dc40de95ea8d03198c34085e90bb658c482295c1153e2df4aae8b128d03198c2f2981b0cc6179459b85e5173e19fe2f2955d1e56036448b46638bd2166c33194d501ed198e18596290bb617a42f2859b01ee198c85d8ead19b5198e18585e50b3617a407b894901a62e7c7958b36869f5e941a74305860a17f22ebc0b1015239b22e8c0c318a9172e3338ba28b8f1acc88845c58356068c5bc40e581ca58522c9c47126f915c606095f68ac3072c04581a52f9114de04581cb06e222dcaf594e28a17072c9a58ffe8a07441481f976a819b081406645018d6a31f2185c053061513dec098c4e881b12ec206430b89ee14042f4859b01ee17941858503149e295c4fe8a0f0b2228dc1b9c20d06e650c2281c5db0952140c51a86152e1e18bc12c82ad140e5f4c4fb45038952176c23897e714a6283468f930d0a1a28ac9768a3e8a0317a42cd80f70bb617944f689eb2726279a27bc5e50bd2176c2cd84f701ed0dce3ba860506e513de4eb89d527262742278caf514ba454457b44ed81120fc225ed50b03de52fa25dc4ab0d6211c4249910f0902012c1428f9902f23e4a185d5690bd2166c07b84a70bca0c2cb188a36892711c434d86472e35103623893f8840f1ac49e182072fce18542c882392e090f661679494874f42fc3ae8e1286e7203ca85436d84b25aaa1a9c05316910d462ed85e530be) (ReplayFast.packedGroup 6 0x2024407876f0f0a5aac8e78a1504b20ab4134949b15311aa61b78c5b0c0a162cbbd82592d2607c42d2436f856231746318e2517920dbc2ed8c610bb2317c35586a903f2540c97582ca8d530ac462e85d918be2a641588c5d18c62f241b785db18c2556c7b88b750c0a3a9ca8581f11012203c3b787852a5e0ddc50a436f85623174607836f0bb631821b7c2b118ba0dbc2ec8c5e86df0dbc0fc88a886df0dbc5e482cf23721d643ae86a891532a64453c3591fd91aa61588c631c4a0d64163955b2ace229c5ba837b2292599a1b7cbc9059e0ac46318e2518ba16141b78a9903f217648dc8c5f0eb242fc8d486c30962556c99d8b750c0a0e2c8db86a902d215442a58c56914f224caf28157271d0ac64db82b12c16303a158c9b7056226745ba42b1932e317c4cc8c6318b625fc30285ab1152229c15886bd80a62c2a158d50b101e1e14405876910121d6c1c28ea7059a448cb7f839b073a07d40fd910d225a5d5c05a82b10dfe397435e49b79332265c62f8c5b0bca31824cec347064e31624ccc3b50efa2a644cb8c5f13323184b058c0f16ea16242d282b500a62c2c0f8957718c526665ba897f0c0a5ccc029943d161607c41eb8759217e318c351838b1791265e30a897f932e317cbf3924712fe54f423a93e6932f25bc63089970bca316a4cbd77b0b22265c811889e932f1df44bfc96f18c231e407b49738b225f9c92394fa92df16444b1d4fb248e4b8a4adcad903f229c24a8d6f300c5252632586532e625cba49eca8b14fd24d60f08ff291db5bcc03048d780b601e4247919891a70a6ca2d488da82a5622445c1970326030ca01487d89e6046a3e8c48108fa021c1f846a7856e0332206c4151d19077e0ef805304390b6e5cb80c7974211c416d8bb32fce2ebc47286b109765fa42068b8b018e44e453f83db15ce2d7c2598feb175223442c2975d0fa10b6e4f78ba105b62dc42ae888c8c7b18f41b6863485b70e5c5e38bb716be014c57382db0aa2222c5d042db90fa014c57382cf2d3a1a9c12c88090ede0b6c936488b911622345b848d183f24a7a465c371116f1ad498548adabbe104a446c3710d6a072c8ae8fff094e2ecc5c0930b0bce2ea2445cb5f10fa222c40496a311ca5922445c2cf0ede49b4b2196aa90fb1814303937f175d1ffe24387fe90ef107c7d043e5a2f61e3c26e849507ca51ca0a6c14d1cf610d473a48699e0a38d40908f4c8f2b066c0ce8e3e8b974ffca0190ff2d1d140e34b95a91fc108c613a975f056e0cfc11885370686140c29f850f209203c4c0e8f268a070d0c7b68cba846309d4118823d25f508c613a833f046226dcb188502846308c413a834301e2163c1dd8503846a162c1fc423184ea5d7c13a8343067e14fc2878f27056e0d0c11a8231303a163c2c585bd07770b0498b4275867e172c35a850307260cfc13a85cb0d6a0d0c1cb8e3d25ee21a41638795065a0684b5a8d43077609948c381a90d72185c79443bb861a3c4478f8ef907763c5a13ac5cb0d6a0cfc13a85038a0603c213ac33f10ee090413a487787260adc35a833f25ee38f411a8343303a21a416382391e161ae441b81c50c2e1cfc0d48f2890d30cfc13a45cb86860adc19f85ca906f608c48c45378c9a14da3f6d64b0c491eee010801b04391e6e805849520251e5615b981c8eef28b432b474d81ca50ba39ec6ad2a951caea80872a8e734afc351472b894e435c1f493ae8df3560cb9f8c648d97085c36546e9ab060b1c73246cb846a47fcb67971d1c19180e33e82350c061b0646692a28d7f162ca1846b7985a0ad4556469d9daa59ac2d1467fadc225d21f7c67927ce50f42c48659046a50348ca83c71c190f9e1f383ef2d9d18be33e91e28c070e4c64e45d1858e09d2102c2dd0409172e0298cbb14861a742e583eb1eda1934130935087d70fac04393e88b973b042e383f107aa1acc28145c79d820dc4238801d010e5b749f484810ca2171c0dd90e72629140e1b8839325bd0ef611a850303420ef433c85378caa478a281c235065a42841b344f7969617645a3446f8f7a1544bb443d5895e443a1a9c7b709a10d3692391f70905081610293a6860f18148e04305846a5592026c04d04390bbe131868084eb07143cd426185ba0c1a084c1c9244d0336066859b021212a47f841098212033418582c327c65aec2fb862e8213033408484a90d6d0426066830b0b36042435885db1f1e3b3cc08850d0c0a4c0c2a886cf27762b34aae8352842b429ca184109819a1a0c2cd810904ea166c2f480f70d421a0c084826100a60d7c10a853d033a0bbc835426182120334341859b04c209d64cd81d1052a6092130c59b0bd203dc35086830b3603342f485db00a604241af8619042a14f492990811f721a1405787fd0f0a098430a862f210e0ab4246849f0f5e1eb43e587210c2206dc155839a84c30e545dd421586161a84341859b019a176c14a8ff7042a2a5cad586850ffa1e143f9875b07360ab4317860521864eec4d59611169108562ed86a1186106ee1f88fd52c29042618581bb042a143402986a10d0617a42ed810920ba56b4ad995b12d625abc7dd8c728213166c35080cd042a176c2e580530a1a1a0c037846504c21a5c9889813152e18144b78b9d166a337c351810f10120424a66426180de0854286830b26ca03342ed85cb00a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c5328a87059e0df406784f117960fc42a3905b01e5151e5e5867503221a5c013911d08961652278c54f098212fc1f7805314ca19d427887592246034c0c78191010e1a5c23e8027223a12bc227859489e315342a88a8706fa42fc8958ac0841f014c5328a8703e20f5c3ac91a90419033e33a8659287a1be42c493e703e205dc26096892d321b242a781af0a8d02164ef8375041e0fbc32c89490cea16444f3879700a60ddc13180cf010a4da2067c2e1019e5a64b4a408586ee02140cf84f085df0ddc14b828f010a0bba4f3c59307dd25262388fdb0ca23db2107c2051292083c5fa494987de0ddc045934d08e24fa47fb96bb2d0e5efc4f38617286251340d4894893cf1644ab049df955a32f46168be5070227440ca83ee86eb196435583750d3527460298b26937b0e040ca437586ea18144de83ef06ee556c53b8ac113aa2ab24d4d50b15810dd64de83ef06ee0dd45328aad15221aac4d48ab92a7e3b5c156954b14ee0df493d839b03e21e042d485a50ede11d43289055268526a61f783771352556c53b49a987de0ddc5488ac1137a0df433689a928320ab476b49bd87de0ddc54349a9870a0fbc1bb837514ca3b5c156839b05965f4c3c081f5054a1d6c3b79105236e02dc70043ef87de274451e830b1486277c30289ef148226a47b889bc93530fbc5188a4513ce27cc50489a9097927ce4f78a412a66277a4f7c9df0c0a2914518860726fe28fa4efc3ef148a28c44f389d513f126a6404875b13a228f41f789e72a8226a24eac66d07161a8c404876f2cc9274652283ef13ce5e641f789e7148a19b451889d1225607bc35149d187de279c404875b00a627444dbcc8f07ad26760f886cb856a55da1f7c99d07de214436543ef87de1b2e15b8a42876b5404a1e86cb07690fbe1f78a3d14820d1c51885d9077a28fa1f7ca41133a29141a383ef147e181c334805313a2539c50489f9191e540a4d4c05313a1267634b82b72a96290a471caad196a30b45938b8f2af232f245ac6750cf614fa285c21110d509e613c8c04832b065406991050eb21d6c8d487812b3e49f20cac08b06ee238c0ca81af1d1109e667b850b04f231344ce82ad116a5a4c12c8cdd14a24f8c56582b5293233ca45ac99d055a0b8c13c8c4d19ba294445a8acb2cda0ad46748cf323fa163a45ac8b5133b09e4626838107361e043b7927d2ed605a412c8f9919910b6e1c0808b05b61e043ad876f220a5424bb542dbadf2473c0d782ad259a4d340b4929084f329442858cdd06e20b8c16d95a704f1142e0298b4685b7034c285899d021a0b6a285c3710d6a4c2c642850b1d85267635a8fd7168e072c253963b274a45744d48cad2c3a154425994aa84f32d1c7e182ad03961ad41b8819711c601ec565930b19d259b413c8749222a46e46024997a7ee0334c0e49799c3a03345414603a16a5c7a25cd4f716310c461e18f092c3e01fa0f4c24300a607a418884b90c0625e44548b370bb22cca4bccb35115314c49af93e08c0726dc0f444b980a60c440f4899704763da427b440d8bb224b2188c1e9047e5d4c0298997047e526459c41e9932e08ec0298603068e0d7432c81e9047e090c11d821f00a627544ce88a913de25e45718b49160624ac1c289df0c0a542c11b880b004a3d4c3b4840d06221a1c59580fd229612e4590497980a6267445489ef0d561774316805316862b84580866d043e1814a85880b0ed225e24f7c21f00a62c6457c8ad90cda277c302950b10161da44f5d75915d9277e355862c933b267458985d9162126762f385e1167922a659f899d1151275611d85a904760d1c4e2cf53046d26de11d8f68933b179c2ee8b4489ef13dc5a0499780a61a0c0f4823f04764becc2f82b706be265c59e85e906162c4cc488b34932f014c97d985f0bb6178c58891fd166525e6bac8af083d308ec19f81e90d424bec4bc41e9867e08dc0f4835900a62d1c11d89970b4a25e42ee9631162d265e27b92fb168125e61ac80531682014c19f86a1167a08fcc2f85e30d66496458846e985aa2bc2301cb47162e4bec2ee8b408ba31a0c15b86a106bd16f61f985bd048239222dec5b11ce50fe630d849e87272ecc19e8ba682235a44baf9583067e1ba4301858b0b7904361c986b5067e4bdc2e8897902220b1c08683f892f3014c11845d1867e1ad497b85d102320fe619f951f2e5e40e41fc48b3a5461df45f98e0d01be065c23c898a91631ab4ba5436f9152322415b80f725f607c432d8b7f143e22cc4588c75229a30641b7851f19160e140298211162a2a841668ea72c0655dc3648499053e0acc8b5436f9152322415b80f725f607c45bf86670d0a1fcc3ad83d706dd22fe8929104915331d450f86ad1152322c5e9873d16fe19b416a8997056255b460c899d117e25e4467855109664e84635858306e522fe07e93b322321da42a88783117d26765e9873d16fe55b460c899705620b54454853512f24ecc3b38c6b13331dbc10649978cb21ab42938c6b0303060434d48a9991622a45bf838b17a525fe9af82b091531cf463a46bd8cda0c4cb4d912a8d53162433a941086df014c58a42b18d7a1aa4607836f18b60ac435988a9058e18ccac18cd285631aa46078a152ada317c63082b10bbe3172454c36f2d22316a354cc6317920ac471282cf07021aa4a8186a303e2) (q (ReplayFast.packedGroup 6 0x47432a864f0ca607ac762802b042a0c3419482dd05ae401c62a900907de0f3c805879b02de0e460d08f9082df00ac80980a706224034803802b202601541c883f920060a8c0b743f980e609942fb8267202a01f4155919a879f03046cc84f303423e44188900d079e4bcc89785cf1f8e17dc12e900287df030462a90090056017420e93dd09e6491c188900c842b07ac762805d035e04c480881ed02563c447d880c1023a5e9443e84d320161e6c10a839087cf014c079439186c2402402780f32db20efc1e48401201a61d43c843618782488c20041eb8ca6193c02e81af026240440f6812b1e223ec406080a700aa04746cc8047034e06847c883612f4a21f47ca879b2016134c03a9007008e36640c683e703d6009c1df83910802465c8cc829d0556401480a827f254e55b471e85970a810f9e805900322de396400a919708020e4698c847b27b90d8602380c1290d05be1b0807502de0e448ba87f887c7015424594050daa47ca1ead6231de90ef68028fa5200e0ecc90a43bb9f1a3e421dac05301e90ec60d08f5a86fb121c8064375891a0fe219ec2832711096e0a28f5a842b4f740298c5483db06a47d841e589de3d6a042c6630396022ca6a80e51cc501b60f2806d04ce0854042847104b609840f68cd884b7021410a806d04ce033c5f84085842a32f45f28cb513a207943368085185a0df4036825b04b25dec3028ea704d2506212dc085185a323cb494215810a0794186806d04ce166c10a8c2d197a2f941be82d5067a5fbc9a1807704b6014c59388e32a8207e436482b30eb2580cbc38ea70eba126402b91792152585a19ec1e500da1dc488a954113a108560f2808500da08541308c41041a1dc488a954100a62cea130c47107162754302944d0bfe154412c912b239a5fba10ac1e5010a01b45df8bf9097a014c40496a915dd083e15a837d0eda08320f2c20f03ca01b4130820f042a2e7c15a8267171e2d5c5d182cb03f2033c5cd4215842a0986107808516d10856107805315be2e3c5d183ef00da2d5cb9d86f9173603340fc8ba12d26096419e420f841e08541f7806d04ce11c413082350b221e5cb6e81eb0cfa164c0d481ab066d09861f782152e7601b41338ec1019e0dd433c834707620fac1308026876311c4036826707de3b0425787d086eb0fbcb9d8095214e0fac3124215997a32e415b8cbb068e19e432c808500da099c35b8c2d042a32d42c583b525461be465b83e70eee181c334959a842b021403682670d6e014c5938c2d03f20b2c5f240cf819e4bea107c20f2ab6085219ed73b08e21e5c7c9865107d6035498a421580da021415b8ce517ee30fc10a8053067a2ce466b81f904ea46aa19ecfeb07dd09d6b219692842b02145fb8381187d083eaad8262838f19c41c286072831033e23896f6810b033c04282b7038d07960298ade810b02141f7806d04ce11c4b9d96f710d5071e06786a1173633640f283ef010a01b413381c683cb02144ea8bf0838f1814b9d81c70429033e06783bd06e9033e1f7837103ca196c067883d17ed033e04281e5019e33942548111018d033e1f7865b019d079604282e303ca191c7b641e587de02141b894e700da099c760973b038e429c3cb8027286218140f281eb08e20d3c5fb8ce51eda275432680c704ea0cfc91083a1049d071e1f585c6810b014c04283bd1976083c65b943d038d083e1de8cbb010a176c97d8cb4810b0fbc1b8808529ce32ea042c053010a071e65a82b70679021634181f100a62c9c1f78371056e3fac9518b8f19720fa489e85eb0bbe074463981c7116501b6107808500da098e15b8cba80db0fbc03683d506e206f40ba92cc841f0f541f7806d077611c410786472d41083e238837109e2022c9f4973b0d36151c3cb8263181a0ec40288e53041e0b841f180e68763022c9a683b1034a164a2a3c6530c9616642fa8e532a8913c623894310ca25c6a1ddc06d07de0f541dd808519761a8465a43d5810a01b45568abf150e0f5453b86a115722b04254c6bf0c0a27521eac085056e2afa1ded56d07dd033e1b8883c810b0fbcab6806d80da02140678c3f00a60fbc1bb8b3917ee0b6c672437580a62ce21b9c37d0329083e9a896c9004d033e1f782b7019e30b4b48808b08e230e424085e50bd230f42548704819f0adc067969101d3033465a40cf856e5a440668b9b19b212f45f88999101102160368abf155a2a1c5488ac1010a154406782b714ed033e98a865106e502160368abf0cc22ab45438a9107021a94404876f056e083453b406d86ea277c0428a9100da2aec0678a77150e2af41068775101e5a2c56040cf95762af4560805314ca0fbc54383812d16486440481af01d20b62036c9df00da0d1c1de406d810a277c53b806d08e2033a036c9df010a2a4453b83ef00a62994543837d041e05a47768771222a448c06984f107aa01b42a343d586ea0f544ef454787de277c0bb9493010a2a445438a7706fa05a47768775101e19d4a6780270466173c30289a889e3021454883ef13be2a1c53b837d00a605a4776876f0f020e6c1568177041e19d432c97b709e2509ca63802689e302145488a8714ee0df40298a6502d23bb43b7878107360ab43b88769059e3a4c10f910d1581033e4ef808515220dd42a68551019e06bca3f8ac0819f153c26084bf07de) (ReplayFast.packedGroup 6 0x100400a81008a8f11e4941900c8a6f02bc00b802b255513d697497cc87cf0304020813b07cd13c6723801724a113be37b85ba89530b348ee9122886f05440f640439c8e005c23d8ec508ea40342188042880f014c8e443f9809e48e406183c71d5e10521f7c4d308250f3ebe68f5a8757135426c901303523d6a1b0c3c10f22465c3c587ab291a3f1c12390050162188443b42fd85fa609c4d142fd8bb64c6a162c41f086e402c37e8e4681d303a465d418b827643520c4c42f008505bebe68f908087616c907401782de3e940c58e47002e066c726401780863b140c58e47002e403c0b78fa5033e066c8098f5b03121074227845520161e6c80484dd06c106260b78fa5023a005c80785730312073c0c58e4703363d6c0908f1101ce03c20c4c16f1f4a005c807857300863b140c58e470056027c6cc82c5031218a417e833d883a4de217ec017095e403a162c16f1f4a062c17e8e468317005c807816f1f4a04740c5825d88b615cc93984ae8317062c00b900f2022047486a900900a6047407881eb899a3c420c5c16f1f4a06fc00b900f023a05bc7d2818b1e225d44228805301e2500c06081eb033e5a220f5c16f1f4a067c8088509193e43a435590ef196e185c724418b82de3e941e790108087005c807816f1f4a010c0c3817f03163c4404381eb1c8e43d480881232f563d6a021c0431c8e07ae02a8017201e11ec804816f1f4a04740cc819f033a066c7c89013200e3d6c03a81211e224b1c802847701520a7480683c309221bac7844043802e403c0b78fa5023a4ffc22d8053202203c41f740178086097400b816f1f4a04740ce819b065a0b149ff89c10fbe40ec029899703d50b160b78fa503363d6c12e8017023a391c72681210aea3c448be88b901e1010e12e80432016016c00b816f1f4a04740e78199033e06741cb8f912026401c03a82c513824a84133915520090b16021900b02de3e9408e825d03363d6c0cf901309ba06647c88075033a401c0e7848900b6005c24d8e47263202ac0908f1122fa0eac16290050dea0a7480a91990c2e465c203425d802e05bc7d281871e22097408e80432016005c0b78fa5030e3c4419e8f5b024640440f6900902fe3e4405b818b2d2a404c26e85bb28661e42021c01702de3e9408e804327fe114c0299011238e0fbe78883cf82460b72021c01702de3e941e78f1122fa099c7238043201200c40558055033e404c2458199033a3e44803807507de401414e923487df09fc1518e60879f05bc7d2825d84ba391a021c01702de3e9402182fd9e22097609082dc80870f1c08e818722fa066c726844b1faa4f2c0784017823a366400b9009067a3d6c0218e471c9a0484788804f04ba0f1c22591f91faa440420a84e70b123b4cb4c8c5484bb3b140b78fa50332067c809900b0086126c98c833d1eb613749fd900d033a401c1948057014a01cc17e90071f2217dc8d09002808705bc7d2819d200e067c80981991f220cf47ad80570086005c8048ec5014a01cc08e87c5008a091c03890111f8e107422684d720160bf401a80a525e2097480685f720050bf680a8e490c360bf2021d005023a010c12a9667067a3d6c0b78fa5002e40243e29011089a402c26c84890c423b143f3820086eb606c670433d82de0cbe0cd8fa48403029472a807e8087047420e9666802f10d476280171c8e00dc0b78fa50652500200bcec5002e010c0208fc71e22167c01b832f0e521e34100948c85bb066c7ad4017823a01c476280a505ba091c7e3859f002e405430d83750f56465c3e790e30be2402c28f84532021005e16e8ec5048e3f1c2cf8037065e1ca43c6948d1cf2005c80681ff0bee5c2a197c6e11de9080600b80d904010b7676290050c4202940b78fa505ba127c194c48b0623067c80942dd8f521b7c77a41eb81e23c420b7c11d02de391c0f58f5b024e047c8088f1103da0104804805329be3e4405d82dd1d7a3b1216ec1eb1eb6047408f8f1102de391c0208127202207b480491e7201e1bf4805841f00a6537c7c8848900ae0b740f58f5b023a047c788816f1c8e049c80881ed2012479c80786fd20160f0420f80af0912091c7e3948d0f1a1eac24e42dd80ea4014127862129da0a6419e900283d706840b78e47023a07ac788812d202208c6118801b00e2114c805805b08b6403c24480af083a00840f690091f223c4405b83d51d8a0b740d3900685bb01d4a41916f200a400c16bc27f04c908c60f690091f223c4405b8075035e06a416b841d08b6114c807900b0f3602bc02d83d51d8a00fc02982dd023608c40d38537200e520c8b790052006091c13f98671f8e3ac416496a50b3e53ac65a42dda45e01b216bc1a920263c440f69009007606bc9c393ff00a63b140c780a1062240347e390090b3e0b5c923900b084616a450d42d789e6402c211955e83db1164022972b048e599a0f5c16f1c8e04740608053280505be0d7811d00ba04ac0988fb11e22404406081ed202605bc0f584f310fa18bc93392f308324024806844f22ae403a0f5c16f00ba06bc098901103da04ac7888fb1023a07aa10ac05301e107ae02981a7018231540f5811b065e19e4afa853d1cc614fa0f5c05d27ba40243cd900b0182366426984e909ea0d8476280472a2505be02e81af026240440f6901302563c447d880c1014e))) (q (ReplayFast.packedGroup 6 0x524723804101863e4400a900b0022402400b8d9902764b8424686d1202a45ec96484d32f9905260208005042a01bc00a900b018a008c00d80211b3210544628412822f0044804804308724042020c0112012010c8088005008210ec0a4404181f2001402081170293062472341179f4a004480480432022001400b805d02fa059436b872122d2045c7624041800a01b40c590130ade15b480780411c8e02cc762914f1172517a020c0410292014c076418b83163e440219011000a005c86090fb0dae06347238149042906360089009000a01b400b92e1241e403c7628577229e22e49d4418b8332010c07c8005031205947ef817a831301041da417d8062003200ac005002a3b140be85931eb505f6002806d00864044008900908420fcc00b84d902fa0ac4253900f08be13bc10a8f910292069496e417d808603e41f9818d00d9005602190110022402421083f300da005480784a70516010c8088011201210840028017256a391c90786d10f1e47c4027c1a9202500560219011002240242108489014a04ec24e8e470f560f9c8cb97831eb500460219011002e013c8058011201e11ec7628015201a05f472383ab031105f60be804f201600448078043202201b422b818b05173d6c26c82b1031b157c284417d809e402c021842d202100560088475201d0046027900b0086404400b8489084e00443d587a70daa05f480684791d8a483c72383e71eb6136400a4011809e402c0219011084e1224008818d1c8d0046027900b008640440028215029200447d241b980a61dea0c6c0ab093905f60219011084e465c1d597808167005c02190110882483c36d87b10dae1c8404f849d22d20ca47d2404f800a101c1e3804f000a02cc762914f08f6403c06f83f10efa105206fc017083a113472380ab0a8d02ce1e380b3089a11240b740b381823d6c05980432022005c1f781010e0243ec38f86d722d23e9487f8e47088a483a021c0051b32010c0c6817d01be402402783c7080e48e4062834d082a1624a7940df80da001406f8e47031a3b1400b81b9201e1594809828b201a12441e18387058a1e821c3c46b20190b1636a929c851701b4021817d000a491c2948214837305f4021800501be391c09d848b090e404cc01900c831b01b400280df1c8e005c6cc914f031a3f1c01781b9201e15cc2b2847728c63e94809900d05160a14053849100f24014801829923d906e624d806d000a453c02180df1c8e06e4804847d0276122c8098567300622e429980f0837306340238043078e112ca1390d8831b01b4002914f01be391c00b8d99238a0a0c146818d24ee40148019463202615d4bfb900f1f4a110c1f14043800a037c723900b0086403c98c84890156127427887aa831b159c93b4043a01601b400280df0aca404c0c69009037204fc7ad84dd008506e6002804f00da159400b80ef2fd623e20c6c06d0ae63e942b29013000a037c72380a70f3605f4805805b002e109401880630da21b5c36a83e50e423d6c0dc813f034e20748039199070e25f20bec06d000a14cc10a413b802e004e00992e081bf054410a4005802e037c804813b201e001476281871f4a060c7c8806d015e06d439187b10e3605f4808857b08fa10cc24e848d202a06ac2fb90072536400a0bec01701be402409d900f000a3b140c38fa5015e06d438f86d525c2391c39187b10dfa0b14c27900a8277037c80480051d8a061c7d2818d00da005c6cc813b1c8e00c405381b50e3e1b54031843b02f904ee0028ec503063e440c6804700da479c808843708a201c409d8f5b0176366423b900d0ad6404c26b84910f8d10de8f3901101be40240028ec503060634023806d1b32402c2108477094e01c42b5813b2026153428484d518ad037e0028ec508f6001476281871f4a005c80780af036a1c7c36a80df086e391c98c91f2886f403c06f900b0912001476281871f4a005c05784372022109c2e340df800a3b1402383c70b32391c2268071082a037c75792388b33001476281871f4a005c80780af036a1c7c36a859923e518a623c837d86fa12722ccc443201d05f6a319010800b05f47d280051c8e00ac04f8017251d05f6002806d02fa3e442cc82dc8bff403c7238441263213cc8084599802e05bc2b685732026404486086ff07ab1c44be5416f9c8e403c01580170886165a002c06d000a06fc7d24005800a403c03683d52012166421b901100f6005c0d785810d2e064c0b7900b084e12242e3c3f907ce3d6a1fcc1b509b2005438d416f889a0fe2002c06d07aa40242cc801708ae062c87f8f5b1f4a06d438f8701000a402c1e383f907de05ba002c3d52012062c7ad801700da166422b90ff1f4a06d438e86df0e3e1c0421b901109b20404002807e8b330294050900f1f4a072486a43d580da0f54052809f0142403c7238fa5094e43fa1eac06d0b8e40442cc91e70dfa3ae4807900b083a12241ea4599806e005c72392ad201e15cc2cc45c78b8e3d6c2ff83e71c8d17fe01b80170876165a2e3c5c709ae404c01b801700fe1b8c39085f5836a17c60cf8fa48b8f00dc9b8801721f61c84be681b51f2205f47d24599a51e3e922cbd20f013e460a2c9c0c100a64ea21bfc03100ae005c05391af23d61b44387879d0356401c1bf81a526de3e42200ce47002e019a00ac78f22f6) (q (ReplayFast.packedGroup 6 0x3e44803838902d50106194807f1d8a403c057817d0366004c80581af008207b40a280051e223d6c05a8165201a123c02d832d0356401c1de916f30ce400a196c169000a06441b881ab200e0cb47a143298366097623d81b91d8906ce0be8165201a004c80583c5091e0974201832906c206cc05380ad200a390c2de41b382ca4034009900b091e0f14115871d0dfe0014788805b00f2005c8f081a91eb602d407f81ab200e0e0c0d9436182ca4034009900b091e0f1411587a904ba100c02d8079201e02bcbcf91e10c3216ac304861720290ca60b282c58aca11f212ec165201a004c80583c5091e1e44115c79f02ca0e1a0bec17d083a059480680132016123c02d8079000a3c4400b845508b2403c72380af005a018c27886d10e2645ec0d590071cb639640d281a91f223d6c05b816b235e5f4c07f417d883a059480680132016123c03c900902fa116c72381a906fe3d6a0bec01320121074805846102ca403480780051e2200ec2478017045605f47e3859f23c908ae05782158f5a1c840da417d82ca403411582472009004e0b2900d002e52d480483c302fa403c243801308a6391c97086d10f0e11aa009c17d09d6004c275841307a20594b8c856283cb13ac29c417d89d6159422784af26a6063429c416582ca3b140f28fa502fa01fa0b2c477201e085412e900b03ca3e940b280051e22600c0d2841d08a63e447c68e4684bb07947d283291f2201d412e8477201e005c1b081ab058a401a1b0c48900b602bc8b54329834a097623b900f042b07947d280af002e06d4194900902ca005c38f871b0daa09749708e47042a402c2299246842b1c6c12e8215002e0ca4804871f0daa4b847239197202607947d28165000a16ec08b80ef07ca08c61188f5a842b0ca4804841d083e491c80541e583ca3b1423b83292012005c80782151c8e015405592e10da2067c0cc819d20263e44803848b21d60b1615582a30bee405210ac1e51d8a0ca48048165007e055c038841d08a6402c1e0848906c2085420182c522f6005c0cd819f1eb651cc80942c587820014788803b0f121e9ca4683e11f8e176412388770162401212ec4d3065240240b2878f22f616ec0c5900a83cb05940f2825d00fd0796162807b065240240b280171c8e027c0f2818b21f61b5c8f541e59c8e134c194900902ca0014788801720164f744a886d10f1e45ec949879b1c6e0792162c32902ca01fc12e82c5083a491c9ee42c5800a05941948f1100fe0974723900900760b1212ec15704b90e46a3984dd0e0e1e642119292865311e41948ec482cb05947629011000a3c4423c8138865311d403f41eb83d640420b2d011000a3c440b2807e83d700140f5425b800a3c440cd81a107763e920b7c09f24fd0326137829f0c3a449a052c0b7072101fe12d900f000a3c440198017065240441d580c900fe165c723407fa01e096c1949011075603240b7804500fe11349a7836f247250f41238621200901fe807900b0912096c19490110756032405280051e2200ccb11807e8193109c064900a875701ec2404329a01e02940028f110066005c194927f1c8d0ca612d80051e22005c3e2940b1f49096e0028f11099e402210ac0051e2202d405b83911eb505be0028f1102de404409c816f2022186480780051e2200cc10a900d090e10fc100421584b6186480780051e2200cc06482152026122c100421584b603240b7900f000a067c7d285371c8e01142268071042a0582162c0170b2d096e0b790110c32403c0028f110066402c2138489040105be30c900f014a0014788803302de096c26983ab20160b1480487c503da3e940a28f5b06525d5a162c48905890eae05280051e2200cc0c58329a2b61bfa12dc16f0c32403c05280051e2200cc12d900b08a6491c806848700fe1b9c3d884a0858b107c100425ba01e122430c80051e2200cc214820083170014788801709a613cc71b8f5a821715cc0c58fa48193107492384d3269e0f240028f11002e03247c8825b08ea11e4022900f1d8a01c401980a500fe0fc43708eaf0e02042c1e740c9883a491c269934f079211d423c8ec505163d6c2ff80c9008a3abc1f8428b800a3c4400b8e370dfe066436f94671f49096e723841d248e134c0028f11005a005c7c8847508f2403c2ff8ec5014a3d6c27a807e842b13f492341b9800a3c4400b940a831b1aac9e8417d88ee05f476286e30e42005c8b4418b802e06d20c4c0050df63c420bec0051e2211dca338ec482cb133423a90088277435409cc4cd2011045e26e83b081df135426e825b2021004e00983c701de113420940ef80260f1c209900f1c8e02ac0028f11005a005c20e844b00c61b4436b917b0e4240440028f110166404c2bd91fb05b902ce00b85f48027403c00b9009002a02cc72392e101561b5c39080130916404c2b481b51f49004e00b900f0026391a059c453248e11f2021d2e124061ffa020c1a51f2100560028f11201200462669010800b00140218011201201047ad80c1002a403c95a8e47016604ec762848b008e404c09c96d701dd005600a900b00823d6c06080051b3205240b28413220213e495a811682cb00140dc4149894e01b208bd12f04a5010600a900b0022402403680170082008c0618f91022e0524723803102ca403c20086d122f65f3425383ee82cb) (ReplayFast.packedGroup 6 0x4fc9224101895601b2076c6b100d9037e0298ae48167137448640afa7fe222a049c0931659029632d9102812701b40578471014a024c35f86050b3902be049865b229a275a052c0930a362cdc86b836e81271a9c59f407f808e030c0c180ec80cf019caad891c80cf24c49af89230ce652641568ecf0c0a0044163891e80c75904036405b8b12168c8fc9058809f164416f804f0b4a0334494404f840e249a021c025003e0872020d85f09ed005e0549359005e483200ac2ad0c0a5062009d201237100461c29418801b550433682cd0eb21b0c3ae8ea72aee5e1cb01910d05520acc26d84992c2d001600b80131c8e003420e80051e2200b402080112012112480780ab00c61b6c3d8816506f900460028f11002200340098e47008205948068017089e112c8078043201100360068fa5002a013c1884015802a4024009843d1c8d013e0028f110026391c016801700ce0594806801520120f0c36887871e11005602083c707de004c7238041000a3c4400a900f2f7e013c7ad847b1d8a016c222901103160a2c37f8f910e22474a02dc0051e2202d40098e47002e483c368917b020100560068fa505ba005c0098e4708860014788802d015639a403140138026010400a844d078e00347d2804500e205047ad83ef02ca403402d900f090e0014788801722ed005600a805b008200347d2816508a6055c3e293ff08fd016e020800d1f4a114402d857302ae49cc868405b808211440068fa51b320054bdf90db008a43540a092390e06560c19c819f2af5013e006832e808300347d2819b201600347d28f5b00821374188404182ca403480580410dfe1e7c91440419eb6001478880171c6d004e80985f1001b004c03f8ec5008200348078551035e013c02b80551eb6391c9ff8145202215ec21f88aa809f0034009900f015e0594806849100f2005c8b5801300fe3b14027900900960104006900f015e059480684910aa2005c6cc805b1eb6037c049810b202a0a7c80280a50c32085425040938082004c03f8ec5201e402c0499319084e02cc9ff409382ca40341e286d5232e004c80780af000a3c4400b94a701265bac723410b878e4364209867b0b7e13cc27c8ed30cae26cc08a942703c20b8206fc013201e02bc00b8efa80b7004c80780af002e464c0028f11016a013c8048041001a005c02d40a5802601fc7628d9905560a94803900304fe0e84164405baeae51cc26991f72015013e009816507b611f2020c013201e059480680051e22005c020900b009e40240218e4708a60042027c0412016004c03f8ec501be403a020c41d002601fc762800d201e02bc0b2900d078a016c804804f20221354a5391970081016e0b2900d078a0034009900f015e124400b8043093a391c3d58093232e529a027c41d002601fc762900f015e116427880418f5618a2009c165201a0014788801704ba402401d80130082013c20e845b089e391c80580a700c61b5446b404f814a01040b2900d04ba40241e180051e220034248810b1d8a016c8059875009d016e0b2900d0922366402d818b30ea1bfa085c3c328ce03beb0f846a80b7104c1e8802300b606147b3405ba8c61a6c25786ab0a71013e0098165201a0034248807900b6013c8f040a582ca403412e9009078600340028f111f22474c38c87a51e11013e020825d20120594806800d0922001478880170142029c7628e47292e3d6c05a83908083097400a401384ba40240f580131c8e0034020804f09a6024c8058413004a36640528f910372068c7629007053a0a8c155900530ce451480a94631c8502960098e47001a010402784d30126402c209801f00e205147ad8165201a097480483c31fea1e8c7844093801a001426a811709ba03bc1189010809f114422d900b09aa4042009c093000a3c4412e90090076003400b8013009e107403186d10216402c1f280a4821710740028f11089e40448fd80a584b63d6a027c25d201210f412e805d002a01042698093000a3c44804803b035e005c03186d70e42096c0ae810b0a7501060208f5b000a3c44052804e81670514808404f80823d6c0b2900d001a12440d087c71f2101060b2900d04ba40241e180051e220034248975704561bfa009d0fb0dae0622006c1af02ca40340028f112026004c808804f091e121c805900f01660104723802d001a1b448bd816b2012112496a83c71eb60fbcbab4041835e404c0098165201a013c247900b090e403c002845100820052059d011000a10742228e47008210e4804404180824352027c0132022404c0d780b3088a391c09c900f00fe013c76241398026404405984451c8e107480981af000a04e40d290088273004c80884390167004c8089013000a3c4409c8e47005a029c00686d70e4202ca09cc0132022404c0d780051e2206a40b0813b000a3c44809813903523d6c0099011035e005c03f84cd1d8a0fe4804817d201504e60099011000a3c4405780a1201e3b1423d8138834b011403881612efe10b4805417d889a4b54372416b802607aa027d011000a1074219842727fe40248058041a5aa0582009d0130026402c020804f0852403a027c0412026004c805825d08464022020c017000a3c4480980411c8e00b405380630da21c3c8bd8165201a004c805848f00b601e40278f5b016a03fc3ce81a50356)))) (q (q (ReplayFast.packedGroup 6 0x7bc067885d108e216c85884f510d9033e81784f701b213bc0679299111107be29a8527019f01d403b80cf10ba218442d886310e219acb6381ef28f513d603a807300ee4bfc3a291a9268a21c2067c4f701b213bc4448849019e13d227bc07300ee206440a8817296e1dcc3a594b325fe208408b882489eb01cc03b80d929f213bc44844f180da13c444985310a6a039c27a84f72f5e211c40a80d909de212227bc06d09e213d4a8e882689eb224c29880e70cb213d48a6882889eb224c29a84f510260dc4a8a44f580e601dc06c94f901b213bc41688cb112113c642184f100da440c32388c70ac24c52278c85700da01cc03b88cb11be014c086886f2b7e2202277d31d296d128603c80731dd23b1a177c05310dd01261bb82ef00921a0224ecd4b1a82187c6a7447f81e211ae4cb843287670b1c03684ab0d660714a1b83b288bf15040e88dd2887f0bdc58b443b879a21a221bc219001910ce6a1869a884f022c078440d833606a42be40cbabe6032c32b440780b25f02201c8f101b2271a0edc1db2cd63b7a200c29b231d0fe62ec85dd06dd0bc617885e507f22eb2178c40105e203f465144018bb6177c17883f981fa32aa1f7c2fd00a6036402042fd85fa269c4cf83e58bca09e21f1cf4b1c62048478143bd94f21a8453f41c18382459a1ddc2cd2416448a0d9cc0b00d9018e1dd89530302018c4ab83bd0366003403683cfa3fa12b43ef96410a62092c82b41b3830210742ee81b312a90ef60c086ab1f36177412e895480c70eec4a981810bce1764006806312a90eeeb4880cf129d06064ac83bb0302255c15b85e51266254c97d805303e2013c4a6913c86bf014c1af418192b206044a985db0bd22554006939300d906061dd811712b24bec0f88519056e24cc89e8180877701b4472894e876b44544db42f58bce0032145c00d075e0a2c2ee891485170ebc9af890d0cea246c33594991d9e0ab430293ed2ab624240088906801b0ed41b7800d03160052006c28b001a25741da836f10a20dc447a428b8d4e25ea006c05305161a9c4bd897d076a0dbc40e881b009e0bd4485825d12ee161400683ba85eb0a2c4be826705ea252a1ddd55b126d0bd602783b506de207440d82cf07020b2c8dc96930d921d6412c8299015a42fcb87897705ea4e2a145c6a712f625f41da836f00a6013c0fc890b1ee2556c4a58605126e0b3c336828a876b06041da897b0776179400a43bb8cb60ed44bd806d12e223d44729691229a25f44a5850f12160ea44ae43b5876a1abc1dd954b126d0eee4be83b52c1625dc073804f0bb2005497d81f107ae1d6485f96cd12950ed64ae8053009e0ed44be838507760054ac783bd0cda0b344a5861d05150ef61c2866d038e00441cd89770c0a1e042c885fd0ede5a344a543bbad22242c4ce92fa876b25741da890b056a014c027894b12fa242c4ae82cb03f20bda1dac3b506ee23d21dad51500d90ec62c185a48463162411843ab871656ea1c8d41f0af9097630a825c8713199cae643878056165a08dd6411151032e065811a86ff024c5a5437da95e2f7a1b6c51f19ad0d86b7c876521510ce63a3977b04b209ca197c3810c790cb6647957685ef0b8417b8014865300bca5488d2863b306c15a8aa285ef0b7403682b7031628841b78bd5059e323432d9691154631b48a68c1b056a473c3c0858b0f2e1dbc1b642e1802a0b7e4f086f92e762dda00acbcf05ee32041708c1507020b7caad8b7b0cda01b4355885109564c4400a863285c30b8417bcc7f056e1c12170d56d14350b7e16f8c1505c22dec17b834318fd0bde17082b716f50b8650d806d05be30541b88bcf05ee0b842a8830d01ee31fc0738b110396233c90f82d912ea149c3b38311a0a20ac217bcc8107162f3a170ca1b18e20b7c60a830d01ee31fc170837b06b238f2170cc7105be30540e5837101ce2c44640912b10120b645e742df85c20b7c16e82e180da2f3c3828b7b14360b54640838106de0b8433a8c7b2d16071c404880f056a014c3ad8785153a555458842e1a6be0ac43568b7b223a014c29a8b11111a25d216fc2b718fd0b7639e806c85571dbc9c042a3821a1c12145d50b10121dbc9a190b710161da41c29759062a075c05d871484bb19d435595370f69096e3028010846319d446685a6845715cc25741ed856e01040f68278842b027c9b59224840f246406c8a6883db036417e41eb8f7213420f0c5df0bc60dba0d2c1f103f23da46614189846a03320c0c053009d05ae298806c80cf4d7c036404f809e24b4033804f125a05ac0368181124206242f38928831305ac036818112420624495804f0bc224b20c0d641094e14c4495818112523da41f482f704921f7a0c0c04f081905ae0b5865911de01b429386ad030224920b5c04f125a019e0b5892e809f0694036804f00ce24ba0dcc531112506ce30a8972834b24a40c5c11700d906264938bf3287a1ab435493d0830b06bcbd6417d856e1a82027c5e50bb624b4027892a82d717ac2ef85e5124224aca80892882cb16a42d1858d1c19046e18e811a82bb557c1ad83fb11ed0506719811f1c3104fe0298b1682773c1c2d241398cd2506208bc6b1095618cc16181170cb64aec358869b00a606fc1bc41178b1656f432d86b10d363ffca4c805305860b1c06a8feb06f1045632d8fd08217) (q (ReplayFast.packedGroup 6 0x16c9e84609848608c2203d49d07ad003e00784068bff003c93c45f5801e53b22f8c00f2211171e007916a8b7f003cabe42fb801e0bea202c00f08090be600782f88b7b003c3bc45bb801e47b22d3c00f2c2d0a8600782a08b3b003c37a40bf801e02fa2ccc00f0e69165e007916c8b27003c904458d801e57722bbc00f28ed15d600794068adf003c9cb456d801e477a2b3c00f0de50276007809c8ac7003c3ce4561801e1bc200cc00f0031151e00788028a6f003c4004519801e46b227ec00f22a5058e2ad816289eb4f6462944f18a4e01b2277c56500d909ce6718272871f4a94ada437589de334427a8893186e0e3c637837509e113d62778cd1071e05ac63744ef871e31bc27784f1aebe3312277c06d071e31bc2f285db199e4e4c66543e988ea3f6a1c7c38f19a20fa4274d02f00d90e3e0298b31071e0adc2f185e91732332c662953b22790fa61f48cd100a6264c5989001056e2e621f4c99307d2325c0298b3101b212cc1c7806d0e7a2e6416684a18ce603f4b0894150ec21c243de87b72cb90fa69af8cbc871f0e3c4c985210a2e334465e935f192d0e3e286851b19a20d743498cbc86eb0dd43538cd086eb0dd40369499055a014caad83af17de2cc45cc8e85156d0dd61ba8cd10bca333a1bacccf06ea01b4b2085d919950dd666785e718dd0dae1b58499091642b21b5d0ab091a42ba1b4c4e92be50c96192826d04de36aa192cd8304d6361217fcfcf1ec209b47ec42ef8d2a1a641dc926084ef57dc0784181828e113c279818100460c9432c853e84eb464417f927084e300c49724181889e48aa065c14724c2032a0bec2fd06ea60941b685d904f103dec0e82b7132d033e31f9632814b029482586212109029630d861d208d02665138ca6812f0e3c20a408f8cda531203ac90300ea25ac03686b5132201de8658ec880eb26444d8818100a6013c03a8077135a062c41b807984ea536203bc91900a6013c15a82cb03e24bec41b40758702014c0278195120501ce078808b2bd5003e03c82b70132226427e807700e601d485b8771222a01e4be980a50cce1d9cbac808f001e025c06785db0bca550488340cf80ee01cc03a90b70ee20ed4470407580f201d403b805310b253940f880cd25f621ea04cc0cf013201d403b807300f21984a3d8605014a1e048e782ad0c3a21fc9c28878813301d403b807300f21984a3d80a50ece003c04c80972eb213d4be940cf80da0294404807310e652fc2a8950b0c0a01e407b80cf112217942f488950ed6221a067c89f019e4a8a07bc0a500f201cc43988092a161e041858891022e596c30e8894819f02943f9807921721a0c23a954f0a3e221c036978f0301029602980cf03e20292067c079056e1dbc3ad807300ea033a052d2fb0149033e0679343296e05f2067c85b07ae21ca052c76f00f2014c353827080e7033c03980a509de01e435088c280e703dc13b805310da01e415b92fb10fe07c4108807310a909de0678079278e4bec15b92a3208a11d486d847b06d2521425040f780f2033c15b86a1014a03dc461407380e601dc29b40f7819e186403c82b70d4217ac2ef836900a603dc039807725f607c43be82ef05ee09dc42542ef80f2177ca80836881ef03dc433417d80a62162052c079019e13bc350817d00a60294433885910b621c403c868306fe01cc03b836b0ee61dd43a5880f2d9a0da43be943d2dbe211a07bc0790d060dfc2f592a307d2217a052c05302fa13bc03c80cf0d42029403c807500ee03dc1b485df11b6225417792fa81ef01e427886612262164428c8271112221ec46d87710eea0b541c585eb0ed2203c3518e1301ee1814ae788ba8a3301d403980770efa50f40f894e510e6212413bc3b50e9209da278c07500ee238444c82ef287905f603c82b7019e13c40be93c725f64a8c822948521b211ec1b48471094113c603c80cf0d4205f400a85e3208a0da20bed631019d029606787f3014a13c4029876f04e205f403c44f189e2014c3f9876f296e01e4341818b06fd13c60c58894814b033c27787f300f21a843b780a510f62384448836b80ea01dc1b540a589e2029403644f18fe61dbc2788053108e52dc42444f18a32014c27845198fe61dbca5b88890fe61d1c03b807304ee07c43b794b700f21a8444886190b161426a1e809489f3453403644f180f21a843f9874700e601dc43396df0b161864a1e809510c513be15b807884e352ec43340cf80f20adc27782e310ea033c44e83b50ee21422067c0cd00f301e4138882b05ba033a138c07900a620a4278882f09f2209c039807704e2146429bd23f07ad146615a884103f2062c41d427180f213e4413805310520b34039807704e207c40fc92fb107513e627c80791069142642e94b7110513e627c8079108913f6029887089f301e4278882f00f220b427c806d00ea01dc9a28775101e5a2c1b48591019e01e494c9641106219aca3d860512c513e603c884100f212ec41c44f78a6a3ada177c1f129c9033e421807980f21d148d484f1019e228c03a807711d64d1444b4079819e01e442b806d09e2228c039807725fe23a408b88df29660bba03cc0cf09e2228c03c8073112e231c4758381011611c477281a31d75033e067806c89eb4a242d9862289df014c42e40cfaf5e13c402980ce83df14c45fd40cf8d5a) (ReplayFast.packedGroup 6 0x1eec8c68433132e569c00a42e185c2189c767806c85ef177400642e1873e01b211bc52900d901de1208077047e08dc296800d1a1a10f422184311b96374486d8dcc846f08fc16382410cb61a6434a86590cba34341708237003a00840798433132e0b8c6ad8121072a0a1c6e442e38d3257a2170c23f0482343408c8659056e01d4324933d1ab604940ce8d74827f33fca588d0280ef08fc03b813f046d01de03b8021003a19740798792827f192432389b302320d0203bd82b2e2d00564bc8dc8801b014c03b806d0cb200348a68015143a04fc00642b18cd60e2c890400d85622ee403b806d05c60034170897e85c701dc17b836e85c30b8406c82b1062201dc03686ad110a0c74aa58b5085630dbc03b8675062201b435682e307024d7c88e82b10a6a0034188866b05c20b3c06c84b3282a441445f880907f31d6412c86350d850e4606c831c85c701dc1b7867500da0b8c03b806d0d5a552c00682e1059e3d0c5b1806d00ee4d7c44682b086df0c4400a8c1706de0e045e8436f802a0b84036807706de2df41a4800d01b22f4427d88bf02d2096400a8f9918d10dbe00a8c1705c20c44336836f002a22bc03b806d0d5a2f441fc800d01b2584418e96010eb20ac40d790bf0a4e0e421fcc06d05c601da1b7c015062222bc17080770cee19e41588b7d063a036421f800c863b0e1416682e90eb60b663c082d907390c46170867b00ee01b435683110cea582c9af95e3056200345c19611059a1d643ae84ba8623005464342e1963201b403b897f05c212cc33d8ad90cda005458984b915f22bb4188800d21521d9c366876f1f46203c31e431180ee0bde33a806d05c70d7445842e185c201da16cc3850ece1e04404910d27660e6ca5f950b055202b42a985c6854b136c2bb4015854a005403b86af0cb243245114015854a005403b806d2a2a0ddc5114015802a0a940298b19061a01dcaad82f6802b0a945c18aa500da0a940298b19183a01dc16c8015031640bc1b7935f001a0ad41588f432c1a2f5a16cc0772a821d64274875d26be00347a1831117ad0a9616c82a500a61a0216cc5a5054a0c7416c818b06de5b34404880f00a61dbc3c28a5f05c60844a97837713950b661c582d5054a0c743348077002a0fe416c82b100a613a452f800d1ee203f430283152d364e2a16cc06700ed0a9618e807705b21694354818b002a13a4006864d0b0a0e2c33490510ece1b343ad876f1f46203c1eb927d096e4e2c0fa82a51c011aa616c85a507160b3418e866906de181cb66808f1012202c3ad876f0ed20f5c882927d062602dc0ea82251c01169618e8a850b4a0fe4b4880148b4b0ebc5e642d980ee1acc1b7958d063a1acc1b785a500ee19a4aad88a71ee22d8c7a186052c8e4e2c0d7880913c20ddc16c45a5ab2201da17bc3f905ed0c7635485a506de0c74359c5d905ed1aae15a96d08d53014c18e868195b219ee16e80768b4b0c7403b80532ab62b642d282cf16a1169603b955b00a6099c0c5801512b62b642c286690cf60b9a18ec5a5063a00541fc858500a619a403b83b315f25504166867b8ebe1d6436187d30cc7131446845a5863a00540298077070a13a400685a52a162024405875b0ed25504036935f06222bb22d2c05300ee0c7400a85d906de1aac1c286690c0a16cc31682ad07361e043c1875b0ed255044f5431d8cd2062c1b78607063a0ad4008431d83160dbc02985a50d9a203cb668aed03160dbc2d286cd101e5b3418e8bb88b4b01dc171831d087e00342d2864d80ce0ac22d2c2cd061a12ee7a193b2887f13a403b431d859a01dc0c5836f0d5e4fb432594e90b4a0dc40f882e70eb242fcb6689f485c701dc0298af905c31abc9f694e906e2272a16fc1f9285104feb058076812b4ffcba8819680ef025400a8077027e033204ac095027f0adc03b4095831602541b7813f056a014c16f92fb03e20b844078c2b24f62c6425e8b0c85c30e5c3c2876307ae12e4ad0413f80a6025416f836f027e4bea151d4590c4504fe0f8821114be2a94753861d2aed025603b8053027e1fcc3f8875b217e01b42cd82e106de0a8c04a8af907ae07c4a1e8c17183a3d0ca7040958b16232c171943d012a285a171c1f1227a272a151c58b02760b8ca1882a30c2e0824a1e42e3961a132c891413f8b1601dc09d859b00a60b84333868525464becac1806d027e0ed440582a3142e232c60842a391ca4d4499695c4827f143457c8fdd116e470c23a93ea80f32c741d54077827e2f546468a2105c601dc03c8c1b06de0e040ca8aa3063a473c165877f03e207e421f90bf002a5b343264079944201b446582a280ef31b409f806d09762a8c0c5801503f22f546468a2100ee01e460d40778d6201da25dc4bb18ed146626e85188caf2a245fe82b517810066a3a801881c7447ca4e80e32eb10bfe7e782ff1d7e3b42329d4bd009a000a089d4a30225193e3508a328c9b50f413c462f823a3154b3b4623aa1652fc24c8385059a1e143b186cd07360e741eb85bf22191716311862f1306171461280531642326c39e8b872c221d643ad90bf0f0218a2317c06d205e188a2e2cc9b0c46014c449853506b228ac1b881cb1c7a171464946238c4609e2314c8bd195e52fc1c293df2a1612641cd80ad053e169a1d9c3590765188e15b8b87195e324c1308bdc80b7))) (q (ReplayFast.packedGroup 6 0x3c407b8d3d1a7e34ec67e802f014e04940988065087e353436881a70a7a45cc6a282a71c5206a41a58d48818701dc05080e90496046400a86590cba05ec6818173034233fc09394b11a32030c0c181ad0a7905ce074824b047e05ec68380a11a06091468280770232005432d86450c86192434a86590cba191cbf2951702e633fc0938d190a7a064c2bf81b70ba6112c0d58d11066e343c2cf8ec9061e2e420dbc65b0cb2197420d8d130b6a09e42e282b70ba203f45d241939a0e196c32286430cb2113c25681c11a2505ee03b80a101d20464122823f083a005432d86450c861a6432c865d02f635b46b781bb02e635440948d7f0a7a06dcafb8193004206f40558d7d089e12b46bd81c18ba616d41788278837b00bc0e9865925961b448b981031aee0e8c1af830d24ca0b5c6b841b7802a196429e865d036d06ee34c8d3b032204840d08d5082f701dc05080e902321a64092812b02f606440d08d3882f701dc05080e9023204c409280a7048a08fc20e80150cb219740b98d631aa614f401792cb0dae1c840bd81b78186060c0d6cc551cc505ee6aa80a70d32196432e95f7032600840db839706be0c3493282d71aad05ce34c865d034215c208cc65900ea197411f80150cb619143218647056e17449308a27127e2694163913105fa1fc42e788fd217e181403683ab1d92253a074c0a100ee10746ba80e91a1a029c044928123e502266868d750d321a5432e80890256068421980c104ed03a632c865d002a196c32286430482091c0028d8701d237342da85d304f2171408c93f1009e4c344cf41198cb61a6432c82790b8a26e415b8dd3029a581c22c8d5b1b9603f42cf8ba481d31a5432c845108a6564c6e940a180ee028432186490c8e06740cf819b03320cc42a5814d037e009a050c077047e19641d6835f0c8619240cd819d066d01de03686952771009e32d865901d1005601381190142009c00a80770c86192419983a330110286013823500ed02261888d5a804f005403b865b0d32009c0bd80a1047208fc6c38d0d005e02240b98411081e12bc00681c505c210f40a681bb1b9505ce0508015047e05ec68686430d321a543238dcd086200340e0814d037a3a5c1db40899a1a16ac26980891ba2003418c840f1b99028632280772b9200340bd8027002a02841ab82e1095e0222050c17b004e01dc32286592b92003405084af03a215046f884431a31028603b8015004e19144c3865b0cb2572421b91ff0c86174c0bd82c10d2a19740e2855f305215fc27981ad0746091414080a101e2265c21f8cfd024a34ea050c65b0cb210dc00686990cba06ec0b9813f2bea120c2fb80a100be10f46c58dd91a5e36bc1028d9c814334146838cfb1a06343c68480a1040b0a9c926413f840a10f409f420587c634440958d46835b1a6432e814d04a657ac23b898a82f7005401380770c8a190c32c8241049657242e9817b2ea2053422f93ff2e4905ee006865b05c201ac25792391ba2057e21a8dca829b196c34c86950cb2197423f4027858e00560138015029a498200ac077002a190c34a82952fce1394c08800d0482343421e84751b950536909806c821f462c0364015802a0b22044cdd10886343200ac02700ee196c34c86950cb2197400a819d0346069c0d5947d081e02241af8d751ab610dc08f950506cd022603b80150d2a06ac0d3947d081e003420886430c8e14140d1865b0d32484c257814d021e374421984350111043e32d86990cb2034cad3810e829b196c34c865925fa043e5219521147902267ea8dca802b005401380770cb6191432186590c8e08fc125926123fe174cae4800d242612bc08780890a0a05640d6815f12f205320afc65b0d32191ca5781bb1eda05ea044c00d0cb6067c2758edf1faa057a00ac0270cb6196400a402782320c3403b865b0c8a190c32486950cb2197432382352a5a0c14aea9809049606740d581a323fe261c28285410afe189c3769505040a3f4ca1f802701120dbc21f839f01ee34ea21fc65b0cb2197407b8d38873f196c32c8125086d0dbe67d8d0319fe5df467e436781e210ca188cd0d024a35d2170c6990a5214020e0c52d00de070203bc0770cb61964312962500d901de17080770cb61a6434a86590cba092c1888367021e0f9c171846a86cf01b432186470abe51f4282922f08a6512a1a0c5e900da589400643118c861924b8042e1858e0b8403b8659062209e403a834103e2094c93083671a0e190c3248119066e35540ce81251add0d9e16382e100ee1964188827900ea0d040f8825324c2046432c831104f216cc03b82e1058e01d41a081f104a6498418682c30c32134c3218649066e0dbc1b38d1d19fe1bb40d58d171a3606740d183031a06340420e94c11c424ff21b7c1ab28f90d9e03b86490c860b1c1708659062209e403a834103e2094c9308337058618641b38d670dda06ac6b08d65033a110c7288d510db61ec4a60436785c219641888075024a01dc3248643058e0b8432c831104f201d41a081f104a6498419b82c30cb6191c0d58505033a0c0c1b3844b1986167c6bc43418586190c324834124c2091468281191aa60cdc092819d1ad90d0632d86990d2a19741298d0d000a1eec2da918d1b9a1e4ca2a8432862301dc17082c70cb20b0c32d86990d2a197415b835f04a6) (q (ReplayFast.packedGroup 6 0x540e282e11a16343c68297f31a050b8600a8431291e36f41378d8c8587196c013822b004a005432c825704a2189411a826305860d5c1ca42d79a9210c467e42c38cb611d432c86250c8a087413fc5c90bf5098e00a8147034e0bba013c025002a1a6432384ef04fe098c14785f7004d0a562cf8d6c851334142cf8d1084c7113c277827f0c2e190c32382892812009e2a484a70cb2098c013428984ca09fc30b86050a1a009494a828908ee0a02144c65b05120adc14a8ac70bca2b4214ac65b0cb2430c2ac86a1077a0e2c54442898cb2087c32e8ad314d208d453f82cd127a2d92140c015064a34a469182691a4d09fe012844f04ca190c32285cd002a196412b84ef0c8e17f485a88ff06464cfc253853c84cb00940db42398cb215cc87b421d8cb2150429f856528f908560a591c6837b1b1c91e41bb802a02a404f8d28836f0054128414983f22c1a05bc2651a2200f468240258c8a190c01280b700a203d423a823b0ba63f6a05bc149016d06060d5857d00d905ee2da827882e735242da8d3e82bf197432d865900820fbcad585d481d3196c32c865d05fa01d420785d1144d02de00681d1016e009400680150cb6196421e8625087208ec2d58d191a0e060467f80e92e42056467e8d03016a12bc01d811d0cb619742948413077e010c7d6940b1a120a0c67d40e9801a009432d86990cb2197410c85410ae604fc039c07304e902de012800d0cb6196468884451bc602dc0c0835701d2357205bc00d0cb619642228de3047606046ae80b701d3086411581251af102de00a8dbb1b3a02a408e834528720e546ec4025804a005432d86990cba34346e5805101d20774bce80f51b9a10c4006845502be16c46eb817308f202da0b9cdd304ce343400a8db7015219146e78601050634ac0158ef70a261faa0afcdcb00a203d46e680151b6e02a46e58475040a4ec46e740f58cb6112491c40e9802a0952050c29b1cae5dda012c025002a196c34c86950cba36dc6868dd7053e00c412a81dd0c3a4b9c21e94230da20034133878f009a438c2198dcd089e13346e94025802a095432d86450cba07740508025297902860ee80a107b6005432d865d309203a410e85f7009a00a46db8d0d1a5636b40b9826b042903a600a8699016f17dc14940a1802a196c34c86950cb2197412a85c903ba02846958db71a1a4b9c31286d3089e1b7c6e984cd0866013413392d28143077432d865d297a1914012c283004711dc30040158cb6197400a80a101d203d42098025069a008c12982890085008e0508659002a008c012800d01ea02dc8fb8d110872346429f81930c4e0d340748d0708260efc20c85ab048a054c1ab81811a0a33f41648cff007a09fc05a8fad1a11009600a80b7014203d4923815f004a189c1a6827f2529057e1258dd10142005407a824b23ee057c00640f581d202dc01180a10cb6191432186590ba6189431380f51a26379c12381b702f503d605b80a10cb6196431286270046003421481bb1a2d03a601180e8816f008c05b80e9848208fc68640b7816e028400a8419016e03a4050800d0cb619643128d9f058609e42f48ac2816f08e4ab940238142003421e81bd01420054923834d1c96104c011864705025d5413f8f670512099400f865d01ea0efc20c85ab052a36bc6a38d6b0b9202dc7d68d9c850306f40508015248e0d34725847d082601ec32d865d00860a0214ac1bd0473028400a92470c8a17ea102cdcb08f634aa0dec0a1001a05cc05080e9001a005432c8443088a10c46f48de70a7e11ec08e948f1a6105ce02e81d081d3028400680150cb61914321865d04ce03a402182472aea08e4acc841703a103a6133801501d205cc0de82052f7e0a0468880a1001a005432c84391a3214e429f84ab05920d5c68642818142005410297bf001a099421e801501421964006844504ee14e42b98281023a35e425591db05910a06050800d002a1964287853f04ef10f46f14265806200bc6c54205837a028400681c508f607460e8946b1a25074621184311a210716698843119f506f6120824b004a06f423b8d2a837b190c32285d30142196c32c86250c4e17ea012c2410142005432286430826491c20c80250b9e189c132929482e706f40b981bb849637420b9c1bd01d205cc050800d0376345c0e0c4311bcd06f60748173014200340db8aff0377028400a81ba836f028400a81b70377491c725847c836f092c6e680a1035b10a400641738142003400a865b1a6a05cc697834d090234c41e4842b07e2011467d41738142046621a800c81d303a403d826702e604620c9c43d030710d468b417b801a196c6f384350886377c0bd8d128233028400680150cb619143218659030604646ef843d0872344c6f482410a72174c3f64183814200541a6417381420034218807b0142003432d8423085205cc6f08d1702f752bc7a980451c3d05ce050800d085a108c1f9807b002a196c32286430d32196432e81191a22362c6f182410a723ae42b985d31b3a065c2da872c823302847a9826481d301ec050800d002a196c32280e9069a04642188f5302e601141be41739a1209b468240e980f60284006801501d20d3421181199b1a09b46d840e99b1609b46d740c3aa72335a050c41d002a196c34a86590cba01dc05080e9047e091412581190186) (ReplayFast.packedGroup 6 0x42414b828f216a0c7c1a281ed1bb6352c8ea80f1030e35f2023c0171ba200960118009004a02ac04d8267218e099c140813f008e0d1404440478cb6196432e82fd07de34f48be804701e635b406081251aa504fe0de865d0cb61964020801503f233b4310861b0c2e371a04dc0ab004a0054004869901360cfc85a813e813702ac01280150046002432d86990cb219740a490b5063e0d1419181bd021207b417e82970312188404d8c511a7a36241cc8fd3030e35b20c4c0151a8235647e98187024a35ca04dce510db61ec401784430c42508c04d8e2c8293009400a80090d3204fe14781098cb619640de81708157009400a825681131914301407d8cb6196432e8149188d009ea11809b093d00960118009002e005411d8db7047606f422181dd002a6174310802504ce197432d8659008207c432286b92e3e09641418c091a565a4c15f9204804b196c32e979d297a1212011c02304763432011c009037a196432d80151a16005c68b862119da239c32e804101621a6468282892ca607e414b828f08f242d468a831f090e343c14e84fc8013008c00a8009047636da011c023002a002468580171b82110c00685ab1b0a394436c823504ae1f6c09f4023802a002468580171b82110c00680ab0b56186c6e385c91b7a1184011823b1b0a394401786d325de1b7c6df84791a5217dc140807c804700546db80098b56005c01180090c3a18846f985c9002e379c218800d08c20054c2e80a9005e4b2c97786d31bda1b7c23c98508013008c2d58017046a009420e8027053e022411d813f002a61742d587d70fba1e3c36d8065259600240548d950fca17246c64089804e0a7c2d58023002e009420e82351ba202246eb87d70fba17243c786db1b9a390400487e4804f16ac0118017004a107432c8233046a19741bf801530ba196c01380a9016e095c04487cf0fba1d4436d82bb1c824814133802d0ca5022620e85ab002e1a5432c85ed0bde0d04185806d037e04249818d750112564c2a8832b100a26ba05bc41d002a617432c80b7027f17bc2f680ef8d2a1974185806d0212174205bc7cf0fba1d4436d82bd245a0e5c08e835e8153364411d8dd0804f00bcbbb94230db207e460340258cb600340c984310886379c6f092390b92392c0288df31a6a00946c84023802e196c68b8621004600340c984291a22344c72592390b9233ec0288d1d1a0a009614f918e804708d432c865d002e345c310837f016216ac10f865b083a008c68c80252cea009c2f68ba719de1f3c34287510fe21ff485f875d0c4656d414e82bc804f1a84036853324c23432012cd19083a005c68b8621002a196c34c86590cba17bc67687d70f1e343411d8d050512594c22582971a2611e4bde8d148047005c34a86590a1a5764c1c8e44802f005432d8659004a009c09f80ef08c6005c6858d19051209440119791081e347430e94cb19d9008e012801501de005c685828904a2196c32c81bd19da187430b8d1c802f009c09f80ef08c6009400a865b0cb2005c6e18d851b76167c1288023037a33b4054840b00da19640de8279002a196c35c93670c0e371a054c0151b0a167c32d86590311008e231865b0cb2103c0c44017804a005412881bb027e107401280ef016e02a403286d90fb6009c231865b0cb2005cbc8840f004618746ca8de50b3e062625380c2804716ac20e85ef031217b200bc1bd0cb2196c0dd8027027e009400a8647002e008c85a88ff02fa4e7c06840238cb200543228699051e2b3c0118280837b191415b8602802f009432c81bb01de03a400b84c91b1503a62ec83e4802f009400a82570376009c09f80ef08c6107407484c9002e36ba074c6590cb6005485a82b711fe05f407496250a26329a0ddc13f083a009407780b70152019436c87db0eaa009c6c98de30b3e06ec6f78265037a071430e8df70bee005c6da41c58cb6196467685c1056e42d46da41bd883a16acbc885ed0c3a37da0ddc025004e364c0778de30b3e04fc20e80b701520194369878b07860f82077c02701de11d46f7813f083a009c0778d19002a370c0128d93005e5ddc368878f089237a41e29189045216ac30b8df681df06f40778025027e112420e80150cb61964253847b037607146de8d85005e3bdc97784d31c8a176406141c5837607146c68d23091e00ac2c99189053e16ac30b8d94838b00bcbbb86d10da61e1c36f923d245234c20dec0ef027e1074012801508ea11ec6c78dbf037a34ca077c0ef08ea3452077c13f0892344c1e2848f004a341400a8d0b08f633ec077923c827f009c01280150cb6191432c800d0c4a094409f811d0432074423a847b0bf617240e282e12891086621c843d1a31074668884451bc504fe01280150cb2196c1288625046a095c930800d0432009c32e813f0b9207447b182d7132e0934257413f8cb61964312800d004e009400a86450c861a642e68263027e147414b8d191c9609da131c6450a4234642fd847504ed04fe0068027004a005432d86591f1614746c98d191b8609bc13b847b1a6d009e01280150cb6190c32c865d004e0034312822b04ae094411a826304fe07442e48237043204fc078934d04f508de32d86590c4a17243229375046e0d3213fc025002a196432d802704a2189411a825704560034322847508f60b0c177811d04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3644a388d348047008c32d865907dd008e00b800900ca368c04180510112003401286450cb216acae4802300d2352c02a853d133637c2034c01530ba196c32e80f104ea061c13380a91a69019601386210049015632d86590cba00b4050830d06be072c4cb4027802a002412a80270cb219741bf8015002e0144c2e8089004a002432d86990d2a01fc14d8055072e0cfc1ab83b9057a0e4c1bd8751059a1b548d892cb00ca001c016803130a60bac33887590eba0c548fa8d6d1a7635e407880e504e90156012801700120224028802700fe19640349261061a0ca404d807300aa0adc62840738cb61a6432e8d6d056e602c0398d3a80ab0c3414d8055001a0a848f78399056e196434a8075026233842c08525196212ccb198cf881370c3432c8d7d23de358419082b71bb60e646284069804a005c004808900a2009c03f829b0cb219741bf801530ba003432d811d068a01a436c875505760af413380b70136154496e806c8137026c67696532c0633e205bc6590cb62ecc0778ba68137005400b805130ba00940048089004e01fc14d811d00d21b643aa82bd068a0034bb786590cba0dfc32d960319de176c05b407f802a61746d18d6f013602f4018802b00fe3674692811d08f201a46d086db090e4aa205ec0650da21b648bd87550fde366c8d286590cba0dfc930830d06423554092923b29ea01d407f85110cca02f489f409b9ade005434c869506ae0ee403f80650db61ec4a6081ab1b4d01fe32d865d005a00ac0178d3f1a4a3604078807f2a0a09d2013c015002e0144c2e8089004a002432d86590cba020c0138397067e0d5c1d283930212366c14e82bd0ea21b549028065005a026a084c29b057a1d4436a91b1240a0194003802d02123514187819b1a71042632e80f10336061c69081031a59026e32e8d25238e34fa013c0150012094404180090cb6026c01382670212498413a82b7301634fa084c0090106052c0ac8d3f09963692013c0830012026c00b8da3002a0144c2e8089004a042408e814b00d234fc36d802d0f62009a084c65d24c20adcc058d3f01e2061c69280a980564dac902409b8106005400b805130ba0224012829b01360aec3a886d5236201a4113811d0241026e012829b010607c40d786590cba0dfc0288089001a005c32d826700861eec04d8ced01522ecc1a2919130160bb46a5875f0fa60cd46708d49021217bcc3d822c8213022400680170b5623441ed841b0a4a119a054c65b0cb2005c0128089001a01440d78083013633b432e837f053607c418683d706be02dc3af81590b5e1f4cb02846681370a6c32d82b7016e03bc2d98c4519de59145d34083802a002412a4051815233f4028808302963432041cd0d00a202a467e80170d2a054c04d4051802e345c0288d1d091a04fa028c089002e014400681090106119a084c089002e0144686800d0c8a190caac86168107022400b8d170012341c02c8025053601446888083015233f432e80f10212346c68680150cb6196427582510a7a09d42b482671a060fb40d58d0e827f34340548cfd010600940048d070536005c68b80b10112196c3ab849f04ce1eac3d7827523621d5468282bd11a60e5c090c30d24c1042624582a11a06061c67d8037040102a604180250012341c14d8059002e345c05880890152122c2b640f38b9e0fba054c6590152196c1f780830152602c079850d0012005432d86450c8619742e782550c0a1b3c055c5d119dd02a607980ab015103ce0288089001a005c23340ab82b23432054c0890106005c0048d071a060144006801504aa119c1a28357028e33fc1ca8d0f12220c3c5b74083804a005c3108d1680a3005c68b80250c4202a400b8d17004a02c40238cfb00a202ac0048d0705360aec3a786df010502ae32d826704d6077c68440a98152005c68b84791a2a121c01280091a0e0a6c04486210ead02a623c804700a2196c32e8267069d0226004801504a2107432d80890152344400b8d172aea0f1c2148d128153005c0c18089802e110c04481931bc1022600b8443083a070432d80170012368c01283c71c9655d420a8d351b2216acb774047801206da012c017002a37046858443002e00546e08d0b30ba009436b87210012365c00680470112034c6db80a904a2196403a865d009e00546db865b0c8a07c417e85d1056e57249298a270ba902a600a814b11f635ca04dc58100d9022600b80151b82342c0048d9730ba011c0448015070e34a2044c0151a82005c6e08d0b0012365cc2e8089001a005403684cb0a66370a044c0151a82011c32d86590cba03dc00a80250dae1c84368870f05c6356400a81b51ae605fcbe58d68808f009436986df0da2015400a8db7008e350409581211ae635648ac8db9054e16f40d48dc4808f0054023936d1a51011e08e865d01e20054afa8187018235cc0928d58804b005432d865d004a4b2c902806500d23614694802d023a35046db842704e9009600a86131b76196c20e84410856370c6de83c71c963f541a68d4111da13cc0908d588047002400b80151a2e368c6e08d9130ba13fcc2a40098012005c00a865b0cb219740128dc1008206f402380a9004607e41348ced1b660ad485a833f188d008e00a801700466174004865b0cb20094312841d008e02a496586d90eaa08ec6e086990cba) (q (ReplayFast.packedGroup 6 0x187c0588cb90a92491c20e856c8047005c1f9947d2ae6008c6fb8d631bea00fe26e85b10b89008e1f9947d001219640108459007e14f40ad8022807f00241f9947d0042116434a857f00460fcc00b957328fa002432c82431b3e09e410d86850ff61c2c04a4023802e00546eb8dd11b9636dc14f80b105f5008600486950cb214fc29c81570afd005e00480170492008c004803f002a1a5422d863308b2114c00b815b0042196c32286430cb255641f7403f8086005c004803f00a2090c02240518996008201fc0210046010c0048451089a132c00a86950c66196c32c8dc300a2364a010c0230086005c00480150cb61a5432c8021048600fc6e18d93008a1144226863300a337c46f186210b3e33b2022cda50c8a190c32c8de90ba605ea01fc06d002e008401380090046116c22c803f0cba0f9c0788045030e1212022c69500aa15fa01fc009002e090c01180430c8a190c32c8d4d08b6114c22c955902e609e2013c00902b60142010c0090d32196432e8027004200fc078888b008a011e0df899a808b002434c865d01e2222c286982a807f005434c8021052e009c0118043002e002432d86450cb201cc3fb8aa9048647f4ae4817080431964021802700ea008c00b8009002a196c3228243008a011c0108d3d1a82167c1b6851323fa026467695c90c423f6c23b8d4a8043002401f850d002e190c34a86590cba545c10a940307ce008402a83010afa266a023c009002e19746a3821507ce35e40938d5c808b002400b82430a1a008c02180150cb6191432186950cb2197486a844d0c66174c0be82790b0208540b9402780ee008e00b8009001a011c0ad814f0046353421684391a9200ec6a34023808e005c0048027002a008c12182670286056c08e80450d2a132c6bf8dc31ac6369412f81811bb9009e12480088047002400b8047029e056c022800d0086005432d865900d2008c56283df00ca132c6f180271f15019634a8d472bae01b2011c0450012005c023814f0d3201a44e0819106ae010c00a80231a7a350469d807d0732068c6a24023808a002400b8047029e1a6403489c103220d5c0ad8043004601f426581a300c901a60048017008e053c0ad804500861a640cb806900e601fc2658d9280ff1a640048017008e053c02281970086611c03486590cba07e44ec4073802a34f46a0826f000501a632c89c2808f011402180170012005434c86590cba09249ff80af303a011c121846900d1011602180170012005434c86590cba055412490ff00e24ffc022829700d2081c14085f7090501a600a8699052e196c32c8d3d1a82351c001859f04de2b12021c0170012010c0d7815500d201fc004805d0cb6197415b85d100e626945a18bab01b204dc386958a80ff020c00b807f22621fec385860521860dec004804302aa005432d86950cb2197415b92610112025404d82151a9a1cc407b409580121f1404a409b872e00546e188071a6d02560048155035e017400a865b0c8a190c34a865908b6114c319955907de04dc17e40898012055415b8249002a191432186951b261f1422d84530c6655640af40838c0a005c03f90c30012010c1248155001a43fc03893ff008a090c0cd85eb0bc6020c6c98d8b047210d46c84083802a020c6dd8d591a82365c1ee82f881070a74041918f1a49020e0e9985323621d448bf8d2f099e000a03fc069002e0024021815500e71434004865b0c86197432382b70ba249849d6851b144e4cdc8b0800c80d3067c0214065802a37746e183991afd010e0328043002e002400a82b7035601bc177406580ca010c2a886050cb6003426586cf0bd617a419d861519dd019600b800900ca0034034815b029e146c6a64069801a002400a86990cba4ffc12480af008e35040018d3d048634fc2f5840080cb019400b800900d2050c0a794cc80d3010c0d58017002a0adc17740658086154400b860500121974286845b02b61b3c032940301820152032c0150d2a18cc32d865d1a82352c31080aa80ab005c00480150c8619240d592cf05dd01460a78d4c808f002432e814f01e1010e03680170012005434c86950cba15fc2be845b02b63ae4124824327fe0254bd88297090617dc140873b1a82351c69e8d3f0006167c0704017802e01b201dc0090cb660d200bc0090cb600ec6e88017001a10d42148dcb306a373200bc41d002a36dc01d8dd10162005c004865b0cb21884021845308b237346e58489066a128c00287ab047a465c6c382b90b3e16ac0de8cec808760ec01dc4a70012005c00686990d2a00ec6e58205008a435407a811d1b9a10b46e991e7045610cca058d748077196400b865b0c4a16ac004800d002a1a6434a865d084610e46e68dd30b92479c002824f2cce10cc29481450076434c1a68d5b077e010c14180b51f5a36b200bc4ab002d009e23d9864804b19640f240239b26132c69e4009801204040048017802a6192004c025004e005c04180090046052c0ac86211a96132c6f84023802e0224006800900da1a5491340098106009c00b80510112003401280090046011c310865b0c8a1a5432c8d7d025618741f780752b920adc077959325b6430c4d240478046020c0138017004a196c32e80470c42352c078874d04e9008e04180510112009400480170cb219740328da30046352c0788069030e) (ReplayFast.packedGroup 6 0x279447c9611059a1d643ae82b113ed01ce02989ce80d305ac44940659922062c64a405587160b543b887750fea1da4407913124b614347098551207a3242013c30d0616009c505405180a62c02013c027061a0c2c526404180a62d0a013c30d0616014c020868300ca0154156806900e6009c10f80750c0a185475381f100a20c24006407581da18b2013c2cd055a18641c2866716ca3ea430280ad0c5a009c35888c880e70c34185804100a6019402a82ad167a03b49e14069870a0a7c14d8b65059a1ba202ac6670022596c30287830fea0154aa7800c80cb0c3418580530082199c03280112cb61e043c1877f0eb61fd43b490b900e6182c4e983850cce0b34abb91232b6a0e24a3c83a703a6048c01c80b500d101ce186830b00a6004a034ce5d0bfd0196186830b00ca01a415a89be80d30c341858a4880cb014c186830b00260c34133830b00820e14333861d257a2024405876f0ed240844fd40558efe42fc186830b0ed612f465a404180da16ac1c286670d06014c02a80112cb618143c187690bc616cc00695b50ed6010202ac0550bc6003202ac2ad0bbe0c3418591fd1491014697d830b0bc6291a023c05315c100ee3308381059e00ec17480458eb21d6c85f878122521a8a01dc4cb291100862f5800d0bbe19840108c430b22009410f87e12b9249f461187710eea1fd43b4880f1c261a12012d5b516ca1d9c30282aa8043177c01087e12b6a2d943b4861d2275008693e97d30eea187440792bc80272a0c341837f17fa0f640128ba70d060dfc6228a830cc2004ca0c8021071d004e3418a83188a0dfc5fe8ba707b2004c46c8661055e0acc0138021257a540c40482690425008610f8683150631141bf8bfd174e004c6738591075218144c38021194a1d6428a917127e5009e5b286bd093218443e585608027198434181e100460ab4159802700764b4400995b4804b2e9c46c8c45004a0784021c043004704e41cd85b30045010e3308683055a009c14c803b16ca3ea435e8499007f02b427e403b843e16cc18481f12a05009e341927d2d261dc40f887692b6e0c22012c66119ce1644012802724fa22fc88f87710eea1dbc3b4880f0f0256d41c486a32286384c1ce829b024602d424c8576804f09642fe86052a061d4c5b240258cc2506416597d3283612640ea874280471e0c3b495b480430dfc6528ba707b20e9a00bc44d2cd500562f085eb04f1002632386590c86002400b80210a1a008c037802508a255cc01380230012009400b84512ae6005434a862d00de008432c80d12c3a367c1218dd70c3a36da012c023001201bc01080170c8a1a5432c865d004a03c401d95cf008e564a01dc0230012005c00a86950c6201bc010865b0cb205f4010850d307500960048023004a1074010850d002e005426587931a9e351c24e8249048634f4a208d3e804b00240118017089a55cc010850d0c861964323806f004a009e28384cb07ce353c6a4980f00a10096004802300de005c2269573002a1a54316845700421964068961d1b3e090c0524023804a008c00b80090cb6191432186590c4a090c2e74023801a0084011842d1b99008e0068021007610e46e54021802e005434a862d0042005c004865b0c8a190c32c8023004e01bc1f38dd31a9a090c0794027801200fc1248026807f005c00484532ae6051432d86990d2a19641f783e70865009e00b800908a655cc22c845b028a005432d865907de090c1f38d9f093a34f43778d468047008400b80090cb6196401181450a7e13ccab986248047005c004865b0c8a190c32c80268043005c004865b0c8a190c32c802300420094013c6250b9e090c6e94025802e00544ed4021802e005434a862d0042008c012819f1afd009600b80231bee00546e1841d1ac6015c00480ad004a11442ce8df0804b00546e180171bee19646f49573092e16c4bed8279037a3692011c021002e002400a865b0d2a1964011862d2ae60094013841d08b201dc03685250ad20bf402280550c3a00fc0218d7880ab005432d86591ab236f417880518b6209e201fc045001200fc6ad8d5f1ac2090c19a8d54807f196432d82fd05e200fc13c85b11bbd011600b8009002a371c6f98dd71bd602c424482432fb636a2021c0091afa35ec6ba8489078216c412482951c1d00fe02b861d053e02b417d8de7091a17d2013c0172ae6005434a862d0cb6196431240258aca4ae2011c0210012114c01294b530060b12010c0170012191432c80210046009c01f845b043a14fc1218987012d00fe01380090042190c3238d630a0a37d401f84510bf100fe00b8df71bd255cc01f40278046005c00a86950c5a0084004811d02b605540a780271bee370c6b18df51afe15f405a829f093243442bb84dd1dd5008e004804500de011402180210012008c0b08017002a1a54316865b0c8a190c32c86250b9a08dc2e74045802e005434a862d0042002432d86990cb2374c6ad845b23ce08ac21b8433023e35d2021c00902a2374a011c1571ba500860118043002e002432286430d2a1964022802128fa014420885cf0b8615042bf8235048606fc0a6405180764d3c23e4045802e0054004841d08a636f46f58d5f1bce0dac30e829f00ae17d2021c023002e005434a86310c86191c6fb8dc31ac614142bc8df51be237a414f849900ae))) (q (ReplayFast.packedGroup 6 0x178c59e40218aba05e4105401180da008c0068085002201a40c58c3300421784618402180421ab4008808500ca25840128b6700460034818805326be143457e9659183e0b3406c84a080d30214008806918660084042801100f213dc6164079804a00440428b6700a62bf4166837512c201e460f94150ece0ac45de4079810a0044010935f185901a60088085185e008c045405ba1c20032011d75f004201b429888932c821ab4011932f002230c42ec8c32804700440108069185d00460298065004601f40108011165201b4356807f00b6008c03e8b1b096601e4006804f0a2e009456e80fd0ce60044594818b165a2cac1fd837509c646f4a2c407f8042008c0088b2903162cb403686ad00f2003481885e1165501f6010935f00462c9a03cc02100ce008c0088b2900ca3da40118b1b004a2b740088b290042062c596804f01fa144c03686ad00fe1f7c2988a63048a1034b09401180a6008c008802515b9004602980110042008c59685d9165601b4b20808a802301b41ba866d1d9e526430282ad002101d61a4806c8047008c032c4e9004101562f0800c8047008403686ad012a00940509641001a008c03c807d26be01d2011c02100da1ab402a809500460dd41c280d92c2212a43ad808300b21e04293831d07360ad403240a180da0254012802306ea028403e8b930cd2181c3558b5481430084356805501b202541ba961109521d643ad808300b242fc3c08527063a542c314860700c90256011837500aa00840fc806d0d5a0294054956f001a14c405095e1012902a6010802303f20154b2080a8814b008401181f900aa029429880a9aade0032052c055004607e401086ad2ade003425693352ca102860419540812b166c9184079804a2e42039c2cd070a1b22011c06d06ea01cc0118a75109a0154010935f07222a9a039c00900421ab4866807280eb10740108bf3206a17845c9405586ea0154487802100da5454031807503f20b2c15682b5131e12ac9cd407580aa243c012898d00f224ec0c581f10d96263a02ac07306ee0dd416d8062808702b42d3402580da008e39e802186ea0084042807500e602840528feb185e2e441c28025197e178c00680531652008c65a82ad23f9009603a80a5010a0284012826700e600847f58b9117ce0b5461783852e1e1854971859104b2431c1b180552e090096052802517ce5a4402140258086029405480252d220252054c0a5010a5a446174043814a00840398feb155d009605080a5004a5a445c84025810a028401280a900ea178c0068381059e029401086192d22230402140a9814a2ac4b488cbe804b0e0416780a500ea028401085ab2e1e0964b5596930eea1dbc0f8880f0f024beca1592bd239e5be45c884990b7e0092052c075019a028615b8074812b014c594402180ea0adc01080951982033403a402180ea02540298085056e17942ef8c2f17222ca41ba8cbf0cce0b341c2859100422abc15a95a1071e00443c1877f043e18143fa8769217e261c3428e131921008603a82b7012a17945c88053165202146178375070a0b34133802117cd02560428075012a026c619409580ea025405082b71729028603a809b8bd60266baf800c812b0dd40298095165a0ed43b8880b2a161814bbd82592fde2faa04ac38500ea199cb4880530bbe02541968a6316565684008943d0f0218140f88338812b5a4402982b514c60ed4405861d2a1502160368009229a01ca03ac085199a01d40c58cc280eb00240428ccd00e65ce45f68085199a0dd461a838100da1ac403a8ab500a62cbc16781f90d920b2c8dc81af055a1d647ff91bb278642fc2a8830680eb2fb41ba838100e6065403a4085810a330c97d8009010a330c03983752d222ad45f6806d229a07c40298099165d02165f680850117179c0064085810a1dbc3ad8095156a014c59782cf276a01cc04583752a8a538c12c96ab18690256042875b00a62cbc16781a505cd02161ba85e700a600345978085156a06945f68095013330d404bc2b5059502560048073229a32ea042c053165e0dd40398377011602141499545055a0b040f88c3505962fb2042c5e7001a03a44048bed06ea186403980850c0a17dc1d596bb2eaa2e5c224867d046a490a042c053165e01cc8158b9706e632ec0428c3480eb014c597407380ea01cc51c4083870a1d643ad90bf0f0252fc9b0839c80e701b4817807311f101de1ef800c80eb0adc03b407380e6036404180751d2a28cc28f8c8f0ba9020e03a82b7061501f65c8818b172901d60418a3900fa0dd4006806d00ea014c4e78a071376025451b81172a8e44cc51989e505be289204ac07d06ea00340369641146a19a403a8a070c0e0ad400889e5011319e4b1f408380fa00340368a392c82302c03f8a371466176451a407f8a621ab4108934680fb01f402989cf14723a5429086850fe61ecc03f80d90baa44fc0f8863f09a20f7ca1e8a3280ff28d403e85e3147101f603e8a3500fe28cc0c585e1146d01fe03e85dd146901f603e806d0d5a40c203ec06d0a4e289403980d900fa20cc16e89e5063a0dd203ec075140d01e697d898c80eb01d403c82b7147101e61a1807580ee01d451c407780ee0dd402989cf13ca0ed43b8880b00f227da03bc30b146501d603a889300da149c5124075912601b429a837500e6) (q (ReplayFast.packedGroup 6 0x2b414f8068804701b40118013007604444658117004a00342f589ec8047004c01d8111004607c401380928077004c01d811701260adc97d81f1008e026403e809b16de02f45c48511242d02f697d81f10cc2320c15b8117128607242c5813b0a5202f4006851b242d02f6ac183510fa9026e97d81f1004d026654a8a7d10a63a9c19680732c06126414f803e80fb011c049801325f607c401d82b7022e283c4f6883f1d4e0cb4bc3913d2c06126414f82b309ae169a023c09b002500ee0098093056e008c0f8803b004e2d8201dc03b00260adc0118217041207c4049805323721d8c3fe80470d0a040492980bd0bd6195449a81e70019011e009851b013100ee00982b7004607c40498117176a009e1eb87630ffa553c04c4025aebe004a011cf69008d004e15b80930d4e030c03e8013004a147c03180ff127d004e03e82b70186008c036802701261a9cc48801316b22e9c01d8b6a8027009c03682b70046624403e82b70d4e030c0298027002600440668261178101f615b86a70186008c0368027012601f45d58c49312233bc06680108187009c05b806c804f01b40618027056e024c3538f2b13d1009e09f80d3056e1a9c4f48023004e01be03785331d99030e036813f0a36003406186a729aa009c07b89e900de1434029834501ba044a07bc0f7027d030e28d800d027e050c037850d0d4e1a0c06180f72e7a059c5cd8357004d050e28d800d027e5354013851b001a14443538a292e7a27a209fc0930d4e293447e866124d1024e02981430126026c353804100a604fc57841438d4e01b408b804100a62bc408b813f80a61a9c07f82b715c104e62ad97150a4a06642bd4137890213b423e4121815201b2084c5490021040615b835481ff098400840cd819a0e142ef810101fe05a409091430aa2152c32881090c0a04dc12c85fc826f1874be941218cce2024405880f0ede1da43c295a12041042616a83850bbe199c35186ab16ca20243f094da820301b406686190cce17942f5800d2e7611c41f584a721ae429cb5d865704b650c207fc08f236e1dbc3c0861d239d033618680cd061a03fc03686672e760834472820f0ee21fd434296c30a165af207fc0cd08e23004b48975f2dee011a07bc1c300d901ee03d8cc281eb4a949d9407b94963fdc6788ca717fe19ac07a8c4700a62d041c082cf01ee1a94404880f0ede1e141b2839d035e01ea07bc05316820b3c07a8c470702154407b876f06ca05a4238854c81ef154c07a8c47070219ac0298b4111ba1e04404839d07361a8c056829f0b8e02748ba80f701b213ea07bc05316820b3c07a8c47070219ac0b691d3096e22fc1fc82e881eb335c1b886b5092503ce3cb801080f72ffc3ad910500f603644d1407b97fe1d6c88291d301a605a474d870f0e36063c03d811d01e633b4036971519e206d465380ad1ffe154482740f3958a1d1cb1b92fe81df0d4c3b040859faa31542c5808481cf14d429893f705ea24e2072c91305ea245a040c0e7184e020461180e501de00342ee825d0b8903be0f7806c81cf01b4072902f12be039435680e7001a014c57d8081184655bc0fc8a0501422a3a073c0811846039403696410bb21712040c0e50316162c03695150022020428440e5940a03940068c2901ce308c2c785eb184d039e61480e50bd20032072cc2901ca1a9c61140e5985203944af8cf500d9039615b80cd1846014c57d95a325f607c464140e3ac821712004c0091f99038600488ac81a3002434d40bd8012231205bc009229902c600483a0815f00247ab40ab80123d42054c0092665029600497b6814300248664095801251ba042c0092d3101fe004946280f300248814065801215aa028c0d9139101263398316808f4bec011c0cd0046003402380530092009c4f440498092312428d8a83100a430c2a88605289a0042024c11d009221945708b43070a146caa79301100a430c3fe84990f0a596c056829f0b8d0126024811d0a362a0c03287f30fe21ff43ad876f0eba1e149f9952500720b94b6d839d073602b433395b528f20a6c0718c01216601a4402404984ce0ddc541851b00ca1fcc3f887fd0eb61dbc85f875d0f0a4fcc1cd81f1055a0a3c12c927d16b2223c6008623054656d440282250be1011e011800d0a3600940208023001a146c01280470046003428d80250d0601943fe87850fe242fc02480512cb65464a5f81af0aa2014c0368a67056a3ffc1bf40518046003428d802500a10126011800d0a3600940288023004e003428d80650ffa1e143f890bf2cb6542ca8c94bf055a18140d7855124ba0124008402580fa1984012826700f201943fe87850fe21d7485f893f103e52044b294bf054656d4b2d829b0be1009603e80650ffa1e143f890bf004a24fc40f948112262594a5f839b21864c0415982af00d312642e340258cc201e2011c00d01ce008c012806880fb2eac80089a480d30024350851b00ca1fcc3ad84f900d101e603287f30eb64504b088b5880d34fdc89189e880cb44c470d402580ca1a84012806d02c6472a012c02500f201a43508a4d228e27ea034c6a1004a00342a880690bd62922034c065058e01a203cc6a1004a27a2034c4710a9a068c11740658c9e009600486a12c5200342f5914d19a9008e07380230d4200342f58b3e8047039c350800d208a) (ReplayFast.packedGroup 6 0xdc01597ac806f01bc009802b2102073c35693cd0d1e19d420c9077028e040473695fb20e100ae03780130052014c0158f25010e027c0e793cd006e10640ae9076813f027c8388113007639b204fc08700563c943e28e6d005a1f147368029033e05bc76e847902fe0042043c01300da1ab401b857f26a641dc04395fb02f1021e009806d006e1ab42bf935300b600ee9ff8484806f004c9e6815a8057004c015805301e200dc33a868d0d5a14ec273803b20e2044c7368485010e01c201dcc551ec6031408a40378056014ca8b8414805741dcba88178805300a4736802b013e00dc92380c2806f00dc7db802b007600a472f810d014615a40cc80108147027c015803b0052397c086811d0a75027e00980290076397c029811d2a2e19dc0158e6d02260214838403ba82e00de0158053005239b408e81310256498c8408f250216016c2799517082500ae0378013005239b408e87df005600dc0e7819b1ef2397c09481872102112c24240378026014c0148e6d023a3edc095926301f63c940d0954b018203c434b95f68057004c3ef802b00de014c0148e6d023a073c0788fb702563c92015c02908ca11840298e6d00563de4085941d1e4900ae0148e6d01f2049472f8fb7030e3b7404f802b067900a60098047005200dc0b38f25023a5d4201bc013006e13c4009803b008f1f7c036403b8026047401b853b064e4caa01bc05300523edc08e9081024e04b47bc8f250182500a014c0290332067c3ca80268053004c08e80290d5a4f343ef819b2ea201c4afd8f791e4a007c8388123210204e483b8155082d00a6009806f023a073c0cd819f033a3de484190690052061c9ff8f250d22048c840845320ee13742364029802604740cf908303363de476e803b005200dc01a807120e23f943488459089a08f484090ef20ee001426b85b50b8900ee76e819b1ef2015c0ce9069033e420c0cc8f9d008e001411e82411fca411c051816b247a00ec14e8717224e1b74842902d0c32158c30b85c90bee4292023c013033a41a40cf908303363de4187804723d24204877812309ae185c7929685021a1a445c6404783363de408e819d20d20c3c15381991f3a02ec0cf90830f8a41c40828fe5048e4e1c0518453008e41da082c30f0b321b141df83c10e6641dc87d84530826134c08240fb8026017408e8053026204ac93190811e4a042c06097a510fa14ac07d41b98236004a0dbc1ef00250696923841307a204220d1c2dd0025065e16782cd16c105c64d285d9135d01be036801302e201ba0c8c1792cd606420cac19513420bdc4d34195811619fa0c9c11302723a1a08cc143023206b473f41919cd6030e0bc80c28313241c0fc893e8307004c33a86c08187050c83b4093896619ac36140138126004a032d69106ee031cb5d84a701860192049c06d0126030c0a94181818e120209bc0c70b224b8c300860504b21ce2054c2590b2203ca032c0c702a602a4032813682fb031c7ed417b879642a20bcc13f035a39b20bbc093004d05d6166866d1f5105ce70580f71e79045e705813f1e7104367bc90810252049c73690ff1f6d03ee8388e6d029241da05bc0c7019102a603c80a9019102c61b4802680df0d64037919f016238f2037c8930a4e06e4b05835900a601bc078809b81363c84b358f23027e57ec702409b82721064791406f81f601ba028c38b00a101be05b8053021a073404d960b06b601bc0ba410d80a602dc0b9960b1126149c0b8835b03c604342018051022e0e2c02783b31d1e5b34405876920a2273208bc0b702e605c403781171ffe014cb05835b02eb015449c4117859e05cc449852700de582c2a88053016e05c40f1850d06b619a406c815d11ee5da425987bd0f821fa4406858529fa4fdc08b893882e702dc009406f80a602dc06981b900de026a067c0cf223105c629a889280a30144031416d82da3f1409f8e3482db06b40a18e328283050c0d6814082d73b74823826f1fc9059e7bc811f1f6d058eb16880a82c3014c581415f927e0bdc4a0415b8a7e1ab40aac53f116a1a320a9c0c70021053e20e83e08133107404c400d87ea00320a6c3f70019052e20f800c829310940064147885e003202fc05f0019050e221800c827f10c4006413b885a003209cc4230019044e21e800c8223147400641018842003207fc439001903de222800c81d3145c00640dd87f60032008c54d002103262a78010818f11c400840c382ea004205ec543002102a6239801081271574008407d8a8a004203cc4bf002101a62608010808f125428c403b806a0322010c0570bfd00561c282d8802702a40498015002603a405e8047007601b40348261018601e403e838100420b3c238805326fe586430282592d3a22fcb8d855101361954a939548815301b41d7803b80a601b401d8093015203ec1bc403b8042005400980c703f2011c05e806d00d20984061810d012e01f2010c0530075005605e806d022e024c00a95830b1204ec01086f8802b01b405e8015094e04e47b482110e55005600a800c819b076c006408d8ce6023203dc1770021004e009807a818f004c4e140c38026031a05ec0131471026e009981c8133004c29140938026295203ec013142101a600989fe808f004c52c403b80262762013c54b0021008eb4480108027008cb488012804b)))) (q (q (ReplayFast.packedGroup 6 0x1bc040410b80de226a084c06f114104160378c44820701bc61c410180de073a07fc06f12c903ee03788f281f301bc4b440f780de25b2071c06f1605032e0378b04819301bc58040c580de2c22061c06f12cd03060378b6c817b01bc56b40bb80de2daa05ac06f16dd02c63468012815f01bc54940a580de2422051c06f1529027e0378b72813301bc627408780de2292035c6890025019e0378b4e80c301bc5e2403d80de2f0a00bc01326be038a007c01300ce01b4009800700c2090c78a806b0a62590479e800f1e7216d42e284d909aa3bcc0d48f3e801f004c030806b2c82001c1248f0f25e6005c79d8f370b3e0f0c01e800f0e5e1e2c0a7400f802601840359641000e090c78a82491e1e1ab4007944f1e8218cc30b406b8026001c1218f1504923c3c0e9800f1e3a0a6c1ae93ff000601acc2a91650b56106479c406b806a09bc39791b10e4e1d440ff808b22fd01860098e0b00c2004c08d8172801f004c003824b001e1ab49af806b02e640c482b406b8026001c007935f0496382c030c531022e044c8fb8f36801f004c003823f1e2a091478781d304960d7402980610da21b5c8bd91730f86003c269806b1de6040c798819d0876013cbe684fb00c501ae04384d31c16066c2798f3d02e601ac04c400f802601bc003823f1e2a091478780610da245cca278f410146092c705834706ba02940d481a71e7e3cc4007809f09221a1c06585f31e750296779801300de001c11f8f15048a3c3c0e980610da245cc0818f31068e0e52030c0610147001c11f8f15048a3c3c1258e0b014e3c140cd819d03323bcc7988efd0d8a0f5439740618026001c11f8f15048a3c3c0e9824b1c1600bc1ae936304e201840b981170a763cdc27984d3078e3bcc21d819d033210547988efd0b560a9c738409f80de3cf40cd81a9034e01ac2bd8e3b1e61021e00981170a561192042c013070a061490c407d802609243044079802608fc122823080eb0d74009406b826204bc782401980a60064036403780261ab4957402b80de4d6c575401980de004c0158007068e006456a8ad68057004c037800700320e141a38aea8053004c35681a9033615fa010d35f00250066009935f0026001c1ae804f068e006408880370042003401c8f8100d601ec01580290ad23f04092811f1cf6500c798402980261ab42bf81090052491c848402b80261ab432a807d005501ae009800706ba0d1c02780190222008400680391f021ab47cf97cb0e321e94035865500ea00ae015857e80eb01e405e8413212a48a4848406b8026001c1ae8347009e00640888021001a00e47c08687004e03242b492471f82424408f81391e62422c023d517010900e6009834706ba06840d480b0806f004c003835d009e0064088834701e200dc84c8f3d034e011c7c440378026001c1ae80f10032013c1a38037034e067421d824b27fe092412180712bf6007c2098039008e3cdc09c8f38808f013c4a2840280733dbc75a8f591ebe3e140e98077040500de009800706ba03c402783471e62100c4e680fd1f0206841b481768057004c0149091000e1a1c0574029827204fc84587c51cf500860098007068e003484c40198026001c1ae804f068e1ab42989031081a415c121800d21323e0480d85130246171479885b52a2e106c848400d80de0e52004c96f0025001e00980470026001c03a802a800f01bc00c8005005600dc014814502a2055c7bc8f251f6e001c2d5873722c5001e0098037005600a40a28f7902ae3edc004904700420064002852f001a106483e9077091e16d4204806b000d00a6004801904a900260098019001200ac01b852f048e39b4061811320e259ac1e381832ae9008601b802b0bae02b40ab8fb6800f0064002829b006e00ac01485750a6e001ca6885bb028a39b200cc013001200ac01b852f047a39b4061811323ee41c2004c01300120634aad809f002600dc0158087028a3de40a88f25016a3f9401c8009031a00a400281d3001a41f40108013006e00ac004818d01750026004821f04a6028c83e8fe50012074c01b802b005205140a88f791e4a00e405a8019004341dc1e282f9004241a4035c4dd0356420a00cc06f014a00dc01581451ef2054479280b51fca00e403580a320fa00240e98059018250f491c90710592167c1e1826700310306009802b006e02ee2978418814b111c00440a3802600ac01b852f248e002410f80a5001b004c01580370a5e491c83b8179014616d40a2815102ae3b742e28f791e4a3edc0a6800d04410296009867507f9002600280130056021c05d8675046a014c0529071027241dc00485c2814b004c0158675046a01ac02980a5284d02ee00980870482411c01b802b02ae3edc0a28f7902a23c9402b8fe50a5e027c186923b0dfe1c0436f91a71dba028c83e80bb002e41dc24784050c2e421205dc47d0147004c01580370a5e11e49239071027241da04fc013005600dc297841920ee04e44e29070810f004c736802b006e14bc0618113083241c4a1e923900960d3201bc01321de00dc84080872cd603fc8384087802641840154037810e4202015c02b210200dc043c13b20ed00de0098087006e00ac029809f1cda4ffc20c93a30d2e172c281409f805603dc8404087802600ac877403780a600a4027803701e2537479240378026) (q (ReplayFast.packedGroup 6 0x9e00080270b0a0b3430386690c0a07040a7808109661fa43b3804902f200cc0524027800255043af87590fa6198cab540018b660002005d34f082a0f4c2fd4001807e009c30280010c0e041401980ff01da18b402d806b00a218ac005860d0c1e16ac2d885ad00b207dc0f9806100be026e0408091804201b202fc2cd0cd216ac269804908321d9c6ff87e900be12d425b859680c304143b5810280b30b341738e391f961d6486d875d1f920124089814f010100fe013860703161814bbd8259136e1d648d497ef00c1009e01389b7059a1d6488a875d221a19a4307860d000201642db8223007e5bfc1c2878310160e741cd94bf05660b340489123013a1d62048c11f0b8d00fe1c282cd0ece1b343b4875b0fd2203c3c183d7224602e4a5f839b03ee0acc2c685970f9212d42aa4027870a000416686070c0a009c8868769007e1e0c5fe839b01da4b62013c385059a183430786690b6e009c3b8876f222a1da43c096ff073a44b404840278cd2183c306800100b216dc05180330136018cbf7802704d2506a04dc6690c1e183400080590b6e028c10f830d001a0e1413382cd0c0e181404d94bf004e2ff405580ed25b203d2013c551059a46dca4e81690f021fa42588026815716ac5fe8bdb029e0c0c7d540a3859a0b9cbc396032aee1d64159809d8d86136c2d34091870a0b343b887750ede44543ec880f0f02448c05c94bf073a0a941cd403f8ece1da43ad876f0f06101a000c6070c0a000401f810502f202ba01fc18b2d22028a005c1090316042a000c2cd0c0e183c3348385007e015c000800b012251e4bc3876903fe1e0c39482d3073500fe3038385059a1834307803f0b66443201fc7690f060e7401f839a81370b34404880b101e1d6c3b4878505d25d84b7f40058156001203ec07d000901e603c8004807300e4002409583d20012044c13d000901d6121800480e3045c002406b8496001202dc23f000901461228004809b0924002401b88c2006a016c005009a07240ac806b021a014408081bd02ce049c2b481a502ee016c2c880d1005a060202ec00f009706b40a18e08805b00b4025828506f9016e002810d03920564028810102ce06f40938569034a006c121928480a306fc036404d8b1256f400281c900d601b4093803b97e606ea019c075000900b604a9206804b089414f8b64803f161400f81f503f602b401281f9070a0b34336802d00b251e41dd8767098e1fa2016c0ad059a13f404e94590e42202440581b50eb61da4b344025859a19b424c950b1012202c3ad87e90ed2448cb7f811f017e3bea00fc585070a0b343369603297e1af488c93a128fe07d40fc81fb10120894056875b224644b405f8751237d007603996032f0e3a9cabb80570049006e08c8160800b00140c6806c800b00140d081a902a5004606c8ae2800f03b4c2c890c800b01b400d8145026204b420c81310252014c003801d002205140968005003e00cc0ae8e6b20ca00b40ce946d1f6900ce02981310252001c078873f033a495a00fc005003a00440038131028a04a409680531eee3dcc0ae819d0e7d0016098812900a6001c00e835b002204b401980050b6a04c4094812d003e3dda019d3ff00a642d411e824105fe0a4439d401fa7fe419476d8033033a3ed408f84a4803b014c0988129000e03c40a2812d013500460298131000e04a40788145025a026c0f180510805001e0068011003604c4094812d028a001c00e801f013606442b9816f1cce3dcca308fb2803f04c40948053032215940118c54803b04c40038011032215cc2b2814500a6008c31740118036051409880070252046c0298011003a02c432580650b46007c78095fd009a3eba00fc131025a016c2558131025a04a40ca401d825a046c95b9328802304c42b98569000e0514096801d02fe016c9238010803b04c42b98007028a04b47a3805a800f04c409681292bf6001a00dc131028a04a4096815a800f04c4094812d028a046c006803b00e2055400d801f082e059400e8007029603ac044906e803b04c4094812d00e2007c0a2811b02aa105c00e8eb9048e090400693ff00a615cc44580a1228a05ac72481731fc63b64961902904da245201dc00d026204a409693ff00ba0514029803b0aca15cc8f3888b00e24e1c1bb801f082602cc0c392a3011204c4094812d1eea41d426e81cc8167051409881291ee63d3c961906d0166419201dc131025204b401d414ba0c6052c832419182620514094812d023605540c841d18aa2073e08d857c839b41bcafd8e6a826304c403641cb80564d5c06241c9821a048c0e2c11b00d9064e086812282ef04342ca416183263a0409f909e81573d8c17980aa811301dc0bb406f80de0582009c0890025039e073801281d701bc07541c384ba004a0e0c06f09e906f60378740837740d400941ab879e004a0cfc28b002506660379480831b0c9c009418780de11b20c2c06f1401060e345801282f33dc400940d581aa004a0bbc06f150505ce03787e282df01bc143416b80de1bb20b3d63f0025055eb1e801282a35904009414fa266004a0a6d1810025051ea8a8012828b4f34009413ba492004a098c693002504be0378378825b14c400941298a6a004a093c5270025048e88e801282371ab400941178d0e004a08ac6790025043633a80128103) (ReplayFast.packedGroup 6 0x3c0018091033606bc7c180fd00322c945919219002d003e03681570013000c186800100da046c0108111001e004407e8013169a0024067810d0aa2008a009c01100da0084088800f0006000401a8039018a03f4088830d15ee003416a8f8301ea01c431080131f0100d6001801101fa01b40108111001e046c1868001019e07442a88071004700e42bf8013823a003401f8f491efe04ac09c8e1721aa3df2008c06d00420444007800101a62c8c02a80390b8a02040458b1f00fa1df403c82d1056a2982007c06d0042000c0168009001e01545a4400f800601b4010802d001206bc007800b00de17141b08af2801f00b40d780552c8a01ba004cb4d168a2c8c00580dd01fa058c9c5400380da000401080030346296c5728ae9017a2b6c15a94190c0a002c008810d04f5000e000811d023602840d18402800301b40d180530002072c0068009023a008403280f1000601d404a8e070372043409f80e11e5d000e00481a3001a014c00081cb023a01940788003009a381c010814703720a3409f834d1e5d000e0d180530002072c08e800900ca03c40068f13001e3c6c1338f0d04a2074c0a3801300060a149ff815118ce059a009c03503fa48f2007c1a300a600040e5800d0012099c08e806b00b60144036811b00ca03c47868e071e264e543928727236645cc36981d7289e394478c8f35001e09f403f81930c2d0026004800100a62bd4000800900a6068c06f801301222c8a009c2d5019612cc0bd808d04b2160c079400980a600240098001006e03245338b43056a01b40b38023022a071c57040378bb201b4011c167025a054408a8b4901c62b8c00fc4a7006d0026009805303460004045804101922b84533866d070a0ad4a0c81c700da181459e80210011006602981a3017a03f4040401380a65d7c08e81a30002004c00f806d0236008400c8a6b164a2ba415a80fd25f6008c01d8051001e02247b7401980da008408d811d003200ee24d92a325f600ec026869d019a012c038804680330004036802102360064011d2a30b1600ec1f4401f80da0004009811b0042015401d80e2802701b40108001023a008c096801300a6037c5a6801f0195008e0108001023a014c5a68b2301962bd408884b30702068c572800d01fa58d416a808d007215444eb85831de2008c64c40018346017c022806d000202d401080810cd6144c2598067220a1d643b0975d0f6e160c26883db0b4602ec2ec807702a20302022c06d010e020c02f8001008a068c4da806113b900e608d8039081901160d1805f01060114030809100022d4c28980010122011408d8b530966034404e80c700b22d640fc807703d5011604380830122017c00081a314e619ac5368381008902760df8156810f046c05080910002021c0d189e2810f020c02f8001034619ac4ee8185008b011488240838122017c00081a3171219ac2598b5d07b24414a0a8759101246a4197975c80c34e44abf405f81220004030805f000201b408d81a3010627c40508a81056a53bc5b04083800201b40418513034627c40d7811b02ae022c5d586f90076065c5d89415004619bc06e846e810700040d18b8c80c3068c5da405f8002068c04f4001859a000402f80870122020407e86730966144ca0a87090ece1ef409981352766012427084e3014e0a9c24a85670f9a155a02fc05f0eb2584202fc66d00020b343ae911700be01b40108081012603f49d9804909665054270838d03b2138c38485530b7204cc09a80a70a8d017e00085130135000689187590eb61d743c0800100be448c3ac80010a26044403684c30042059c00b956b0c9656f4654405fadfe0e1418d4001a2461d6c3c087610f6e1d643ae82cd061a01b408d80210002134431b84b328f2010c5178cb301422aac15a81870735010e891875b0f021d6485f84a9297e542c1c2849905520e6c021839c800301b401091230eb242fc3b182cd07b613140308071025a01dc041805f095219b4a85821f0c82181400085830b9e171202fc06d004232cc654805f0b520ad45f181f12aad020e3b0870b0eb2445c07e867309c6052409a406180da046c89187610e161d6488b875d059a020c091810d0c96197c03080fd29564ecc02484e3026604d41c1849503621aea030c06d004217142d1956b1951017e6549691155501669f592fa807f014c0704027804e012c21d402782da05041e6400b8c0a002c0a6800b0b5601b40b3864b02f9002e0d180010c0e002c01382f7174d009e01380010346181c00580df0c0a5dec97d825903e25a4c5ae400b8002068c302818b01da00cc2d580d50c5a002c035805b1bfe407c34f8fab034e06742d985b102be3d740928fa6804f000430381a3004e02d40c582f70175009e00086070c0a068c0a680b48003014c01380010c0e1814065814d004e000430380cb01da0c342d5860501aa18b4005805b203e1a7c0068faa804f024400080530066013c01383850c0e16ac302810f164601b407e80e901ba046c067962d0aa21e0c1ce81af039e15fc01c92b7012a18e2013c00100a6181c302803301220534036812d003f0c34027806d02362c8c07e83850a2610340068f82800316cc00082cd0c1e009c1c2910d02ea1d9c3b4875b0f060f5c00f839a804f000417b80010b0a0b34334802706261d9c3f484b30135))) (q (q (ReplayFast.packedGroup 5 0x60c01989890102002c75381f9000d003600080ed0306001400780170102004c076818303563282004c005000203b400181a30066003c00681830012005400b8ca90026020200bc0d90ce20b3425980fd282a1c243b387bd026a04cc9d9804909c6029c1ff856f0daa4d8c017803101de0baa00ac671059a269407f881f0332260400595972a162d9401284b31012202c40782232c561d6c3df87850b0e16e4891839d09be036c06b80ad0aa6165a004c2cd0002143400489a501fe06644c083a7132a1dfc85e40098012004c2898ca8801b0054088800c802b003c00282cd0006068c01989a501fe06640058ea72b2e542c5b281f1055a2024407821f0eb61e141289123073a4ffc06993f7035e063c0b4808f00c5003600780050006003400a8091195100560078005001a004c04d400d8ce20b3425980fd01ba505422e4005802a001400081a3000603b400b8b9a800b003c0d18003002a00cc49f80d9017600045d580ed0b5601b40108b85216212aca4c841901ba01c4006806b14de006c84880050095007628680ed216201b200ac00101da0bdc0c181ab00d9004e00594a4801f01b4019801501e2003c010804f0346000400c80131d9e12aca4c93bd0c0a00a40359247004e01740d781e32c8a100a00ac0210066013c0d18001031603b400c84ab21625264038806b01c206fc00a401980da06dc0004017825a42c200ac01b0afe00140d4802680270004009800301920bdc0e1806e802701b4062811b0066013c0d1812d0306000400c8009095a543c00681a900563e0a007c3af0001000e0c580018066014c0008003001e004c00a9691009e246c15a81a3128e323caab8062802b004c007800100a6013c00a81a3002e07c400e8907056a0b2c0314017a5f6000a00ad6910005004e000806d0042261425989af0cd6208c029804f001e000c0d18943059a007400a81f107621fa2008c06500d9003e000800301f61be4034807b016d000e036800f00060004029804f002e00444d2801300c6246c167817103f226ac0548272802f03fc2ec80c302a2022a009c11b06ee0bd4a7481668023000c0298001009e00444de806280230004029804f0006003c00880630346062404b890680230b341c2866d0022004c15a958f038e267c09b8062802703940a884a7025a021448a400f80060004029804f135e003c0d18942801f03e4007801186e6018a007c9a101f2245c0fc801c80070004029804f102203ec482890111fa01b401088f7034623c418e80e7003e0bd2000c0530006036400040038006068c0e540038002132c00140098a260202001c003061a0034004806d025a) (ReplayFast.packedGroup 3 0x7e4566400b80da0004002800d148e04ec01684ab1ffe0084a4c8129001601ac9fb8012801b00340004015863a010a006c06d001a0714255800521620084a4c8129083201ac1ad801381e20172006c02d027601b42558021293204a47ff806b01e2002c09081a9004e067c133812e801752d40834007800e00260e18000800f0014007803d0066068c1678099018603040b9866d01b2584427d83bb117e1d648ce875d0e5e0f5418a400580120bdc000801d00120014007800d0002001c2c282cd0066002c07b806d0126302c3ac95410149002e00384b30b0a002c259803324be06cc48d400b801658acb2a400781da)) (q (ReplayFast.packedGroup 2 0x29ec5ad81f905960ab4a4c8000802b00340078007059a0054b0195771d4e01ccbc383d709320a7c05680570eb215843ae87cb2512443200ac00f03f2001c006803300160044002800f109e2454009c0d900290036019800b001e00146758bb1135601dcb08811101b21d7c3b087d30f6e134431d80110b42) (ReplayFast.packedGroup 1 0x6402980030012068c019800f000e0014006800111aa267c0098ba48003001c006800b001e001400a806d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42618 : (runProg 6 (evenMask 217) (s42618,get4 s42618 0) p42618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,Z7561,(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4978 u14 14) u93 93) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,(R (R Z5576 u93 93) u127 127),Z1787,Z1787⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6721 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z4363,(R Z7759 u28 28),(R Z270 u38 38)⟩,⟨Z1107,(R Z5221 u127 127),Z1107,Z1107⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5697 u127 127),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R Z3069 u127 127),Z6858,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4748 u14 14),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1331,Z5346,Z1331,Z1331⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3425,(R Z7072 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z681,Z4870,Z681,Z681⟩,⟨Z1557,Z5452,Z1557,Z1557⟩,⟨(R Z2506 u110 110),Z6350,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3615,Z7260,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4027,Z7631,(R u65 Z31 65)⟩,⟨Z928,(R Z5000 u14 14),Z928,Z928⟩,⟨Z1820,(R Z5618 u48 48),Z1820,Z1820⟩,⟨(R u52 Z2897 52),Z6767,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4457,Z7799,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5255,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5801 u48 48) u127 127),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6893,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4787,Z548,Z548⟩,⟨Z1373,Z5385,Z1373,Z1373⟩,⟨Z2262,Z6034,Z2262,Z2262⟩,⟨Z3472,(R Z7129 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4891,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1634,(R Z5492 u48 48),Z1634,Z1634⟩,⟨(R (R Z2585 u54 54) u58 58),Z6426,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,(R Z7401 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4111 u14 14),Z7682,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z5039 u14 14) u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1836,(R (R Z5637 u48 48) u127 127),Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6800,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4625 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R (R Z5297 u48 48) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R Z5825 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩,⟨⟨Z577,Z4808,Z577,Z577⟩,⟨Z1426,Z5406,Z1426,Z1426⟩,⟨(R Z2294 u106 106),Z6126,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3524,Z7166,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z790 79),(R Z4932 u14 14),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u1 Z1663 1),(R Z5515 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6514,Z2652,Z2652⟩,⟨Z3722,Z7456,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4279,Z7729,(R Z162 u20 20)⟩,⟨(R Z1049 u53 53),Z5199,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1867 u116 116),Z5678,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3019 57),Z6831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z469,(R Z4691 u127 127),Z469,Z469⟩,⟨(R Z1282 u93 93),Z5321,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2212,(R Z5850 u48 48),Z2212,Z2212⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩,⟨⟨Z595,(R Z4830 u45 45),Z595,Z595⟩,⟨Z1461,(R (R Z5430 u93 93) u127 127),Z1461,Z1461⟩,⟨(R u79 Z2440 79),Z6214,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3569,Z7227,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),(R Z4954 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),(R Z5557 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2672 52),Z6610,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3824,Z7518,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R (R Z4984 u14 14) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,(R Z5584 u93 93),Z1791,Z1791⟩,⟨Z2832,Z6741,Z2832,Z2832⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4391 u45 45) u93 93),Z7769,(R u102 Z292 102)⟩,⟨Z1114,(R Z5229 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5705,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3116,Z6865,Z3116,Z3116⟩⟩,⟨⟨Z522,Z4771,Z522,Z522⟩,⟨Z1339,(R Z5351 u127 127),Z1339,Z1339⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩,⟨⟨Z690,(R Z4875 u127 127),Z690,Z690⟩,⟨Z1564,Z5478,Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6366,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7283,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,(R Z4059 u14 14),(R Z7643 u28 28),Z35⟩,⟨(R Z940 u20 20),(R Z5023 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1824 52),Z5623,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2924,Z6774,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z340 7),Z4479,Z7823,(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2068 102),(R Z5806 u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z3237 u61 61),Z6897,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z555,Z4793,Z555,Z555⟩,⟨Z1379,(R Z5391 u45 45),Z1379,Z1379⟩,⟨Z2275,Z6058,Z2275,Z2275⟩,⟨Z3491,(R Z7134 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4896,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨(R (R Z2612 u116 116) u118 118),Z6446,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3690,(R Z7424 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4199 u93 93),(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z5044 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,(R Z5642 u127 127),Z1845,Z1845⟩,⟨(R u121 Z2953 121),Z6811,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4649 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5304,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5830 u45 45),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3333,Z6971,Z3333,Z3333⟩⟩,⟨⟨Z583,(R Z4813 u93 93),Z583,Z583⟩,⟨Z1430,(R Z5411 u127 127),Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),Z6142,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3530,Z7193,Z3530,Z3530⟩⟩,⟨⟨Z797,(R (R Z4938 u14 14) u93 93),Z797,Z797⟩,⟨(R u65 Z1692 65),(R Z5523 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6534 u28 28),Z2658,Z2658⟩,⟨Z3754,Z7493,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4295,(R Z7736 u28 28),(R Z166 u20 20)⟩,⟨Z1077,Z5206,Z1077,Z1077⟩,⟨(R (R (R Z1895 u38 38) u45 45) u53 53),(R Z5682 u45 45),(R (R (R Z1895 u38 38) u45 45) u53 53),(R (R (R Z1895 u38 38) u45 45) u53 53)⟩,⟨(R u57 Z3029 57),(R Z6840 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z480,Z4723,Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2219,Z5855,Z2219,Z2219⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4835,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5436 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,Z6250,Z2487,Z2487⟩,⟨Z3575,Z7235,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),(R Z4960 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1750 102),(R (R Z5561 u45 45) u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2680 52),Z6638,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3835,Z7531,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3973 u14 14),(R Z7593 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R Z4989 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R Z5590 u45 45),Z1805,Z1805⟩,⟨(R Z2848 u53 53),Z6752,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4399 u93 93),Z7777,(R u7 Z303 7)⟩,⟨(R Z1125 u118 118),(R Z5240 u48 48),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5790 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u116 116),Z6885,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z529,(R Z4777 u48 48),Z529,Z529⟩,⟨(R Z1362 u28 28),Z5357,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u42 Z2245 42),Z5998,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z701 u110 110),(R Z4881 u45 45),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1579 u15 15),(R Z5482 u45 45),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R Z7322 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u14 14),(R Z7649 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1828 52),(R Z5627 u45 45),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2928 u118 118),Z6785,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4501,Z7834,(R u7 Z344 7)⟩,⟨Z1191,(R Z5287 u45 45),Z1191,Z1191⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R u126 Z3304 126),Z6906,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z564,(R Z4798 u127 127),Z564,Z564⟩,⟨Z1390,(R (R Z5396 u45 45) u127 127),Z1390,Z1390⟩,⟨Z2285,Z6074,Z2285,Z2285⟩,⟨Z3501,Z7140,Z3501,Z3501⟩⟩,⟨⟨Z775,(R Z4903 u127 127),Z775,Z775⟩,⟨Z1652,(R Z5502 u127 127),Z1652,Z1652⟩,⟨(R u52 Z2619 52),Z6466,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3696,Z7439,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,Z7700,(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5049 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1851,Z5650,Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4665 u48 48),Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z5311 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5837 u45 45) u127 127),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3351,(R Z6982 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z587,(R (R Z4819 u48 48) u93 93),Z587,Z587⟩,⟨(R u84 Z1434 84),(R Z5419 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z6174,Z2401,Z2401⟩,⟨Z3547,Z7204,Z3547,Z3547⟩⟩,⟨⟨Z811,(R (R Z4945 u14 14) u48 48),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5527 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R Z6550 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3775,Z7503,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4311 u127 127),(R Z7743 u28 28),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1097 u30 30),Z5210,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5687 u48 48),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4736 u14 14),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1316,(R Z5334 u93 93),Z1316,Z1316⟩,⟨Z2223,(R Z5862 u127 127),Z2223,Z2223⟩,⟨Z3388,Z7044,Z3388,Z3388⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4841 u45 45),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u126 Z1542 126),Z5441,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2497,Z6302,Z2497,Z2497⟩,⟨Z3593,Z7244,Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R Z4965 u14 14) u127 127),Z864,Z864⟩,⟨(R Z1762 u106 106),(R (R Z5566 u48 48) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6674,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3858,Z7540,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3999,Z7598,(R u1 Z18 1)⟩,⟨Z908,(R (R Z4995 u14 14) u48 48),Z908,Z908⟩,⟨(R (R Z1816 u67 67) u103 103),Z5595,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2878,Z6757,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4419 u93 93) u127 127),Z7787,(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),Z5249,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5796 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),Z6889,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z538 79),Z4782,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1366 u28 28),(R Z5362 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2252,Z6014,Z2252,Z2252⟩,⟨Z3449,Z7109,Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4886 u48 48),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1614,(R (R Z5487 u45 45) u127 127),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6410 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,Z7348,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4095 u14 14) u48 48),Z7661,(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R Z5034 u14 14) u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1832 52),(R Z5632 u48 48),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2941 57),Z6793,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4595 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5292 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),(R (R Z5820 u45 45) u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z573,Z4804,Z573,Z573⟩,⟨Z1421,(R Z5401 u48 48),Z1421,Z1421⟩,⟨(R Z2289 u106 106),Z6102,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z4924 u14 14),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1656,(R Z5509 u93 93),Z1656,Z1656⟩,⟨Z2629,Z6498,Z2629,Z2629⟩,⟨Z3715,(R Z7449 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4255,Z7718,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5056 u14 14) u127 127),Z1023,Z1023⟩,⟨Z1859,(R Z5673 u48 48),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6824,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u42 Z456 42),Z4681,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1270 121),Z5315,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R (R Z5842 u48 48) u127 127),Z2198,Z2198⟩,⟨Z3357,(R Z6992 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z591,(R Z4824 u93 93),Z591,Z591⟩,⟨(R u84 Z1438 84),(R Z5425 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6190,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3563,Z7210,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R Z4950 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R (R Z5552 u48 48) u93 93),Z1706,Z1706⟩,⟨(R u52 Z2667 52),Z6570,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3795,(R Z7512 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4343 u48 48),(R Z7750 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R (R Z5692 u48 48) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3048 121),Z6850,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R (R Z4743 u14 14) u45 45),Z493,Z493⟩,⟨Z1322,Z5340,Z1322,Z1322⟩,⟨Z2230,(R Z5872 u127 127),Z2230,Z2230⟩,⟨Z3415,(R Z7058 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z638 79),Z4846,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1547 u93 93),(R Z5447 u48 48),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2501 u110 110),Z6318,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3609,(R Z7252 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z882,(R (R (R Z4972 u14 14) u48 48) u93 93),Z882,Z882⟩,⟨Z1771,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1771,Z1771⟩,⟨(R u117 Z2764 117),Z6713,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3862,Z7553,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨Z889,(R Z4979 u14 14),Z889,Z889⟩,⟨Z1788,(R Z5578 u93 93),Z1788,Z1788⟩,⟨(R (R u117 Z2771 117) u125 125),Z6737,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4371 u93 93),(R Z7760 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨Z1108,(R Z5222 u93 93),Z1108,Z1108⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5699,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u15 15),(R Z4749 u14 14),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,Z5347,Z1336,Z1336⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨Z3427,Z7074,Z3427,Z3427⟩⟩,⟨⟨Z683,Z4871,Z683,Z683⟩,⟨Z1558,(R Z5453 u127 127),Z1558,Z1558⟩,⟨Z2507,Z6354,Z2507,Z2507⟩,⟨Z3616,Z7261,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4037,(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨Z932,(R (R Z5001 u14 14) u127 127),Z932,Z932⟩,⟨(R u52 Z1821 52),Z5619,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2912,Z6768,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z337 7),Z4463,Z7808,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u48 48),Z5802,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6894,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4790,Z550,Z550⟩,⟨Z1375,Z5387,Z1375,Z1375⟩,⟨(R Z2267 u48 48),Z6046,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3475,(R Z7130 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4892,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1637,(R (R Z5493 u48 48) u127 127),Z1637,Z1637⟩,⟨(R (R Z2607 u116 116) u118 118),Z6430,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3666,Z7405,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4115 u14 14),(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z5040 u14 14) u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1837 52),Z5638,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2949 121),Z6801,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4627 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z5298,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5826 u45 45),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3325,Z6955,Z3325,Z3325⟩⟩,⟨⟨Z580,Z4810,Z580,Z580⟩,⟨Z1427,(R Z5407 u127 127),Z1427,Z1427⟩,⟨Z2332,(R Z6130 u28 28),Z2332,Z2332⟩,⟨Z3525,Z7176,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z791 79),(R Z4935 u14 14),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1666 1),(R Z5516 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6518,Z2655,Z2655⟩,⟨Z3729,Z7457,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z163,(R Z4283 u45 45),(R Z7733 u28 28),Z163⟩,⟨(R u117 Z1056 117),(R Z5200 u45 45),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1868 u116 116),(R Z5679 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z472,Z4703,Z472,Z472⟩,⟨Z1288,Z5322,Z1288,Z1288⟩,⟨Z2213,(R (R Z5851 u48 48) u127 127),Z2213,Z2213⟩,⟨Z3376,Z7002,Z3376,Z3376⟩⟩,⟨⟨Z596,(R Z4831 u48 48),Z596,Z596⟩,⟨(R (R Z1469 u30 30) u61 61),Z5431,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6218,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3570,Z7229,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R Z4957 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1739 102),(R (R Z5558 u93 93) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2674 52),Z6614,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3825,(R Z7522 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨Z899,(R Z4985 u14 14),Z899,Z899⟩,⟨Z1793,(R (R Z5585 u93 93) u127 127),Z1793,Z1793⟩,⟨Z2834,Z6743,Z2834,Z2834⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4393 u48 48) u93 93),Z7771,(R u102 Z293 102)⟩,⟨Z1116,(R Z5233 u93 93),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R Z5706 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3118 u116 116),Z6868,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z523,Z4772,Z523,Z523⟩,⟨Z1340,Z5354,Z1340,Z1340⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z692,(R (R Z4876 u45 45) u48 48),Z692,Z692⟩,⟨Z1566,Z5479,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7295,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4063 u14 14),(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5024 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1825,(R Z5624 u127 127),Z1825,Z1825⟩,⟨(R (R Z2925 u116 116) u118 118),Z6782,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4485 u48 48),Z7824,(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5284 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2070 102),Z5808,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3301 126),Z6898,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z557,Z4794,Z557,Z557⟩,⟨Z1385,(R Z5392 u45 45),Z1385,Z1385⟩,⟨Z2276,(R Z6062 u28 28),Z2276,Z2276⟩,⟨Z3495,(R Z7136 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4897 u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1646,(R Z5498 u127 127),Z1646,Z1646⟩,⟨Z2613,Z6450,Z2613,Z2613⟩,⟨Z3691,Z7428,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4207,(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z5045 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1846,Z5644,Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4651 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5831 u45 45) u127 127),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3337,(R Z6972 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z584,(R Z4814 u93 93),Z584,Z584⟩,⟨(R u84 Z1431 84),Z5415,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6150,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3531,Z7194,Z3531,Z3531⟩⟩,⟨⟨Z800,(R Z4940 u14 14),Z800,Z800⟩,⟨(R u65 Z1694 65),(R (R Z5524 u45 45) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6538 u28 28),Z2659,Z2659⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4301,(R Z7737 u28 28),(R u84 Z181 84)⟩,⟨Z1079,(R Z5207 u127 127),Z1079,Z1079⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5684 u45 45),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u57 Z3030 57),(R Z6841 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,(R Z4731 u127 127),Z483,Z483⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5327 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2220,(R Z5856 u127 127),Z2220,Z2220⟩,⟨Z3384,Z7017,Z3384,Z3384⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4836,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1473 u61 61),Z5437,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2488,Z6262,Z2488,Z2488⟩,⟨Z3579,(R Z7238 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),(R Z4961 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1751 102),(R (R Z5563 u45 45) u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2683 52),Z6650,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3837,Z7533,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3975 u14 14),(R Z7594 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R (R Z4990 u14 14) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5591 u48 48),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2850,Z6753,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z305 7),(R Z4403 u93 93),Z7778,(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),Z5241,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5791 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u116 116),Z6886,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z531 79),Z4778,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1363 u28 28),Z5358,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2246 42),Z6002,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3445,Z7098,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4882 u45 45) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u79 Z1585 79),(R Z5483 u45 45),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u121 Z2547 121),Z6386,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7337,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4089 u14 14) u45 45),Z7652,(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R (R Z5030 u14 14) u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,(R Z5629 u45 45),Z1829,Z1829⟩,⟨(R (R Z2930 u116 116) u118 118),Z6786,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z387,Z4503,Z7845,Z387⟩,⟨Z1196,(R Z5289 u45 45),Z1196,Z1196⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5815 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3305 126),(R Z6907 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4799 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,(R Z5397 u48 48),Z1391,Z1391⟩,⟨Z2286,Z6078,Z2286,Z2286⟩,⟨Z3503,Z7141,Z3503,Z3503⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4921 u14 14),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1653,Z5506,Z1653,Z1653⟩,⟨(R u52 Z2620 52),Z6474,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3708,(R Z7444 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,Z4241,Z7701,Z87⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5050 u14 14) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1853,(R Z5651 u127 127),Z1853,Z1853⟩,⟨(R u121 Z2962 121),Z6820,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4667 u48 48),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5312 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R Z5838 u48 48),Z2189,Z2189⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩,⟨⟨Z588,(R Z4820 u93 93),Z588,Z588⟩,⟨(R u84 Z1435 84),(R Z5422 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2418,Z6178,Z2418,Z2418⟩,⟨Z3548,(R Z7205 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R Z4946 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5529 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z6554 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4315 u93 93),(R Z7744 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5213,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),(R Z5688 u48 48),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),(R Z6847 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4738 u14 14),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1317,(R Z5335 u93 93),Z1317,Z1317⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z626 79),(R Z4842 u48 48),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 Z1544 126),(R Z5442 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2498,Z6306,Z2498,Z2498⟩,⟨Z3594,(R Z7248 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z869,(R (R Z4966 u14 14) u93 93),Z869,Z869⟩,⟨Z1765,(R (R Z5567 u48 48) u93 93),Z1765,Z1765⟩,⟨(R u117 Z2757 117),Z6686,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3859,Z7541,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,Z7600,(R u65 Z21 65)⟩,⟨Z910,(R Z4996 u14 14),Z910,Z910⟩,⟨(R (R Z1817 u67 67) u103 103),Z5596,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 Z2884 52),Z6758,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4445,Z7791,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5251 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5797 u48 48),Z2030,Z2030⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z6890,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4783 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1369,(R Z5382 u45 45),Z1369,Z1369⟩,⟨(R u42 Z2256 42),Z6018,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3469,Z7119,Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4887 u48 48),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5488 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3656,Z7349,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4099 u14 14),Z7675,(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5035 u14 14) u45 45) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R Z5633 u48 48),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6794,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4599,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5293 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),(R (R Z5821 u45 45) u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z574,(R Z4805 u45 45),Z574,Z574⟩,⟨(R u84 Z1422 84),(R (R Z5402 u48 48) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2290 u106 106),Z6110,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3519,Z7158,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4929 u14 14) u45 45),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1657,(R Z5512 u93 93),Z1657,Z1657⟩,⟨Z2632,Z6502,Z2632,Z2632⟩,⟨Z3716,(R Z7450 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u93 93),Z7720,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5193,Z1025,Z1025⟩,⟨Z1862,Z5674,Z1862,Z1862⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6825,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4683,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,(R Z5844 u48 48),Z2202,Z2202⟩,⟨Z3359,(R Z6994 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z592,(R (R Z4825 u93 93) u127 127),Z592,Z592⟩,⟨Z1439,(R Z5426 u93 93),Z1439,Z1439⟩,⟨Z2428,(R Z6194 u28 28),Z2428,Z2428⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4951 u14 14) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z5553 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z6582,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3799,Z7513,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z247,Z4347,(R Z7753 u28 28),Z247⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨(R u102 Z1963 102),Z5693,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z3058 121),Z6851,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z496,(R (R Z4744 u14 14) u48 48),Z496,Z496⟩,⟨Z1325,Z5343,Z1325,Z1325⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨Z3417,Z7059,Z3417,Z3417⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4847,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1553,Z5448,Z1553,Z1553⟩,⟨(R Z2502 u110 110),Z6322,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3611,(R Z7253 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z884,(R (R Z4973 u14 14) u93 93),Z884,Z884⟩,⟨Z1773,(R Z5572 u93 93),Z1773,Z1773⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6717,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3863,Z7554,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7578 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z4982 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,(R Z5579 u93 93),Z1789,Z1789⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4373 u93 93),(R Z7762 u28 28),Z290⟩,⟨Z1110,(R Z5223 u93 93),Z1110,Z1110⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5700,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6863,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4750 u14 14) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1337,Z5349,Z1337,Z1337⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨Z3428,Z7077,Z3428,Z3428⟩⟩,⟨⟨Z686,Z4873,Z686,Z686⟩,⟨Z1560,Z5475,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6358,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7267,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4039,Z7638,(R u65 Z33 65)⟩,⟨Z935,(R (R Z5021 u14 14) u45 45),Z935,Z935⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨Z2913,Z6772,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z338 7),(R Z4465 u127 127),Z7818,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5257 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5804,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6895,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R Z4791 u45 45),Z551,Z551⟩,⟨Z1377,(R Z5389 u127 127),Z1377,Z1377⟩,⟨Z2273,Z6050,Z2273,Z2273⟩,⟨Z3488,(R Z7132 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4893 u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨(R (R Z2608 u116 116) u118 118),Z6434,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3670,(R Z7413 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4119 u14 14) u127 127),(R Z7690 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5041 u14 14) u48 48) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1838 52),Z5640,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2951 121),Z6803,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4631 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5827 u45 45) u127 127),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z581,Z4811,Z581,Z581⟩,⟨(R u84 Z1428 84),Z5409,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,Z6134,Z2334,Z2334⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4936 u14 14) u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1672 1),(R Z5518 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6522,Z2656,Z2656⟩,⟨Z3750,Z7469,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4289,(R Z7734 u28 28),(R Z164 u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5201 u48 48),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R Z1869 u116 116),(R (R Z5680 u45 45) u48 48),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3021 57),Z6834,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z477,(R Z4707 u127 127),Z477,Z477⟩,⟨Z1296,Z5324,Z1296,Z1296⟩,⟨Z2216,(R (R Z5852 u48 48) u127 127),Z2216,Z2216⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩,⟨⟨Z597,Z4832,Z597,Z597⟩,⟨(R (R Z1470 u30 30) u61 61),Z5434,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2485,Z6222,Z2485,Z2485⟩,⟨Z3572,Z7232,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4958 u14 14) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1741,Z1741⟩,⟨(R u52 Z2677 52),Z6626,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3830,(R Z7526 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z4986 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1794,(R (R Z5586 u93 93) u127 127),Z1794,Z1794⟩,⟨Z2842,Z6744,Z2842,Z2842⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4395 u48 48) u93 93),Z7772,(R (R Z294 u69 69) u72 72)⟩,⟨Z1119,(R (R Z5234 u93 93) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5707 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),Z6874,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z525 79),Z4775,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1341,(R Z5355 u45 45),Z1341,Z1341⟩,⟨Z2242,(R Z5990 u28 28),Z2242,Z2242⟩,⟨Z3439,Z7086,Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z4877 u45 45),Z695,Z695⟩,⟨Z1571,(R Z5480 u127 127),Z1571,Z1571⟩,⟨(R u121 Z2541 121),Z6374,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4067 u14 14) u93 93),(R Z7647 u28 28),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5026 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1826 52),(R (R Z5625 u45 45) u48 48),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),Z4491,Z7826,(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5285 u45 45) u48 48),Z1182,Z1182⟩,⟨Z2073,Z5809,Z2073,Z2073⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,Z4796,Z559,Z559⟩,⟨Z1388,(R Z5394 u45 45),Z1388,Z1388⟩,⟨Z2277,Z6066,Z2277,Z2277⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z4901,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1649,Z5500,Z1649,Z1649⟩,⟨(R u52 Z2614 52),(R Z6454 u28 28),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3692,(R Z7434 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4221 u45 45),Z7697,(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R (R Z5046 u14 14) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4653 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5306 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R Z5835 u45 45),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3339,Z6977,Z3339,Z3339⟩⟩,⟨⟨Z585,(R Z4817 u93 93),Z585,Z585⟩,⟨Z1432,(R Z5416 u127 127),Z1432,Z1432⟩,⟨(R (R Z2345 u110 110) u125 125),Z6154,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7197,Z3545,Z3545⟩⟩,⟨⟨Z803,(R Z4943 u14 14),Z803,Z803⟩,⟨(R u65 Z1695 65),(R (R Z5525 u48 48) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z6542 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3757,Z7501,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4303,(R Z7738 u28 28),(R u84 Z183 84)⟩,⟨Z1082,(R Z5208 u93 93),Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R Z5685 u45 45),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3031 57),(R Z6843 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z487,(R Z4734 u14 14),Z487,Z487⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5328 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2221,Z5860,Z2221,Z2221⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4837 u127 127),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u126 Z1539 126),Z5438,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,Z6294,Z2489,Z2489⟩,⟨Z3589,Z7242,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R Z4963 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R (R Z5564 u45 45) u93 93),Z1754,Z1754⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6654,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3841,Z7534,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3983,(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R Z4993 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5592,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u117 Z2852 117),(R Z6754 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4411 u93 93),Z7782,(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z5244,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5793 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),Z6887,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 Z532 79),Z4779,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1364 u28 28),Z5360,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6006,Z2250,Z2250⟩,⟨Z3446,Z7102,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u110 110),(R Z4883 u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5485 u45 45),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7339,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4091 u14 14) u45 45),Z7655,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z5031 u14 14) u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1830 52),(R Z5630 u45 45),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2939 57),Z6788,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4505,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5290 u45 45),Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R (R Z5817 u45 45) u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z6912,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4800,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1392,(R Z5398 u48 48),Z1392,Z1392⟩,⟨Z2287,Z6082,Z2287,Z2287⟩,⟨Z3505,Z7144,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4922 u14 14),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1654,(R Z5507 u127 127),Z1654,Z1654⟩,⟨(R u52 Z2623 52),Z6478,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3712,(R Z7446 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4243,Z7706,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5054 u14 14),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1855,(R Z5652 u127 127),Z1855,Z1855⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z443,Z4673,Z443,Z443⟩,⟨(R u57 Z1248 57),(R Z5313 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5840 u48 48),Z2194,Z2194⟩,⟨Z3353,Z6987,Z3353,Z3353⟩⟩,⟨⟨Z589,(R Z4821 u93 93),Z589,Z589⟩,⟨Z1436,(R (R Z5423 u45 45) u93 93),Z1436,Z1436⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z6182,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3550,Z7206,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4947 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5530 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z6558 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,Z7507,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,(R Z7745 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5214 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),(R Z5690 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z3046 121),Z6848,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4739 u14 14),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1319,(R Z5337 u93 93),Z1319,Z1319⟩,⟨Z2225,(R Z5867 u127 127),Z2225,Z2225⟩,⟨Z3412,Z7049,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z629 79),Z4843,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1545 126),Z5445,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2499,(R Z6310 u28 28),Z2499,Z2499⟩,⟨Z3596,(R Z7249 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z873,(R (R Z4967 u14 14) u93 93),Z873,Z873⟩,⟨Z1767,(R (R Z5569 u48 48) u93 93),Z1767,Z1767⟩,⟨(R u117 Z2758 117),Z6690,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3860,Z7547,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,Z7601,(R u65 Z22 65)⟩,⟨Z915,(R Z4997 u14 14),Z915,Z915⟩,⟨Z1818,(R Z5597 u127 127),Z1818,Z1818⟩,⟨(R u52 Z2885 52),Z6759,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4447,Z7793,(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5799 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3230,(R Z6891 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z546,Z4784,Z546,Z546⟩,⟨Z1370,(R Z5383 u48 48),Z1370,Z1370⟩,⟨(R u42 Z2257 42),Z6026,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3470,Z7123,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4888 u48 48) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5489 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2564 52),Z6418,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3661,(R Z7357 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4103 u14 14),Z7678,(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R Z5036 u14 14) u48 48),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u52 Z1834 52),(R Z5635 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4601,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1207 u20 20),(R Z5295 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2125 121),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z6936 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z575,(R Z4806 u48 48),Z575,Z575⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨(R Z2291 u106 106),Z6114,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3521,Z7163,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4930 u14 14) u48 48),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1658,(R (R Z5513 u45 45) u93 93),Z1658,Z1658⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3718,Z7453,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4263,Z7723,Z141⟩,⟨Z1044,(R Z5194 u93 93),Z1044,Z1044⟩,⟨(R Z1865 u116 116),Z5675,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6826,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4685,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5319 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5845 u48 48),Z2207,Z2207⟩,⟨Z3372,(R Z6996 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z593,Z4826,Z593,Z593⟩,⟨(R u84 Z1440 84),(R Z5428 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u79 Z2431 79),Z6202,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4952 u14 14) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1714 42),(R Z5554 u93 93),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u52 Z2669 52),Z6586,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3800,Z7516,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4351,(R Z7754 u28 28),(R Z268 u14 14)⟩,⟨Z1104,Z5219,Z1104,Z1104⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5695,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z6852,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,(R Z4745 u14 14),Z503,Z503⟩,⟨Z1326,(R Z5344 u45 45),Z1326,Z1326⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨Z3422,Z7063,Z3422,Z3422⟩⟩,⟨⟨Z679,(R Z4848 u127 127),Z679,Z679⟩,⟨Z1554,Z5449,Z1554,Z1554⟩,⟨(R Z2503 u110 110),Z6330,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3613,Z7257,Z3613,Z3613⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4976 u14 14) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,(R Z5574 u93 93),Z1779,Z1779⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6719,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3864,Z7557,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R Z4983 u14 14) u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,(R (R Z5580 u93 93) u127 127),Z1790,Z1790⟩,⟨Z2830,Z6739,Z2830,Z2830⟩⟩,⟨⟨(R u102 Z291 102),(R Z4375 u93 93),(R Z7765 u28 28),(R u102 Z291 102)⟩,⟨Z1113,(R (R Z5228 u48 48) u93 93),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R Z5701 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,Z6864,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z520 79),Z4769,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1338,Z5350,Z1338,Z1338⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨Z3430,Z7078,Z3430,Z3430⟩⟩,⟨⟨Z689,Z4874,Z689,Z689⟩,⟨Z1562,Z5476,Z1562,Z1562⟩,⟨(R u57 Z2521 57),(R Z6362 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,Z7277,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4055 u14 14),Z7639,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z938 u20 20),(R (R Z5022 u14 14) u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,Z5622,Z1823,Z1823⟩,⟨Z2914,Z6773,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z339 7),Z4477,Z7820,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5277 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2067 102),Z5805,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6896,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z553,(R Z4792 u48 48),Z553,Z553⟩,⟨Z1378,(R (R Z5390 u45 45) u48 48),Z1378,Z1378⟩,⟨Z2274,Z6054,Z2274,Z2274⟩,⟨Z3489,(R Z7133 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4895,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1641,Z5496,Z1641,Z1641⟩,⟨(R Z2611 u118 118),Z6438,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,Z7416,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4191,(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5042 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1840,Z5641,Z1840,Z1840⟩,⟨(R u121 Z2952 121),(R Z6808 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4643 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z5302 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5829 u45 45),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨Z582,(R Z4812 u127 127),Z582,Z582⟩,⟨(R u84 Z1429 84),Z5410,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3528,(R Z7192 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z796,(R Z4937 u14 14),Z796,Z796⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6530,Z2657,Z2657⟩,⟨Z3752,(R Z7491 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4291,(R Z7735 u28 28),(R Z165 u20 20)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨(R Z1870 u116 116),(R Z5681 u45 45),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z478,Z4721,Z478,Z478⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5325,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2217,Z5854,Z2217,Z2217⟩,⟨Z3380,Z7005,Z3380,Z3380⟩⟩,⟨⟨Z598,Z4833,Z598,Z598⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5435 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2486,Z6230,Z2486,Z2486⟩,⟨Z3574,Z7233,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4959 u14 14) u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1744 102),(R (R Z5560 u45 45) u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2678 52),Z6634,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3833,(R Z7527 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R Z7592 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),(R Z4988 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨Z2843,Z6750,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z302 7),(R Z4397 u93 93),Z7773,(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),Z5238,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5789 u45 45) u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3120,Z6884,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z526 79),(R Z4776 u45 45),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1358,(R Z5356 u48 48),Z1358,Z1358⟩,⟨(R u42 Z2244 42),Z5994,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3441,Z7090,Z3441,Z3441⟩⟩,⟨⟨(R Z700 u110 110),(R Z4880 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1574 u15 15),(R (R Z5481 u45 45) u48 48),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2542 121),Z6378,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7315,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4071 u14 14),(R Z7648 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R (R Z5028 u14 14) u127 127),Z943,Z943⟩,⟨Z1827,(R Z5626 u45 45),Z1827,Z1827⟩,⟨(R (R Z2927 u116 116) u118 118),Z6784,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4493,Z7831,(R u7 Z343 7)⟩,⟨Z1184,(R Z5286 u45 45),Z1184,Z1184⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5810 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3303 126),Z6903,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,Z4797,Z561,Z561⟩,⟨Z1389,(R Z5395 u45 45),Z1389,Z1389⟩,⟨Z2278,Z6070,Z2278,Z2278⟩,⟨Z3500,Z7138,Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4902 u127 127),Z758,Z758⟩,⟨Z1650,Z5501,Z1650,Z1650⟩,⟨(R u52 Z2617 52),Z6462,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3694,Z7438,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4233,Z7699,(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5048 u14 14),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1849,(R Z5646 u127 127),Z1849,Z1849⟩,⟨(R u121 Z2957 121),Z6818,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4655 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5836 u45 45) u127 127),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3341,Z6978,Z3341,Z3341⟩⟩,⟨⟨Z586,(R (R Z4818 u45 45) u93 93),Z586,Z586⟩,⟨Z1433,(R Z5418 u93 93),Z1433,Z1433⟩,⟨(R (R Z2346 u110 110) u125 125),Z6166,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,Z7198,Z3546,Z3546⟩⟩,⟨⟨(R Z810 u72 72),(R (R Z4944 u14 14) u45 45),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u65 Z1698 65),(R Z5526 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z6546 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R Z7502 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4307,(R Z7741 u28 28),(R u84 Z187 84)⟩,⟨Z1088,Z5209,Z1088,Z1088⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5686 u45 45) u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z3032 57),(R Z6844 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4735 u14 14),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1315,(R (R Z5333 u48 48) u93 93),Z1315,Z1315⟩,⟨Z2222,(R Z5861 u127 127),Z2222,Z2222⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),Z4840,(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨(R u126 Z1541 126),Z5440,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,Z6298,Z2490,Z2490⟩,⟨Z3591,Z7243,Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z4964 u14 14),Z859,Z859⟩,⟨(R u102 Z1757 102),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6658,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3854,Z7535,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3995 u93 93),Z7597,(R u1 Z17 1)⟩,⟨(R u84 Z906 84),(R (R Z4994 u14 14) u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1815 u67 67),Z5593,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6755,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4415 u93 93),Z7783,(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),(R Z5246 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5795 u45 45) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z6888,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z535,Z4781,Z535,Z535⟩,⟨(R Z1365 u28 28),Z5361,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z6010,Z2251,Z2251⟩,⟨Z3447,(R Z7108 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u110 110),(R Z4884 u48 48),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,(R Z5486 u45 45),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3649,Z7347,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4093 u14 14) u48 48),Z7656,(R u1 Z42 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5033 u14 14) u45 45),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1831,(R (R Z5631 u45 45) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2940 57),Z6789,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4507,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R (R Z5291 u45 45) u127 127),Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R (R Z5818 u45 45) u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3315 u127 127),Z6918,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z572 u28 28),Z4801,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,(R Z5400 u48 48),Z1393,Z1393⟩,⟨Z2288,Z6086,Z2288,Z2288⟩,⟨Z3506,Z7147,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R Z4923 u14 14) u93 93),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1655,(R Z5508 u127 127),Z1655,Z1655⟩,⟨Z2626,(R Z6494 u28 28),Z2626,Z2626⟩,⟨Z3713,(R Z7448 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4247,Z7707,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5055 u14 14) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1857,(R Z5672 u45 45),Z1857,Z1857⟩,⟨(R (R u121 Z2964 121) u125 125),Z6823,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u42 Z450 42),Z4675,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1265 121),Z5314,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R Z5841 u48 48),Z2196,Z2196⟩,⟨Z3355,Z6988,Z3355,Z3355⟩⟩,⟨⟨Z590,(R Z4823 u93 93),Z590,Z590⟩,⟨(R u84 Z1437 84),(R (R Z5424 u48 48) u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6186,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3551,Z7209,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z823 1),(R Z4949 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R (R Z5531 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩,⟨Z3793,Z7508,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4341 u48 48),(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5215 u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z5691 u48 48),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3047 121),Z6849,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4742 u14 14),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1320,(R (R Z5339 u93 93) u127 127),Z1320,Z1320⟩,⟨Z2226,(R Z5868 u127 127),Z2226,Z2226⟩,⟨Z3413,Z7056,Z3413,Z3413⟩⟩,⟨⟨Z632,Z4844,Z632,Z632⟩,⟨(R u126 Z1546 126),(R Z5446 u45 45),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2500,Z6314,Z2500,Z2500⟩,⟨Z3608,(R Z7250 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z881,(R (R (R Z4971 u14 14) u45 45) u93 93),Z881,Z881⟩,⟨Z1770,(R (R Z5570 u48 48) u93 93),Z1770,Z1770⟩,⟨(R u117 Z2761 117),Z6698,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3861,Z7552,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,Z7615,(R u65 Z23 65)⟩,⟨Z917,(R Z4999 u14 14),Z917,Z917⟩,⟨Z1819,(R Z5617 u45 45),Z1819,Z1819⟩,⟨Z2888,Z6760,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),Z4451,Z7798,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5253,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R Z5800 u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨Z547,Z4786,Z547,Z547⟩,⟨Z1372,Z5384,Z1372,Z1372⟩,⟨(R u42 Z2258 42),Z6030,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4889,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5491 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2576 52),Z6422,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3663,Z7365,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4109 u14 14),Z7679,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z5037 u14 14) u48 48),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1835 52),(R Z5636 u48 48),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4603,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1208 u20 20),(R Z5296 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5823 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z6949 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z576,Z4807,Z576,Z576⟩,⟨(R u84 Z1425 84),Z5405,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2292 u106 106),Z6118,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3522,Z7164,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z788 79),(R Z4931 u14 14),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1659,(R (R Z5514 u48 48) u93 93),Z1659,Z1659⟩,⟨Z2651,Z6510,Z2651,Z2651⟩,⟨Z3719,Z7454,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,Z4267,Z7724,Z159⟩,⟨(R Z1046 u53 53),Z5196,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1866,Z5677,Z1866,Z1866⟩,⟨Z3018,Z6830,Z3018,Z3018⟩⟩,⟨⟨Z467,Z4687,Z467,Z467⟩,⟨(R u121 Z1277 121),(R Z5320 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R (R Z5846 u48 48) u127 127),Z2210,Z2210⟩,⟨Z3373,(R Z6997 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z594,Z4829,Z594,Z594⟩,⟨Z1443,(R Z5429 u93 93),Z1443,Z1443⟩,⟨(R u79 Z2434 79),Z6206,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3568,Z7222,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R Z4953 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1726 42),(R Z5556 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u52 Z2671 52),Z6602,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3823,Z7517,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4359,(R Z7755 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨(R (R u102 Z1972 102) u110 110),Z5696,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z3060 121),Z6856,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4746 u14 14),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1328,(R Z5345 u48 48),Z1328,Z1328⟩,⟨Z2235,Z5962,Z2235,Z2235⟩,⟨Z3424,Z7071,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z4869 u48 48),Z680,Z680⟩,⟨Z1555,Z5451,Z1555,Z1555⟩,⟨(R Z2504 u110 110),Z6334,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3614,Z7258,Z3614,Z3614⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4977 u14 14) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z5575 u93 93),Z1782,Z1782⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6720,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3866,Z7558,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42618 ok42618)
