import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 7969786155846221561878) (lf 155653)) (node (lf 1876133) (lf 1026919677798449204) (lf 1876133) (lf 1876133)) (node (lf 129206375243971) (lf 8486511185782886891584) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 1130522263792844822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 882806693846089776) (lf 1155211)) (node (lf 4228243495) (lf 100061329965110) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 1144042956669141064) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 1103500667773452336) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704687637) (lf 8633895967397272535068) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091735) (lf 8634103147273783115830) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 1053967664244621398) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7231799291609604079624) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 8855419025868775440412) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624272048) (lf 1026943867054456890) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 1130500272620437512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 882782497342226444) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 98965375221812) (lf 882790193923620890) (lf 1597575)) (node (lf 12416508069) (lf 954862082821095476) (lf 12416508069) (lf 12416508069)) (node (lf 14832738507) (lf 9150666030031676768320) (lf 14832738507) (lf 14832738507)) (node (lf 202317723713584) (lf 137999849668640) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7526974222789667537028) (lf 123154362794070) (lf 1071964475802632260) (lf 7526974222789667537028)) (node (lf 1369155863667154990) (lf 8486367065097252634678) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103367511432038939215052822) (lf 9371972922318135263308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056429) (lf 1130512370872401982) (lf 2056429) (lf 2056429))) (node (node (lf 3691175955) (lf 1144000075715264540) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184567) (lf 981890277923356730) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862875) (lf 9371972930014716657754) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7969732104954111623176) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 8855491083462813499420) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1117021358502264890) (lf 14161633475) (lf 14161633475)) (node (lf 16712081637) (lf 1130534357481406472) (lf 16712081637) (lf 16712081637)) (node (lf 3473761) (lf 7969669061156398088212) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 864791193341919286) (lf 118759604551712) (lf 2483200005)) (node (lf 1450121) (lf 8265123228703135580212) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 1053958868151468104) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1130514568150859812) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 1035953265466703883) (lf 8191327255104513048646) (lf 2214731789)) (node (lf 16174817457) (lf 7822338321638029361206) (lf 16174817457) (lf 16174817457)) (node (lf 5973385289) (lf 8265123246295321624660) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678910) (lf 1130525565549002822) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214764553) (lf 981870486714122268) (lf 2214764553) (lf 2214764553)) (node (lf 532509) (lf 131948912115770) (lf 532509) (lf 532509)) (node (lf 15101305049) (lf 8634112179761805312100) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 7231979435594699227144) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 9150404814656219037748) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 7822338327135587500096) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498250) (lf 1130534357749841932) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3506539) (lf 8781397857995132813332) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 123154631229498) (lf 828759099599880230) (lf 319495)) (node (lf 11879620749) (lf 9150611980239078457396) (lf 11879620749) (lf 11879620749)) (node (lf 5839151123) (lf 1144034160575987784) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 134702523826218) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 8264952078723155656732) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1008906378532274230) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 9371999948313946046548) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 5682263782215928414216) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 8265096193911231774748) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117039) (lf 1117009263874179130) (lf 140200686117039) (lf 140200686117039)) (node (lf 8634112179769926238370) (lf 1103458883646619656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 7527136372163099492404) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 8855392024062220468288) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856929895) (lf 1130522263658627092) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 8191246162823429537812) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 864776894657298439) (lf 972878684648833046) (lf 286739)) (node (lf 15369412773) (lf 1116991671688036404) (lf 15369412773) (lf 15369412773)) (node (lf 1053954476615417994) (lf 8486529200181396406336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735727) (lf 1130493676758532122) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 9060401224) (lf 7969849220534656024624) (lf 1155085)) (node (lf 11879702695) (lf 1035927976698921014) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 9150539935839179931724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 134703329247300) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 864776894657544220) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 8634112154473037873206) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1053968763756265558) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 8191029983444245594120) (lf 3162395) (lf 3162395))) (node (node (lf 990878240020267148) (lf 8486511165991677591580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1117015860944044090) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1130507969201946632) (lf 16577847527) (lf 16577847527)) (node (lf 3473751) (lf 882806691430170636) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335443) (lf 1026919677798285323) (lf 882806692369694746) (lf 1335443)) (node (lf 11879637129) (lf 8634031088580233429044) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 112155958018120) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194289) (lf 16845832224) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 136348502523990) (lf 1071965575314260038) (lf 1187979)) (node (lf 1450159) (lf 9371810780636921724982) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 8855491109851092566092) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 1130534361105285182) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279781031942) (lf 864776896133988380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 1053947873035026490) (lf 16711622837) (lf 16711622837)) (node (lf 139653010940122) (lf 8855491117547673960538) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162411) (lf 7969741112153366380552) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 819754092120686644) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 1144050653250650170) (lf 55530236715075) (lf 55530236715075)) (node (lf 136355549855972) (lf 1130488178260787212) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391845) (lf 7305604288900155785236) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 1053942377423388726) (lf 909834881834975264) (lf 11074084997)) (node (lf 32438747488291) (lf 8855419039062914973748) (lf 32438747488291) (lf 32438747488291)) (node (lf 15101173905) (lf 119852807929928) (lf 15101173905) (lf 15101173905)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8633995060882726027318) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 8855446078252865290324) (lf 8120967257) (lf 8120967257)) (node (lf 3187075) (lf 1130534361910591562) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323024916) (lf 1053928081825792028) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244535) (lf 112155958018106) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 9150639028225121796196) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 8191237149027105013768) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 918833285130829876) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 8412634137495366893632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444022773874507946) (lf 1103473178103300116) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3342703) (lf 882806691967041556) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 909828290939273254) (lf 1368199)) (node (lf 129754184630436) (lf 9150620987438333214772) (lf 129754184630436) (lf 129754184630436)) (node (lf 14698569923) (lf 1144037459110920264) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 1130512369530224682) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 8855247889082935050268) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1080963973643943990) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 1008926169741606998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7231790284410349322248) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 8855392004271011168284) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 125351037157434) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 1103464381204840456) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162443) (lf 7305577262904345001996) (lf 3162443) (lf 3162443))) (node (node (lf 55528894275589) (lf 8265006135112823734324) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 1008911876090413120) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 137998775877654) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 792716001010778134) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 1035913683047514123) (lf 7305766419586253045782) (lf 1106053)) (node (lf 10846928735012479320070) (lf 8043699249423435006004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 9371972915721065496640) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 138001058578458) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797112474035109892) (lf 128652189450312) (lf 882809992917844030) (lf 9887797112474035109892)) (node (lf 12819226795) (lf 1144014369366425654) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 1117004865827684428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924184) (lf 134703731900490) (lf 25233924184) (lf 25233924184))) (node (node (lf 117110136348821) (lf 85767678803996) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 9371999931821271629878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1144042956669141078) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 747672307484590088) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 9371954881531346681884) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1080989262411497530) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 7969876222341210996748) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 1053941275965161483) (lf 972867685371379744) (lf 1089541)) (node (lf 1368201) (lf 981883680853770292) (lf 1368201) (lf 1368201)) (node (lf 14832738445) (lf 1053954470104891464) (lf 14832738445) (lf 14832738445)) (node (lf 1974449) (lf 138002265882656) (lf 1974449) (lf 1974449))) (node (node (lf 1302667) (lf 1053962166686400519) (lf 7969876249829001691198) (lf 1302667)) (node (lf 132504104607919) (lf 981884780365283382) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288983) (lf 981901273039814740) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563640414) (lf 1103503967650562116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100066162565254) (lf 8486367050803601473564) (lf 100066162565254) (lf 100066162565254)) (node (lf 3959775259) (lf 112155286896698) (lf 3959775259) (lf 3959775259)) (node (lf 139652943790238) (lf 9372026973210245202010) (lf 139652943790238) (lf 139652943790238)) (node (lf 3178801) (lf 7969786148149640167432) (lf 3178801) (lf 3178801))) (node (node (lf 2214846493) (lf 7822239241346715402292) (lf 2214846493) (lf 2214846493)) (node (lf 55531042086981) (lf 981890277923422272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 1130500272888872972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359079) (lf 101165002129428) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 1144014370239397942) (lf 999907975236206624) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8486511179185817124916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15034056848) (lf 128649974693960) (lf 15034056848) (lf 15034056848)) (node (lf 2056403) (lf 1103489671985922086) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 6715425576528734748700) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8265096208204882935862) (lf 12148170899) (lf 12148170899)) (node (lf 15034163412) (lf 8855464092651374805076) (lf 15034163412) (lf 15034163412)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 1053954470104891450) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772459235) (lf 9372063007504822370404) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 8781541966586139164680) (lf 3277119) (lf 3277119))) (node (node (lf 6644097059) (lf 1008905279020417076) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 9150503900445091135552) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941739) (lf 1130500273425743892) (lf 1941739) (lf 1941739)) (node (lf 3457393) (lf 999900282278887444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899020805) (lf 918839882200645639) (lf 7231979452087373643814) (lf 4899020805)) (node (lf 1433647) (lf 9371999930721760002100) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1117018059967332424) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 1130525563669954602) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 8855419040162426601526) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029609626) (lf 1080983764853276758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 8191020976244990836744) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1008892084881113116) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 136347495612474) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15906676933) (lf 137997836353544) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 8781316788803793485836) (lf 3391821) (lf 3391821))) (node (node (lf 1315106070263537668) (lf 8855301945472603127860) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1663051) (lf 1080969471202082880) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1130500273559961622) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 891795194289324054) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 98965375107124) (lf 7969885235038023893014) (lf 1597573)) (node (lf 12282290339) (lf 8633995059783214399540) (lf 12282290339) (lf 12282290339)) (node (lf 182524098199564) (lf 9371981922920320254016) (lf 182524098199564) (lf 182524098199564)) (node (lf 1144046262788341934) (lf 1130514567479771162) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10537246853) (lf 1035940071326973963) (lf 891820490707484740) (lf 10537246853)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 9150593979034708475980) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521802424) (lf 138003608961118) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087519248530) (lf 1035913683047759900) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 105557948629050) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 8412724223781565628506) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 891787497707929608) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 9371972895929856196636) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1080990361923141690) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1130522262853320712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 100059450884103) (lf 972874282441244704) (lf 4630585349)) (node (lf 1515685) (lf 1053941275965440052) (lf 1515685) (lf 1515685)) (node (lf 8707854107422429315212) (lf 981901273039798344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1026943869403299936) (lf 8191246189211708604484) (lf 1433759)) (node (lf 12953460881) (lf 1053942375476953142) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1053958868151484500) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 1130514570432561222) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972877333) (lf 9371810766343270563868) (lf 5972877333) (lf 5972877333)) (node (lf 532539) (lf 123151745351738) (lf 532539) (lf 532539)) (node (lf 1585320401457315872) (lf 9371981940512506298464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 909828288926007304) (lf 3309873) (lf 3309873))) (node (node (lf 6509830173) (lf 8412535051706494795828) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182403) (lf 1053947873035092032) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407546245291) (lf 1130512367516958732) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359083) (lf 999880487445200916) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 9328721978) (lf 7231979450987862016036) (lf 7231862348606289805445)) (node (lf 11879669925) (lf 9371954894725486215220) (lf 11879669925) (lf 11879669925)) (node (lf 5839167571) (lf 1026940568519524424) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1103500667102363686) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8855392018564662329398) (lf 1482805) (lf 1482805)) (node (lf 136354476007636) (lf 9150621005030519259220) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 630578716770140168) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 8633995046589074866204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 981901273039798330) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 9372063008604333998182) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 5682263784414951669772) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 1080962874132086836) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8265096213702441074752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 1103489670777962516) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 7453367392674450538516) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 1026926274868150283) (lf 7969876236634862157862) (lf 106507)) (node (lf 7449485359) (lf 864791188308705334) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 1117019159478976584) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986667575) (lf 1130507971886301232) (lf 7986667575) (lf 7986667575))) (node (node (lf 3557007381) (lf 8043600157037493141532) (lf 3557007381) (lf 3557007381)) (node (lf 11437512784544503578646) (lf 8855446061760190873654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 1035951066443415638) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 6124994647185017716744) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 1080949679992782876) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1053962166686400570) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365607) (lf 1130494775062216712) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 828747003226963980) (lf 3375445) (lf 3375445))) (node (node (lf 12148056227) (lf 954862082686779444) (lf 12148056227) (lf 12148056227)) (node (lf 58829979607107) (lf 8855419045659984740416) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 1103489670912180246) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 810733698323546119) (lf 855785094336987158) (lf 286725)) (node (lf 12148056197) (lf 1035926877187407924) (lf 12148056197) (lf 12148056197)) (node (lf 129207314784459) (lf 8634085138372831739968) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 1130525562327777302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 1144019866924613639) (lf 891813893100847152) (lf 1269899)) (node (lf 7449468967) (lf 981884780365168694) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1144046255204073544) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 1130525564072607792) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801187861) (lf 8855256896282189807644) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8855464076158700388406) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1080989262411497558) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 7305586267904576503816) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 9150566931048665137180) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567416) (lf 1035951066443415610) (lf 12953567416) (lf 12953567416)) (node (lf 13208400238163494748198) (lf 134702523547656) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 891789696731185164) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 918833285130780683) (lf 891797393312579610) (lf 1204363)) (node (lf 11208532105) (lf 8265096207105371308084) (lf 11208532105) (lf 11208532105)) (node (lf 15906480331) (lf 9372026958916594040896) (lf 15906480331) (lf 15906480331)) (node (lf 202317723713584) (lf 138000118136864) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253969) (lf 125353654517846) (lf 909835988728627270) (lf 253969)) (node (lf 1369155862660497424) (lf 8633941017687197483062) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1777753) (lf 8634112166567665778764) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 3691241495) (lf 864776895194464284) (lf 3691241495) (lf 3691241495)) (node (lf 16711622839) (lf 1008911876090232890) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 8634112174264247173210) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 828753600028393480) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 9150638988642703196188) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1144042956669141050) (lf 15235375299) (lf 15235375299)) (node (lf 1974501) (lf 1103463281961631756) (lf 1974501) (lf 1974501)) (node (lf 3490145) (lf 8191029990041315360788) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 100064886849590) (lf 122058139484192) (lf 4630814725)) (node (lf 1515657) (lf 8412697181293080428596) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 1080980466318344264) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1103500666968145956) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1144039659006836836) (lf 8781623065464292442182) (lf 3288473613)) (node (lf 132504104607889) (lf 918834385313693750) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 9150566961834990714964) (lf 8120901717) (lf 8120901717)) (node (lf 1148555360443547838) (lf 1130534361642156102) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5972959253) (lf 1008892084880998428) (lf 5972959253) (lf 5972959253)) (node (lf 434205) (lf 136347495497786) (lf 434205) (lf 434205)) (node (lf 123709958095064) (lf 8855473108646722584676) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424567) (lf 7305766411889671651336) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 9371765743541136310324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839618) (lf 918839882871832640) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224444023324234498218) (lf 1130485979774369812) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3162479) (lf 828759098391920660) (lf 3162479) (lf 3162479)))) (node (node (node (lf 581639) (lf 125351036928011) (lf 855785095410728998) (lf 581639)) (node (lf 15906250893) (lf 9371972909123995729972) (lf 15906250893) (lf 15906250893)) (node (lf 14698586323) (lf 1026943867054456904) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 138001058709546) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 8412526031313100505116) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1026920777310191670) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275482) (lf 9150666041026793046100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 666607513789169672) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 8412670146501176623132) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117023) (lf 1144030862041055290) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 6493920523659648335884) (lf 3408201) (lf 3408201))) (node (node (lf 15235113123) (lf 7822284277342989189172) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574827) (lf 1130525562193559572) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 8781623037976501747732) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 999900282413105174) (lf 548883)) (node (lf 125906229436549) (lf 1144013269854912564) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053962173263995018) (lf 8634103152771341254720) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140203773485287) (lf 1130494776270176282) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9887580933094851559428) (lf 123154362794056) (lf 8781505959779352690736) (lf 9887580933094851559428)) (node (lf 12819243183) (lf 1053942375476838454) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 9371900864724097204300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 138001864130628) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136283283) (lf 85766739279900) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 9371981917422762115126) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 1144040757645852758) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 693629111553441800) (lf 3195163) (lf 3195163))) (node (node (lf 120956816359564) (lf 8634085118581622439964) (lf 120956816359564) (lf 120956816359564)) (node (lf 4765294659) (lf 1144037459110920250) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 1103489669972656136) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 891813890684928012) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 1026919680415924276) (lf 891813891624452122) (lf 1597587)) (node (lf 1450151) (lf 8855392017465150701620) (lf 1450151) (lf 1450151)) (node (lf 14832738501) (lf 981896874993221704) (lf 14832738501) (lf 14832738501)) (node (lf 16175194289) (lf 138001460477984) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 999917876880851032) (lf 1187975)) (node (lf 12953460911) (lf 918834384642572342) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 9371999943915899535436) (lf 5973401685) (lf 5973401685)) (node (lf 137455329968348) (lf 1103490773510832196) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 819742003734659206) (lf 8043645193033766928412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 1080969471201902650) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373598) (lf 9150639022727563657306) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 6494019600652427411464) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 7084369478396991160372) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 918839882200711232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 137998104789004) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 738671705165398036) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 1053942375476805643) (lf 972885277557686304) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 9150566944242804670516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174915729) (lf 123151745466440) (lf 16174915729) (lf 16174915729)) (node (lf 2023635) (lf 134702523793446) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 1117019159478976523) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8855355989767643299894) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 1103503968992739416) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275651919880) (lf 1080949679992668188) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823350956091) (lf 981896874993221690) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 9371999957110039068772) (lf 6778806339) (lf 6778806339)) (node (lf 3277117) (lf 8781532959386884407304) (lf 3277117) (lf 3277117))) (node (node (lf 3422855203) (lf 954862082686664756) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172895966150788) (lf 8486421113790339317824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177963) (lf 1130494775867523092) (lf 16175177963) (lf 16175177963)) (node (lf 3375473) (lf 891813891221798932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 139647037456442) (lf 972878685722574886) (lf 1630343)) (node (lf 129754184630412) (lf 9371981916323250487348) (lf 129754184630412) (lf 129754184630412)) (node (lf 14698569875) (lf 1035953265466703944) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 1130514568553513002) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 1116992771199778870) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 1026940568519524438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7305577260705321746440) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 9150539909450900865052) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287656622) (lf 126450683002938) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603336999258325028) (lf 1130485978969063432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 7453151215494289850380) (lf 3195211) (lf 3195211))) (node (node (lf 1315079680977813508) (lf 8412580087702768582708) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1477229061188665412) (lf 1026926274868330560) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 69826572574799) (lf 1130493676490096662) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473785) (lf 101165136347158) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 1053928081825431559) (lf 7969849206241004863510) (lf 1138821)) (node (lf 10847144907794593103878) (lf 8265060178308352278580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8634112159970596012096) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374758) (lf 1130507970409906202) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10537279629) (lf 136348502523976) (lf 891817192172601406) (lf 10537279629)) (node (lf 16040452267) (lf 864791188845625398) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587159) (lf 8634058123372137234508) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130777) (lf 138002266783818) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136283269) (lf 981870486714007580) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 9150666024534118629430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 1117024657037197398) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 792708304429383688) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 8486529180390187106332) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1117018059967332410) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 1103492968507588616) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 675621310113693716) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 1053941278180196404) (lf 101166210138144) (lf 872488965)) (node (lf 12416589989) (lf 1008905279020646452) (lf 12416589989) (lf 12416589989)) (node (lf 15906480269) (lf 1117004865827602504) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 138003205521440) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1053962168901124186) (lf 7969885257028256448574) (lf 1433739)) (node (lf 1581233) (lf 1008906378532159542) (lf 1581233) (lf 1581233)) (node (lf 66526426882121) (lf 1008922871206690900) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 1130525565414785092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 819742003734659206) (lf 8633941003393546321948) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 116553870278714) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 9372063002007264231514) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 855785093397463048) (lf 3211569) (lf 3211569))) (node (node (lf 4362346527) (lf 819754093999734836) (lf 4362346527) (lf 4362346527)) (node (lf 97926090784102505085681668) (lf 1008911876090298432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 134702523580428) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408231) (lf 882786895388737556) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 105557411708935) (lf 828753601907441700) (lf 11074183301)) (node (lf 15772016811) (lf 8634085131775761973300) (lf 15772016811) (lf 15772016811)) (node (lf 16107798672) (lf 136347495612488) (lf 16107798672) (lf 16107798672)) (node (lf 2056371) (lf 1130511269750145062) (lf 2056371) (lf 2056371))) (node (node (lf 1187977) (lf 810733698726395932) (lf 1187977) (lf 1187977)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 9150611997831264501844) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 1080976068271767610) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 1026919677798334516) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 9371864829330008408128) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 134702523645972) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 1071957876316946452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 954868679756480519) (lf 7969849215037097885734) (lf 4899086345)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 1144039658134208584) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 1130534359763107882) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 819740898920677404) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1117012562409111638) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 5682272789415183171592) (lf 3162383) (lf 3162383))) (node (node (lf 2214830107) (lf 1026906483659030556) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 139646433148986) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1103472077786349576) (lf 15369543845) (lf 15369543845)) (node (lf 3440973) (lf 828744804203675660) (lf 3440973) (lf 3440973))) (node (node (lf 1351843) (lf 9150449850652492824628) (lf 1351843) (lf 1351843)) (node (lf 50032947060803) (lf 1116998268757917760) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 134702523662358) (lf 61030076833839) (lf 61030076833839)) (node (lf 3219847) (lf 972859988789952534) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 864790088797028363) (lf 8191246163922941165590) (lf 1138823)) (node (lf 12282355879) (lf 8855355988668131672116) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 8855491103254022799424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144045712696983726) (lf 1130525562596212762) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 1008922873824018516) (lf 909834889216999492) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 8043645207327418089526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 8486529206778466173004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 134706147819630) (lf 2089211) (lf 2089211))) (node (node (lf 954862087049461892) (lf 1053928081825677340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 918839882200645690) (lf 12416639157) (lf 12416639157)) (node (lf 69825364418639) (lf 8486511200076538052698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 909801896485847048) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 8634112140179386712092) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1117019159478976570) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 1103503963624030216) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 828744804740546580) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 100059450884107) (lf 104465953177632) (lf 1409392645)) (node (lf 1351817) (lf 1080962874132316212) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 1008922871206674504) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987))) (node (node (lf 783713206245867654) (lf 1035951068658057312) (lf 8781541999571487998020) (lf 783713206245867654)) (node (lf 16174817457) (lf 1080963973643829302) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1080980466318360660) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 1103500669249847366) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214780937) (lf 918820090991411228) (lf 2214780937) (lf 2214780937)) (node (lf 483381) (lf 125351037042746) (lf 483381) (lf 483381)) (node (lf 193520556769312) (lf 9150639026026098540640) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391797) (lf 972878683709308936) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 8486322028001467220020) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 1080969471201968192) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962059) (lf 1130514566540247052) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391851) (lf 828752501322055700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 116553870163979) (lf 7969849213937586257956) (lf 1105927)) (node (lf 11879669901) (lf 8486529193584326639668) (lf 11879669901) (lf 11879669901)) (node (lf 6107603027) (lf 1035947767908483144) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1130525563401519142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 7822230220953321111580) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 9150539923744552026166) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 9371981933915436531796) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 828739306377019400) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 8855355975473992138780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 1008922871206674490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 9150666053121420951658) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 666609712812425228) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1116991671687921716) (lf 11476983971) (lf 11476983971)) (node (lf 13356253318) (lf 8412670166292385923136) (lf 13356253318) (lf 13356253318)) (node (lf 1941733) (lf 1103490770289606676) (lf 1941733) (lf 1941733)) (node (lf 3424627) (lf 7969876226739257507860) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 1035933474257109003) (lf 7969885243834116915238) (lf 221195)) (node (lf 3154468903) (lf 100060390441014) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1144040757645852744) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800375) (lf 1103489672657010736) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 8264961085922410414108) (lf 5704491029) (lf 5704491029)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853197) (lf 1080987063388209238) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 6493929528659879837704) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 1116978477548617756) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 1080983764853276730) (lf 4362477601) (lf 4362477601)) (node (lf 65428391780391) (lf 1103475376321282056) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391829) (lf 7231817308207136849932) (lf 3391829) (lf 3391829))) (node (node (lf 125906229436579) (lf 98961818452020) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 1130511268676403222) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408255) (lf 7231871356900223533078) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 85765799510023) (lf 882806692101259286) (lf 548869)) (node (lf 15369412773) (lf 1053941275965325364) (lf 15369412773) (lf 15369412773)) (node (lf 129207314768067) (lf 9150593972437638709312) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 1130534358420930582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1400971) (lf 1144019866924613643) (lf 972878686393663536) (lf 1400971)) (node (lf 7449600047) (lf 1008906378532044854) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1144050653250650184) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1130534360165761072) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 9150404801462079504412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 9150611981338590085174) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 1117018059967332438) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 7453160220494521352200) (lf 3293463) (lf 3293463))) (node (node (lf 120956816408724) (lf 9371927859933582409756) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953567408) (lf 1053965465221333050) (lf 12953567408) (lf 12953567408)) (node (lf 16040911075) (lf 138001058430984) (lf 16040911075) (lf 16040911075)) (node (lf 3408215) (lf 972854491231813644) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 98961818288135) (lf 972862187813208090) (lf 1335435)) (node (lf 1368229) (lf 8412670159695316156468) (lf 1368229) (lf 1368229)) (node (lf 13758980237) (lf 9372062987713613070400) (lf 13758980237) (lf 13758980237)) (node (lf 24696987696) (lf 138000520839200) (lf 24696987696) (lf 24696987696))) (node (node (lf 385055) (lf 126450683002891) (lf 972886383511928902) (lf 385055)) (node (lf 11216124835161333678096) (lf 8855301946572114755638) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287348821) (lf 8855473095452583051340) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007277) (lf 1103500668712976446) (lf 2007277) (lf 2007277))) (node (node (lf 5838725143) (lf 7527136358968959959068) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1026926274868150330) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 8855473103149164445786) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 7231871349203642138632) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 9371999917527620468764) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1117024657037197370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040037) (lf 1130484879725854732) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 828747003763834900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 1035927976698888203) (lf 130854232637472) (lf 9463472261)) (node (lf 828759099600830600) (lf 8486484157588052852788) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 1117009263874179144) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130534359360454692) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 1053968763756265483) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9371927890719907987540) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 1103500669518282826) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5972860937) (lf 1026906483658915868) (lf 5972860937) (lf 5972860937)) (node (lf 1423172670513905692) (lf 139646433034298) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1859683) (lf 9371981942711529554020) (lf 1859683) (lf 1859683)) (node (lf 3506487) (lf 7969849198544423469064) (lf 3506487) (lf 3506487))) (node (node (lf 1335331) (lf 864790088797077556) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 8043699256020504772672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234301610) (lf 1130488178797658132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 7231916391796985692180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 126450682773515) (lf 882806693175001126) (lf 1122439)) (node (lf 15906152589) (lf 8634112153373526245428) (lf 15906152589) (lf 15906152589)) (node (lf 14295916739) (lf 1053965465221333064) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 1130507971483648042) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 8486313007608072929308) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1035927976699150390) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 9372026969911710318676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 6493920521460625080328) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 8486457122796149047324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833775) (lf 119852807929914) (lf 140200551833775) (lf 140200551833775)) (node (lf 55531981545509) (lf 1103463281693196296) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 828743704692031500) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 864790090273521716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 1130534358286712852) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 7231817313704694988822) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 981870490002604060) (lf 1071957876451164182) (lf 548899)) (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 8855464081656258527296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 1130496975293464602) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000833945388945089052676) (lf 125353654517832) (lf 7969876242132420296752) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 1080963973643714614) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 1026932871938097228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 134703463465030) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339626117) (lf 918820090991296540) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 8855491097756464660534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1080992560946430038) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 828747002958528520) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 8855446047466539712540) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1035953265466703930) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 1130511267736879112) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 972878683977744396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1035926877187244043) (lf 972878684917268506) (lf 1597603)) (node (lf 12416508041) (lf 9150539922645040398388) (lf 12416508041) (lf 12416508041)) (node (lf 15906480325) (lf 1026932871938015304) (lf 15906480325) (lf 15906480325)) (node (lf 1974509) (lf 138001863180320) (lf 1974509) (lf 1974509))) (node (node (lf 1302673) (lf 1035947767908483083) (lf 1071975470918910040) (lf 1302673)) (node (lf 16174686383) (lf 954863182198407222) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 9372026965513663807564) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 1130512371275055172) (lf 2089087) (lf 2089087))) (node (node (lf 86871553228934) (lf 8265006121918684200988) (lf 86871553228934) (lf 86871553228934)) (node (lf 1116998273120780468) (lf 1116998268757737530) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1144037465621479582) (lf 9371999951612480929882) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 828759097586614280) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 819754093060210740) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 954868679756546112) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 747678904554356756) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1053942377691824182) (lf 999906875724562464) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 9371927873127721943092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079569) (lf 125351037157448) (lf 16175079569) (lf 16175079569)) (node (lf 2023603) (lf 138001058676774) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1144040758250029158) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 9371954912317672259668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 1103512765085892696) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1116978477548503068) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 1008918473160097850) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 9150666049822886068324) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 7969885227341442498568) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 98961818337332) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 8633995066380284166208) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726117) (lf 1130496974890811412) (lf 15906726117) (lf 15906726117)) (node (lf 3408241) (lf 909828289731313684) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 139647305891898) (lf 999900283486847014) (lf 1122313)) (node (lf 129753781928076) (lf 8855491096656953032756) (lf 129753781928076) (lf 129753781928076)) (node (lf 981901281160872082) (lf 1053967664244621384) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147447) (lf 1103500667370799146) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 9371756723147742019612) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1144014369366655030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 1035947767908483158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7453151213295266594824) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (node (lf 1144019871287656606) (lf 128649974693946) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 195719848296484) (lf 1130488177992351752) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 7969660049559096819724) (lf 3342667) (lf 3342667))) (node (node (lf 1315106070263537698) (lf 8486367063997741006900) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1477229061188665352) (lf 1035933474257289280) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 69826572574767) (lf 1130494776001740822) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506553) (lf 855766396733489174) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 819754097556504628) (lf 7453367393773962166294) (lf 1204357)) (node (lf 10847144912192639614982) (lf 8412634130898297126964) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 182524098199620) (lf 8855473088855513284672) (lf 182524098199620) (lf 182524098199620)) (node (lf 1080995317913796782) (lf 1130511268944838682) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479126669) (lf 139647037456456) (lf 972881985465417790) (lf 112710479126669)) (node (lf 12819226791) (lf 7527136373262611120182) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 9150566957436944203852) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130745) (lf 134704671424600) (lf 16712130745) (lf 16712130745))) (node (node (lf 810733704834072708) (lf 1008892084880883740) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 9372026953419035902006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 1144046255204073558) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 101164196823048) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 8634103132980131954716) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1144039658134208570) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 1130514566271811592) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 6051207677487115059220) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 882796790993436704) (lf 1409359877)) (node (lf 11879620745) (lf 1026919677798563892) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 1144026463994478664) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 138003608223776) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 1144034161180262490) (lf 8781623061066245931070) (lf 1302663)) (node (lf 1450129) (lf 1026920777310076982) (lf 1450129) (lf 1450129)) (node (lf 5973401673) (lf 1026937269984608340) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884563509310) (lf 1103512763743715396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214780949) (lf 8855301932278463594524) (lf 2214780949) (lf 2214780949)) (node (lf 32439015923739) (lf 5771952186) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 9150612004428334268512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 882806691161735176) (lf 3244337) (lf 3244337))) (node (node (lf 6509830175) (lf 8043600170231632674868) (lf 6509830175) (lf 6509830175)) (node (lf 117111747289283) (lf 1026926274868215872) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630361895557480490) (lf 1130507969470382092) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424615) (lf 891794094777696276) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 105557411708939) (lf 7010555471708161441828) (lf 13221666949)) (node (lf 15771984035) (lf 8855446060660679245876) (lf 15771984035) (lf 15771984035)) (node (lf 16107962512) (lf 139646433149000) (lf 16107962512) (lf 16107962512)) (node (lf 1859795) (lf 1130512369261789222) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 7084360458003596869660) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 16644776148) (lf 8634112170965712289876) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 8412634117704157593628) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 1117004865827602490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 9371999958209550696550) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 8781623031379431981064) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1035926877187293236) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 954868679890862144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 138001058529300) (lf 16175177933) (lf 16175177933)) (node (lf 3506545) (lf 7231979442191768993812) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205138888510980100) (lf 981890277923356679) (lf 8781505954281794551846) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 9372026952319524274228) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 1053968763756265544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 134702523875376) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556941843) (lf 7822239228152575868956) (lf 3556941843) (lf 3556941843)) (node (lf 34638307581975) (lf 9371927874227233570870) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 1144034160575987798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 675614713043927048) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1035913683047989276) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1026940568519524410) (lf 4362592305) (lf 4362592305)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 7231799293808627335180) (lf 3457357) (lf 3457357))) (node (node (lf 12148056227) (lf 9371810779537410097204) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1144019866924793920) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 138001058545686) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 7231862349700968775702) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 98965106786356) (lf 8781541974282720559126) (lf 1204359)) (node (lf 15503646887) (lf 9150503893848021368884) (lf 15503646887) (lf 15503646887)) (node (lf 182524098150412) (lf 9150639008433912496192) (lf 182524098150412) (lf 182524098150412)) (node (lf 1974385) (lf 1130534358689366042) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 1035944469373550603) (lf 972885284000301124) (lf 13758472325)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8634103159368411021388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 138004682702958) (lf 2056427) (lf 2056427))) (node (node (lf 954862087519248516) (lf 1080949679992553500) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 954868679756480570) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658228184424664121374) (lf 9150593986731289870426) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 972852292208558088) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1144040757645852730) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 1130525561388253192) (lf 1974503) (lf 1974503)) (node (lf 3408225) (lf 7231799298206673846292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 100064886734902) (lf 107764488110112) (lf 2483134469)) (node (lf 12416589961) (lf 1116991671688151092) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 1026937269984591944) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 1103489671851704356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 1035951066443415563) (lf 8191327254005001420868) (lf 1187857)) (node (lf 16174686353) (lf 1116992771199664182) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 1117009263874195540) (lf 6510288981) (lf 6510288981)) (node (lf 140203773386943) (lf 1130522267014070342) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972959255) (lf 954848888547246108) (lf 5972959255) (lf 5972959255)) (node (lf 483357) (lf 126450682888250) (lf 483357) (lf 483357)) (node (lf 15101321437) (lf 9150666047623862812768) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 999900281473581064) (lf 3522869) (lf 3522869))) (node (node (lf 4362346513) (lf 8633895980591412068404) (lf 4362346513) (lf 4362346513)) (node (lf 117111747289221) (lf 1116998268757803072) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962027) (lf 1103500665357533196) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441003) (lf 828753600833699860) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 119855827861562) (lf 8781505953182282924068) (lf 73735)) (node (lf 11476967565) (lf 8634103146174271488052) (lf 11476967565) (lf 11476967565)) (node (lf 6107619411) (lf 1053962166686400584) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 810733700605444124) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 9371900852629469298742) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 8855491114249139077204) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7969624018563054534664) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 1053958868151468090) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 9372063010803357253738) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 6051198665889813790732) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 1144013269854797876) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 8486457142587358347328) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941709) (lf 1130512368053829652) (lf 1941709) (lf 1941709)) (node (lf 3473779) (lf 8781532965983954173972) (lf 3473779) (lf 3473779)))) (node (node (node (lf 352267) (lf 1053947873035026439) (lf 8781623047872106397734) (lf 352267)) (node (lf 4228243499) (lf 918834384642457654) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1080992560946430024) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 1130512369932877872) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556941829) (lf 8412535038512355262492) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 1117015860944044118) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 828744803935240200) (lf 3326223) (lf 3326223))) (node (node (lf 2214830093) (lf 8412697168098940895260) (lf 2214830093) (lf 2214830093)) (node (lf 106115691389105) (lf 1117012562409111610) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7305604284502109274124) (lf 3424597) (lf 3424597))) (node (node (lf 1482917) (lf 981883680853655604) (lf 1482917) (lf 1482917)) (node (lf 99740291179273090748661770) (lf 9371927879724791709760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 1130512368188047382) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3441023) (lf 7969741119849947774998) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286731) (lf 85771235573788) (lf 891813891356016662) (lf 286731)) (node (lf 12148056197) (lf 1080962874132201524) (lf 12148056197) (lf 12148056197)) (node (lf 981896882577490058) (lf 9371954901322555981888) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203907735783) (lf 137999044313114) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1663115) (lf 1144019867797536832) (lf 7231979457584931782704) (lf 1663115)) (node (lf 11879702699) (lf 1026920777309962294) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 8634031101774372962380) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371723958) (lf 138001461477438) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 9371972910223507357750) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 1144039658134208598) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 7969669054559328321544) (lf 3490073) (lf 3490073))) (node (node (lf 120956816408716) (lf 8412724189696705167388) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953518256) (lf 1080987063388209210) (lf 12953518256) (lf 12953518256)) (node (lf 15504007367) (lf 1103486371437723656) (lf 15504007367) (lf 15504007367)) (node (lf 3424599) (lf 828753600296828940) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 1008905281906409524) (lf 828753601236353050) (lf 1597579)) (node (lf 12416589991) (lf 8486457135990288580660) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871749) (lf 954875276826345544) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974511) (lf 16443179040) (lf 1974511) (lf 1974511))) (node (node (lf 81605370723245044590002182) (lf 131950455947350) (lf 999907981276201030) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 9150449851752004452406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106603593) (lf 9371981929517390020684) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261))) (node (node (lf 5838921751) (lf 7822284264148849655836) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 1035933474257109050) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202699612319) (lf 9371981937213971415130) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 7305658325498614562824) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 9372026939125384740892) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1144046255204073530) (lf 1613893) (lf 1613893)) (node (lf 2040049) (lf 1130485979237498892) (lf 2040049) (lf 2040049)) (node (lf 3375461) (lf 7231817312605183361044) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 1053942375476805639) (lf 972881979022753824) (lf 10000343173)) (node (lf 1400875) (lf 8634058110177997701172) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 1144030862041055304) (lf 16175079629) (lf 16175079629)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 1080990361923141643) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 8486421108292781178934) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 8634085149367948017748) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 1130525565817438282) (lf 3162371) (lf 3162371))) (node (node (lf 5972959241) (lf 1035913683047874588) (lf 5972959241) (lf 5972959241)) (node (lf 1564735) (lf 954875276826345530) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8855491123045232099428) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7969876220142187741192) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 98960878813236) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 8265060184905422045248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224435015574619766954) (lf 137998641659924) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3309935) (lf 855785094202769428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 136347495383051) (lf 891813892429758502) (lf 1237127)) (node (lf 96768433094796) (lf 8855473082258443518004) (lf 96768433094796) (lf 96768433094796)) (node (lf 14295916691) (lf 1117015860944044104) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 1130511270018580522) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 8633886960198017777692) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1053942375477067830) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558295504352788506) (lf 9372062998708729348180) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 828743704423596040) (lf 3227913) (lf 3227913))) (node (node (lf 981871590655615114) (lf 8634031075386093895708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200551833759) (lf 123151745466426) (lf 140200551833759) (lf 140200551833759)) (node (lf 195719848542276) (lf 1130484879457419272) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490121) (lf 7010429357724455305228) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 8043645206227906461748) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 981890277923536960) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929839) (lf 1130488178931875862) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 738672804677025814) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 7231979443291280621590) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 918833285802065972) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053962173196812426) (lf 9150611986836148224064) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773485231) (lf 1130500273828397082) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797105876965343236) (lf 126450682888203) (lf 8781623053369664536624) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1116992771199549494) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1053954470104973388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 138001998348358) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 954848888547131420) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 9150639002936354357302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1117021358502264918) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 738665108095631368) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 1053967664244621370) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 1103490769484300296) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 7969849200743446724620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1053941277911760948) (lf 8781623041275036631066) (lf 7158066364012550996100)) (node (lf 1515687) (lf 9371900851529957670964) (lf 1515687) (lf 1515687)) (node (lf 13758931085) (lf 1035940071326974024) (lf 13758931085) (lf 13758931085)) (node (lf 16175177905) (lf 138001997414432) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 1035947770391609434) (lf 7305793463174249873470) (lf 1433745)) (node (lf 16174686383) (lf 100061330079798) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 9372062994310682837068) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 1103500669115629636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100065692762246) (lf 8412580074508629049372) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228341787) (lf 1144019866924613690) (lf 4228341787) (lf 4228341787)) (node (lf 139653010940062) (lf 9150666044325327929434) (lf 139653010940062) (lf 139653010940062)) (node (lf 3309867) (lf 7010555456314998652936) (lf 3309867) (lf 3309867))) (node (node (lf 999903581552459926) (lf 7527091336166825705524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 105558888218688) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 1130496974353940492) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506533) (lf 792714901499150356) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 1144014369366392843) (lf 972886377069330464) (lf 11074117765)) (node (lf 10994736881380318601226) (lf 8412724202890844700724) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16107962572) (lf 126450683002952) (lf 16107962572) (lf 16107962572)) (node (lf 2056419) (lf 1130507971215212582) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 1144040757645852683) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 954863182332723254) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007636) (lf 8634103163766457532500) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227907) (lf 1130534362850115672) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 1144000075715379228) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705591) (lf 1035940071326974010) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 9372026978707803340900) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 8191246156226359771144) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 981883680853540916) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 1103478675661520916) (lf 15906726093) (lf 15906726093)) (node (lf 3441009) (lf 972878684514615316) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1140924421) (lf 105562176553024) (lf 1071957877524906022) (lf 1140924421)) (node (lf 129754184581260) (lf 9150639001836842729524) (lf 129754184581260) (lf 129754184581260)) (node (lf 1744981) (lf 1080989262411497544) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 1130522265135022122) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 819740897981153308) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 8634058111277509328950) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 1053962166686400598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 7969660047360073564168) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 981870486714236956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287591070) (lf 131948912230458) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789637) (lf 134699301470216) (lf 15369789637) (lf 15369789637)) (node (lf 3375437) (lf 8191020978444014092300) (lf 3375437) (lf 3375437))) (node (node (lf 1315106069256880132) (lf 8633941016587685855284) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1477229061188648968) (lf 1053947873035206720) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 69826438324327) (lf 1130496975025029142) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 882787994900365334) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 98959939239947) (lf 8191237156723686408214) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8486421107193269551156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495237412451287052) (lf 9150620994035402981440) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144046262788374702) (lf 1130512368456482842) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758505101) (lf 1008918475777507404) (lf 1071961177267748926) (lf 13758505101)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 9371927886321861476428) (lf 52232775720983) (lf 52232775720983)) (node (lf 16711884985) (lf 138003206307928) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 1026906483658801180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 9372062982216054931510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 1144050653250650198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 855758700152094728) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 8855464061865049227292) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1053968763756265530) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1103500665089097736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 6124994653782087483412) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 1116991672963498036) (lf 882802288551657504) (lf 2483101701)) (node (lf 12416491657) (lf 1035926877187522612) (lf 12416491657) (lf 12416491657)) (node (lf 130305886822541) (lf 116554004594760) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 138004682096672) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1144034161448697946) (lf 7969885260326791331908) (lf 1433735)) (node (lf 1974449) (lf 1035927976699035702) (lf 1974449) (lf 1974449)) (node (lf 8120901719) (lf 1035944469373567060) (lf 8120901719) (lf 8120901719)) (node (lf 140204310388959) (lf 1130534361507938372) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1543675913) (lf 9150449837458353291292) (lf 1543675913) (lf 1543675913)) (node (lf 11584834533905444192282) (lf 119852807815226) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818520) (lf 9371972933313251541088) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260721) (lf 891813890416492552) (lf 3260721) (lf 3260721))) (node (node (lf 4362346525) (lf 8264961099116549947444) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311491) (lf 1035933474257174592) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407546245323) (lf 1103489670241091596) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457383) (lf 972858889278324756) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 9060286522) (lf 972878685588357156) (lf 13221798021)) (node (lf 1053937981793255562) (lf 9150593965840568942644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1008926169741606984) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 810733699665920028) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 8634031089679745056822) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16644833497) (lf 8855473099850629562452) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 5682227753418909384712) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 116554004594746) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772475619) (lf 9150666050922397696102) (lf 15772475619) (lf 15772475619)) (node (lf 3342661) (lf 5534689831825006821388) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 1053941275965210676) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974509) (lf 1130507970007253012) (lf 1974509) (lf 1974509)) (node (lf 3359091) (lf 7305793440084505690132) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79174032212100) (lf 1026926274868150279) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 4228259887) (lf 9372062981116543303732) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 1080990361923141704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704425491) (lf 819740899860201500) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 8634085132875273601078) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 1026943867054456918) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 6051207670890045292552) (lf 3244303) (lf 3244303))) (node (node (lf 1946378261) (lf 1053928081825906716) (lf 1946378261) (lf 1946378261)) (node (lf 4362592289) (lf 1035947767908483130) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 1103473177297993736) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7969669056758351577100) (lf 3490125) (lf 3490125))) (node (node (lf 15369281699) (lf 918833285130944564) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 8412697187890150195264) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 1130507970141470742) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 7969732112650693017622) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 98960878764043) (lf 101165404782618) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9371864822732938641460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 9371999937318829768768) (lf 13758980293) (lf 13758980293)) (node (lf 24696987758) (lf 137999715434528) (lf 24696987758) (lf 24696987758))) (node (node (lf 13758603405) (lf 119855827861590) (lf 999906881764573252) (lf 13758603405)) (node (lf 1369129474381430800) (lf 8412580088802280210486) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 103367511405016791359471638) (lf 9150611993433217990732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 1130511271360757822) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1116978477548388380) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 105558888153146) (lf 12953526455) (lf 12953526455)) (node (lf 105785658223678075989245982) (lf 9150612001129799385178) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 999873890375434248) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 9371981903129110954012) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1080992560946430010) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 1103512759717183496) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 7305586274501646270484) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 864791188308672523) (lf 108863999754272) (lf 4630618117)) (node (lf 1515697) (lf 1144013269855027252) (lf 1515697) (lf 1515697)) (node (lf 7449731147) (lf 1035944469373550664) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1103490771363348516) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 8781623064364780814404) (lf 1140957193)) (node (lf 12953460881) (lf 1144014369366540342) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1144030862041071700) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443678942) (lf 1103503967784779846) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972877321) (lf 85767678918684) (lf 5972877321) (lf 5972877321)) (node (lf 532533) (lf 128649974579258) (lf 532533) (lf 532533)) (node (lf 15101321433) (lf 9372063005305799114848) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 1071957875511640072) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 8855256909476329340980) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 1144019866924679232) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 1130525561656688652) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457387) (lf 7231871355800711905300) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 119856096297018) (lf 828755801064947750) (lf 188423)) (node (lf 15906201741) (lf 8855464075059188760628) (lf 15906201741) (lf 15906201741)) (node (lf 5839151171) (lf 1117012562409111624) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 1130500274902138922) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 8043591149838238384156) (lf 5570224147) (lf 5570224147)) (node (lf 3557072917) (lf 981884780365398070) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 9150639019429028773972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 5534689829625983565832) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 9371864809538799108124) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117047) (lf 1080980466318344250) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442787) (lf 9372063014101892137072) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 864790089333997620) (lf 15235080355) (lf 15235080355)) (node (lf 15436669062) (lf 8634031095177303195712) (lf 15436669062) (lf 15436669062)) (node (lf 1957999) (lf 1130514567077117972) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 7969885233938512265236) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 1053947873035026443) (lf 7969849217236121141290) (lf 614411)) (node (lf 7449468971) (lf 954863182198292534) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1117021358502264904) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1130514568956166192) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704425477) (lf 8486322014807327686684) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1035953265466703958) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 7010438362724686807048) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 1144034160575987770) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 1103478674856214536) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 101164465258508) (lf 3473749) (lf 3473749))) (node (node (lf 1351813) (lf 1008905279020531764) (lf 1351813) (lf 1351813)) (node (lf 99740291233317385788735498) (lf 8412724209487914467392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361574202983892762670) (lf 1130514567211335702) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473791) (lf 7231916392896497319958) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p36089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e1218e76a3871a6c329864706260e1c1b551af872212641ec47098e1206a48e14709a35a02048d88e49046a474c3848e5f235e02dc8e181cd23960a0c030869f0d3a45fc70791d7042615dc2be8e7d2222473c73f80a70b5a1bd4366876b238a3a0c26e83ff07120f728ebd17f1c1e472c14180610e461b4437b80a7033647568e28e828e131a6c1488708a3a71a7403d807d1c1e397c8b4829123a300a412b51c39cee090c8e151cf8d3e1a6c8bf8e0f033647362988e82a3971a7c34e843f0886472673f91111cf9471e05d8023025945fe041917ea38b1a7c34d8530a38738946c0813b1be147068888ec0a36346c48d651bf9c2e444470c42a5854a029a8dec08b053e46ee37591b98fe61cca611c69d0d36308c60d85ef18291c0638091b78fc21bda8d8c22523610a9637d82a50e731b5439c4005800a0f5a8dac07b00fa38328d8c6a1052a02048b182688e1f1f1438751858d3602b48b751638d3a46d211ac6a10d3a08d40409163230a0a548d88269236b076c12b51b1a30a3a748d5c69b06fa465e17f836aa30b46148cb51a185e60dcc8da51979cba08d404091ab0d364684742828b2362465c1b7837d22ea02ea8cbc23504b639cc13d807d00c21a6c0d68ed122ee029c37b86d10e4646041799196a36346847428e370d3603146d091b1035246dc8cbd19706d546de3298647047a0c4a8d8c28b0d360acc1b751a1a2c6391472e81c7046a0204350869d053a09a414882570052468c70e807b234245940648e36a3430a4434e82350102095c00f91ab22ee02ec0d68ed0a2cb09d4030869b014e45f437b83730da20dac39182f30421458e11a869b04ba09847398e8500fa09cc8b1818d035a06a47688e051c6e45dc02f80c9014e1bdc368872322ca39748be918106e60bcc1b55165a2c6063411a825d1ce601f41308e8504e606b476891770352381402f8e370192029c37986c90e620a7c34d837322ca0daa8ced19d0e3d458e71b9163236e36828b1d1b1016e468409d9162a36f08dc74e51b5853e443410851b38fe21c7a8d8c23504c246be34d870986e2464c1b74235846a02c48d74235a35a38dc350870904da46bc0d48e05027608d28d7d1ad05161a6c8d74235846a36828d7d19706dd460e3f9870a8e1337048d68e370182460c14580790d3e1a7434d825904ae3914014802d007a468c70e817101161ba43648709235e0dbc0d681a9081e3b447028ec901ba13740ab51afa32e46b6350869d04d609bc0428291235146ae350869d0d3602a405680af06de0ae4067826b04de46a60ea8256a34f1fc43ac518d8fe61bd28bcd18d0df51c4e05391790e25469634f81678106059a8bac6530c8e019c034831322e9468e0d29168a343050409d8de51c0a0384095519f8f8a1c928cec7f10dc5466e20883faa3331fe43eb519786fa3a728cac0c922f9464e18f8386a3231094205518f810e103a8c6c21123171b54393518982d600ac20747fb8ff61eee3fa87baa30f1c9c05386d50df545fe34f917ea30b38dc8c1c18d0d3e063c0c88e1d1c0a020c8bf5181839a08428b1d1631c0945fe074816aa2fb0a7c8bdc0a70e6245e63f886f2a2ef1a7c34e8441087a3b0c8888ec8a2eb1a6c05a80b706e145ce34d9171815a1f4605783708db71b6c3e85121a2421aca8b7c38706dd45b60658076a2d7199c8aa86b2a2d31a7c8b3c08302d5436e33390daa2cb0bfc74e516386023a721b6c6670d190dae1b680b906d51e0e14c861a8e8f181c36046df898a447a0efc6df0e8d07760ee81df0cb51b863c186e10f3614da8b0c47522bf1e0434786dd8dba1fb28aed14722ab45543fb515b837214e28acc6690d15455e33386b48e771fd439d51518cc645428aac6e10fc61a3a8a9c67507a6126a8a8c2cd05d5453e0d6852ea29b199c347514b8a7211643cf91498efa11d28a3c6730d691cfe3fc873ea28b14dc3bd87f50f39450e22e84e2a28313ec355513f895a0f4c861513d824e0be289dc65d06561a623edc7db0c791df63f4877ca2731a6c33d86c08e0f1b7438351378ef21e363fc878c8e871e343fc87e28db31b643a182f8a26b126c899c77922631fe43c1512fa256196a896c38505630b0c15880baa25700a40158560a253142404a8186a24f19e42589125824e1272891c6b12243187c3fb87f90f95447e345911d8a6e446e3f387e90f3d4466253911788b211ca88ac01500560f12889c39b080d4446043839b081d443e151910d8e3e1fc4398510b815a14aa0ecc69b0d55075e0eb81d90cb5442603583daa20f039c236510581c2045a881c5dd0d55440632e867b0d3143fe34d869d174543f633d86810b5143ee1468618880f021c20350f98a7a1aaa87bcd9509ba3672878c087072a43c287ac06b07260f72879c06501a601da878c41f080d43be33684c90d1d43b62ee86510c8643ae28486aaa1d30fd42d950e78d1a15a4872c7e50f531fd43d450e38ca2190c2ee90e18a021aaa86fc3f509cd437633385990bbe436e34686b321b31f8c86bc7f90fed33ee33584b70d1d332686b8cc9095233ea86bc4af097632ea86ac66d0d1d434e869833906822472869c935067a2caa868c46508ce00ba867c5e50bce029a866c1db051e087a865c50d08ba1382864c4ad2189431e8638aaf098a2b82863c4af09662aca862c3d307d5) (ReplayFast.packedGroup 6 0x484e91a92232426383a91fc22104d148e61be8e10a46b48d491386530c8e1a6c159836b06de06a411f822b062548d691a86530c8e48e470982b3247a08fc115830ea47b1a6c34e923d06920d3c60f523d8d361a74588834b154548e611f917f0566194c3238311246a1a6c34e92391546307c1a78e86a473194c3238311246a1a6c34e8e8706960d2458852358ca6191c34e90ff05660aa45949235247a45fc11f8311247148d634d836f034a38447039227047a486491a523d847e384291dc34d151548e6545834d1d0d48de128872d0e561f843f987230e6646048e7834d0aee0a9c30e8612a46b379c09d8d6ca46706a41895223a44e069491188b11ced48c633885110d6948be751843f1d5148b634d9227245706941b8517f834645fa914c0830d3e038c0bf8168a44f0a64912c28b0af5488e0d2869b053a15ec14c916f916245ba910c13b22af04dc6e347f78ff21fdc8ab521f9c1a16b470c50f7a1ee35b290ec58b0c35486e13982751c8d486634d81a906020dc290bc0e32345485690a92171b4a05bc6d4521782f205c46e252159b8e381c0ba8daaa427482c908c299241f1a6c34e920d8c36167430b48b18d3622c2904c06703524822905c29d0af54826180812aa3fb47f46f3818f1bd1481e053918d0e551ca63f88728a40b06b405d52018d3e1a7473591111cd1459604282910d3a095c0e29164a3871a7c34e840b23f61044019808ca36f01848c082170afa39a275cc7e10e451b9e3f086e68e131a7c34e8d9522223642380c05f014e1c04094457b9d7215ec8d891c304721c22458c36f063e0dc2384d1b70af61a7c34e82430e1244449028dfe8e13090c11a87090af646dc90088b1240b3654901c13b1c61480603082790d3e37fc6f58d6b1bfa071c06384430afa084c00283e521e237ea8ffc257005a103a8fdc69f0d3a021c888840b084a36e28f1c0c9018e35c2611c69d0d36304c61185e9183d46de8db86a123c646b404091fb236e3ae411a843f00fe1c2434e829104ae00a40e291a323fa459406480c7048635c28fec191032e381a8fdd1b71d7208d421f807f0af61c2434e91fb1bde02141488257005207146f491a30192379c0c79164a3f71a8412391e3847209a28dbd1b10af6470a75cd1b11c9a46c471091b10af637b4121813b1af115ee8d891e30af517ee72b857d1d7115ee8d8857b0bf622c472b517b8fe61baa368d17b054517ee11a91b10bf615ec3688709236e08d42be8eb9116346448d646cd85e64602364c69f0d3a382c70c857d2222385a2bdc1a922fe17ec2bb91b1046a15ec705857d1c2e019c1ef457b846a1b440d485fb0e1246c42bd917f236a16b436491c51cb51b2621f857700ce09e40cd84dd0d920f7c72a46c98d3e1a74458839107fe1dac36686f5014e0324710457b846a1b440d4917f236a17ec38485790af6073403085ad04f21a8434f869d0d360934394872b0d921b34398872123020bcc1b58373054217a469690ff04d2080426f833503ce352c8fbc569233318f48cc87a6a3b70cc45bc46d1835245fc8da85fb046a1c248d8869f0d3a391c706857d1cd244448e291f71cd639c40cd84dd00c210fc13c80a70dea1b343b586f30d921cc48b282a3001a17841ff45fb835245fc11a870904f246c434f869d0bf644448e291db23c6391c7388e0d1cd6111403f91f700c206a48e28e710d36066c053917d0dee0dcc368836b0e460bcc10b51f78192388a8f1d1f723c5476e0d485fb238a45fc11a870904f246c48db85ad23f6382c8ed8e5aa3f701f403081cd239e47be126872123db1fcc39551db846a46c438485fb236e16b421f824700fa09e4350869f0d3a066c26e88b104d208e411d91db014e1bdc3688e4d0e46473a8edc0c71b0946de03e81a9238a1a7434f911122fe386472b8ec70336073422291faa21f46dc391475980c2473a2fdd1ad0eb201f48d891db035245fc11a870904f217ec70581cd239e1c84366872b049a16b48c88e188f87178c69345fb8d421d641238269235a01f48d891db0c8e193c2cc81a922fe08d43848279019e464436b85fb0f86395c0e691cf0e421b34395824d049647f48f791ed221d47f634f869b0bc6349c11d81531b2a031c8b247c38d3a16b41988b968bf71a84123826904f21a7430e823b221e16b45cb85fb0f861b2439883390541443e72b8d95239e031c88751fba2ca032471851f9831e05c4053808d1cdf1bcc3f886e88eb347dc8d891e31afa39a40d4917f0d461a848d68269040202043ac804f07ce0f947378e67019e10bc1e680a1090a06128f1d1e3235947de0d4869b23e60a441b7837106020e1a8fac0c3054547ce350823b04d1267e2f1899ea3e31a7434d8b9d0bc62e5a8f7c69f1a4a2e640a8899ca3db019c03b91eb8d46011402381888daf10fc2218eb88dab1d8405386d70df9001638f87270d921b54371875f00091d668d891e323b608d438482791c8e39a46be8443018e4644735839107ae1d643af86c90daa1b8c39380750006084a8f4c1a900ce02ea8f3c6d123cb1bdc05351e383521a6c148837104ba0c0412251e1814e1bcc37b86c90da21b8c3ae8005800a01d28efc7e10eb9477639387990ebd476e03080631ca9476610991d7838a095a8e7c1cd04254646040869f0d3a4642384c709239e36048e9c0c51c49)) (q (ReplayFast.packedGroup 6 0x1ec6f681ad1bee0a040c6805d0e4e1e6437d80a70e461f843a7872d0dde02e434d869d06aa37bc0e6833306ae09442fa928e86ab0d640d58de700f637a4062825b2546369a08fc07b0502063405c80b10d3e1a6c34e8e330e4e1c7c39187990fe21f8437d87310e9e029c1aa83331bde095c016840f053e37fc6f8843f251d01be08f806e8e0b4a14053406f80de4a0a381c69d0d3602e492543db8b5a3992130c28300ba031c05386f30dee1fc43f087310e460a9c109861d0bc215dc61141af84ea02e434d869d0c36185c2bb861d04264434153406f817204ec1308e35035e4a341ac869b0d3a381c03783db04ea0a0c94a8e2487b702e4058805d0d361a74714837d1c4a031c1ed8e370c36185c2bb861d054e1cd43f087230426473c8ab462984ae388a1edc5df0af506be09d8359023e09840d78e0684c306b471541af8276047c71a837300de38aa094c7f50fb218f2037d28d027602e434d869d06d60bcc0378275050618a4712406f80ba03740d78e31087a01ec0c680b500da4a6c39387990df61b4c38280a70252478c03784991c5e09840e383db0712003a0d7c18d017202c434f869d2222103c717802d0932095c0948e230e0609ec8cf9180823f047c1ac83471c0206ba952c23f1d31380608f806d1c021a7c34d92a4a5231a7c34d929106920d345bf4a9b8d3e1a6c54d8bfd069e2c82953c6e70e69488e05c80b10d3a07140e69222a54b14fc29452a3806605c404552a19ce60964722529fa32239aa94ed24b1cbd4a4e13e82731cf14a066d592291b8d165e2cb861a907f16b4763435986b220fc940928d82763882945c2851ce54a061ac813b045e38a28ebc13b1c450d6641f814d0bf2069c0d2917f031a01746f68de91bee380c92a80c5250e37bc03e827d014e1bdc3f0875d06b20bcc9408dff0b5a475c7025281817202d4058805d0d3e1a74888840f1bfa00b41c48395043e37ec2bb925787ca0f5a1acd17f034e380c94381a51bee20fc6f692551bde09f46f480c5031a017403e80a70df21f143a891d71c0a1abc1ac83791bea089c6f851d781721a6c34e884f8b1a186a41fc1a7034a45fc0c6805d2502213c6f48df71c0603141409287107e4a2c05386f70fc21c8c719c0b901621a748c0821123ae37ba41fd17f034a213c6fb82811bd2031494086530c8e083418b805d070a37c41bc883f2519213e036884f1c6603148f18e249c674a040d3917f031a02c402e869f25260a04719813b1b8e38d491480e31b5605a403c816d25361c9c3cc9256a53702e4058869d230208448abd1d71c45213e0d39157109e4a6609d8e34a2af031405f8dab2452455a94bc44522ed213e9498281250245fc0d286530c8e083418b814d0bf2063405c805d0d361a7409d9297109e0adc30b8b151c6e1784867910fa21e085a94bc0b90d361a7435786299c6e18a430b52958582185c71b5293834a4a0a314c6291c6d4a4634f869b15ea0d2c54152858df21f143a85281a50a06948bf805d0d3637a46fb80c505024a041c2927f06f24a3442a834f11094a368bf8de9034a37dc1bc81a71c064a1c0c6917ca50345fc0d38e03250e06946fb82811bd203140c680b100ba1a7c94580a70de61fc4374928d1b4e00cc7198dc301c64a02947d24b1c094a368bf8de9245205046e1528b80fa01e46f7928984b6369a943c69f0d3a10f42208dff222237f2942c1a505ea4a0e09d8e2aa503022c0b68168a4ff39e417a8df0a4fb1a6c145922aa47748ec594518d801e029c8c686ca8e5f1e64397527b8d3a38e472f91a9810a46a293cc0e124ef019c0d5812ca4eb07541355273850e391a938c0e124111d863a98760a4df0a34925526d8f321c42737ce6f014d49ae72f83331cf1465e34d9196a4ab02149284e33826e4952700ce331c01098606280bf1c4a387c1308daaa4d30ccc125526788ba143427152658a1a34da931c69b034a0a2c1b7526180fa092a92fc33f24bb0ce44eb525b8676496619f8b28a4a31a7492852578df61bbc053843d0882470c71847498fea1d22910d16901c645fc9108dc324ab05046f452538e5e1e64377525183b60a3c12b496792ce28a407d88e692cf03e40808966a49f1e6436947138e26070a926c7c50df138ce7198de9028e35aa719c13f027a35c2700ce011c6604ec6cc524b8c56185a924c45b0986458236ec6dd0f01490688d85388f1f1fd43c747e78fd21f9a91ac6fb014d484e709917f1bed458e8bf8e108ef71fd43bd45f9a46a484c2fc9163248238aa923c40f1d45490e1178e86a48345fc6fb813b247f3a1c91ec2431b11488e12b8e64a2c745fc91e92412446194c32386a122c548f691186530c8e1a8491d9163862e0c4410d9163247d48ee1b9869d247517e6909869d1c2617e49218373247748f491d90fea48748d49098e130bf249061c291ef8d3a49022fcc5f9017248d470792131c2609dc32986470d361a74179821b1c160c3c18f91ef052638747038379183e1abc8e28e1aa3df018470691b5039a47bc8c045f9a46a490c2fc8e0aa487488c8b19242a48b0c7c1c052438d4209a41108e10a48348f459445f9a46a484c10683850bf1488e3508085010209aa2fcce072426382c03092351c1e384c13b869b0d3a064c1bc80c9165221fc60f829f22fa0d3c39a87e10e46085c90785f91c39) (q (ReplayFast.packedGroup 6 0x1a6c350869d06664a7493d92ab810a0a4c12b81d50c2e02ec31592a9819e09ba951c0850d3a0a4c12b802d0d3e103a94fc5771bed4a76199844109ba01ec02e869f0d361a7494a8e6b1c4647ec043840b018a00cc20891f904e209dc94e52958d361a74149920ca51f16441ef528d8d361a7430b85970c5639f2945ced109323812944c69f0d3639946f78e711ce612643578cf4a50f46446df4e2d9d4e36d426e8e2ca3f739c46d784dd253d38be71786d702e247ea41fc6af107d1bf637e80a6849f0ccc2d6824ea50b380c26e8dfea4af476c92b52838d3e1a747508ea722221374751527ba402137473852579cca09fc754524b814e1bcc3f886e300e945de208840a80df01bc1159176a44717e490f8e1ca3c316b41ff49858d3e1a6c35784dd1309476e13e928aa3871bcc3f886e300ba470601c83e500e946fe2078e6aa35746ac74c45978d361a742cb519f80ba47828c3d1111d8d45de03792550d42089413446d78dae3b0c21d8ec8a2af1bcc0534e2da3223a8a3a7d29304ee3992314c69f0d3a10f422091be86b302e4058869d038a0734314406f8d3a1a6c05c920d00dd047e34f869d087a110475191111d4101be03781a9023e09861308283050a393a130ce5d05023aa208fc74f00de06a408f8359031a02e4058805d0d3e1a741308e5d1c3a38dc7548ed122ee01ec05386f30dee1fc43f087170e4638b47398257005a07140ea840f1c8a3b2401b84dd1bee08440f781470aee0bcc2b18e9d1d9e4a4434b8a9b0b5238ce16083849c5b0d6470e807b031a01748bb80a70dea1fcc3958885866607341254355a3223702130c74f00de06a408f83590d3e1a741308e5b1d4e386c1aa8e710666221421f84431b5b4704763488586aa39c40e683591c3601ec0c680b100ba1a7c34e80a70dea1bdc3f987e10e561d7412885ad1d8e44442078ec107120e542be92571d650d561ac8e1b00f6063405c80b50162017434f869d04ae00b40e2840f1d8e10fc6fb85770afa0f7476042618e9e01bc0d4818d00ba1a7c34d84451c5a0e141aa888500f6029c37b87e10eba36b41308e211c9e395c72486af1c65433e1bc8bfc84c309840d48385017202c434f869b0d3a07140e3922304ae49ec3578e231cd638ce1bc84dd17f90986222818d00ba01ec05386f70fc21c8c0d483851bee08442be82f3219e1abc71982611c62137494850cf8aee02e405a80b10d3a3a847328257005a0f82719c6af04c20de4719929084c301ec222869f0d362ff41308e3389ba39fa442c06f03520e142228359031a02e4058869b0d3a382c7098e071c1e3834357837904ae22140e2826086ab01bc0d48e2d070a11141ac818d00fa0d547058e131c0e383c0e6837904c138b6222874f06b20634058805d0d3e1a7471685f91c1638cc8da8e0d243e029c2d69111081e1bdc3648e1707120e543f08e150eba495a719c359031a02e405a80b100ba1a7412b825b005a07146d480791bee15dc2be83dd1c2d38b6222874f00de063405c80b50162017434e807b014e1bdc3f0872306aa38b47108e2304ae00a494d82f3025d38b6222874f031a017403d80a70dee1f843ae83551b5a1be43e287970de61fc4374806f035238cc3578e2d09ba39ac12d92a31b7538ce03d8e6504b64a8c6da4e2d831a02b428e85331bf718c422a4db9865e2dfa6d6c0b90162017434f869d07e2103c0168389072a095c7338e47184648021aac4450e9e063402e807b014e1be43e287510dee1f84391875d0de61fc4374806f035202c434f869d06aa4444205840f08220e241ca91911bf636b47168db902e2470a6d6c07b1ca636b401c8171011938b602e8e018afa473a6fdc05d1c4238bc7168c238afa495a1aac18d0d3e1a741aa8dfb18463a8a6fdc6af06660ddc1ab43558d3e1a741aa8e2a9beb16b45bc474f80de06a408f83590d3e1a7406280c7017e381c7158e351c6e38946d5825b2322388c1aace31066616b426e8b7880df047c0378359031a02e4058805d0d3a379c6f68e0300f61d3c94383551bde095c0168df51c0a0a0c6fd8df7018e02fc9448df09bf702d42bb857d07ba37f26fac06f06b2379c08f8e030d3a02e46f692870e9e01ec0c6805d0d36186c30b85771bea37dc13a82b71be137de8c3821286ab01bc08f8e03250e37b43a783591bce01ec0c680b900ba1a6c34e827b06aa381430d86170aee084c39387990df6029c6fac0c70c5637c21aac06f1bda09ec08f8e03250e0d646f3869f0d3a0d546ff8c2389ba1f662d691da86ab0d646f3807b031a02c402e869f0d3a44442078dfd07120e542be8dfb07ca0f5c3ae87e10dee029c0628de8835f1a6c34e924a823f01bc0d581ad1bee37a408f8df506f208fc6f8411f80de06ac6f6874f06b2379c03d81ad1bee0a046f480c50ca6191c18b818d0172017434f869b0d3a047c1098577035e186c6f88e050afa37f48888dff087e029c37986f50fe21fcc374872b06aa37bc19985ad04a106be3a783591bce01ec6f480c51bee063402e829d070a47bc0d78e050be209823a7c0b901621a740e281cd04ae37ba08fc05d00de06ac0d68df706b2379c6f68de9018a047c03d82810ca6191c18b818d01721a6c34e87270e3e1e643f886fb0e621d3c93f8385054e47bc30e90cf0c2e38123a7c1ab00de37a406283591bce) (ReplayFast.packedGroup 6 0x46ac8d8437582aa0a6c2bd806f0d360a2c94e836e86af01ec037805d0d361a7404292510522396c12b83710506071417982110e4e1e6437d80a7049f063c71a414f82aa0a6c768843f00f601740cc8285014e1bd43f9872b029e49541278e70829f055414d8ed1087e01ec0cc805d050a029c37a87f30e56396c0a78e710b5a0ccc0e68250829f0a6c72d81551da210fc03d819900ba0a1405386f90f8a1d440a78e8306ea18741f980af08a610441978357087e029c37a87f30ed6178c2f483fd001a37da1f9c06f04910dd614280a70de61fc43988375054d053e04286f50fe61b2c37987f10dd20a6c03d805d0d3a0a1c12d82571b7e071401990ff01160fcc0a7800e853721ac375829b048e1a841158355a32209aa157d17721fd0a6e43586eb02aa0d5414d82af017e38b414591c2855f0554375886b06aa0a6c043869f0d3a103c1ca838904e24a5c0cd807b00ba029c37b87e10eba48940aa8ea900ba4a0c7278c231d3d0a6e34f869d2222091c1a383330536191c32785990d361a7472286af173a2e8c2f082af174d0d56375806f06aa0b0c8e1435590d605541aa869d0d3e1bac8888e53230a4a5c03d819b1d5209fc02e80a70dee1f843918e010af6393a8c2c57b1d41394e375806f0587021c34f869d05850d560aa86470d3a1a7c37591110c9e1664435819b00f601bc34d833306aa1abc5ce8ba30bc246145d343559ca602fc1aa4e539cba073413e929700ba394c05342c381aa0b0c2074e45847e3a72435c06f0d3621ac72292551cca0a541b88309237f475c6f74e4582aa21ac75486eb010e4a5c0cd807b0d3e1a7472291db04e20a44143840f2506393c73c83950afa031c8df8e9ea3b73914375869f0d3a470604391fe9d5308d47544e4582aa39cc72382830dd6021c34f869d081e0e5490c486b8dd6021c0aa9297033601ec02e869f0d3a21ac138840f072a391492a828924f6399c72f803907ca031c9254e458dd621ac1388e45050e47048e1d191255147060aa86470d3a1a7c37591110c9e1664043840f072a102c94b819b00f6017434d80a70de61fc43718eb70d5e0cbc5d18b9d0bc22e9c2238b8b0a1a2dca75bc05d1d86470475b4e4582aa3914739486b8dd6055494b819b00f6017434f91fb10d6495493d91db014e43c48e18e66a3f7021c037869d017a02fc8fd8257003e02ea435c155068e098434e869f0dd6021c94b819b00f6017405386f30fe21ba443591ff1c8943fe019808e9c8b1abc0aa86470d3a1a7c37591110c9e166434d927b1c8e15f41978b9c90d7021c03d869f0d3a39cc12b802d03aa10347228411084a00dc0478dc08dd71374375926909ba21ac73586eb04e205547649297033601ec02e83330d5e43fc1448e7f018e029c37c87c50ea20d5e1ba8356a1ff055426e886b1cd61bac1389297033601ec02e92b309ba395c0e6833300f6394e37a87f30e56092a435c6eb04e2055426e8ec9252e066c03d805d05220a1c7518e7f0d5e031c05386f90f8a1d44435928506ad21ae37584dd05220cbc75146eb82aa13747649297033601ec037805d0d3643fc735827f0dd63a8c1b892b1014e1bd437b87f30fc21cac39192031ca51bae735869b06661abc436886b0176035437552b3814e4ac60628e30a50b0de471850ff82aa13747649297033601ec87f80c7017e39fc12d8dbaa4d3489c75152038612480c9424e5384fe01bc34d8e5724d23a8c1b882f31ca549a672b81cd04fe48de03d9268a1ff017434e808524a2095c72b801f005a07141418df70aee0f742fd4e5380ba46020aac07b00de017434f869d02aa394c87f808722224a8c2078ec11ce20e54759803907ca46446df80bf0d9e09c414b8e5b039a092c03a86e70e591b3e043869f0d3a103c010869b0d9e185a87fce5302aa01ec02e869b0d3a3b1c9078271051a0a5c14c82931d06396c7538e71018e07340cc92b107ee48dc87f52b180ba1a6c34e92afa53237da956c61325571874368510d854e44348c0529d86fa3a6294cc57723cf189c3094e53a41e0a4c14b828d04e202cc26e819b02aa01ec34f869d253a44442059191083e103c1c492192552189c02e869b0d3a184c2bb8e5325323952729c05d0882479c72952a9818e02fc6d84e5380ba1d7439183d707ca473c729521989ba066c03d805d23f6480473380bf0066110490c529d85260a5c138805d1cd6395c3139299839a1a6c34e86130aee084c39187e10e5a092a90cc3e5249546fe1f2919ea30b1a7c34e8087081e008436742498d3a021412b801f04911bae35080cf04d51b3e34f869d010e4abc20542498d421a74042825701760754954415582aa092494c8e02849305440a9807b00ba09249078271053238b408f80bf006639bc04542c3804202ea124c4dd0d3e1a74199929d003e006c01080b704ae46fa0aac06702aa0924753829924323a62124c06f0d361a8434e8333255639c20aac067253a0554941829900de1a6c1b7921909ba1a7495680870176185c161918482ab019c94e84dd02aa05440a9807b00ba1a7c34e8441256248447168ea3017e00cc043840b081e10441c4808d0dda1bac3f087f30d9e1bd40078249014d4ab67518299255945e68bc80a6a563019c037869f0d361a7494a8e6b1cca021c20582990c2e4abe22580baa55b4864749529d80de)))) (q (q (ReplayFast.packedGroup 6 0x7143d940dd825603742bd921101bb04ac03d805d1cf206644598e85050a029c37c86fb0f8a1e643cb87c701ba39f40358e791d0a0a140cc814f00de093c741827f0d5e397c28e824907b714cc05784550c3a17f42bb83de81bb04ac73c81991166053c1ed925501b90f6e12783da916704ac73c8199252a037606e8e5e901b1a7c34e91c88f870d2c15347b380f6017405386f70fc21c8c0a7917d04220bcc94845f78afe04a43d9429b8d361a7414983570c3615dc14d43f38f86348a1edc3cf0c8e193c2cc869f0d3639e47248e851d061abc2be8d2681bb01ec02e812b2526029c37a87f30e16091c0a7806f0d3e49ac42e815b01ae03740968df0800301ec02e80a70dee1f8439186f50fe61c2c37987f10e621b8c0a7869b0d3a391c73291ab00ea15dc00080030c26056c108861d06920a9a1bace83093237c2156c69f0d361a746988d290bde349213fce79035e3a1211ad21b04f63922095c14f00de1a7c34d869d053a0ab40349255051204ac11a928d04fe3aa406a80bb116e17d4459427fa52e38ba11ac289079e0b0c71686d682570ab4144806f1d7a0ab4144925500d20a740a7814d00de1a8c34f869b0d3a04ac13f837106124a3411a91bf01aa0b0c05d80811166061c2d6880d1c6205c46dd427f82560ab4144925500d20a740a7806f251a0f6c756837504fd0f6e75480d505860f6c05d43758d3e443a13fc69f0d3639cc73286af01aa22dc05d41af8d3e1a6c19986af16fd04ae156828924aa053c037869f0d3604ac1b882f31c5a08d413f81af0a620fca13fc12b055a01bc34d828906e20c2492a814f00f601746f782c304fe37fc05388af23b21bd20d7c07b0d3e1a6c34e80dd093233bc67a85f70e0104ae156828924aa053c03d806f00ba06bc92b80a70dea1fcc3b58ec106ea01ec02e82ad24aa0a240d79257014e01a40a7806f0d3e04ac887c33310be37ea760ce651d520b0c4578ea29b730ccc125412b829e1a7c34d8db902553af60cc917687b70f6c7514eada4aa38be0a7806f0d3e1a6c2988df58d3e1a747608e711da244441998df51d8d0dd637a87f30ed60ab492a806f0d3e1a6c298814f00f63b4473883751d8e22be1c891e087e70fcc73847d98fb23a8a125c15b0012092a156c2ad051601bc34d836f06fa45d40a7869f0d3a22bc06a82c31c5a02ec72b8235010a22cc2d68e46915f0ab40a78e2d046a0a2c037869b06de0df48ba869f0d3a22bc747911101aa3a4c05d8085116616b473148af855a0a2c037869b06de0df48ba814f0d3e193c32383cf1c5a08d42cc857d115e37ee06a80ba915701bc34d828b06de0df4714483fa21e029a15ec27b23010ab615e80d5029e01bc34f869d1c5a3aa41568ea100d6444475183db01760a1c3ec8e6487b71a7c34e808507b622ca156cea91c9e1a7c32786470d361a741e7857d0b3222ac4578d231a4e02ec2f182ad1a490af60a7806f0d3e1a6c15e8531107d22d634f869b00de14b40a7814d0d461b5c8c890f10a7e061c7568e2f1d7a0fa44a0483f8d3e1a7471692971da2110c21f918723850af6127814f00de1a7c34d8e2d057a396c72e86af01aa2dfc45a88b701760ccc93942bd833201ec02e8e2d04c2029c37c87c50f2e053c34f869b0d3a0af488891fb1bf60ccc5bc883f16fd37ee035806f1bf639c48ebc0d523ad37ee0cc814f0d5e147429980d51bf522160b88984857b09840a7806f0d3e193c323869b0d3a16648e188850afa22ac6918b771a4e0ccc35785e31ce20af469248858dea1fcc395807b1109147e357851f1a4e0f4c63051fb833201ec02e80a70dea1fcc3958885910a04aa8edc75b23b31fcc3b551d7810a0a1c05d440b810e102a8e1c69f0c9e191c34d869d1d823b0c2cc86af1a4e2dfc69688b50bc20ccc6988e69057b0a1c15e51ab80ba029c37987f10dc601d40018df6857b021415e80ba9b731abc6dc451f8d5e147a005c199029e01ec005839102b60ccc0aa519f9d5245be34d829900de45ba8c2c69b0d3a09c49065177829a1a6c0c791fd1c560c241b84eb38d3e1a748c74ba38c3a1a6c34e8ba30bd247c45cc4e5385ea16b45454dab9c46096c6d54355848e1a8471683548b2f0a5c2cb4e4586f22ca2716c69b0d3a49ba427c69b0d3a213a6d7c05d253d213e14b884e8d9f021c34f869d081e0e5403783f1068e053435192011cce110c1f28e7323221b3c6d78187051a388c1c281711cbe0de4491414f849e053a611c1eb067e0a7a095c6f70fc21c8c739808524a239741a3826100de017434e92a1050e071c12b8211003e00a417982f502563812435c751252a39a23a8c43b02a91bae13b82811c910d5e34d869d0526487214dc05d0d3a3954734808505264762127c69f0d3601bc2984155a52a39aa0a7c69f0d3a055414d814f22223b041ab86eb06ea3a9c12783f39da20fcc13f844300f601740e6857d1bed0dd6375807b03320dd2375c0bf250d0dd6768827f0d3a1a7c8888ec10886021c02e80a70de61fc43749191055e36fa1abc15505363b4434e869f029e44447608443010e01ec73892511cb60a0c2be86eb06ae3a9c0cc83748dd70a6c738814f018e47ec1438e8286eb0dd434e869f2222467c76043758d3a1a7c8888ec107ca43c4759414f8536053c06392a51d05053e14d8ec7029e0dd475343f39cb6) (ReplayFast.packedGroup 6 0xa4c70681cd087601fc13b80c700ba1a6c34e812b255d0b0e949874f1cbd053e00085f900de1a7c34e8e2d0586384c754808302d600ac0a785ad248d053e161814f050e3992161ce2d00de0d5492a8289055e0b0a1aac00100de1a7c34e835507b6021c888840f881e385c015816a87b70d54716806f07b60abc143870b8d3e020c037816b01c645fc38587c30fb337fc09b8dde8f871a7c041806f02d6038c8bf80010bf216b43b5cdcd026e37ba385c69f010601bc0b580e322fe17f21edc00100de385c367806b23ad0d56037869f0d3614c43238e2d0c9e0f3c2cc8261000201bc02e869f0d361a74095835507e2021c207802b07120e548b48e151c3a386c36483e508861abc1eb88cf0eba1f8437b80a7017e46446d443558c8e38b432783cf0b32098400085f900de194c34d86d70e1645fc1578317050e0d5403e87510b5a17ec7638dff0d5e0f6a3a8c69f010601bc0b580d722fe00040958e052516397417a8701018a38da385c6470c9e0f3c2cc800100de1a6c70e8e0b1c361b3c06a86af0afa021414388cd01750abe351869f055d1b3e0009222858700042fc806f1c3a0b0c90f43db8932342a1aac6470c9e0f3c2cc8e7107b60d522fece050a3f04dc6f243f38b5a37ba1edce730afa391a1aac69b1ce6391c6f786af05ea2c2a157c083234a05ac00e80e3017603340c5424fa34e1b8a0a7c00100de1a7c34e8e131cca020c8e8816a825706740d08e0322fe386a000c001018a031c712812b00020314455412b8002031c0628e25049e053c00080bf02561a7c34e82af1b6a3aa48c887d8855f1a7c0378001017a053c127833310be217415480ba849f000406391d3000202fc0628daa825738b4000811f818e474a000c12b0002047c2bd415580ba443208fd21100030004095814f0d3e1a6c34e8155023e0924127833316f22dfc2fa83851c6e0ab61bc8b20849f000408f92970d3e1a749178ea91d4e444422188b4823f213c000806f0d3e1a6c127811f0a623a9a127c06f238a0ab434f814f02aa0ccc42e824f00de396c1578a8305ea04c470142af8666053c34f86530c8e0c3c18f8b2106f238d2156c1550666053c34f869b16fe000428d8b64849f04ac0aa800100de093c406843d23a90a6e9488a9a849f0004095843b06aa39fa0aac00100de055494b824b088610fc8e2824e84ff0de454d424f8d3e1a746d6424b80de1a7c34d8ed10a5a14fc71b81471d9d09268e58e8482ab000406e8e6502aa480421e824f1ce10556367875081bb4a8c1ab886a800304ac000857b000204ac8b7400181ba04ac0a7807b00ba1a7c34e8155000249543a780a70dea1fcc385872b0ed60924125829b04fe3aa475091111d4616b48f0800d049909fe3a7827e8537092c124815500f6017406e812b000249543a780a70dea1fcc3b586f30fe21ba40a7869f0d3a0a6c75488af1d46021c8c882af1b690a6e125815500f6017406e812b000249543a7829a8497000492a8e63049639a4034928e8497000492a8e65049204ac0a7806f04964a441c28a9a8497495434f869b060614c49444249909e00060aa814f00f6017434f869d0002098405386f50dee1fcc3f0870b0e561dac391824b04920ab47508e4f1d52444475191cf23c215dc1c690f51d3d0ab60a7826104ff055403d8db88493092c0aa807b00ba000413080dd0256053c037869f0d3a09fc7508e4f1cca01ac88882491d4602bc1ef80a70dea1fcc3b585771bee00341fd84110da21874229427f8496055403d805d0002098405386fb0f321f1c37c87c50f2e04ac0a7806f04fe397472a8e47049e01ac72d82490d5e0f6c28e427f8496055403d805d0002098405386f30fe21cc406e814f0d3e1a6c34e83f304fe0ab405b85770a3e17f469687b38bc21b422fec69f0d3a17bc2f487c316f1147e1ef8ec287e7092c00080dd0256053c34f869b1ce6093c6fa86af070a433c71142ad814e1bcc3f88731107e0bcc948829e84ff021406e869d04fd092e0aa807b00ba000413080a70dee1f8439186f50fe61cac38582ad04960ccc7278e011d51092e0a7807b04950ab632380010c9e0f3c2cc826102aa03740a7807b00ba1a7c34d869d055a393c754857d1a46349c2f186d0855b053c00086470c9e0f3c2cc815500f6017413080a70df21f143cb869f0d360ab472e824f0a3e396a156c14f02560004323864f079e16640aa807b00ba098405386f70fc21c8c06e806f0f66092405792ab0c8e193c1e78599029e1a7c34d869d0bfa15f41f982ac8bfb053c1e7807b00ba029c37a87f30ed61bcc3f886e30d3e3adc8788ec9072217f23d9c3cf0d3e1a6c73991b70afa2ddc1a78d2684ff09fc12b400182aa04ac03d869b0d3a000494987b31c9e07346d791e68f6701ec02e829b814e1bd43f9872b0e16053c6dc400182aa000414d8ea106ae399214dc1550002037403d805d04ee029c37b87e10e460a6c9008e470c4e01ec02e80a70dea1fcc3b5814f0d361a7430b8613015e36bc229800d233505560cc818f1c550006000812b2526053c03d805d014e1bd43f9870b0e5605546dc8e4e82ab1bdc3f0872300ba1a6c34e800ba532473a000c0dd029e01ec02e869f0d361a7494a91851cca066405380010dea0f943f98e670e161dac31390f10016185c0aa80af0bfb0fec208845284ff)) (q (ReplayFast.packedGroup 6 0x452156c37904c210fc0de8dbf02e20cbc48442618d3e3b446e084dd02e224aa0a7c0011b4235c40a78d9c84970e1434f869b1c9238941248e8500c206f48e6421380c2084a0dec6eb033201ec34f869b09ba1abc5fe81c1037a1474053924d0f2d08f6000869d1b4235f46b885ad0666391208fc69d023e0a4c34d920c846b0de48be411f823e1a6c34e80b92419047e34f869b0a62047a0e2c6f9014d047e005838523e6047a0aac04521e501de0328076823f000434f8d7d1b0235c487b8333055901be3298647061e0e0414d400b801602b40c6806f1c263864705807f00c20a0471692231c3a096412d843f1c1236a401e811f014a0304703411f88220adc229406f823e01bc0008d95047a3a4a037c12b04c21a8c329864702aa0c5c037825904b6061c120807b00021a7c34e8d791ad636846b88d751ac6018417a843f007a05c4060890123f20fd447c406f8ca6191c0aa8317025601ba0d7c5ad24750556095800b0356090400086a31b4243dc6ce8d71035e35f412d8187029f22146b1412b8e06002a08fc001000901be12080011afa0ccc037400b80161a74042828704ae007c6fd40a59cde023a051c8ef069a2422037c0010d3a35e46b58e531b41002e0058e2d24460904000869f0d3a36246ca8da1066616b45bc91c521ed002e0008d7d047a398a002c2411b11000634d806f000a047c000829506e20c2400582af23f9002e00091b100090006037869f0d3a0004043918900160006125812b023e028c0528005000201bc02e869b0d3a382c707814f010a0a4412b836f06e207148d0414f8002047c05180a5000a01bc34d869d0d9e383414c836f06e20dcc17981550c3a185a08fc005023e46c408f835500de00140a7811f823e021c037869f0d3a462408f800b825600140008e0b1c1e09d4005857a823f001408f806f0d360a541b882ff06de08d41c3835580de001414a82ae846b001408f806f029f1a6c14a837105fe0004708411f800a194c323814f046a45fc08f926324fa0df41894235818a0004703414f800a01bc34f86530c8e1a6c34e814f04e20dbc1b88355010645fc0b5831300520df412b8235237d0d56002806f0d3609c41b780011c1609d491c8e0e829f053c125c06f2441053e0958005068e00047078e191c16053c21f919e829f000470c807f000a01bc02e869b014e459437b86cf1c1a1f8414c87230d9a0dc2095c005000201bc32986470d360a2c1b7837106fa458c1894005800a00049098e130d3e020c037816b01c604dc6eb4005829e0004037869f0d3604ac002806924aa0b0c42786f50d3a1a7c8888087000201bc207869d0d3e021c037824b23120004037805d0d3e1a6c7078de7236a38740638443014e1bdc3f0875d1d660e241ca8e1507ca0f5424c85311c35092e0378eb3005604b2002c69f000201bc34d86f50d3a1a7c0959111010e000403780051c2e45fc0b580e306ad00160a7812b0d3a1a7c043806f23121bac00583f10002017470e8e0f1c161b2422180c71d660e5470a83e523560014003821280171a7434f9111000201bc02e869b25463acc015839522d238547078e171c16383401c83e5018e01d437187f10e3e002a095c12b04964954367869f010601bc0b580e322fe1f64095824b24aa1b3c34f808300de05ac071917f000217e492a83da84970004037869f0d361bd40a7812b06aa09841f9869f010601bc0b580e322fe1f640958261029e0d541f9917f0ca6191c18b851f0bf610f421f824a8bf71a7c041806f02d6038c08f917f0bfa17ec406807f00ba029c37b87e10e461bcc3f887310dd200042fc82a322fa17849488df7042e0fd400181c705ea023c6f5825d1b4d17ee6f881371ba1147e34f808300de05ac071917f0f8617f21f9c00100de38747078e191c2e382c03f843f0e9e031c00085f900ba0fcc6f382f50f6620fa1f9c00107e603846e281411c0d0fce037806b02590d56095835524aa1c2c36743db86ea0f6c2d6851e87b704dc6e6437587e638121aac85d0d3e01bc34d8531025609840a78355010645fc34f806f02d6038c406812b029e09841aa917f0bf61a7c041806f02d6035c08f83cf0dae0f6c1ba45fb8c8e0f3c327859900fe3b246ff8ec70bf6126445243db879e191c327859900ba1d448be86d10afa47c41a4883e86eb39fc93f8df106ea01fc3804355879e1b5c0008e1d1c32382c1aa81931c0d0d562be807f0002383c063805d1bee071c70482391c2104ae427885d00de1a7c34d8531029e0d54095808322fe01bc34f816b01c620340a783550256020c8bf806f023e1a7c0b5801d01c60f6c149802b0dd61dac1ab83dd0fb2073403e8daf087a380c09b8de287b71a6c34e861b0b160d5e6fe81371bb904ae375800100de1a7c34d8e191c1614c40008e1706ae38340e6807f1c1e031c02e869b0d3a04ac70d86291b5e4ab21aac84f06aa45fc42e814f023e1a7c041806f02d6038c907829307b61f6242ec00100de1d3e34f869b0deb14c409543db872210ec03f86eb0d3e020c037816b01c645fc02e80a70dea1bdc3f987e10d961c8c1ed874f101b37b409b8dca8e9f1a7c041806f02d6038c06b917f00ba073400780351b860bd48c043db8d3e020c037816b01c645fc3b5435580023864427814f0002383c037869f0d3614c40008e0b241e) (q (ReplayFast.packedGroup 6 0x14da3abc11b0eab141c0c34315818600f43a9430d861a193418a43d7a3ba0f5a3a9c0792379029603c80a48ea301846fb474f80c220fa3a5c0c123f11d1e02380768e7b10f48d740dd848e0372395c07921fd1c9e00090f680eb017403a421180c20842047c079011d024603c8090849b01f4126415780f6055a0adc07b02b50f5e03183d6811701e404543fd80fe0ff21eac06307a90f6603183d882b301ec0ac421580c2085210bc061042d0fee03f83fa811b01e4046425180fa09421ffc07f07fd029e34d80a68e471fa43ed471f8fd21ed238ec7e90f0d1c6e3f487aa8e331fd43b847158fc21c6a389c7f122ad17f63f885fc8e171fc43b447098eaa1cf2382c7a50f451c0e3d287948df71e943c546f98f4a1e0237bc7a50eed1bd63d287668de71f4c3df46eb8fa61eda371c7d30ee91b5e3e987648da71f4c3d646298ff218a2367c7f90f711b363fc87b08d971d4c3e446c98ea61d5a363c7990f8d1b163cc871c868b1f141a246c38f8a1e5a360c7c50e29186e3f9861a8d7f1fcc38c463d8fbe18f234cc7dd0c7918a63eb863c868b1d2c1a2400f8da6003a30dc6cb001d17f6363800e857b018415e45fba44e22c22fcc69b0e8d17d6069845485db198c17642ef8cc60bba204c08708111036043840c8b871a742e1421f80d2087a12bc08504ad172634d86c48b8f1a6c36045c58d361afa2e0c69b0d85122e330848a89df1a7c27745978d3a171a278c69f09e113ce34f84f289db1a7c276413380ce04ca050c081014104b6033812c8aeb197c2ba44918cc21242246c661091912263308488891f1984247451f8d3a171228bc69d0b9113d634e85c085d7198c17542f18cc60bc2174c66305d1103e32e869882cb020c0b241638106058a0b4c08302d10fe634f84f487bf01ac1ef43f780021c221f9c39b22110f8603490cc87bb00046ce43db800236621bbc0011b290dd60008d9086b300046c64357800236021aac0011af10c260008d70858700046b542af8002359a156c0011ad909fe0008d8884c30a6405d42598aba00ba125c0e1025f019c097413180ce04c2124c5dd04d108f68dc872a846b15cc1e3422d803a00ac1ee41af8a32145c382835a833b01ac1f0416b8d2e135a06cc5d104d5029e30186c4808349b4393400b8ea61db2002c0a71d26029c743800b000a029c03f814d0ca6191c8bf83110bf20e0414d83f70082495416180d9058639dc714819d00be096206cc07f22fe37a46f8826106f2092a020c00b014e0014037823b0081029e0058005014e00046ca822d1cae08dc72081c71d461bac8bf8dff00be0bd4108871f0fe21cc473f8e3101920de414f40a784860922020c38522fe04ac3298647062e01fc0a685f90dd60a6c1fb83f907ea09840ce804102d638947108e1f05ea0d6494d87270f321bec36980a701864a0406c823c82d70674375917f025605ac914827e82d706bc11a8db11c7200f40524041a2fe04ac375826101061a7c0b580d701c60ab47108e1f1b8e0bd40e380410422003c9278726855b1a7c041816b01c60674375917f025609fe12c81351ba109868bf8de91be2064c12cc0c90469092603f814d0bf245fc04180010ca6191c6c48d811ad609dc02f819d070a478c6b8824906f2494418b917d07ee09fa125d2550d3a018c43e8dfd0b2e0dd2124d17f000235ac6b88249026a359a124c6a1245209aa002c001000a089c1148d84847b010400741bd805600541e4406f80023612002c001000a002c8bf86530c8e0c5c120806e8257017c0308dec80df05342fc917f0106000434f869b0d3a35e46ca8d711ad60184140807f03260bd47168da1087e16b46be825904b60a1c12b8d751ac600a4060803d014a45a41fa81a715ea1abc6ce400b8002002c0378d6d045a3842037c06f2486002a037c06f070a002c92a869b0d3a04ac73f8e311cd60de41998b2f1652213c76485e30bde2cac2ce8b26835f03240608db08257002c0378385046249540008d81109e08f2037c00b000206f40058001035e04ac005822900023684318800124aa35f419985ad0d3a2e7c5d18227043a0e0c03741bd845236220d7c2291b29054690382508017002c7088001048635b208fc04b21e5002e005811e829f000491e411f800248fa037c69d066606ba005c11f00161bac0cc807b0ca6191c34d8385049601bc72b8e7f1d9238c403083790192054476381ab062e37fc8f782f5155217d42f182a480df092c0058385023e000403781ab029e35c41218e28829f194c323831705361bac0cc807b0d3606f41bc80c923de0fdc124814f1bda017c15285e3065e2cba124c14f1cb906f63298647062e392493f837704c101be0058385023e01bc7248e2504923a1474180610379092e0058385023e1bac0cc80010496365472b8e7f1d9238c4030837902a23b1c0aa8e7f1c62032403d86a30d3e1a6c34e8dbb030e05c449c89330a5a17d4299871282a300046ca80651d921a8c34f869b0d5e2ff45978151127247ac8b681868497002c08f869f0d36092c298806e84c30cbc53c414f80c245f2037c00b070a047c037815500021a7c34d8da11ae243dc6ce83790d5e2ff2037c3850d461a6c0c3806f06f20ab4130806111061abc72d406f8d46061c0a783850ca6191c71b8e3509ba2614037829b242a0c5c02380e10636) (ReplayFast.packedGroup 6 0xeb420b476f8776223c3288d6b09120ebc44e43cd89fe34b444e43bb879a1dbc44e83bb1182211424385dd074e1f04465865d0d5635ae34e88c50a9234a43b9c5670e361ef23b7c3cd0bba223c367cd2d0f82232c32e85b3115a1a7c35545b380f601fc6b58a9a879b211444c8773090e0e9c3e088cb0cba01fc03c841b0ede1b3c1e683b9118234a446285a18d3a36b21e6c3a700f201fc44c88450ee6106c3b786cf090e01541e383cd0f82232c32e8d63119e01fc03e86ab0d3a23142d985a090230d0419f8811022220b23b9c899074e223c03f80790ee622721e6c07f00f2371c6e1841a87870f0c00c83cc882f105c6e18d289af301442148395078921164478845113a34b43e088cb0cba01ec03f8d79153622b434f8d7d0d55364632b85749afb223c422889d00fe01e42ee8d909af3211444e8d6b8f261bcc69687c1119635ac1d788c11b8e16843c986f30f82232c32e8d63119e01fc03e85b3118a1a743554d6b9af21e42696cd2d117a35f4280879111321df41d58d6a9a5b01ec03f80791a5a2a6c45684fb1b2322641d58773882e1dcc6bcc77d1ad744644524d2d80fe01e43c986e31a5a22b427d88990756105a696c78f0f3a12e46b188cf0a1e14da422cd63119e01ec03f807916ee22b4422850509fe226445e8cef9a5a1392422cb77115a358c467848b08ae364445287910ce2146438e84b5093a192c3e088cb081e1f044658127064621122d0c5a1118d2dde27c846309151f063e087e51b611f063e088c10f762ddc69488c496ef1eec6f68b770d3a1e3c03d807f19de22f46be86ab0cc237746bc4cef8f7637b45bb8cef0d3a35aa677c78f0e32358c467807b00fe33bc6dc4ded8f8237a634485a89b571dec3d485670c6e11ca6bac4590ef611ca3e0c7c11b621f943c78dab117a35f46f488991aea1eec6e38de58cbe1aaa6bac07b00fe1a7c6f288ad077635d26f5c463091d37a66d887e50f7637a46e3cd63119e01fc03e85d30b9a371c4634de99b621f943c78dab117a35f438c865f0f8201fc03c841b074e37943554de784120bba6f2c07b00fe194434f848f1af136ae6d887e50f1e1c643e08de5113a36ac6f388990756223a6f3c07f1b621f943c7807b0f821c646f2889d153622b427d8d6d1bbf027c0c54dab80fe36c43f2878f00f61f0438c8de5113a2a6c45685db09761f8c86b87bb0ef6358c467807d08e6115c31b8de7113236ac27d86670aa2100c2768ddf09e9379e6d887e50e3201fc03c841a9bcb358c467807b00fe01e46c884e5115a13e424783a70776105c44c4de385820dfa6efc5df0a161ac26d8cd63119e199c447868f096622926b3c3bb0ae91f066b68d670f8222b40798111113a130c6da47c18f8236c445e8ddd90ca13dc34f833b105a375e33186aa9ba3358c467807f00fa174446285e30b6637363dd8dcb8f9a187a6e3c8c50b67178c2d94dbb8aa213d26d8cdbb1b6222726e2c4fb080613b26e1c6cf0edd37063bd85111b7f1e7429b4dbb9b7e36ec0dc88109b7f358c4678667099214ec88d868e9b7704446b34db9915a139628784e49b2301ec03f845708c636426d8c0f3097636d44568db11ad936d603d807f1536116c8a487909b6312ec0798d63119e199c03f807d0d3e13f4432868b0fca1dec3dd84750c6e0cec2da882d118a36be3318dad8ba21aaa6d5c5b5118936a616083869b4f1f943474da1838214ea6cec5550aa600ba6ccc4bb08ea03cc0c54d9588c613b26c8c4e7115936363048ba29b1304441774d85840a0ba26c0c4230d5535f603d807f09ee13fc6bcc8ad1aeb2a6c44e4d718c8213d2677c07f00f213ec6774d6d90220cf44324d639ac61f0434d8d6b8d56198c6b3c82d067621926b1c86500f601fc03c833d1022141c27e8509113a22b444c8a9b1a5b1e4c37184188f831f046964d3180fe01e420c4d2d9a5a176c4604d2d9a5217444624d2980fe01f457a47c180fe01e43e086f70bba33ba692c32505e1348e3f387bc99eb0acc1c04cef883222625fec7e70d1d2e8e22680ba96ef01fc03e85d30b9623044628af58a9216d254dc45b09cd1d7e148922a800f01843af91df231647940038212930b02040c348f989f613ca466c05101410d6e199835a916f093c03a48b58aae13d2459c5030315011602280a08c570a3431586149163177421c48af81de058a3dcc5cd0f7122ae0b1816701e213b2442c07b00c20a040cc9178910706a4096486b8a821aaa42ec62b08a909662af82588b2b136c29545938b26165432d484f8a0a20fe33086aa901b141c35547f98d0617121cfc39f073a196a0a8c07d04fa0ccc0a847f5a33a084a3f9c7230f2213823f8c2cd05d11fa62e785968fc31c5c0f547df8c06147a3eec4310d551f6e0c086aa8fb306b41b447d78baa1aaa3e9c28b035a37ea130c1ad04c11f2608b811d01ca0ba23e3c5570b2d1f161c583d48f871b6c34c47bf87320f223dcc5510b2d1ede070812c8f6b1af43cb47b38a0a122a3d8c62d0d551eb60678181086202823d5c39322111e9601683c68f471a5c26a47998cba1aaa3cbc2990c311dd63ba83688f2b06a4098478b84ca1aaa3c3c5050d551e0602480768eef1af41b74775853217123b8c5d104d11db62e786aa8ed71bec31e47698f1a13823b3c5730ecb0e4c1e4439987320e5c32d475d8e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x114422a86311d92467c7ee8fc5018e05948d08fd882cb01a47df82830886019c7ce80ab08a2115430e8e01016a016c00e807f0da21aac87b81970a1205947d351a188421ec28cfc42b0f61462672b9188a00b401409d903c9f0704ec8204f7d9efa408c0ba8f829efb05e40b78f7ca33b01ac0338ff1026e3ed28cdc6670d61463620184f4a313131425688a8a30f395c26b518588c614aa8c0c1c71d8545e672b84cea2ef02d400e90eb02c93b8627c86aa9db302d4032869b0d3e14b41ee4ed79dae3b8c76981711dc13b5e76b8ed902ea3c2a76bc17902de3b5a8bac021002217542b883c6a2df17542e58408a2db151c2b3516589f6375a886c06700ca44328b1c33b10ad229e2d388a6a2bb048c090918ca2af176c355514b820211e28a4d2a7054522268a488a1098e22228a4c4b1096a222a8a0c0ab08a944f679d813d1df9443687f910d1dce019c032910f826a3bf2886c06721fe019478a50ffa1fe04ec0a08f9aa1ff3ec409b8feaa1ef1a7c05584511c024502877c4830d55433e09d90429c0302ac7004fb9826e04ec7dc50cd8d6a1d763ae88008f0f17543c34fc189fa1aaa768c5db041236441744e578156169c22a4dbf9cae36fa767c6750ed6454a370c4590dc2454a764c0ab1c213b1e08088a49d8709d43a84ec18caa19640f24ebd834604b275bc1c71d5b0a0c1094ea9872a101a753c6830b8d13a627491669d4713740ad43a38746196a750c0ab01520e5402a802e9d3f01541e3411d82fe0472749c66322053a1e0c388b31d0b038c8b34e838b760e8c2044e7f8cd619b473f8bf106722dba3c9c6f30f2539fe5748e7d86be0c7c1c14e799cf203e408089629cf3238c07d8a249cef00840088447078d39ce03391c69ce31f943d485669cd7181c734c6810b89399e33f8323081d399631c82e09cc70ebc72fc5490acd3976341835f0b81396e1d685669caf12e472ac3af1b55394e3e686249c9f100c21c46f7882a1bdc3d747738a921dcc2d74e4985a2042c1774e478bc215342d74e458bba027c13547c7810e02143e34e4181e60bc271cd0a11e7e0f948544e379e4641941f290669c6b1c6c3e74e31810202142ed820904d938be0fe82669c5b07f417847f58fea01d2173c2e71b5138ae05484549c5303ec70b45f98d0217e2712c087010613f42784e2185ce02cc05883710705384631384549c0318b422a4807810e02143dc8081004e004c2e7880690bf177c2e447df8b961f7a41ec63d10331be423945d38ba61aaa28bc5970a2e172c30c48159f623e940b88f648e1313dc71042e78656380438482e6900f0f2421c470985660204042826b04ce17442ed81e7064a1c2434687e50f520cec4198e0b10551c26336881485cf0cac700883d05ce1c2440347ef8102021415d88868e130c9442f42e79c06384443081e71c4a03cc1738819058e0b8438487ef21dd389604080830305388e1a790da9c43021c041852109e1387e1fa84e09c3b12f470dc45b08e9384e043808309f2384a70cc6792279385e22c84ab08e9380670088689c2b0fd42da47578102008c00980830eae060a700c3251c01384e23184f29c230204042808304da383e35481868b0b161432d48878bae09aa428c6d30acd2106443885106962102443c349069e221a706c6a905f302140408e0c83bf0be40ef868c8fbf021c04287de9c1b0acc1354e0b8a9215a2704c1fd04d938163368e048db31b643fe4e0783be0be2702c2f90d1e077e0ef87ee902b0cec40a4e038102020c28181869c030cec41b4dff804602c40994623853a188a42fc34310311b56287885e83c71b541ea41e183c2078c32d4dfd8f1e1e7429c4df788760e441ec91db07fd37d603081c70bf91c4e03f843d0e2537c614081a123c937be06180c91db137b60e381ea9bbf19bc35947f78fee1f8a6eec45b09c537462b68dc7a1ca1a323dfc0570f7d370e69185b09b7318846dac6db0fd536c64de833f154536b613a82791f8135f626e83fa9adb014c08d4d6b8b5a0ff26b1c085052202ea696c0ef22cd09ce15c85dd012e09aa11ec273053e08f49304cef834603a409948cf834a0a441b448cb869e4572463c5091bbd231619f89dc9183243c1a08b1c917b12948a548ad8a8e15a2452c459094a11d244ec54723ed226629c888f8e0a20023bec77d0ff921ee281854290cb0acc1c3482d83fa0ba23e0c4ff0d551dbe27f8488823b038c0b14119823a005408c44e58bc61aca1ddcd6d07761dbc45687c109ca22f23e0c7c111961dbc456886510f6128c6b188cf00f601fc26688a5113a19c428c8a9b1b6a1c0c0808801105a1ad41938347070521963e088cb1ac6233c03d807f09ca22f426688a5113a19c428c8a9b0e06200435a834b10c913966b188cf094601ec03f850f09ca21163c78dbe9023118c244476f89fa1a7c3e088cb0cba1dbc3d888c68edf13f434f87c1119619746e886aa8d9f13345bb45b38b961aaa1e6c39b03390eee4478d63119e01ec03f8079079a22f41dd8d2d113a141427c889919de22b21ddc3bb108a1f0446585b3113a1224408864b227621ea2d9c3cd111e1f04465865d0b6622b434f86ab0bba175c22743cd911e0f341dd87c1119619743b788c10bb61aac3678651091222723b7c88f079a1f04465865d00fe01e43b786ab0bba174444c88c5082f) (ReplayFast.packedGroup 6 0x3bea004c009092a12040398541000201ac2b88ddb0d5515c6000883e80e70024000849500e6228403585711f692286004806b207d01ce2408009092a01ac033807302763e7a039c0ab08a200047f08072890302ac0b2c62d117101ce877918680130abc03383e5200a0f94157806700123e7409d8fb2801312040b2850100e601c41f28001055e07447f088a10d560f94157813b00d240d40e88499033e11047dc904900fe0e4411f8009206d2286208806900ce016c7fd8fef032a20fc2198f75047208fc7fa83d11ffd225e13a874a89030f9400082af092a12047788571815611547f08697234213620b2c49507ca05942b8869709aa120c7f0800101563e8a380c2f30e9d15c61f282af0903019c8024165800202ac7df816508a615043d842af8022008438083c70ae2125403283c5090a0abc24088a08e03225c24a8701090a1e8a454c06700ca06540cf8ef48e03074473b8495112e1c0424c83a709461a5c7ca83ef0dae1fac34888a89f2b225c0e88e770e023e542178f9782763d6a7cac4110e02067c11f82391f2a02fc019813b00d2016c7d683d11f553e5609d8fae8e031044033842f1eae3e4c0ca8701047e3e62380c06700ca3b7c05f803300d23e5c02d83d104723e52004c275018e016c8f2807123be3f141ec8009041e1c02828c1c704213f5e2f4857e9dd317a41a68dde9cef1254774854100d601941ba8e769dd743dc1f54ee980ca01ac1ba80ab08a210ac73b48979e92225c75f806500de1aaa73bcebf11433d243554897892a0084008848108560f12444c8891e6e0fa484c488987ce0f8c79a4495892a008400e80111112140428184ff078a225c08b88a09b3719ac34748a78dba11ca44bc01d0022045c0358065112e3bac1f48fd6912f0f9c1f18ee89113125405584510856225c44488a180d601947778fdf07ca3f6a44bc4950d461aa405584510a0a461a24bc1bb0a75125624a81d1112e0004055806b08aa222424b8ebb0f61125e44480ab08aa00041f290f90f6112560e888a1114e125c24a8534892f01ac0338065092d229e0328d9707b63f62450c1d1112f142c2a145d39b6a0db229ac0ab08aa228430e84c5114e22a224bcf031e32125c29a88a083a307442e988971b3639dc1f283e72172414429e90bca173366c73b8897217145060e68750a1730f941f390b921f33d2475750b9800222ee05588baa0371ec445c475984f61d6273bcd9b112e019c0358e77202f406409d904e9d7f02ac216917508a539de6cd83e90ba6074444b8ebf202e39dc29e800100d63aac3d84e778b4639da80bcd9b07d2174c0e888971d7e14f480b806b1d5602ac22980012205405e05584530ba6074444b8d9b1d7e14f40008f49085a1aaa75fc001015601ac8608ebf07d242e480d9016a16f1fdc1b6505180420044243904d8a020f126cdc5d303a2225c6cd90510156114c85b904d1e9202ac229917521f142de29e904d216e1ec21e8c275038e029404783d10dda3ae4109505183a2174c44b8d9b20a242dc29e904d220542de03580651b2e363c1f18d8aa0a3174c0e888971b3641342168f4921f1413605a91c49e93008400886610cbe0f226cdc06b00ca3d4c7a783e31e92366c80dc021002210ac24383c49b3701940358f4f1ea60f8c7a483dd1b3602ac80bc7b10d5610b422948978ba6225c29f854100ca0f746cd80ab1f4601941ee8d9b22053f8600e80110cc63f8241fcdd7003a004441f811a9fc3198408d4ed98b7e095a44bc5d31db2225a7dcc0ab0c5a108c2294ed987ca01ac033853f1193406c09d9050912f174c44b81d091771ec435588b98bba114a44bc001004200740088897090a0f241e281170cbe226e2ec90ea912f019c29f9017027641322e9c5d31192225c45d859d2281225e1e988a08ba7232472b88bf015601ac7f085d3113612fc8bc90b7075e462445c45d383a23ee4241866111923b6444b88b90ba6450244bc0ab08aa395c25188bf1db2167445d86690a8e1a2c3f287a91cb61f5c44b4fb99fc202d4055806b1f7243042288505230a12227f0c02100223f841e480ab2313168c22a4fe19dda10ac05584551db219843d84fb99192395c26588be9ddb02ac22841d180ca01ac0e88eeb1fc2019c7cf8eed0a7e04fc7ef4fa38f62114a776c8c903a202ac72b88bf08aa11442d1859d117222ec77684b311413bb672b88bf0cd21a2c3f587e30dae44c41f583a7075e226c282848f08ae454c45041d183a20f947768ef19f7e019415781649ddb07441f38eed00ce14fc7d0813b1f6d3bb60338fb91f4507460328ef103a2395c44484d71ddd074603280671dbe3b8c09e853f1ddd073e0e881cf0c513b963458dad8c521f8a464c0b5015601ac034806700ca016c29988c91cae46248cf8eeb1dbe3bc4777845508a210447718191099e14ac28284db08c6123c20f842f1dda3b4c03f843b07220fec06086311d92002c7728dad0df9467e299919ea31314cc8c4519f8156115476c80ab08a238048cf51a189061ec28cfd1870f0f19843c35187803a004408d811722bb198c87550f78dea1fb27e2c27500b648d48c5915d042123268c390f707ce3f148a090f71cae167446483d3115143de263806b209e01ac0338fdd827640627ecce010d553f1688e86909f7f008400886610cbe0f246ec41658156)) (q (ReplayFast.packedGroup 6 0x15343348010a34b1be43d751a1852647028cfc6810b31228633488a11c8d4676472834113d93efe7df87fca31312ec25f8c64a30f17a48b551858c7611d28bcc343067e24da8bbc8eb068227ca49ac9351fc145d61a18968a21b1f943464fd78fca1a427ced10d1fad3b5676a8f9ca2d31a5c78a4f9f85663e7a8aac66f0bd21ac288dc3431349337688d8cdc926b0d0c19f8934a23717a466a510d86860cfc49c4c778bc617bc63b4cd78bc617bc66b4cb18a1e144465850f98bc617bc53350f7a20e196a54dc45b153644dc2394cf98a3233e2877cdab0fc942e607d92488e871d0c3465099a2be11e2826c33f1659412625d8478a06f49744f75035857209ba80dc33f16393ffe4e5833913c53fee29d911b0d21336e2f08cda8fef1fdc3474ff587a615fa7f9c3af22313ab67788eac98fb0acc13740f181e231f27f7d0d71f713f962f1916a9fc323a41a089f09fb31bcc3ff86b29faf23b41a089f49f8b3f1c7e986af1fa13efe3f3836c9f7317a46ef4faf868625ea7d6c7e522993eae25c84bb18e13e7e100826e9d473bb475149279f3e0d0c19f89269f3f236c1a089e29f3b239c1a089ee9f3312e42528bae83b7076c14782569f2b276419e88e89eeb02bc05682570052058a7a4c67b0b813cae25c84bb094a314a78fc2b504dd3c6e78883431e330cec48a4f1193a23c2619e88e09e0b3be4780c33b0686243a77cc8db067a272a779ca670bde29d2778c3430676246a776c33f06860cec4844ed5867e0d0c4994ec98cce19b44e14ebf93a60cf44714ea39d460d0419c88d2903b001c40e4ebd897212ec5044ead93ae0cf44734ea391aa0cf44e24e8793be0ce44e34e7791ae0cf44e34e718a063a1a465c673119508d602b823482a306640a8475381861d4a72bc66f1fad37c60308df086b709f41ad4e4f81a61d1a376c66b0dd9023e01e808e9c03066c7514df989f6393a6f6c0371bd9227e13e9236816f069c05b48078a02201a395c0e91d7902d605f872a80cb02d4032806b06ea1a7c34d889f0a620f726ddc5cd1b75032e0d380ca8f5b01343d64dad881610242318395091d35a614980ba99970d1c1c24c7b867e0cec42a48c1903e20c636e8cfa90470acc1c2481f8202385a20bc4cd081d01fe40f807f00f2176c2e885dd105220c420b882291770e9c3b748a986be3a9a450cd230d1d225e3128db50d211fe60d686bd0a591d864608339067a249a3a5c339067a24a2376c4a908b2127a29ac4ff091513ae33a866b0ce23562274c0f118f6178464040f18bd2178c63a40cb81e213a2022c0cb0089126627b848188c613ba157c55b005d074e33388a0833f0dbc3fc8368816f13ac29640ab81d24822039c5cf0aba100427a40698a061ec2033c1d3043d016e25584b1009712dc665403b809601da00fc6690a8e39c434640119b5a1a32004c57d1d59001e00f8007055e0024033801107ce00860a08ff28023019c03282c31ad23c1c1f18f011d7e00440cf8534803f019c0328007055e01cc00f8ef5015611441f2803b00ce10ac7f7401f80e6001c24c82af0012007c01a83e511523bb405b8021082222a40338065058601a402d86a909f645dc21584211ff63dd47f29015047e01e421d88971ffd02de776843100770f94454802180ce01941618fd8803f01cc05584510012001c03380650ec23b5401d807900d23be46b480730586126415780b700b6007c20880210dd21c2c70086ed085613ec2108f0122ee3c141c58ef308760ff43a585ab047e095c24046ed80ca019c6b486ec917314240c54761800e01cc03280671ad20b0c055876080e7001c157800900e60f94454854100ce019416186ab1d7e05047f748a980ce3d246fc407380ce019400382c309320abc6b4886b0a7e019c0328f0911523bd40348ef91ad215041618ebf117201ca376c2c30d5505ae282848e800f002409b8009055e1264376813502d61a5c26a866109fe1a5c45d806900ca14fc78f823f1e22001c7894def8bb2197c6edc50103b122fe22d84729177019418448a78c8e1aaa450d1550d6120fe8c582128faf1974267476188a20f6422a473d8d22116c45346ed801204dc004813900ca002409a8f1c89330024079910c802300443554495838e09d418a808b06e61bb438a8eb91bda084416c82f306590abe00482af092a03cc8ce4495855e050400443d988621ec2010c1790041030628487b08043030404640118042004427f904c87a314043eb42af8012019403580671e0604d478c41d18caa123a0cfc4ad0966395c45f4009892a20fc0b5883f0156115400482af03a201ac034806700ca016c008806f1b063b9c79b8f231dfa3cd4220819f09320e2c76486311c723cb42be83d90ec2228476d87ad0f61001e355827500ca019c77a88a9113e110402d88b907a23ee46f785771e36001c39e48a180f209d406186fc907f002424a883f0a822284035806506ea22ea45cc0ab08663e8a450c49503a200242a088a1113e20fc055901a890309d424048a183a2227c004883f0d55227e28580b500ce0194010801d0d3e0b0c759916909321c9c44f483f80ca007400886630cc2046c6b245719b6a187a240c27b1e550f4605586a10d4a1aa43d884530bb216a2039c0ab00ce019402d82c31ad23c0476a803f018215043d88453047208fc2088ef707a2) (q (ReplayFast.packedGroup 6 0x3cae79584bf09762eca9afd095210a0de48204cc19966146466052bf897a4afa9aecb1d069e2a5a9adc34d06962a3a9acc4fd02ba13ca9abc5030f31039607280e70cb54c563339314a6ab141c0c5535385aa0c3a9a8c1a7030d22c628488b0a69f13f4276534d81c6061a0a8c1cd02a145162879144a697024c0c353498176024c738534788d613ba948c6691a152716346836d252126ae4d5834f13893efe7df919aa68b17449a1c69d2683140c355533f81260ae41355339a6722f8a997c4c3265d4cf62348408a677128c733532da65a13042558c52a67312ac5f95337896628e2949c34d25254cd626589f8a6674cc425f84a918a14cc662084b319714cbe5d684b317a94cb665e84b5188948fe33c845d07ea1464892923f09c14cae5d7812715254ca6551812717dd4c9e22e8ee4a64b152472d53238cce19b458a5321848e0fc42da531f8a9216ba892c519224933c622d845919e14c761928da8a637049c804531988b611645f3512588ba4492987c3b1261d4c0e0799302a5df0ec49774ff58bc23fd26e5c7a91b954c5e26a8542a62b19c43398aeaa6270cac1c35311a33222b2987c3af18654c361d8930ca02b049c80a530d875e30aa985cd8d0b894c2622d845d19794c1e22480baa60b141c24553038112062a980c2b1070d4bfe2f19122855f156415752fd8ef211d2930c3a724c14bee28585c8a5f30ed42474bfd8bbe17123fbc6670fed1ff69188bfd0ff92b7e335866d15bd4bde26b848aa5eb07d4101802ea5e7142c1f884e0a5e319ac3368ae28f1b1e346ee4df58e161ba23f0cdf5038e1f82872d0e50d213b963368ee4a5df19e441e527f8fca49fa976c68b21cb439470552db8f521dec70592db08e94bae33c82c70c794ba61d689fe8ed31da43d352dd863a4b7204dc09b11714b9e09384b507a64062972c2c70cf21c8a971c14d030936fe25c8dbe8deb1bd43d7471b8e361e7a44cc8990d694b8601492c4a5bf12948f74c8b875e322a6fec4b11bfa432a96ec11105d54b6e07992d983ce0bba2b5c3a70ad54b5e34b82449fb33f6496ac5490b614b4e14991388f271e4c2d7446d805a11b2968c477234a397a967c0f308f14b362868538a4971174286924b24cd4b2e1d888bf259346942b652c7876248da962c185030e4b0e026811aa58319d422c883ca57f131c2588c36a57b13042558c4a80b719ac02d52bb8a16127295cc4c113fd4ade2ef850b24114ad6149852b0b914ace076812ea5631a042e352afa47e432a422c84509c145161d584b9228a22fa956c51122a91f5638287d4a55711742869126a5530fd472346cd8d9a1f2a953c3ab223138760808e1ca54b116c1fa84b9075611cc951c4150dc61dfa8afc66d22be22fa950c3ab117d4a7e22d90dea53b178c30f529b802e00b41e24dc39b861a3294cc66d0cd22b5294bc54d0bde16c294acafb09722af2949c5e321b53cae7958bd8a52319a45354ebd9d7a282452b84b914593af69488ebd098a27e2948c9ff097e288a795c4c517592b4656884bf1565016e2a685e12425012e0258f2b0992016c65e404b80964a4c948404b809632ca949c4a9097e312a948cc67094e33f2947c6670cda19a458541f78aaa07dc2ba528d895e27ea945d2670a1a2112944c54d0bc216c2943c66d0cd626ca942d285149a143451f52858a22143c5184233870608cc1c25283896e132c6255281810602040c4527f8d1e49f6336866b153149ee28384d7091149ce1fa9262a4df463c21c526d8872033c22a50e98bbe1eec874526b8cda1b7a934c3950811498e28688452195498622b8488a4b714648cd52579b720db2928c5e90c3d493e2b8836c89cf0534273515b8a22456a926c3d31cad492e3c8871d224d491e1ca840ca487126c91fc71d0f21268e4d183411839476e28791daa47b0d34918455b8d0a156c32d523b8a32143c67e52398a3233da901d0e50d15460627c846309122ddc1ca8e9e9bbf03248c047fb8bde480c3fd8ddea23b44748a64dc79b8e397a91bc8191cbd48be1d78e63103320643d7522b88b648a622c8cf295370ec454d5225820211d2911c33f17553b961638ee4a4430ec46d5521f867e2ffa90ec447081547ee8fd87aea4331444358521387a612cc90952158c961702909c68f0fd61bac2bf50e78a8e19a48735211858e19dc314520f8d0a0c4a906c33f11c5482633d85c4a40f19a434643a387420e8a901c54d0bde16ba900c71503d547fe02780a0a3fb033c05051fb8df211e27d6cdab1f5947e61a1896aa3ef0cfc49851f391b20d044f051f18a2228d28f7c3b1222d47ae10082689117001c44551e7a4b640da8f0c33d11ad45e604390d10912122c1ca8109005d45de8bc9176a3bf06e449751dd8992132c63151db8a2233aa743d1db1d0d2ff63338bfca3b70cfc19d8b189127001c449486f800e21ba12dc25d04b609128eac1a506dd413619d904ca3a700ac00c811aa3a30ce44e751cf8976366434851cd8672275280dc9d1067227a27ffcfff0676406a8e5c33f23930cec5904b7f86762dfa8e3c6f315e9471619f8be0a3870cfc5fb51c1858e0b828dfc29d112d46f625d868b0fca36643d486370ad246e60f38c7ca36f040492451b5856e09ba8d7c673069a1aca8d5c5191465469e319868a9b3314243f2877b1b31237e19e88de8023) (ReplayFast.packedGroup 6 0x1b2636486f0a7db17449ab53eb929e250c2878940a7d3011c08d53e7826204bc05693e5802a01da9f1c51127c307040dc8928a7bf4f7c60381b912714f7e0e081b713214f7622285368bff11142ff53db80be018417d53d982aa09129c2c5d704d123e620188f88d6313dc29084ee8bd717ac28986b0903f1dec40f52dd853a18928a4c0c7229201d2033c29700cd1ff625787fca48b0d7c1c152058cd217bc35850fb8d3e13f43cc50b98d3a173c3cc4eeb875a263630f8e350acd1c7e16692dc870324b4775871f131e169c4c6898905660cac1c083470d973ee436587fe8e3f3bac4c4871f0bae263478cc5e90ae2481a775c59d0e3e26342cf898f06da1fac36d85d1253a262a28dc51b03890dfe225920486bb0d741bf4e398dd61ffa407ceeb0d151b2e2f486ca8e3f24b438f87eb0fc61b6c86b880f0b3e0cac4c485a7131a17a47dc8f190c41203e48a880f130e263c71c90db0b4643ec4c64e39901e261c496834f11f642e471c50fb8bd2166c4c450b9840a4e1278cc3472171222e20284ec901f24b478c898d131e199c38f87e30e7e435c3f5880f11160acc87d8c7d04d24f644c58255122a491486d8fb90676177c4c488e10aae22d4192882d0fe20bc4162864d05a223ec02682f7005e08341cd8598a48b24b41a3834f248a23ea9ecc5e3234143ee0fe8e389e334c7471ccf1911c11c7e9ec898d0d5a0db44c7859f065616944c489871286151c2f493db053a090431087cd0f9e1ea438f85671cae0e9c1e790fb1c714f6e1b69313131d4f662d3836d131d4e1618c87f0a343152436986f3234215a292bc5e3270a0e1414e9256a2cb1a7c8b24dcd9b9a16ba9ebc0571f4135d62548d7522994f563d4877b0ada0b7c23b53d3819e10940508019080d4f4630185c2890313e424053cf8ef61d8a9e6c13b1fed4f2e83582f521294f2634484d68db319c436c9230a78f425c2be9092a2c70fc427a481d903a001c8b153c188b2126a311c6db0c4536d66da868ca7770b1431453b98f521eec45691a1a5aa079c1238268a2af0284137447d8cc2196c23e82ee9aeb35d43f250b9853a0e020e8c5db03a215d27eec1e104ad0d6e0cc835a9163027c4584df98b7e46826b3c5d91acd023e061808e961f173c6fc415f89fa057a408c4f91021125605f849487af15f41eb800885570ae415580ba95df015488a8116909719ec2e282991e9104960928ac90a021a6c425484da7620e12425d3bb06762a2a424c66107db135474a412587da189c09243ed824a2b9c2088453015e0fb430a4847a54e1dfc365c6db0c3d0fb658685df07da167c58743ed8c3e36d467d4125824a169c1f6854109aa19849db43ed95ce169c587866b07da14942a184f709fe140c5778ad7217224021f6cab915ce12d42d38b0f0cd604c436585c90bf2142c2908b0907be2bbc1e9845d209e406424d813b0f121b5c1f646cb889a213442493b12771049609292090a4a04c429f8ae708222ae425a86cb0aee2b9c55c845307be0f4c069904f1fba3d32365c59f161104965868ae708221ab44258847161e19ac25b868b0fca1fac3f1878f0db644c430f862504f2455c2e2850b0a422bbc22e849b093a138421d8125278217fc36586fd017a114a9e0d13122a62ae28abc681161218fc5878ae70cd612dc34587eb0dae1f943bd869b15724f0486283ad22ae2c029e2ca8b067626f29e1c6810c22171a9e0c4f709fe2bbc9508ad6a77f03541c3462b8c5617229dec5df0c3d4eee74989bca7732a8c19c8a8aa76f1a6c3d853b592020d0455153b387064ec61b1836101754ebe1b085c7051a0e128c4c9bd06862402663d1891882131466341379f9e3cec09b9008a28f143c8a35035812640d29d6c0af0c2d4eae05c8616930b020c4c253a98102021c21c53a79a2e32142538ce6a74b132c61b53a3816214ba94ac1ad06dd2b465689294a6eb0f049ba53098316061c0718d6c9a3b015408d4cc1a476330468e5291a6123092275c4eb25214e7e51188bf1481443e0c58187020e4e7a87fd0ff1e2a443c77353a187721194247539f810600ba7d0c0871f414d1e1a489c282bf057c9a3539d815a11429c2c34721b53ede0d2916680cb01940c3818b0106468c071921700aa00147d0c395005d3bbe7778b39097e2d6a777c4bb270910362068553072a15d2010c0211f6e3bbc09d8fa0a7370aec1374021a73200847835399826a04dc78e53978756319a825d04b1e8e05047ed5395870a4e4e1488256a34700b401491a31d673acc00243a18742101a9c7c31311060c3a568cad1098a4e3a984cba906922c5a914d3092452330a9c8c15d09dd3e0e8048f831e754e3e5568ab309762af2703c6671c0e45329b9c68526f2196a9add35b26e54e361a58a7aa7172e249c4c51116e14e1e1c9937aa50713249415385898a2cca9c1c313270303b432d537f815e02b41b7537d820e00ba9bdc2cf05a200ba9bac3b926e94de616982d5005d4dde31a8472a6eb04449b650cf9e7a433c8055373965a0d3c5534cc18a2233ca658ccb119814dc62868cbea6df2cbc19d89f4a6db392417782cf005d4dae5d085ef173533a623988bf08b233a29b4c11105e14ce69979338a6cf141c868802f0212122a9b2c50b1f7d4d8e1a5834d15014a5694a8adaa6c312ec53f4f2b9e562ef45f184b91809)))) (q (q (ReplayFast.packedGroup 6 0x3d7c030802b01d603b4011801d038602ec38086fd00161b1c38780d700523dbc7ab8f6b09ba38041998f6104ae16ac7cbc3ff072217fa7abcf590e4a1cde8c7840909f613ba392c0610b5616fc0a8c1511ec11c063808f6f088217fa380c1c31b4a368c0ce8f690e0210ec7b547019eae112c22684090c0614ba363c02b01d603b42c680e91eb2066403d827b06063d7c03086c1038a008c00e81c30e023dbc39b8725005236946d18dfb1eb63d8c1bc82a70c3a1b1c7b4843b1ed63d5c2bb87591db23d827abc6150c3216ec35b865a8d8f36946d186c68e0336946d184411ed21b1e2c9819c8d83007401181c30d81163600e802303861634360c0bd017516367b886c101d23d6403d827b03320c0c7af80611eae48d4363802b0e023dbc2c6857d0bff06747b4458d8d5e09ec2ff85ab0b191c067ab802b033a3da49f883031ebe15f40748f5900f609ec0cc87009eaf110c21f91408d83070c3608685026116360748f5903320c0c7af827b00521632360c5771ee203a47ac819906063d7c07680eb04f600a46d28da30cb6155c2c6c2571ec201f4015851d888612668848f6886070c0c17f439d831e3d6a17fc1c3026109ee138839d1ee200a413d82ff0b1a087a17fc27b28c23d8c13b82fe873b517413dc01d1ebe09ec0e1c5890386518c7b341c39f2e3d5c7ad80c503463d6403d81ab1ede4dbc7af828100c2063405684990a3a3dc47b2862708aa1a5c299839d1ed211040e286c1047e3d8c1bc81730385518e0d48f6d9eb6221609d8f568d87031c2c4c5891da50bfe17f8f668933126428ecf6d028e3d6a24ccf5b1eca12641178f5e8933221409d8f571eca1a5c062818d00ba06a47b3828503463d6403d81c50d8648d436381ab1ede1abca3185ff0b563dbc7ac818d09ae135429984990a3a13747b5918f08160e54232816a873b1eac88484d709aa0e7427f848ea8c715dc2be83df1ed12216221843f1109517613c945ca8c3089c7b2545f835204caa2ec22b1ec54e06199815aa3af03ac9c051419ed60f347b44f5d9eca08847ae427b84ea09ec7b191d71ec12216a2e8f68873f0e7c8844751839a2212181c3031ec90bfe17f8f64801b018437e8751001600341ff407d80fa4502934c41f24d151761f98f6aa6df08bc7b2400980123da22c4c2431ec916162c48584a043024c0c548c5a6de0ce44624db586762c725cec5d7056e50da40acdb510292c2e8108b9d06922c2a583cb0718220d245ca545ba8b62a7c1a78b24a8b70d341a58a86a8b340841a6834b1511515e8208f15027e3faa948d35b25214e4654e834f16453e4e09f8145028e3e4a70fc4fd27212f5e5eb8bc11c3e2f52802d0051e691d96028876492cb510432d48e592ca04044725455820203ec4764431819e10c4228545386960d34542538d869e43325fac34d27192b7656e8b6306922f925b9cb7315da0d245fa545186820ce4485544f867e280aa26c1110a0e4a02a25c459095211d2875c45b01f611d280fc31b22a1382604080851c111d5604080830ea93e7e28181d89c27176c7cf401b9c26006c04080270046004c0128117023613f4887479387ea1e4c27050038ba21f1a7bec5dd21d5093e019824f203d221e0408085110d3de681d813b200522067be8f7890d321a444054498152004c03b54478a5e13dc2795445816602c41b74869867221a228bc0b3010e021428b54438a7e1152a20c02d00560b5a2b5c4570c6e15aca00543f82aa09baa1ec66b2407480c72f4de58bb63792a1dc085010e1ee2a1cc26d019b0334050543783fa09a2a1ac21d0b5150ce2cc85a8a863071c10a542f8f5215b29d2c32f09c546668cc81012749507e21280cf08a54e96261941ea333197433093a5197926468cc856687030e044c8542d838e50ae13a8212a43f487c5275429885e2332a13d17b01195096a128eab1d120f9c1218d8aa84b0f8c1f48e8d0486363aa11c65d0cc2012aa10c103131d1d9632f86610ec9507e32e866309822822a0ec96b020223aaa0dc101147950660808a68a82f17442ab85c29b8715342f08dc2a82b0cac67a54138bc2187aa08c29d23412036330880ca81f0d9c0965383861e0c4c0d49383025950366d58da68f4b005c3d2540b8b3a113aa04c60b1151501e30592089f5b0eac7d64f0380ba017c0318f02862b0de413b83149dc3198434f8ee08fa748243e99138a337143c8cd54058cd6143488f476988b615241d8856707ea1da2a01ce63097e480a89ec055091144d688b84592269387e22e8e1e9e63178c2d84db5a27a36d47984c238e423ae435f87351845039e07180e709dd5006283848ea79b0c6c3f851238bd219bc89146018c0222d289ec1791e61408660c8b27069e2a8280fc0bf00e93ea614982569f030ccc5b04f7ba762170231dc63b093d05d67bd817502de3e027bdcf7b02f240827bccf691f6a05c47d44f319efe05bc7bc43d788860f5a6dac175203d1bbe6da86248d8b1b1437746178532185a790d13d028e04ec8044efb9df6051c09d90009df73c8477d4ef79dee051c9e64f21827a3cc277bcf21027a3bda9ffc6610f814ff6019808aa7f7069445553f989fe14fc0d5848b08ce04b2426c44d10994fde336866b155d4fd60568452a7e700549f753f1835604c211ec1c904794fbe01583c68de300b401582d70731) (ReplayFast.packedGroup 6 0x151c2bf4f71897e3eb27b7cd9b14713db629092089aaf176c15991ea9aa7354c6ab85ef1ab5354e2f185e91aa535666ac8d5f0bc235727b5cf791e653cfe822900d02763cfa611c1c7018600f46114f69832a064c3fb48ab915613c27b3c0bb0a4e3dea7b2c60b1ec7174445a4f618d060c3ca0783129caf07f441682f104de194c3d68dd6997f130c65f4e398a8e455471c8e569ebf178c6e5cdcb1cbd3d762cb84f5052618622c6c5e90b193d6e26584b7098630da659d2bf257a30ec25a8cb2990b14142444895890a3d623f8c31b02311b268198ff902763c8a14ac295043d0c7618e87f08a733fbc3d3417b8f1e1e740bd853880fb173403e43b3859604a201fc03f07661b240464893895e366a3dacc8518d212bc62a47778f6a3d6c3bb86bd035a0a641b8831f277d1fe6539833b17491ed635e87b5068e177c44947b58ff219742cf87b48eef0a640d687769127001c44990db11291ed635e87b50b661e0a76ec13b027a3b723fcc4fd0a061fe27adc6bd035a098404181871c0613f4296406b80d64e1a0b4c16302d2069c276415b887e056a7acc05523a60f223ecc2950fb13d5e50089f7076227e2472c8e501f603e45134f218c0622a277ec6810b811dd63ba85c09db32ce40e08b189da70d241a78bbe9afb10f46be4e65830e01340c24e018ba21e626fec329105936962eb8ee09b47367410482fe9b2308249b64d6b809a47f268dc31d22a133b6104839c8def0eb42a486f71cb50e76354839d1b220bba5bfd3df208129369b18a98931b330469f48a78a46387a442c5cf23191fd631f864722051fa63d4873b1cca15a23acc5d703fe46d239bc6030b8d16ce34e85b28c0b181405d47318762159a397c3bd02d5052634881490e0e1fb2392c1fd27991c4e2ee826e8dfb1bf4590470186820ce448946fd867a24aa363c02b00320452361c6c301f6040447446c392d203e451546c18a1a37f211ec23d14b117fe5bf8a4c8b7b33b42888d1a826f04dc2de8f9b028a3bf22dec13f02723b9a2c9cf531eaa1abc7a2458d8a8e26322c4c0d508a91476790945689330e9c901439d87720f04243936c86170b440838de686071a6c913836e85ff176c2ba42f5806e1fd215ec3c700a2062a158c5a3089d0a9e19d8b66851f0e9c1f888b085170d3c1658127096e381a144c4a923dd0946326864b04a109ee31f88a684a3044417781e728020e9c2b6423d86762e2a116c4030fd10846103811305dd073608c90fe838710a4923419b834a060a0adc38d1ad5054e0288fa082a3173c45a40ed8b160f7a074c41f08a501f62a8857480133d941218ed31eb6221400481c302590106229850108a9008e2e8826e801300242c4401d85263b62004c0091ed900361468dfa80170bd41084009805600742ff800b00123dc414b8f5f001a0a4c7b082bd05e60bfa006c00b00123dc414b8f5f00c203a47ac82991ece0a4c7b08333039a0a347b186c3001a01ec13d80d700561c8475c91ed23064794128815b087616ac011401d801600247b882971ebe0a4c7b081cd051a3d8c36182991ece03a47ac80ed01d609ec6d28da30aee164c7b4872f0082084a004c00b003a3d8c14382891ec23d7c03e8721001215dc3ac400980fa1c84005801d1ec60a247af82871ec20734116800880fb03a47ac800b003a3d8c1458f67050e3d8419982891ebe0734006827b01ae00ac8f6918304a2056c2d585ad0047136c8c78f6a803b00747af80e91eb2002c14a8f67051e3d84199802306f23d6a011c6c3047a3d7200ec02b0a3a1b0c00680e91eb201ec13d802b038644247b4857d0e9e0bcc098400d81d20e747ac400b805612640058f71004600740e180bb017a00347b383031ebe03a47ac827b0afa110c03e400b804600740e180bb017a00347b383031ebe01840748f5900f603b4075827b005636946d1800b054e16ac1588f6b03360544380865b0b7a0dc47b082f3039a0af43908eb923da47648f2825102a616320a8c1c3001a05447b3419b9b4636940e180eb01da00347b382a705623dac2bb859303363da2158c5bb02a2196a153c00b001a3d9c07680eb1b4a368c2c287828337008c00e81c3017602f40068f6706063d7c0748f5904f610ec03ec39d00f61d3c17987948017008c00e81c3017602f40068f6706063d7c03080e91eb201ec07680eb04f600ac0148da51b461ae435e865b1ede066c1858f6b087a1c4c26e92350dfa1cc48c5800b0b1a095c7b0807d057a15dc179861506d218741b982b1054e3d8a2c6c5ab0aae3e5a185c5bb0e6d054635c830b06e10036363870f0b1a1b040748f5903320c0c7af807b01da03ac13d8029038636946d181510aee164c7b4872f1ec2095c39285ab0b7e3dbc7b5844109ba0032397c19904f6035c01581cd066601f43ac815b08761c8426d8f6b23da463c2d582508e4b095c2de85bf0c16196ca238f5682a3008c00e81c301761b1c387858d0d8203a47ac819906063d7c07680eb01ae00ac014870102a23dac3928257231e3d8426d938082a300ac2c68e01033a3da436080e91eb201ec13d819906063d7c03080eb01da008c00e81c301761c0437e800b246a1cbc014839102a2095c7b081cd113d054603081c31b4a368c2d583ff09b63d5c32d85bd02a13d5e35b85309c03163436080e91eb201ec13d81990606)) (q (ReplayFast.packedGroup 6 0xcf419d88eaa5b302b40578521033e172291cc33f140d3fc61a18a5e832f063c0cb8ff0a35f17442af82550b8535a60428d68915f06944574907815e114a051c0a3120e24828d5d1ab14b134de91c8d3698ab143c2868c54a1b3435486c91ae9a4745646919288a59f148473452bf87e6166295ed2bd0956130c57552bd959e12dc56d41838306062c27e8fb69ab34a0c2588c669aa7354c6ac431986be0c641c152b98cb2119423392f51b114ad61d891fb0e61314e9418c53098e33f2956c09f0bba49ba950c4a722324f3c1f5525d84020bfa923c5471cb5490634185210b8105462018150a46b0d949e151f5873e1662767c4ad08ba143476751bb8a8e40961d7883ca047408c95c8a22a047131c25e89f89e17408c78583e72049023e04791bb23e948c65fa8b44a44f182c45a4edf827a3b7a90cc08104cd47f6a2a896d01f228ba3b3c0570ecd028e48380a283ff07cc0ff802e920f241c49c834f11e147b607c80fb139547aea0e80fb01f228b28dac34d069626a28d3d34713b9241e1a58349120d06ee52788e3037627aa8c7c1c1036e24528c6cc0d06722e428c5c1a50ee9461e11581db04cd09f6140827d20bd300e1a18924801709d40e38c230015294e5298c03036e262a741ce8309d92c1ea2d8b06a2f32c941a08916a2a7193432286530cb23f727cacf9506760d0c48e5151867a25128a1c4c5135903ae075945e82d305a42795141869e48c2892ca3506762da2877d0ef21f7273419e88dca1df0d0c19d8910a1b70cec5b64a4b8676292a576c66d0cce2bb2866d3150cf22c5a864c50f223934ce6608d3280170a0400550458ce24862630c0b918c140de27f90da90bb035442e47f58a021fd229ec5dd22c910c629e8430a01b141497c4ffb8d3a4fb27f7c2bb27093f062e593d089d71a242754f978bae4e6a6cac4f91b2918062e586009edf033ca144f5b8cd6484a71cc671224931861b092b498af141c8bc413982724e62275c66709d529c67ad932c8ab70b4c2ad4a6f989231842888c5694db045408c8055102110a6028839508520f1a532c1a51ac51e262a384a90f11297696c856c94a706e40e08932948f0ec425d940c8f3f131429b879d0f3e1ea43f391a71cb528e61bd8ffa94531a7c7e04a05a1de1a42000c001206d1bd637a90c8937b151c96f91a50e61239e28890cc8f37175c40645838692440a000c00114a628e42588a0511ce29c42c18a6f0002294c51c85110ce21b7a2c1c8e714e228e42c18a6d0002294c28885370f36435c956900c91cf00042c1844f137a29bc32e869b1f2e3df447349d7824e05224dec9d7115226f451c866b0002294c257868b0fc61fb439f87050a6e142c7f785c893af28e4335800114a612bc2c18a6d0bbe4112419c34f230d20be30388a88cfb49046cd45839c663ab451c80010bae294c41788330b06291c34f84fd0d5618fc33e850b0a2229c47bd85c5206a4cfc38ec1d51f5119f600085d721f629bc6d28a29147219f452945839472160c0008a530a1a1c7429b47cb8d36203238eca3908ba0004529850d068e1e7c3cd871d21ae48c4538835f224e26f23c4cf6f222d19f633584bb223d160e0008a53095a2812271c0ad08a9000651c8a0509c629bc3e5850b13ae19f40008a710a42291c22e8e3914ca19d41e985a514ba151c25a91411d9e454c4de82c50f120c8c3758313041a160a8a0ca0514ca19d422e84e314de1f2c2858127096a450424e84cd0f0a39545144e3989c6167c537400189c629bc2cf8a0509c629bc3e5850b000238e4536467d940a138c53787cb0a160004536867b0cfa29c471cca6507a638e42d28a5ca28328145328a3913ae0f7c97351038596386286dc4cd091535d67b78ff293af3ab428187cb0e5649dc070818489c73ab43e5850b13ae29c42908a4714721174335868d0fca1e3c271814d1aea28a427f8525105e20cc81b82ab070a061c04993b09aeb1f2c4eb8a710a42291c51c845d0cd6142c254868f0fca1dec3c78e1b09c605dc47385031ae936e62ee880c93df36e434649d78f96142c417883306da42dc3f283470f1e275c1a589ef070a0cbc15585231472450c5234d7588b6386c27180f325c5211e1d392ce8f970004536884714e235d425187cb14de45343f586db0c4a0a7492e89ef14720e1c18f89bd0516275a3e5d0371472211c881800114da29c433887cb21ae436c35983472829440e0008a6d108e29c430f90db8bd240362cf8a64943312fc95048479aea0004536882f1066403453784cd1e92212c9048a051452177c51c884714324c1c1b19036a01b40344de8e5d206d40366ba900d0bbe19b40008a6d094641162b8868aa01b35d425185c91cd229948ac87e30e7e3fbe51c83471c320b2c4eb4d759aea150a7d6c4b726353e5e19e89d68003169c5379037000235d62818eac80033e5c5388d750a86128c0004f979aea20bc419844d2762189c2e44001a29a1fac36b85d7140a168c52e844714320eb47d683ef145200049ff4f79876247bc7b7d1a50acd20c607d8831289535d62238a191f2e28a450283ab0b4e29bc7b78a470a4229c46ba8a389edf3e5c5148447143228141d58f79117e1be43f685a71ede29ba7cbc661088e175c7cb8523035a102c00287c09f2f19842eb853d03b23b842984f79940a169c99b8a6e8aff) (q (ReplayFast.packedGroup 6 0xe842d784e11882311461f86690c0e22a455682cb189215241fa87230d321ef436985b5115a1dce12381e71fdd181e620854907ea177c98f87bd189222443c944e189c231fc2a4845b0762397c5fe87a70cca1a0c31482cb1579138622d8607258e2ff4254868309c2313a303c3b118ea1e2462845af8b5e31247908aad188a30fc2a3929907661f9453891588b5f3c841d8845b0b5e31e455e8547059650122d7cf210b96180c22d83b109c22adc165866d1322151427a83f1189e4a8c14444e18762151c334878913220b2c55743a198b230f4638845b0ee631b41fa85af18d6181c73588a90742142c55a84e10f221f9c86a45af88b631c42a686690b5e177c45483a1156a22361d98da68b5f0fd43c985af0a161ef472e872305962ad23b9c5cb0676280415d83251cad0cd62a483f508b60ec454d91ef107a1dfc19a91c68ed30e0ca2383310b3a1da41d88773177a2edc3c48bae8ee70ce41c14769a8520e0a1d0cc71095231321c1c33116762ccc59b8b430762116c1c183a1167e0fd47008b3d1cd64df428588bf226e13821d0cb331e424df48af8a7a87072cdc599845b07620e0c59f8b1916661a6c74394510cc601a477792c687072cdc599869b26fa22fc74386f90cc61fb48ac90d5167a29ec34085570c020b341d0865a86631da462d833118562cc461883391756309c22d8c2d0a920cec99d838313ee44041af84a315560b2c2cf8c2f0cee38b431480f325f91da662d83310ee622343b48c3918ba152419c833b176227f4193910109464ad40798e2c91231c8c28582cb1cba2ab23b4c331111a22443b48c5b1bfa1dca448c88d18b60cc43b98c411122197419c833b067a2ee40008949064e44041c184a306c64b2c0f382e91a5a51b4268488d98b60cc43b98007111a0ce419d833d176a28044a2832707060d8c1b09349089d1dce59f8b3b16662cdc3b4c3b107ea1da495b87728663316c1988c2b18662cc46188c27185a116c2a4833906762eac4fb8319155619b41d9910c8e870b2c008433198b61d0c5998c39188230f46228339175a0cec4fc8319155a0b2c33683311893117461b43318a920fd434c863d0de61c0c57a833121bd2ff61fa83b117f91d0e62d85a928be1d0c1d8929f18be317472f87af0df20a24624529f98b616a4a2f874306724a7c19d833d07621a04a3783f517fb1da45fe8772a8df001c340889118fe00044a4866306322ae43368a4718ca51b49d79349015a069c7bd529f87622ee41fa87730ed243a62ef850b1cd11d0e62c8c6d06722ed4638833b14020c6455a866d21d21d0c94f50e9911a1a0419d8a0106322ad43368663067a25141fa845b029a0cc4a368c6309762114345850b0fca43a42e2546d800e1a6c28186ab2696383c9d88263070951ae9de8e68a8bf2cfc59d8b371686116c9be92c6a83b517ca0e546986722eea236c02908d9515e9108fd6a22712a459a4e018762515a62dd1130b3e444c62d8e0116614cee19c833b17560c9c4fb4e01867251945d54c5ba226316c5998dfd867251945d64c5ba226380499d83b11bfa316c8b683390f5e2ec437c913b0946445c6244dfda226380499d833908b60ec46fe9465865621926fecbb71d0e151c6fe8725058a2a4ca02c67713214cee1d88b37167a4cec8b682c50f5e1be445f84a3227637f47434e019c02444c59d86a906720cec19e8bb51402251419381fd18fa060471651139c021aa42d485570c16489c889919f045e087411594649c031a6c7009404a677116c59d8b3d0762151c8b689910f5e19dc37c8a7b267622faa02d4050b52155c889860b233e08741178681010e494c2e393b30fb1519e59d8b4314f62ce43368a46a8cb1a0473485c7070e1f62986cc3918be316c98687891891518e2e894618d360cec6eb89f8a8bf198ca2ec33b140144ee33d913aa767001c9df93b2a8b72cf4a2bc78916695156a148b3aa88f0ce45d6542986722ed2a0ec5d103b1503e19e8b36a80b1744a02540d867627f2a02c69b0f32076432084f50c1616a29fdc4fb08064fec278530f988a4c3c638488b800e47cc445802e8b7713dc29086550c9213b42dd93de84b3001c12c53ed87e210529efc5210b894f4627d876c9ab30ec45d64c539ab2314a9e7c5210a854df659a84a91665494e3058e68990b0ed4642489f807a07240459253113d475e003810d26f93fd68eb812c93af15347fa481d896e275a003c81d0566001a665cccb1c314f2e104826e903b20740038325070d4f0e285887aa73714dc30f8bfd8a162ff29ccc4af28094e069c082ee9b1304446c48659280106860888d890cb2122a091c1230342381281cd03905dd4e1e26180fb25694e1627f81d89aeb0ebc2a38d749c83079c72050398cb214d27f4c111280137ae27c8dea9e273c4c7f4813f20714e0632c848ea6df176c406534783fa362299bc6690bc227ba437c09f0e2521463bf854710a1215e9e59008893b117424e400790de001c19c8856a65b175c6eb531b910a19546e252f98522454a97aca7d14f60eb454352e7a7e21e547a452858a0e12428d5c0fb2895460e1d58a1495db4a148d58a4095370fd454d474d8cd62bb21add0d1091d06660cc835b06661d348c18158a3e711ac234802ea20f171c298447f88fe441a6e1c6691b85300e8f9833f18054b8e2a8925c91d7) (ReplayFast.packedGroup 6 0x1164144866b0a9223cc3bc82cb0c511f7e3c4835f02e6223400387df273a1144067930104723e5a446c0070fbe1484053844d276121360b9835f0f1205ec317804b099e13f41e1869b0bae4cb40ec8eaf06763d5a3e7d32d28b918be00384fd0e121f3c0ec862f10991e260bd878910430ce419e89228fcf180c05385c50c96192434184ef119e3f023c4c17302f60d7c3f3942909fa1a6c2eb932d0d560f0c02584cf0f123aba3f3c35f02e61a6c03487cf800e1c2429086430c7e229c98547898762488c7ab45bb8cc616ca29ec6030a424f7c2dd80a70c961a0c7e088cf0d610d7e0b9853d09f60d7c34d888c8ad3151c33a93108a7b14f41af856909a244ea2b4c53d06be19ec2b481728c470cf449e45698a4217041b187091eda0cac003800d070d14f60bd9469117a0d7c0bd81730a7a148419c8bad17562ecc7cc88208a7b22f41af817b02e648242ef865d0d360ce419e8bad1756248c1d884fd0d5617446e58bb886bf05ec34d8a9b06be1e22270c5dd03b10dfe19c8bbc86bf2a6c0bd817306be0cec29e8a0686bf2a6c1bf817b02e61f3c55584e10a16012c19d87e70ad20d7c45485df0c4619ac18c89fa8ad34fdc88f44e18096397434d833b09c215a4336853d135915a619d87e70d1614f419385dd0ad11f9e29e89fe8ad3027c3f28d990f5218dc2b481e70b1209ba3e7c00706fe05cc54d84fb0a421c24555844917fa3dec9d887cd0f9e192c33285c90f761f9c6e284ed0bbe1a2c1f8931f26652ff600384490c3e4ec442f4aab82e62a6c29e8e86953705ec0b98a9b1556310c6228bfd1876012c19d833d13f224f418c84fd155a518c3368c410d161fac3f686db0e0a504c30f853721d230fa5fecaab188a310c54d817b02e6148427b8ba31cba128c556866d0d161fac36d9463188251aca098c3e95572aac2274ba389ee4f3a555c17309ee14841bf817b0d360cec19e8aab186628244a68dd70ba231fc2a4887b094613dc96392b508ae03cc276941f11652aae2908aab094612a443d893e95571484a2b874312752a6e0bd944706fe05ec54d833917562ef4795881917652a6e0b9837f02f613dc34d83391d0e2eac5de8dd7076217445dc8e5f0f5e1be41448bae948f001c3408f7a917b50a40bd437f82f651740b9817b187a0ce45da8c7118de0c6455a866d117a318c1bf868b067a1fac3f689450db61c1427e861f0a6e50742ef850b18da39a42f08c6a917b05cc290817b067a25143a1c4d510f505ee0bd85a70e8522b631b873082f71d0c5998b3b02e61a6c5a0817b166213ec446c5dd0f31216629e8b3082f705ec59c84bd10430ec46d5879d0f9a14dc95b861e82f70ec427b93cf166a128c88b877f0da645b40bd474382e61d0c41085d522ca271c0ea8343121520860b98b3b0e862d0c5998b3110422ccc1d88b430a4239aca2d482196723bbc40cc3b1148e18cc31a88190acd1d0e5a18b3b02e62d0444688210e8629ec1af8e5d115214842ef8eef166a19ac311c68b0fd6188c1c2474389f62ccc42c869b0cda1d0c4e385dd06861aac485809f115a46f459c48ad800e18fc29084491ef51d0e599874308b22cd2410c88d166605cc59888211cba14842274891a442369a446ce8702e614f4599817316621c9441048878986515a410cb3b07622d0ca338a7b0a4219b400f8dc7167a494c59f417782ee242a3b9c33d12991cde19d8a088c030fc4300437f9f56318a0eac69b1efa18fc15b886f1c8a07541bf84e784ae3ea414885c686ff001c34d8f7d056e221c722863f0c061cdc129837f0b89062604f88b103120fc42734331867e28020b9c3310d3605cc3b9478d8a1242e2391c007260d0e86696818482f7167c59e417387421c8c32e83310d363df40b9817b064f0cec8f0417b8e460e84193886482e71a6c32e8f7d121605cc0bbc343138d05ce32e85dd1bb62ce459b869b1efa242c193910109462cd428681771c3622f43bc81730f1905de0bb817b1bb91ef619d8a068e470cc434d87230ee72ccc270c33b067a27e4270893c8ed31e245a1472387420cc434d87230ee61da43c4c33b067a2824270894c8ed30cc41d087230ee61a6c19d833d0ed227f427089408ed30cf419d83310d36116c3c4882111ae027c7be863f0ed2473c4ff4769800e1da23c4c3190cc6116c19e869b0f121ef4336833d0d3617747be8ddb1292250c2a484bb11191ef67be88f28f13198c22d833d0d36173c8ae8ddb11e6250c33684bb0d161f943c783b30a8e251c91392f324a51dce5a18007166e116c42c869b0e86271c1a1890b013e3df48e7863f16721da673880ad0a4a3dea3a1c31914f619b43a18b3f26fa0c949768e4122c11d0e18c8a7b0cda198c34d85cf22ba376c4858eef01f64582391c3310d362cec19d833d14022514270c6631ef90e8619884e10741181e2ee809f04d916be36d94110c4113862ee84e087430cc42ee83a089c31a6c19c833d1d0e457449143a196321a6c743915d28a10e0e0038ba286630e0c2d3833087070cc41c18c2b1662309c1d08bab0b3a181c22d8c2d186630bc2a3866909c230c42d785df11521d0c555460785960b24555831913ed16be39186290f7a1e9c96a87731c1513866198c2f0cd230b42a3845b1e422aac1d987e5185212a48ac43a186722cc21c1c33107061da42ce83a1261a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a49ea8565074e0ec455787e89b4f178c2d74da38a023a4a4a7cb45067a253a6c8cda314f52fd62618aac955f2cc4079818892834f0c85b42f58d760bd20c4c50903111af628483a701e60622306c60d01750bd602b867d06d629c426a82f5212919f633e86bd15250bd62d4823f045e090c11c8577211241cc7a2905b04ea071c06382f48d7b19f47698b188cfb48c41a48bf5157d17e68098f450276411a2ead2bf1169015e02b85a70ba9081e73582070bf117562ea8b4300ae05cc34d879b0ee517562ea867d00ae05cc6d2940e8cfb015c2ea81730d3636943cd89408bab22f473e85d500ae19f40b9869b0f360c9a2eacd910cfa369c19e805702e636442ea867d155e250c35e893e9b4f015c0b985d51b470cf4479467d9b222ce46d1890b099206e433e8b349b47015c0b98d998d361e6a6c8c1730cc2015c27f93b6955f2ceca2e8b3b00ae05cc55785d522a12abe02b81730d3613fc99648bd8d3605cc02b879b04bd1b061fa86c0904312dc59a45d58cc21a6c28381110d56175426b82bc8f7b2af425b8aae8d7b19e4286845d224e1e143c783b3219615242a383f112923d944a34177864e05da02bc057067a0d0c35e89c68e3718542e3405780ae1af4193890a8d7b0afc35dc32510c910de1d38dd0884f1aa413743b581ce29b215fc05704bd081e0d6852a83f3123c9c0846708ca081c0fc802e855f0aa445e425fa8a2208458c40cb860a091202bc0570196097c89d42659dee0994818813f1fcd099677b8f0e84bf032c02b8173099a162498940cb82e6141c12f80cb02121aec157864b08c60992157d0fd0d3605cc330805704be032c08781110a0e1aec0c38757021210dc355927b076a109c01781dd0e36069c88482af0b8e0e1414682bf01750abe35e85a9055e467a38dcda30b811aee02b825f010202544118c3300ad10de34d85070cc21aac2e78433030e1aec7db9167086e149477e46bb8a42108c6ca44379f6e459c05c85250c2a1722214cfb722ce0d6e29285c081971a6c28386610d560d6c283864b08c6119c065818486b7141ca00843703150af6283848b0922119415e425fa1fa05cc12f84630f7a0d6c02b869b09ae39f438d425f82e610a408485070d76097c132c18701973edc06585c084bf05cc087869b00ae141c33086ab01020994131825f111a0e1c1178ec08d7705cc3de835b00ae1aec283869b09ae1c6c72e93510a551aee0b9835b1b2249ea214c69b00ae05cc28386610d5636643259401030a062c04c826308520f1c1c2802b0d76368e6ca8fb69b330d6c0b98d9909ae4a126ccc1730a0e062c6c8c7bd0d36015c0b9866101320f1c73e86f08f7b05cc0888507031605cc02b81110d36141c33086ab04ca34921adc17300ae36641ad8d910f7a2d021adce0306b621ee5d1887b070a14946cec361155536460b980571b321a6c28386610d5636746c884a31b4525964b284089b471a6c02b81730a0e198435585d106762d0c59a8b3f19f619ac6e390e50fc60b6c39f8e7d0566332c97a4d918ba2380c3b480011b221fac36d941314061a04a3593af0a4214945554d9d82e6015c6cc8d9ba8ba2cea6ccce030d36141c33086ab022222cc810826318660e123b4ca09096e27ea38fc1bf22f91c6e28386610916122408786f1078d0e86904884b0c29015e74383a102e6141c330869b02221c7c355805728aa1da428581850196122c24784a3074e17446cc833917662ee429b871b1cbd366659f8b391db2397c38d853a8ed319ec7a487690ee9015e0888507099a40dc0d0928508ca015c21683c6874305cc3aa8e87074205cc283811118da4bda1bfc37f168536465048d9b13f5363694689fe83371dd40cd85c09ad31cac0c24d6399de06121d0c3a11d0d34b632a865923e933b60aa88b298f31cdc5a148938176033c4594769834a06121d0c1730a0e198434d8111289a1aac1d087690a4214946368507091e22cc0c2843700a24fbc8b3476982e617043269346874305cc3b485210a4a044428381fd07420bba3b4c1730222407c34d81730a0e1984355944d02225154636876918f239a444947698222141c24783a70d361984355944d201a10dc1de819b184e1dd40f386651ba21da263cc6b918eb4fd43ba489383fa1744177864d0b8a0a6430a46dd9d8e1b74449435b920e21ec29288bc800f001c1ad4c71800e35a2637c00723e531b600392b883ff001c0ff4a65800e2992635c0071ecd316e0038d9098af001c6764c4f800e368a157c007055d0e76003839c9893001c8964605800e18120a9c00702a5310e00393d6801b001c0064c3f800e4dca61ec0071b3930e60038f7a8fa7001c3e942ab800e0aaa619c007276130c60038fa0985f001c8874c2d800e4d9a615c00726f530a60039374984f001c9b64bfd800e4de2555c00726912a6e0038c569247001c6b148cf800e3632130c00704c122f60038dfa8177001c05d402f800e00ba446c00721a121361a089428fbf0d0449e47898bba376a33ec50d0cf9188e1a0894886bf14846e243198632248c1a189de86330cfc1a088d685131484358933d09e105ee1d8893a82e70d7c2d3817306be0a2427d85d50d36375c0bd8327051207541af428986be05ec0b982890c4613f42eb946085131f7c426878902f6454419e8327129a24ec49f89490632) (ReplayFast.packedGroup 6 0x13dc0b44c638d120c9262ec65300d131661d58ca0989b19542908e8327bd013e0278053031518261b286091d4d312e4468488977b31bc2764bb18d1e1f943bd873b230a0b825cac5db27952cfe22691e896772f9c19f8a30967347fc1354b379e763f3c0a090409667143469c4843889602ea1adc68306ce0d6a3dac8430f692cc619c8b8c95670cf449749178686245a558c33917292abe19f8a3692eb0d044ba4a7b89ee1aaa52ecd371a3113ce23184f902d2038c2794a3b815a14ba501c341122127e6330869f08c6196a4fbc661111a30fa4e3c36501750c061668301025a038417548cb8226232a4d6c52f034e13ca2acc4ff0caa15644cb83c70edd265e89e848a929f130c99a494b896e32fa4a3c1ad0175250e19d891c92830ce45af493fa38a28aa485c90b067e24ee19c89d892172cac19d89f091e70cfc51d48cb821600ba45dc34314c51dce3b988e30676245a42cc33b1729210e19f88338672274a3dac7b5164920860f3886e8ff7483449747cf86820d0c4f547bd9816139460847b5867627aa3b9c33d0686274a3a1c0e106251cb67f889968acb2a4c19f89ac86ff0dfc54944998b9e213a247c9470686280a1bfc34111e5068619281a116860c9c98e8736864f0dfc192c25f03420c9424783270aca1264396833d09922ce2396c4990342097c192848f064e1594336833d09462cec27f86610b662cfc2eb86ab0ca222ec6e3449984be0c9424c848e8acb126419e8da5229a1f8c89889f7166d1266485828b127d0c9e12f832709320cf49be4499898624f2193c48f064a097c0d08327067a068412f8325091e0c9c8a687e50ef62cec5998343138e03ec8758479166e0ec442c43278cda015c49e89451216232c2eb849912864fac40c893b22ca0c9a24cc447112224ea247c25f00ae253a192cd9104bf097c0d080570e860c9424787b5218e13243b98b38891f141c33085b30aca45343f190d70e5a1ef41a787cf0932451c2478da52819123e1a7914d0fc6435c8a387e50a0e19842d98da50cce31742a4848f076512668a686670fca31942a483b3091e0cec4ff448f88ae141c0888499091d1ef62b2914d0fc6435c28386610b662ce459f8da5166e143c902859d16791cb66d28ab30cce2ac4287911e8acb141c33085b300ae2d146398abf190219b42a4868f0fca1ea41d987bd022215942b543258e86012c0d0825f0e861cb43fd882106491f3e1a7914d0fc6435c631914718b21a7c27e87ce9043232c02b882109fa16ea410c8cb229a1f8c86b85bb0d3e4cb43b9914110651dce1458c4a864b068412f87430ff638cc1a383248e87097c0d087430e5a1fec3b9882109462502410d14d0fc61cfc28186610b661fdc285844710424c741458833867627ea410cb3f16622cd470c923f058e2cdc4e38d95022236b23a1c25f03421cb43fd882114e2232c285874290432cec59984c30a0645343f287190ef6111c59883b1083a4c0c23c47fb80ae2d1498e87bd8676282a396c25f03421cb453d4773868e38ca396c33b263a26b236cc40509e916ee537850f0a32312a21bd44d18d90bd6088944d18da14d212fc0570cfa097c17a843706722ecc3fe8bae886f068402b836b0a063a1c99685bb0d3e487400242f58342015c1b5867d04be0bd4192cb390ffa2cd217ace870a0616ec59f85d71bae191c327869f000a09fc1f891110ff62cf486e9255044608a4134425f80ae2d1419c8bbe8393027c2848186834306845a1877305ea06840e48b4284a3049c36c41c986720cec5de8a09022227e20d0c1a102ee015c0d0894f04be1ef433681c9067a0b2c1a7894b1c460db42f187e312921cfc2e882f7041a0c940fe82b327b231f20e4c82100ae06844a787bd05ea097c5a0836d0fc644c459a8e39166e3b8492b85d1167d06863de82f500ae141c0d081c90676282c503834f04a2128c4a08d8c84a30d3c3308fe50b4200020e4c1a11d0e1ef417a805716822d1412881c8857b0af404f935484a30d1c41141c986da1f8c86b85070cda198427285a1167d068617a85070f7a19b408888331086094419c81c9094606820e4c111039227e45dd41c9869e0b2ca26811105b245348b587f71fca1f942f6850b0f521d2421b8aaf08c612046ca9401029a0e541d383370ada29740e4824d18561cb40189200955f27e45d844378a3210da4fcc3251c5910de2838c510d3a36ba128c2f50f7a20cc42181110cda015c21b84a3229a27e43f28b370f52118c1289401074e45b42b68567167a079c2a2863905e22abc192867c955f45343f1873f0cda45ac3fb82f70bbe142c10692bf1b2910de08885070343068494281e7086d27e68a687e3226227de71c8b3490872cec1458c4c90670bd4a2681110a0e1ef43368057168a31cc19c8bbf03f20e9c2b28dd08f7b0bd453d8d9106720cec54989ad0f7a210c283811103f20e9c02b8abf156a45343f287a90ada15960f38d2485eb0bd463c82f500ae1594193833b141627e45008a07135a199c1a78dcb112220cc8b58fe5155e27dc50185df000205444fe4dcb8946250475e4aaf88b6199c44887f722c227dc28780f3013e22cc4ff456585ea015c59d8b33168229ec4e38b450ce60d0c163836d12161f943f18565166e444c3dd88911b562cc41d3809f11622c3c1f88b3f0bc64c7a2b2c78f08b6)) (q (ReplayFast.packedGroup 6 0x358c7fb41738e020c940a485770b361c9415e89590d161f943dd87a90fc6203c12f8e5f1c1634a42a4817300862c7454b88731f55097e4ac868b0fca166c344825f0851203e39289590d161f942cd868917aa097e72a825e8e0315dc0a4859b0e4a0af44ac868b0fda1c1419c87011b422e02380c33912b21a2c3f687050fc61f94380880f02e636845ad41738a9205ca407c3391b422e12380c3391b422d9a192c5770292166c39282bd12b21a2c3f2868915661d8472a8324857b1a24113811109ae0af2113c9590d161f8c89887e50f761ea455982271cbe382c6948549074e010c38087890f7a24b4955880f1cd621d2496ca79067a23c2407c68b0fda1c1c3f187e5024e20740a581b900ba3eac48447bd925a0cf459147898e962c7a380c3410672245447789112556463c3808e6b10390bd6a268c2882e711649dd92da8293198c2ce814905ea1e240b942f58d12128c1fc82f526720ce437bc4c3096e2d5a1fcc3f90dee12dc3a546f7896e2c7a1fcc34106720afe25b891082e71c944ac859d0292166c15f86f70d161f943f587e30f1e1b6c89887bd1566140c1fc8ed302e6203c19c8bc882e7256434587e50ef605cc1d592a7117e33aa3dec9590a921ef24acc66b0cda49f419c8a808f7b1a2c3f287eb0fc61e3c36d91310f7a140c76983f91122203c19c8a9526320eca407ca7d16923db45a943f98a063b4c558880f06720fe4285946a901f2d6453f47bd924a22443b046359a5a18d4335866d245e2b3a37bc1250cda1a2c3f2842902e61dec72a8b21193910a65ae833917bd0afe0fe859d02921a04392859b1c923e64214880f0f7a2acc37b82be8f7b13fc3de46f7924a0eb437b920307ea2b7a492c95916360cf4492480f89fe089c3dec1110309089e5e68b29067a24ca0a4c1490e4a07f42cd880f044e1ef4790d0371b1308fc437422799a2089c99947bd8d121ef412f4ab196be0ce45f047bd8e9a1a2c3f190d715621ef4696c68b0fca1ea49018e55264a2f9c647c33917812ac63a6868b0fc61cfc3f2877b191e2ac472a8b21a54e3402558cce11e422b5a407c1490e4a1d340fe859b0d124da49a382f5289a3624590832509460e9c34687e321ae203c6e387bda31a2c1c3de84e51561203e3a6868d0fc61cfc2cd8d2d191e203c5838d01171e440c5804c8f9956323c5a8828b159134b65cf833918350526392874d0b361a245598f6702921d84a018324844f1a244a592bd25264ce20a4c7250b361a2419284cb0b362acc0fe859d0292177486987251ece1d3434587eb0b5e177c3f287bb24060e9c1b586631fe2089c11f8249048e2bd41f8800510d61dbc3258d2c9ecf2f3460f8b2917de0a2c55141498b361c943448149099606825e6c3410672246a0a4d0d309fe166c55987250e9a07f4344814905de4e041d39203064a203c5e641498e4a1d3434587e50f52166c0798f6702912f364ac8bcc901f195c326868b0fd61b6c3f28719075a187c407841d0bbe0f3c04491870b313d9e869859b15661c943448f67264a06827b3c95917a63d9c54a495986820ce448641498e9a1a2c3f1873f0fca1c643d48689029206820bec5d727fd05260be8149276905f64ca8341181505264ac8bcd265224cc1d6841d02fa05224acc34112b226944bb8e5b069a18e470c4f1f8bba025c78f50378bba07f4716882d059e40c43e4809d202709bc809826ca063181c43790138552095a7f8c5dd105a194c4274b218cb20b8c5904fe7881213ca457c659115e1ac21e5c39900aa0f2a7f2c36d1b4e1faa113c1fd03b6089c1244be7875e0eb45a34add95ba4d741a6833914fd118623080430a9d14d634484a3250614d45384b21a01a3dea43ac66d17ce2c8443a8fab85960ecc7d0c4610a9d3e6623185210d62462c2e04f7b859e232c3978c2a9edb11647b64b5996ae2d6422e8f6d824e4aeca354f678cda3d9634587eb0db64a72790cb5d19720d3c881463b824e18ec70c4f0f824e32e23decb070f7923064608a5e95672acc8bc4ef789921a2419681c120813bce5f5944b17b53b6676c8cf69dc325541a08bc895670ce45594ed997fe160c5c0454f8e7e049c70c82fb038e0a0410987210c36153c22f86289da71a04290828902ba1dd2763c5e321b1082e044841c83f704446c49401041607ea760cef300013a0e097824b08ce14d2668c4b7098632ea460ccd11182340a73fcaf909762b62735c0f31bd518ae31583849cd3258ca2589729caf06e429d4cf199e211ca6a2c5e31a8939068ce834323ed25d64ba8bec91e723cc5f84e01946a0cfc5f54dfd84ea452252ed1db14b937ee52784bb144937768e689ec964f0cec19f8b269ba319b43348afe99f30cec19f8b2498932dd42868b688ff702643ac47cf8f9e1fea5ebc01703e6455a585c1191cf23f3a535d459161527364f2833913990fe65eb8bde82c311ac293816107f116f63348dd0840716f42878cf883eb0d0c535410d821a080c0fa8c48821b0ba4178810d185531268eb8c2b05d50dc605780ad06e231224b0c4c312c13746335866d15c9372e2d18324989b13dc6264b39967209a2626c649189907ee0fd888c9b23177442748af8a4222ba6c6ce7f264522be45785c09a6f0ee416788ca9a4b26fc546c33b15193466214815d0a421dd265fd3ab06e1328645f8a4898cb) (q (ReplayFast.packedGroup 6 0x1bac2de868918c608040fd832d0853513c10692388537318c10081fb24bd03d61928507001e16f434587e50f521f8c33086890852127c343832d0b02175c15b85a301ea0a6c5f58e0b264a079c4378bc281eb16f434589ed01ea30222c0c689001e16f434583250852127c343832d0fc644c43f586eb0b020b1c383801108ae203c0e583d308ba2fe409384a10a164d3c70f815f07e604b4803480f904a2fc2383c00f0b7a1a2c3f586eb064a10a424f86890d0e2c9c2c046878a0e1fac37587e50f52513408881fd101207e40fd83a71cbe1c1a24fc5bd0d161f8c898873f26522fbc60983d30c76127c25083470c6e142c90985df0d5e172460f4429864a141c00785bd0d161f8c898873f0fd61b6c37587e50f5219843448687101e0cb421485d7056e168c40c833f10420a6e1e9805fa2621cfc3448127093e18ec22e829b2682017a410ca3510be2084705485f946a4c945074819867e473202fc4d700be3eb2214c8190d12003c2de868b0fca1ea43f586eb0db61f8c39f9131064a1a1c407883f067e15343f191310e7e1fac37581cb07a63d6c093863b0942177c2148ec0907f23cc412c68b0fd61b6ca0948199032003c34485bd0d161f943d487eb0dd61b6c3f1873f22620c94343880f0b060cfc4ea48198d12003c2de868b0fca1ea43f586eb0db61f8c39f9131064a1a1c557880f886e04440fe8809280207ec1d38e5f101e20640e583d317220d2431d4819a826340a407ccff0b062e32405c26904de0f849ec48098a0e10dc088839725ed1a1e192800f0b7a1a2c92f87e30e7e1fac36b800f086e04440fe940103f60e9c343801f218a3402343cd090b062e5a2c0c9e513da072c4f844d3a2621cfc499899b12ee049c1e984a1093e18ec2858637068e0d347ad885f1349118648188f7039623fa214c34725f50c9619285a3001e16f434587e50f521a242c0832d0d0e135c8208a5309a610a42a48e5f074e20241a1846111e120267728457091a092c1a1833f2012049c49446878b020c9400785bd0d161f943d4868903421a1c8c48eed13724c9422389ae8d0f1a241928581065a003c2de868b0fc61cfc76a868703ce4bb467c89d3146a160c4f54687856e175c13793ff02aa01ba2c0c32503fa0adc1cb85d704de055434484d707b63924097884f1ad600821cbc5d703fa0adc137866109fe4ffc0ec836b23220012192c689064a0cb4404800f0b7a3b5449a82010d161fac3758e41041b15346e185e1266e091c2c0829d04ce08349ec43259012080400786891c620e5c26b821107720f041928c2b090e0ba412183db1bc9084672481e905fe195c1084397840238c42ed866109fe0764343880b07720f042b78325185627e4242839705d2196c12183da901739240f48113270120260078de88f9f2c0c57f8b0103962b8a3c4cacb28262b1a3a5cb09161a04945738547249a2c42269c4d3036e477c5ff4707981230340e58bea8e0319647bd46ff897620622fec69f27a115ae33590cc85eb02fc9fe41fb85ea07ea2a7c64d115d07eea2681fa88ff06940b34397872e11fa032c6a300c9152e02b8c7281d70c1c075449d88ca403224ac27518450ea60198494864b38c462d42819c62315a0f4ce31189d072e33a89d682e71a443f281e9029504160b98227001e1a2426a859d0b36068408286910fca15dc0e581e9067e2f6c40f8bea83d303d434841cb8d221f940a5c33f17be207c5f741058cda1a443f586db0fca1eec3d48689065a000407e88c1146a0c947d693f128d503f62a48e5f1c164c94a0183a703ce036c506405f8496358a007c59d0b36003c0b98691044e1a242bb81a100be1ed407ac33f24fa1f943dd87a90fc6152472f8e0b264a34a40f483a703ce0b6c06d8129152a2f0c4388fa080bf1a44283928701ea017c3da40f581ea297c4dc8a3513d620741bd889681eb1a443f287bb0f52152472f8e0b264a0e9c0f380fd01b6283c4f080f5103a070450940db8c0e4c84458405f81e61f8c89887e50f761ea4237816d0a92397c7058d2907520e9c021940108ae18a40e580db020a1bfc2fe805f00c6127c41240fd937e153c4d740f58d221f8c89887eb0db64a1c50d82bd141e3b4ca3581271422142c24e400f8b3605cc00086910fc61cfc3f287a9044e1a24196857703420cfc93e8c1b2652302c55183a9058e0bec07a80f305be03f42b581cf001d03d610686910fda1c1c3f586db0fca1cec8e0814b03ce01b496e8244801f1a443f1873f24fa4ca4551887f10fa381417d80f5001e0a0441f43a98752152c2b3454fa37e21ba113c173044e0464344832d09aa3f3c2cd8e7912ce068434887e50f52398c49344d3925e07044c34461838223ea214c42911aa06e44f4442986820704470422782e615dc2cd8ed50632118411386910fca1ea43f5859b0cc213fc2ce842888c31a443f287a90fc60cfc1a1927d12522024405892f11e250f42a48e0b058e118477244299fc21f3c9928c030bba07646d38f9c864b298c4dc8a5f1d8e27aa15eca1b13c226bc7638a1e84bf01543e441738d7603da0a4c74b14061e2207fc755022231b498240f782924a0c392895903fa166c0a485770d121a2c3f287e30ef644c415e84d3064a1c040b98bff17d62a7c43c88771de6302c5ed8b25024e4aac07980ff01ee0b2c5fb854f09fa) (ReplayFast.packedGroup 6 0x1f943bd85832356049c06084d3129103f62de868b0fc644c439f87eb0dd6333c65c8c4119aa3c3c1e9857f0c7612842ef86af068e142c2e48ce0818307f4060860710de160411f900881832e3c9108b5081231f942de8bdf18262fbc605854708b20ecc594405b80221a443f28001001e052a008c0fd018203dc2de868b0fd61bac3f287bb0ef6024400785db0b4605cc02d81e900222ba40828ae4802308149538011158e46ac6c4846080234a9c22c85db0cc615347ad81cb002217bc56582c5162a379c6ed80f3114a2be20b9cab71576041699b9289053a091ca1b40fd818203dc2de868b0fd61bac3f28091001e03f42de8c630f9e500c02d40fd83fa1dec3d486630d1213542eb82b7101609bc12183db01fa04147318ae323564a9c47e886f15890416569932507b22b0207ecab700ae2ad49dc85ef157d0306048800f0d120cb4060859b0b7a168c2b186910fd61bac10085db01fa2ba41068ae481fb1a443f586eb0b7a03f434484d520ae202c120822b1e7641ac01b81c703de1c5c8d9821520a215342f98f5a81fb083c55b405b955a2b3c56a805b15b1030617d86910fca1ea4007809118c60dd473189b9103e2b8a048c2fb0682003c07e80c1012203dc082817321aa1f943bd81e90bb6081434484d5048608fc1178269093e091c09389791b8625d20b9c66d21aa1f943bd83390f7605ca0f4c20505e2211c7684173840a05cc11f830b0bb62e541348099048e07a41d3911708e618dc2d88b6b0bc22dba0b9c2f11da203cc1d390988123030486a87eb0dd619b4007868909aa0cb4082859b012204647e781730d850246007868909aa0bec19681050b36158c06080fd21aa08042ed9057044e05b4344832d21aa1f943bd84d5067e0af4208809f1f1a00f404886c503e10af634484d5065a3a54336844f0a06076415e92a7107e28da113c7eb0dd619b4214410581821a2408285a88183030433180fd05f64354336800f0d1213540fe85d7056e09bc2d1815507b6089c1ec87e50ef60d04631940312e64a9c7704227818207f415b800f0d1213542eb826f02aa0f6c33180690b4603f417d90d50fda1c143f1873f0cda318ca018226818303f4336800f0d12135419685a3018204645858fcf280603ec08088d68183003c34484d505f60cb42d18e951d2e03f403480c10d120cb426a83c3213a19b434484d5067e3d5ca018ef7243d03f686a87eb0db6003c34484d501fa03dc22f8325024e0a6c11c8243047e08bc2d4849f85b2176ca1b8247093e16060978131005202e412b449f9fee40047fe8f07038e09d46f680c70e2e1c548d987350426370c151445f81fa0bec00781fd056e168c3b0868909aa175c137815507b643543f190d703f621bc22f8c37187648f40d0445fa1aa1fb438287e30e7e18d4113cda11db1068602b8c4681fb43543f586eb0cda003c34484d5065a068422f80fd0232089c7e785a902e7160447240fd801e0bec344832d034243543f586eb0cda03f42cd820102e5117e34484d5053632ea0b9c93f067e083451340fd8342003c344832d21aa1f943dd87a90cda16a4631849f0aee05cc07e41a1801e0bec2d189270d120cb424f90d50fca1eec336845f0cda1a24196849f0342480a24fc68909aa0a6c65a41a18d12068419c8be688bf4bb42a4920307af079c1d380da86eb0cfc4d843259976504c65b42fba4fa003c34587e50f520bec54b8a931cc62a7c2cd8a93153249f434587eb0dd60f5c55042fb801e1a2493e868b0fca13543d482fb01ee0cb42cd8c6305362f547318bea85f7003c17d8bd517da49f434587e50f522ebc7318beb0b46203a17dc00f24fa1a2c3f187e50d12135489887eb0dd61dec093829b047e08e417d832508b246ac3768375176e24c4953886f17950dd693e868b0fca15341e983b316310c965ee8be103962eb217dc5a3024e1a2c3f191310e7e1f943d482fb0dda0c945db8e6318110c961e98c6285f7049c5ed8bdd175a15241e992130c7612842ef85ef068e142c2e48be485370a6c9f38fac85373eb41258b3683f7198c9a040f586820ce4477405f886e3fa2007c325001e16f434587eb0dd61a2402f81fb156e2ae463180f5065a08042d1820f841a2aea0fdc05f064a003c2de868b0fd61bac0fd820f05360bec1ba8a9907af072c2d18aa486eb017c107829b001e16f434587eb0dd60c940fd82fb067e26cc0e585a3137d0bee2a68689065a16f434587eb0db61bac3f287bb0f52198417d837508be0f5c19f9213153e17bc9928aa903aa2a5222fc3a721ea397c57183d31d1e429403484d687af1eec3d48ae31c164c940f380db15850dd63dd87a91372382c72f932503ce0e9c06d89ae85f71f3c7058e5f264a079c1d380db0f110a6e02f81fb1b61083e02f81fb001e26ec19f8aa083f70c94283800f0b7a1a2c3f586eb0fca1ea43308689086e044407a940109160e9c87a84d719da07ec1078e5f10121f3a107c7eb0dd61f943d48ae716020f4c3a5924706ea0f4456441fb95fe397c58440f5840a07ea02fc3250a0e003c2de868b0fc61cfc3f586eb0cc21a2407a829b17722edc5d7932b0a9a127c19689df058e484417d845f041e1a1c2eb82b70b46017c5da83d723411a1e6318bbb0b030804106449f83fa07ec631429b81ea0c9400785bd0d161a2414d8dcb0fd6)))) (q (q (ReplayFast.packedGroup 6 0x21ba1a4cb8b180e0d2457e426d84da267e0c08dd6931b26345b9499b8c4e113a4c6ca4d069e4d8c58f47cf9a2a1f3c68848f799ca336c6704203840623da4c3cce30bc6339a4c0cd6b04dd2496a1c82688acf2c1c9488add13020ebc23c877f0df21b4c3f6868b0c66159a43ac875124a334a4c0d291097e2b72492c3ab075e327a43ac3ad075e3222436c1b9036e3012178cb13024e344a175c2eb01a60bc2175c2eb10ea38b2175c86d1c5a03cc41686530412128c35d836b05d613542cf824b1b463dac5838a6b0a8e1d8495a892492eb515c492493f801e4a423b6c69d0ed924ce34f8a7a91034a446a9909690db0bac4368e830a3921b617586bb099a38b4125836b10da003c9488f6a90db20b4329886189fe36ba420cd371b091b561ef89328a5b0f9481f42eb8d760bac054944505e2220400d8dff016214b47b590cf1082218436a886c910337fc87f42eb8d760bac007882d0c9a22044ba840f127d25d62688881905a00441678e2d1196220432c8c85089d25668c084f2910338b441682cf11961214241882d0ca607f432c864d1182004422785890bba2204405493f80960dac84a935b16fd220617486570ca619643318881074a360422742eb8d3a20b40fe8e2d0cb21934460801105d6134443ac24b0a3900460fe859d00210bae4168659059e38b408982eb0d3a07f432688c105a21744097893f0b3e21d440548c18cc60bc40aa80d1015e23024a4c69d109d24fe26b851c926b3d141f290b29267102c1d24931880a13ca497d2651a4124062948900925b17846a249278a5e13ba480c8d7215523ee70d89808407080c693850d1a1523de1018d3891af33044c68d330a1a345a178c78100ee011c17848c184ce09bc2e88fdc90e7173c43948818b220912161c69b0d3a0e141ab86ed24150ab60c78191055a45fc161439d8982132c4b5417591023b5c1f2817500120e740b88fa6915f3aa47ae439d9f660f947da4211873a0842456cf771dba3e12455ceb7042609d4847462b986618aa444c65908ca232c177487f8a62150a274c3df08460e92263c4c718a503c627480f085d730ac17544c7a506131a43ec8890d0d21e679383e31e4921de2e88c7c90eb113c42e807290e718642e148718b86147c043825890bf01541e4484d88421142423c42b078520fe05f80c51efd20864108f289063420c84083e51e591af699986bc904b00ac00c81168f931f2417847d18fa2114a410d07907ca41ea40fc4e30fa2115240cc54d0bc217da376c299197d16ee2dd8a6f18aa31a201ac03500660022274c4e90dd9203e2f19120898f131c25a8cfc9013071c24a942a8fbf176442747cf8bc6178468547898cae0e92175c8cb05d51da63ca93f10b811a1e343909c8e9713dc14447078b4a015a376cc7719051bae2f0899e8dcb18542e246c585d20bac0299104851b0a3430a46bd98fe337c2538d0e8d0f3cec1f290a484bf0ebc9648ff284133b44104825f05e118ee8fd916c81e303c4640463787564a8231ac547256918c68b48f1c8c470eac2f9c3d3254116c61ad84f70a4222ac20482890056058a143c86f0c0e0a1c7ee458380ae282a2c0cbc707622f622bfc33b0001159614b85c681eb03d4496454f94fe2a1454386ff14f9139625d853a89a722b49ea44a989522242257c66d1121128625785112239127e22d8ebd08c3386c35e88be88bf0b3c14d43d78a92371c1eb8e0a8853279c1a1892a84d7175c0428081056e09aa1e0cbe117762f3c50c8bf886ff0eb46ac43758c624212192c33b16350c668e489e68617176c17dc65f14510af63b084a902910a6e3268fa925f2171a140c69f0d02153c32d42278a92159c9308628842b0a047188209042308446f393a1078230aa107c2df1c1503de2868536801f085400784cb01ee188c107421581ee003c2619331001e132c07b84a301fe000419f820f977203de107800f099603dc1bf420f801e132c07b8bf5001e128c07b84cb01fe159207bc0f7001e130c26582150fbe03dc997800e81ef0a6c00784cb044e198c33684ff057a0ce434687e321ae083c2ed81d901ee0e5c5a08b451dd22cf215ec00f099612dc5d7429b801e13242658215109a003c26484cb1765089e00784cb06320856344800f0946085407f8a70842b003c10a84cb0d120cfc3b44215801e130c10a8db513c5085600784c9099619b4330820f0bb62ecc7cf85a30d1a19b43f190d7177619f42728bbe841f003c106c4cb18c507be34f84f7265907a608781091879073e2a683b282e74b74437414b84f21c7a082c4d5174503f633680c1a806015a048c69b2659016e2bd800480230adc2eb880a801f003c008805b01222b5c5738cfb10621f94480877b0182081456b8ab9254e3c8456440c180b602440088ae7001e2b5c418890119f61f9422c80f7161216f45809221159207f404f886f239e0a7415b8af7161a04944f785e916210246008809117de0ce45b64091801e004402d80f70b7a1a2c3f1873f012208142ed80c10d12135422c868b0fc644c416c81270dda0a6c11f8243045e50dc2c08f071fee40047fe80c7006e09d40e78ded0e2e1afc8d986e504260f4c03a40c197be32e42c18b5c8123016c07b8011001e03f40488d0918a234041d7801e8123003c008805b01ee03f434484d50b7a1a2c04887e30e7e) (ReplayFast.packedGroup 6 0x84426486910fda1c14051915b1319017e01283290d7603fc02f8b890672301202fc0ff00060adc0fe802301121aec128833906822e045c58121122a453443787e5169a1c6402f801f083618045c1405f874e0ec402f8b5a84a3301c5918a9d05162fa2090c02506521aec265832681ff009419486bb0242094419c834103822a3c5d4891f0ce64e2444c84a3097a03fc5b04251954e30945968205859609445f94121804a0ca435d8121098a0c9a090c12106720a84548820521a90a868a682058fda1c146d041218d76000c15b81fd00460d24044812118222f4c5978aa9067a435449c87e50e32055c00f841b0c0230620abc6bb074e0ec402f8be482431aec3fe8a990d76009400182b7173a07f401187f70ffa45343f687050fc61cfc3f287490a1e1454285866722d60ca41a4824706d6187416c820502da2c7c1658e07066e0bdc090828302ae1c3438887150e720a8482a8ded04863cba102cab3090e0cf4165892b066e05342408204890f395c4844349813e03d426490d50fc61fb486b87051b4215643fb916b228e142c2ef931b0df908461a494532721081619384d90786145c858413f98b2152a035c86d126d000e01283290d76084400789d70d7600941948211027e1aec1b5806b040a00941948211001e4a442438d530c2641742b182d9000608fc1178717211641d48d9827520a219cc89044878b3601aa108c02500d6166c102823f13a650ec2e6856704221a7433184868acf15442e68b951af23d72243c4870d551566597833d127114b660e8339174111f65c98339181d04fe0078ba90672309209ec13f028e04f477f413f9e2e04fc7f6447b88f60ce419e893688f7247c1a08b2c87530ce41a0891e83f313fc0fc406b804a0ca403585a883d71744a1b41e58b9e2522035c025048607ac0f2866303fa11ec177864d0ca6196423e8287004a0ea435d8329001e4a4432b83270a064a0411788b3013201ac2cc85df0a5a35446af8d5d195e1524775452da62a1acc3ff86db0c3e275a23ec1fd03ca11ec17786530752140c6d7447b83fa07ac0f28025022236241e141eb83ca1aec012847b001e07f402f857706520b6411f822f10de0dac193929110ea3d0482c907103d6421a23dd0030ba2155c0fe823f04de21bc049941f27ea183427a42f197c60ce45b041e58752009419486bb0cc608fc11c822f03ca0bc41b5847d0ab24a4413f85670a5a11ec2c38585275a0b3c7d4858f119a38ba2c7c49d0f8e1c022c3c52d05de193432b87ab0b31159e35d802506d60ca42ac929104fe0ea4430847c8ab3079417880250d76128c34887eb0db6003c2ab8239045e0bbc32685590b32177c30f90d28ab3155c2c58a028a5b13fc9c0447d804a0ca426a81e487b71d844ba8ab285e30794012823907521aec19482e309aa1214125836b064e1564007929104fe11f429683db05e24c5440789a288fb161c2c7847c8ab31a7433185d110d514b68078eff07ca4042211c86b0a7e108c27643db8d7e345a0f2c025045e08e411f83a90d760ca40f29039064e0dac29683db0786159c2c3858b0b1e280c00788751faa42c40a28f4087b70bbc16883db0492454c05c812d086729c401043db864e14b41b585cf100e09bc04e8c2b1ede01cc2c5856683cb00941178239047e0ea419486bb05c60f6c1b583270866079400792910ab200b43d291090acd156635d802506520ea411c822f05c608fc1ed843303ca35ac717890704ad07962ac895909fe1db40f286d48edb02c443f46d58d3a13fc331888911961b542c283950ba213d2219c32706d61db400792910f8e10cc01691090ace10b4440c42f04dd1f1e04282488edb155c2e787c70866079612a81e48d7f049c58b44339112321446543db86d60c9c29688810ace209488443a9804a0ca42d48025048615dc01283290d7608fc11c822f089e24d402584d907b6198c16c836b064e1afc0b6850922ba1db4007929120e6422482d8f45075210cc7c746bf86d614b4839908920b63d140f5c275038e00dc10987210d7e07aa49ac5050cc60dac749876d127e09fa47bc4d701fd05ee49e817b12892206412885e8dab044c62545678daa159c49a46d5a15e3d041f390b08acf0fa41f18f428a5b028c56e80fb0acd145e1d68be7075e323a274c4e9069e0d3458d44e994fa0d2c54a43a593c62d52175ce2518de13ba012c1fd05d623dc331802518ba0ba20f6cf150a5a40f2012c2eb11ee140c0f6810d004a004c0408c2e83db38b44f485171102169447b84e905d6044423483df114e1a7c016882d03fa0e9432683c31182009c0f682af048a507c8c344e99c5a20b447b82eb110227a432993570daa10b432b865909d11b5644082eb0cae196408885a50a2e27a41e186d4910327a428b86130d76003c1b588808a2f20b40fe82eb11ee3fec17589e90cae145c0868a1900fa17341ca8f5c943327a42d44a038ba217524f4ce2d05d6167c2cd86bb022203cc1b584d514e20c9c2b3909491ef0bac47b810d130a1424054845093c70ce45e848f7802223da4cdd36b175123de4cd844f00e60bac01683a48f1323dc66b8cdc874b07f481841f18c9619241d241ed8cb21e22001c1ed000607c24ebcc2106722e924eac77b160e2b749108e1b178a2d2c1a58c9693a7081403e499b93360bac4d9c1fd10ba)) (q (ReplayFast.packedGroup 6 0x4ce45f186790669044635d80f500220c6c001828b0cc61a6c2818de503fa042c9a382ef0d02041c1e585030d023464144869b0a06379423e840b0d021da4296833916e22d845be8b55151e0fd41d890148217004418d81530005009629084f70512462c77e4011804a0ca40858011059a19fc80f831d020e0a52085c011042a042c08881170049042e012867f059a0ca40858149271d08560128d1b002104460888011004a0ca416685a50cc609640a4c225063900460128329000644040a484d100061a6c6d180108293000c008869b0a0a3a4a088c7250221045e33f8329051a045a088c0110d3a00941948003220236446d184d0804b00943928002804b00941458011022207f4790411185160044331805f0a1226140fe8148804b0044145944d022210dc397849d03fa309a00dd22b08ed004610a802504a2006c10a86bb0d361c940fe882d1c5a004432c864d059e230414d821f048a09b413182a90e360da40d28e0e84a3085412880118e4a0042128c44f042a09440124295844a4e3a146c2252799094600d86630ba23e7a00dc215003600963928024841332f466c83d3188907e66d693f318c9045e01282cd0d8a0c4a048c875261d006e3928091022e1a6c10a86bb0cc60d0414585a7220219ec0fc84d10036118c7f384f3005a0e8c10f82e511820914157828d0a4e17120fcc52118e902460488117068a1aec07a83268123045c34d82150cc6082404881f90cf60a5416682590432089412882ec852b07e433d82152202169c35d82a084a3209412841f981ea024410486bb068203cc0fc409189fe024410a82950b52082610a82090d3613fc6f24117866e0d0417282d10692045c0268023056a1d642294349842a0a2c88084cd068b169c2274341842a38b219bc21510590a8629f8c74852b133488041f9875207e210fc21f052a159210ac31b00060a8419b8239047e085404885d7030209ba10ac3290b520c6c1508337047e000c34d821517290cde150823f04720cdc19485a9054208fc6b58b94866f175c4c04327864e30745e88bf300d630143608bfa864f028c4d18341130625744bd86c1131d0af6292836885430af411c831b00060a845ce845f05dd0a8635d831b000608e4177864d05a20a842278503060334640c242e986d21c6a15ec23f04720c6c001869b0ba2008c150899f047e08e401182a101260c6c00186630ba23e7c1778657057a0244301884d09e90af618d80030ba20a843318f9f089d0a86194828b81ea1aec23d41f9981e4ce460b8bd10c6a2f8a0f5c5c30a3e1574203416782ce06940d385c081eb1aec392800f0ba2000c07a85570d02182c0f5822b0ba907ae0fe86bb0e4a003c2e880f500061674913941f04dd054e30585570d02174411785d481eb03d40f586bb0e4a003c2e880030d3607f433182b707b209ba0a4c09f0c0e095445c91d7136601ca07ac7250006198c35d800f0ba203d47cf81fd03d6024430182b7173a09bc129939d08620da42e441138a4e387a07ac6bb01ea0af435d80f502a60f6a07ac6bb07f21aec33187250006003c2e8938503f238240fe8113124a095446589310b7a03cc34787e3226203d40a4881d05161ef40dc92ab12550a2e19c918e83f31aec0a981f9057a0f6a0fcc6bb0e4a003c2e88e09051607e40fe82ef0cb24f24246428b83fa0bbc32b86bb0e4a003c2e8800303d6024430184f91d5213d20f5c6890b52054e35d8725001e174470480030d36274c0a983b7077e30ac416823f172a10d46f241538d761c94007800313a607f40a981eb05d20b3c02a82d1186236ec2ef86590ba2382442083a70b461a24331880b0f920a741578f9f009616f434587e50fd61dec36d93590c420c020f5c6bb0e4a003c4e985d11c12000c34d823f172a07ac12a828b15de08560c08de482a71aec392800f0ba2274c1d385a31c12000c34486631c5a08546f3823f04864a6c88a8659172a07ac0a9825305423e7c049804b01761a443f287eb0ef61b6c9ac8689042a012c0078dbb0bbe187c180c3c119e22502150c215222a2e5446680ad0266085434484d508650a2e1dc88ca84b31a0c34d8f6122564e0a128c56121ed081630285c283f70eac1d7895483df009c1e493a883a7475494a84ee838b21c404282590db200ba0abc685043a483c18781a90601053e9b08a848243491c63140ff8a420d7c9fd921480bf173c6ed400380be168c00140a3838206dc4c7405f8d7603fc001805f004a0ca4948800f0b961a740fd80a303de0e5c6d18add064e130407d89d51fad03fe001805f0d760dac01283290cc607f415b85d704de0e5c07f81550ec20c9c559827f075e13041e883c310d642c207fc14f03f5017e001802506521aec02f800f252214b45ce824701fe0ce45478b93175219cc7ec859d133503fe02f86bb004a0ca40079291154e309459682051809017e01283290d76017c948821109921a443f687051b421aec0128003065207f415b802300be4a44583821109921a443f28719011203fc597833d014621bc5e98157003e106c3008a6a81ff1aec0128003065207f415b805f25222c1c10882d901fe0d3c07a886f09d204843cf832682430844288898c81ff4a4410884c90d221fb4382812114f2215442980ff06a20d4c0b68345038a06fc29d4121a7ba144c0e940ffa522) (q (ReplayFast.packedGroup 6 0x8a48cb806e8707020c1c1430b8616222a1a0c67111cd0ca67f783e105823e5c02285d70c3a000c0f48da5126604641e18341065247f46b28dcf1bb2372401c81a1191637f21a0c5d7126607a46d283c3000604646318341073a39e45128a15075637621a0c1e918c64a3c34587e500060d0472a8f00876b13e41da8b768773397c8b68d54876f0f9475743a9830e062c0718fb6874b1a4444b87eb0fda1b6c382861f0a6e14ec2f385e5032a1c7a150c343067624820fcc33b16b5076e27f8463054207e40ed431d8f520c721cec33b122d0e5e3af8e0e866f198419b435f896e25da1a9d0c914210d463d48001264a4a74503434183d20d041a4c8d9067a27221a0cef91ee2318a19bc69d0ba21f0219ac3b126ee2242193d247064d0ca645d8998864f131429b83ad264a143c28884151bee0faa18ec3b109a506861d883ad03410c6ea2083a28617020c04384f083d3166c0f443018bc6328a154cc31177907a62d1844f0552140c0f482fb8d3637920f4c1e90b46009400188c50006009448584eb0d1a1fac36d802500064a748f342f18a0637920f4c1e905510bbe19c89e085db187c20a85df22c50b8e19d8b40858b0d0c48642a9804a0a2a14dc507021e062a0edc2a11bd507460ed8244839f4d4c93b830c829306ac2404025804a0436159919280a34fd40b1402580a2000c32f8025021a141c0a4800f0b46176c0ec81d1278a34940e7833b1522174c94e41cf839e0b120e8c5a30535073e8a189b682931a74028810d0b9a2032086c02500a2000c0e781d10b460c2c692859b02920cec0868a8883ef091c6e141d180a2073c007865f0a06168c18085db0d560764206831a839f0094001868900fa0e9c17882fb0b46073c568869105520cec17741cf95b239fc39e8af0804b0144001865f0cda0c742ed82e3001e0c0401285070b46076434687e50e32166c6ab8c7d1c42091c04481d1074e073c0fb8dc3083a285c19d8b4e83ef000420e833b16a1073e336868d0fc6435c0e781f7067629d487c8e2283ef2e645bd8b87174e17bc8cd41cf80020cec5cf402586020b8c00785db063a19b4001859b1aae168c63e8247011207dc630868d0fca1eec0e7802505fe15141768dc31e6216d419383f51a4d0bb60008cc706763b945ae845b16f100962cd83a70fca1dec38c83290049073e3368d570bb607dc630868d0fca166c0018cc905da0cec0e7800083ef095c94d81f68653370c20e83278fd61b6c94e8ca6804b331c20e8025190d0b8e2ed80510d3a203417142ed974e2dec8648b8685c701f41d3831d0cda000c34483010b461a343f2877b05c60cec77782ef05d90b8e75e82a98fca1dec154828905c50bee02885cd05f50c762d180510a06197c2ed8f9f06020bc4007840d0d560c6e00286ed06270acc2bd430186160142178c5cd00a2197c9a141e98cbe17349a141d18a0e0bfc0f481d085df1f943bd8289169622fc5a342ed96f622fc5af41cf945629244ec8a6708b6073a171cca114550b465118a1313fe0eac9cf42cf869e451a144c7eb0db61f9438c8288858b3b247b289c2857b0d0c19d88ee8553283445f8a10829326fc4d789bb000205244da40d181a209ba150c6c71fcd01462d1844f0542176c2d180030cbe24cc02886c319a2363434587e50ef60aa41a188fb12d10aa65158e1b14910146001828b0bb631f46ab859b0566168c1508051048e1a2415493331b860af41a1839d091d0af62618a268553000c2cd828b1aae091c15985db18fa0a8432f89330b46014434887e50ef60aa40008dc311ca289c70d8a4480a3197c2ed89330d3a154403e80511af20f141c28dbb0de21ae445742af80063e52154c33b06863bc46e1891885430a2c2d1844f05370acc2cd85db0cbe1f0449993850d3a1034309805a852b0d0c4af428d931a19f41e98a6a8517000c7514289882a187c1f88288838b024c04c860d03890a262ef8dba850f12fc45f4281a70e130c3198890825b04b428e426d875644d20eec46d03b9098e1b389c684b314fc39183650b810946048909c842b155c2ea420797122d842528b7083fb183c05d410b8cf2042a0a7c79d0f9a4e6a086ca8314fa053c0868a8a829315340a441e18d36078427341df899225820abc66d0596077a0a9cb8716a62e4437f8b5e829317841fa8dcc822f118c6268280821b0fd4450410b8ed64aaa083c4ff274103d61b18162804b22fc64940118a124ab2001c0110b3e0044083800300221a0407a869f004a041c331828b09fa2614086802d00560064234859d03fa042c143844e8217182c2e881c481eb041c00880f50007000c166815681eb1c9408b8025020e004407a86bb040e0a2c434810d0292166c81b810b08f90526008860b00e6113a08bc02511ee0a2a012c7250006009434d8da2804b1aec0088003020e03d40fe882d0b360b14088828b004a4da423e81170a5a0ce42a48b7116c22d54547845909564bba088c60b282e494c9588253057900963408024820f0a2c08381fd1b11042e17883a50762012c91584732266042a083c10728160042085c11706722dc45be8b8925562a3a083c28b00220c6c00186810d76140c08382d105c60c02083c0f503fa042c145831b00061a6c2818de50d76004434082ef268e041c68c828908fa044408bcaa717a22fcc5968bfb183a) (ReplayFast.packedGroup 6 0x8e415d83850a063fbc9c98a6525c1016e00c826b0d12016c044c37108a1016e34e85d70576140c1c280690c82016c81a80932611016e28181b5017606b498b401980063a8c00181df00321414330805b0bba076415080888033025c00c805b0ac60af478080fd0541025e00c856302423be433680c100b6022200cc05b03be177400c86610a0a076404b911b0001025e143801980323ab404b866d0241025e14f81df0ac61a343f2877b012e0d0c19d82af00ad025e3f287a909f6100c04b85fd074e190c320856d02d2221411681e702c23c7c638429f80b60a8204bc5dd080617f458782f90c7e190404b859704a631aa143c1e503bd089e0928b1080b7000c143836d0fd6077c2ee8da71f2a089c1b687e50f520a1c70581e703be17743dd87eb0ac60aec7f791a1048e177c57a83f118c6398c14f805b0f0d0a7e1a18ef8844f0a1c1b687eb03be17746d387e321ae0a7c15f8227128623a2113c5dd057636948d085ef0b3a089a15fc36d050e1f943d4856318c6398c78088da853f0a1c1b687eb03be17746d384471f290a1e0018ead0006077c34e85cf109e0a1c2b1829f18c50abe4898205121d0a7e1b687e5053e0cec77c894f1ca90a7e333829f068647b477c9249139d0a7e33388d3122646dc4874121857a0482143c5fd0c861904143429588c60a1e4428dc50bbe4d920efc56303bd089e4c488ff12fe0b3c48c41df8006077a102c3af050d077e113820503bd089e1a48205840a0d0c113801703ce4a1c34687e50f5215b41d68582840b005c0f38295057a19b4102429591a219b400b81e7040b08143464227802e079c1b682058fca1ea42b683ad18c5005e00180171d45076e45e8bbe837f155c61f41b58b9602e41488204808b132c02b4017808a39f400b412193520cf446840178006005c09084c91e3504861598045002e076c00183731e363e5411386650d161f8c39f81b506760d0c15e8121122106d63f687050fd61b6c3f28719000615c41a493dd1a62189429d8279037206d40df880322f9089e7ca86910fd61fb436d87052735076e00b81db1f2d077e19d82c483b7033c228417b80061dca022c045000607a43b941179dd627fa022c045002e4a0a022c04505420114001808991da0cf44ee4045802e0dcc044833b06860e04022890d06860cec8a687ed0e0a1f8c86b87eb0db61f9438c866706e60abc69885eb0a76189430f88051ed209e48ca4045802e0dcc0448343070201140bd8da52192254a044c0030692045c8a687ed0e0a1f8c86b87eb0db61f9438c86670006005c1b983510b560abc43b8f1b0ae2022429d85370c4a17ac2f68419083a0324287829f071a0ffc8ec8732822f0114001801702f6045c509417ba29a1fb438287eb0dae1f9438c87a90006005c0f48da9063e3c6c1938c62822f36941a9404582f6011418f80030232005c0f4868903b6000c08b8667044d076e6fd8e7909b23f3a022c04502f7005c1b983430702077c00181e90d221f943bd81db1cf2258c4aa9049075605ea0edc0170686077c34887e506e60e040ed8295063a25b20edc1e906861a443f687050fd61b5c3f287190f52076c4a883271279076e34887e5140a39540bd404580063b24001801703d21a343f68705008a293c6fd8e5711c501160018226803343ec3358e77129e1a2c3f28e551df1005e0ed801903d21a2418f82b319ea4efc00b94350489005e159804500ee21dc13380172725076e0ed80188503460c50041db863e36a208bca2f143e0a04476401983d2006497882b30d1a1f8c39f8117068623f44b98121858e332a08bc0031d7d00661948343067604840ed8661066e006408b8ef1057a244c15f89110a924c9a00cc1e903b61d3434687eb0db600641948337066a0d0c6c6895b0d1a0cdc3f2835f13410ca60f481db00064a1c34687e50f520cdc000832906910d7e3d48329a64a318a113c3c11df222441a441db800607a43b981db06760d0c15e83c91e0212bc48641db80060d244438ef882430ca400181e902420f2c19b81db0b7a1a343f287bb078a0d0c113899513262554954897c844f0d0c2de868d0fca1ea43f184ff09460d7c1138e0a878b04841e585bd0d1a1f943dd81e900060cdc0ed8001078a296c50a92a914850f161e581210b7a1a343f586db0fca1ea41e243cb8652000c1e083c989863c021e0c4c31df10486001801903d2363434687e502421cb2194c003003207a419483370782374434587eb0db61cb41e483431326504c4ca43c98d161fac36d8a5b282600021e0c01903d20ca419b80030d221f943f587a90db604841e283431d5a0f0463143c5866e000c0f4800118c6504c9928a16844f0b6c11343c1a8264c944ab433585424a7477841218f520cd41a1899d0242256a19aca670242286a194c00303d21a443f2877b065239e419a83431cd10cd673c8a251c2e28d2194c0030d221f943bd832906860cec780833512190ca677c877b066a23647148a0e80330ca47f78f970c4e00621dfcbd71f5100660aa87ef0bae0b04344844d27a635ac5eb80a100320efc1e083c90af60f121e4c5d71d660f169ff8a7087830e141488b3f00410efe2a083850af61aac6b89392865316740018da5023213dc34f85d70d56190c29a8689020a0ca20d0c56303410bae27e82ea873b11946424229a362))))) (q (q (q (ReplayFast.packedGroup 6 0x4347514029802e0bcc02c80750aee1a142cf8029098e41ac4808e95045a027412c8a6d02da04dc7ac811b1ada4b0c84e803120ae3e34048841102924fa479d4149a86202fca138720826f13f44cb813724f502762cf84c7120216747e7859f16ee47ac74a8f7d089d01d602c8017021a027403a84c700d6240474a84fd045a0f7c0a48f5918f2393c3434149932e0524186937f00ee3e0a03ac05900e9074e9a693e8826f0524154914f061904b6363811517fa1d0a04ec075098e240416783df214901d633f840e80b3135c2d384d11b22113a00bc21b043a0164344928309ae16a474a8231002e1a0c02b83df0d0e189c75385c5060a0d9c1cc88430a560f0c74f8b76802f016434484d7250608c411582251d2a08742d48219021a175c00b826f0fb601d200bc68909ae4a0c00b8b3702321b1c282819d058a1a2426b9283214a41045bf8529215616ec1018aed27c60f4c15340759f9e01d409b839c80eb141c245810f08ce4e740964059821a01642d384d7098e01d40358d9903aa094203ac059021a0adc2eb809d0b4e135c26382b7210a240430e821d0436086479d80c7062201ac27e87fb07be31bc0e9909504ee0a8c39a86e706de3d6484e8687007201d21b7c21918de13f4408810915360dc2188c90116ee3f3c8f5813789fa04da128c3c304a10b3e5bb8fcf01470824167941907a6506a035c4c709ae4104051806a80b3113c10e85a900b204341a48ea280b3016422742238282410a04ec223287d016610e85a90cfe086c086822b044a21bc02c86c709c61edc389804d17fa0dbc1884059846201642688cb3166d01661128231043214141da809d00b10ed610e822b044a21bc15f85a90cfe197410c83bd111a00bc0f283b4826f35a409b43b585aa44ba02cc059000d0e9624a9050873b14a48558aed020232c46629371199908b6325822c871f419c220906c831f06440c790090e5640b21c0c6c30b1a23921b8c2a926b214ba1afc86f03d10bde17b904d13b50d4e28686e0869319741a443518a1a1e4a1a4c69b1ef909b61e9826c866b08ec2ba432983a22e8a193c67f082d0c762888537111e4552185c5e91a950836342820c851f3d7c1478dcc85ef0ce419d89f285cf09d43a942cf8202282215fc6c709390af63428029043a141426b839d057a22340178259057d0b16231814909ae0ed44cb8a3b00ee1472116c6550cb24e0a0a4c72b029208b2161c53922d90b061d686f5248d043e1ce8c2d077a043c24842bf8f660f1c246425985aa038412c42bd802a265c32c938e855f129c96042a188b2129c917429f91d6276c1a1891e853714dc3ea861e8397072ca09428787e61eac21c41cb8d9a072a116c4f9050d069e6e28885045a23e451d81a718e10a1e231892684b30874907422782de499a106d20f01c24e3a0f7d0f9000106fe34e81be83bf0954090409d813a001a0e8c35b0d0609620dac6530c8a3df20b4c3671085058604c829a82a7090411d886e82970ebc1d68bc08027004c0f74085810a4862014c02905a608649c740e383a209a204dc0e30946048c00780190136000c071894f06761bda04dc39d00061d5c463809b021230b40ff82550c0d038e07180190006048c007869d0d120cb40a540e38032048c00785cf0d3a203400c809f0006054c091800f0b9e142434e8689118e061c0718cef065a4fa4435813b9c4e37cc09d8d8282a7000c2b1820d0032048c00785cf0d3a1a24406815282af2c9c6ee4153865a1a7426c814b9d2a3df2091c0030089048627e815f0615037e04f85cf18fa142498440979c3628c2022c019008a025c33085dd0246037c04d81208247027c15d8f970f0e46b407e40df808a006404b809f01be01946dc40df8032025c02288c70212026c3aa88b102461004017825501bd048e2c484551c8a21bc05791a882434d04879806f047e0b0a04dc10f013503f611c8de281bf0acc72240978032011404f85090bba4c2463e405b876e3aea022c0fd00b6158c022407f8566380c43d405b80fe1a443f1873f00b60acc1c28347067629f41638e191691016e03f80fd00b6025c00c87cb0ba21a443f287a90fd61b6c3f1873f2442037c3f687050e320dcc091866d058e4f6c0a981210676052a090c5370c4a187c29d8d310241052e3f287a90ac6052c5c241538f520cec2b18b9f02974c9402b4123951a0cec41d8839150a0e94545409780b603f403f86910fca1ea43f586db0fc61cfc91080df0fda1c141b981230cda0b1c9ed814b06762d6c42d80968297158c19d81528247158c19d854e81bf0acc3568563070a0d1c19d80df066e015c72d93250c72089c70c8b6c81bf29fc1638e1916ad025e29b86250c3e048429d407f81fa1a443f287a90032025c3e582b30ba200042a48e0b1cbe048c4d7866d00861f2c03f87e30e7e1f944e482cb07660e3c1c2834702ae0bdc06f87e0824703f434887e50f52006404b87cb0ba200043568563264a160a090c4450246052a04bc6910fca1f8c39f82b3070a0d1c0908097135d048691089b11396440c51040fd856603f2055d2710156061207ec05b070a4fd43e8405b80b600641738e330bae30cc9df80c1847240d204bc9c92206283a02dc0190582016c33085070b660e143cd80898af616743c1405b80b609ac044405b80b600646d4826b06e2) (ReplayFast.packedGroup 6 0x469492341f98f2a0e120f1c67b09a9078672e8ea281d71a6c2e080eb0cb506be16382ae8353178c0f0419981f603e44d8417182aa074a0b7c06503bd01160b781df008905be7ca8065008905a66e38000808b297c022810d12150116022890a82b318240b48ea6829b25ec1e9894c8237116c2304087800607e4511407b8a424f7c14c85c0809b26b4294403f89b643c200ed03305260074791803f1ff204d4026403f8e5600fa026c7471f7900fe00e8f23052600fc9f28fbd0526409c0b7878102aa414c7c3824120c20c544419062807f007479182930e8d007603681410d923ef4070801d007e04bc10683de807f0074036814720d60a3c83681411f7a1b2407080c520ce01ec813811b010e022c23784850902419471b80390716000c08a86c7009a3e1c0b882fd007e41a420884068117000c08c4087800606a4070806d05c6419471b812f05e60c3c33f84d5204e0e3c8368483030e05b40d49063032a031402e806d010e096c0454087a0ce00e40628086823701b41244087916e1f1203dc06d0e561b2200ec06d028e41ac147906d02823ef436480e1018a392c726864d0cae01ec7c3803303320bcc18382d3059a0b8c83281af03c6419c1c78087060600cc8368195018a05c417e801d20d1021e05c8ff4803b021c0a69063006641b402e811b003a022e82f827d02b1007603c801d20de022c1428e6e83c71cac813817105fa0bfa0d7c0e105c64194019806d1c6e0fcc884872b20d21b1c813816d05f9066603681411f7a092c364411ba04e418c836819920ca0154242811b05ca30ac8298389072a227c1ea906920be1d6c26e915323b216ac1ff41998716093c1ea407b80da051c835828f02823ef436480c500ba0c4c12581a3204e01ec0d49063009a0204836819501c20bcc16982cd17fa045408d838902da0bac242825b20be09f4199815916ca1374834839b20ce0e3c71b81e282b30ccc03d81af066601ec0ac81990e1e146a189c6570c9a0c4a18bc12711e10c4e7258e4d1fea1b22147d033051e3c8a181c72b204d0bfe1f990688527034c7919033015a0922147c6c9028249e47de42498d9205043db8fbc83c3152414741df840207a20a1c5d104de1dc404c81de81e321bc38e8e4480d70bfc078806500d6169423d40f18aaa154415993951aad01ae0e18d910b4a070c32f80f100d6133a078c59b05fe154c0ce85510c92195c2d280650b46070c2ed865f01e207840a187dd1c25050e2758613001e1a343f587e30db6435c0a18fbf0d660924856861f19a109261a3850b05e6000c121822f047e1fc418b8a710e563f8c861859320fa423c81783030882031c3a841438006050c85687f123fa3f8a0f0c0f10b360bfc2a9819d0ade15542a886490402168c0f08249053a090411f887d04fe096433589ee8493003c1a88ea70e360a4c12441e18aa2192432a865f03c103c617f85550aa2192410080650bbe03c42e3831306a107860f08d5686a34e4c124431380060acc75140f18b360bfc2a9819d0ade15442d180f10626090411f887c862708042ed826f0386176c32f87dc8613248c638910686071b0c8f588e51b86259a17fc65f0bb6070c10082ff08561aaa156c1a10387176c328869d0d36191c32786530d3e166c2d182010c260d441148005038609bc120823f00dd08a632986470d360c4c2bd830306d608a411f9232836b0ab418440658bb6197c284809f1efa43b40da827b0c9e0194100835086cb2e6c19d800314d107fe63e91d303fd0d7e20f90f101d2113c3d283c327e63a8436743518cbe15d4350865a869315cc1e14311920a040c56d430d8a421404321863f09de4f7c2e081a505321c8a05fc5110eba4112046c033017e023217ec38d082602366be8df501190b8e2428d1c859f0bcc093869707be0b3c121824b1e9a413c0a08fde859f1a5c80c42c588ba0d4215ec4cb0b05098613080810eed0ade26d85288553197c34d889a854f14042a1427f85c6000c503425984b209fa151c2b304020d7a13fc00313f5096619d8b3484a30d6c91a80ba845b0bf419641d794160cec5a240ef8cb6075c0778c42843b15f42218ec283a7074c0c5421b8246003a10ccf391e7a13747864139827229746834203875a187c71a856c839f0dac00241a18cbe01aa0c7c343131d052605780ad06d1050e4a593a6827b11b40eb413994ba24ba09bc4211b0100860108f93026e04e40a18ef4826f3e4c76f8ee2825b04f42fc40a38d360dac00283f104fe0a341fb409d8746102203ac0570a96068461a406b8bb2438202cd10b08a9014e7c58edb07ca3e22014cfcb1dce0f947e44017802e00a4344928309ae41ac02980590b3a2cdc12c80751ada01aa03ac2bd089d01ae2c4824480b3135c79d906b00c216a430e83df214a0dd413a80c70c4e42b4221857d20820eec0c786d080a70bcc0aa824104763e348429057006309d41d24029821a00a402b80310b3a167c26b84c7089e3a8c15e805304b23d648e993e922121a1a029c8c7089d00c60148017021a00c402980591c9e16a41ef84c709ae015c343879b1eb101662d38349089d014e341806b025a014c023824510ba1f4a018c029002e04340189101098e3a547e7822d07be42940359305014500c600b84d709a200c4283805906ca0d9c81080ba80b31a0c0e78f488063)) (q (ReplayFast.packedGroup 6 0x3d42082c4ad0681019e033805281ff132c25b825881eb492c12d84df021503be9f081b9062d03ae19f805281d312b413e40e79c16000206cc2272599032e73e812280ab015436381151d3e15bc07240a78a0e043a045c04514e501e60e388aa80d7080403581e880e701cc5da86bb1b3501ce001833080cf0cec028405380a6295c80d802514aa168c52781230b3a01ca029c0250b4e2952012c02514a2167c033402580f2293c012901b14ae014c0914025a03600943ff832b282a0d1c7dc8a592202128c78d865d004a1dfc04580010ba21e343e580d880f301e42d28a5680f300943f59206804b406c0538a5700a6048c52780790402009203cc0a72036295c029812300d6293a033d01b14ae014c091859b149d014e52b808b0002187480d805100f22944a048a590b36293c029833d00ce238203cd01b0aee19a403c40a7814e022c000878d1e21029e0538a13011600042e889ff013b1b6c37186d31cb60eb42a282ec8117406c04e80e714ae0c849228a590bc6032c52785490116045c509408ba03602740738a570642491452c80cb0116293a073c0cb149e027480d868900a617747f28a5911520af42ef86910b5e1faa065c59b0196294206cca2905a1032e80d8d570b4a091c6e18a56813b406c04e8a4f0196295c2cd8d5703ee2942065c09d014f1694527409d936e187480d812314ae19745198679013a113c28284e114b201441a7880e813b28cc04382a113fd01e634687eb0db629545288e7d24a22962039ce7d14a227143f586db00a23c2487381e70d12014c04f81731f2e2952033c36d0fc6435c3f287bb0f1e1dec3d486670d12209c1eb80010d3a16742ab809d1482019c0b08a3324b6177c03991af13ed019e344849f010d014e52b80671cfa29641b687e50f1e014a033ca1300f220bc52892e900cd01e6509807914ae296433392e902d101e634e85cb0b3a0144528833d00ce23841d8880d010d014e52b8a330cd62954029800100f2294478c8e7d14b1014e52a80530bbe178c4548a5880f3295c519866b0d1a1f8c86b8a55142612a4043940900a2296403c8a4115da11749d286b4813b295c1b687eb0db61f9452a8079010e02745098ebd244102769de815080f3174433084f903b2296478c8a510aae0a542e8866109f2076452c805114260cf4470836d0fca1ea42ab868513f20b5423186610d3a156c2e88827063e0acc974835d0ada07148dc4067803e295a029c5710d1901460338b8900a2000c4e88343122a014c1518b2280a3000c4e8805100062e040338b89021a01e2033d46500cd022e0d48f1a80f70f4c25a82ce80f32744091805080cf2c8c029c003067e2742028c33f1645003602980030a42003492980f500a20784007405180a2000c02980f522ed014e029800d0d021c245d180f50a42019c03c81d1084a066a03cc00d00a64b3c308852124a63bf4384874b034a224a033c00d0a424b3c30887091dfa13dc27881a51126014e006859b00a613dc290800d1dfa1a0407a8067231613c2033c00d0a42494c02986810d3e019c3218659026e0272033c00d0a423bf434080f523161ac2029c05300a20412029c521001a494c967861106b61c2439185b102da015c6268251019e034c5d180d5017a0bcc02880031dfa1a042bb80f50cc2118c6ca848513f203ac1f9822d060a07b4149883100a6433c13a8079032a085c3a78721088245ec17a8f3680a3167c006c7090a4200347a4884b00a2113405d81a502390146006852109ee0e8432e85a0801b000c0458051174603d438485210d3e019c1ad868324820ca4006807b189a02ec06984d50cc2118c2408d951bd627e4077822d0195019e053808b052e019c1f08627045616a430a87b9283e099a053c00301ea0cb4045805117461c2429086270b52135405381071b2a37ac006841f023e08d412240a7815a13542408d951bd6069493480a701d1022e29085c900a2022c0af81830a424f7c32584f709da18fc21281fe811714842e480f527be192c35881a5033e058c01584f70a42192c276863f17461a7c211827b22de241a028c52109ee039c06c80f502fe1f9c07f808b00a212020bfcba309ee1a7c0bf8447051e192c31f8422851f01ec30a93de82ff0364147817f0e950a3e29084f70c9613b400186c7081105fe29085c100f64f7c0d283830c2903665d1852109ee1a7c06c864b0c7e13b4211827b02fe07fc32588a70e12233c483861483ff03d427b869f25b23e8a0bfc0f50a4213dc3f385b725b2114a06cc4f70a421a7c03d93df01b213b435888a707061b942db8f9f0f32197c2d440d9a7be01ec29085c10e12190c0ff81a502fe28a41c1800d0dca16e406c41ff8c864f7c03d852109ee13c408e86e50b6e3e7a08ec0f50a7a111c3a540f589ee1484147811d01ea13b438482af0532168431f807b27be31ac2df82b9019e036208ec69f09ee379431790fd09ee148416684ed0e120a3c0ae828506c23974449811d0d761c8c626815f0d3e0b4c352866103fd0b4e9a28964859b01fc384828f02ba0aac1c384630f450abe27b830d09c10a6627b8521051e03d427684090056058c0568a470c5503d6325846b01ea1702147c52109ee1ac4278864308d2438c2d08408850b0aac1c2427d8bc602fa12dd2af2555093e6b381e884931bc474f420d9fe6) (q (ReplayFast.packedGroup 6 0x63c3418adb15e614349148173030e1994094863d107a1fcc3c286f9074e0fc424d88a5079e0c440f880108337151c2a68d48831f05cc163810b0cf648a4340836525d61be40c78ecf19863fcc68f418f80ae042e33d8059245205cc34083650d061ab40c7825918fe032c55e8c670a9a0b1c085418f8cf605cc3408365030e1a0c332819b0b46063a0cdd229033633f457d8d3b07a60b1c40c419ba452066c5758d0f058e06e20cdc1cb19be0d4c695418f9ab634f45898d131a5e15341638ece80b319ec3408365030e173c02c818f099e0f7c2d18d131a5e09fc69e83d30c92143410b83f1044e43020c7c0590cf605cc34083650d06063c69e8b131a26353469782c70a8e3b3c13f418f831e173c33d922902e61a041b281870d06199432486031f82133c02b84f507c20fc41e681ff07a607f483d90c315f6066c69a41ff95d6341416391ba83fb0f4c10b913f20f6347c579819b8af20ebc163883c831f05cc33d868106ca1a0c0438cbd15b6330c66982c70a8e046e767805680b319ec34081870236021c65e8cc30a1a1874267820907be0164860411b8cf648a40b9868106ca061c341866502362bac0c78d0505523eba0c7c2c70a8e484444e877905be11d208dc67b0d06061c340836502e648a408d819b1a6a01940c7419b8cf61a0c0c3868106ca05cc914811b0d5a066c68f80cb03fa4b8a0cdc67b0d020d940c380030a1a1b8463c411b8d5a151c6ba821f01960e9c08d850d0686066c48288b107e221120cdc547058e4bac2b486f905be229208dcafb25ca4bac3c886f908ea046ca1041738cf6000c0298a2d0336022c0ff817284e7192432588850d6e37120b9c67b0d020d940018a3d14c21a0c4e0866502e5087e428911683ff000c33d8a2d147a1a041b286490402176c2ba8a0903fb0e9c2f9419b8cf6000c51681870335077600082a11411066e33d868106ca000c2d18a610a8e28f422c8683138219944ed82cb204a015a0b9c9db059611642a389bd0ad20ecc50e81e7053e1f340b941878cf6012a078c69b03ba087a03ac06b00e903062e68334812f512c5d8809680eb066c03a4095a252025474288b880eb03c403a85d103fe0d8417c93b3018202ea03ac1fd01e201d414282ab06c2061c05d809307521aa41399034855714ac2e042859cfa07f407f80030cca048c03a868b0fc644c4033911f18920cec4dc8a43255628d2139c36123524cfc61941ff81e20a140c3c083010238340c341fd81e2066c03f8e0300ea14fc13d8c3901e21a6c31f806921f9066e1b1882282f7048c0bd41138b8e112c61940f1800639f40cd407580ea01ac0018e7d0246142c006806701fe4bc488f407580ea03c4089804f815a38942e882ab0126067c02741139c4a30cc61c85c90c96044c0fe40f19cba048c035817a80eb01d40358e5d0246000c078864b0c7e199434080ff0d161f943b987bb09fa4d3c9db83f106760bba078c0751cba048c03580030b8217142ef87731c4a13f4091806b1866024c81080f306762a1c33682c70d1a1f943f5873b0db60b8430f81e71f2e2e4203ace5d024601ac001882b00ea13ec27086430c7e13bc2e085c518660ae413980f11ee901d672e8123000601ac4dc866d001a014c0ff8a2509761a2c51a87e50ef6000c51284bb142a1ab488b92a700e907fe00180011cba048c035869b0cc236946ca804507e203fc4508a5b0d0207fa17ac7df03d10bbe5c88b8d1c8e2e3a175c8c91e9d0566313815885cb0efc59c42d58d360c8c1938016859f000c1678a3685a7337c1b2854d1912337c70a8cc285a30bbc4e442cf86762daa166c0ff0d210876320865f286507860f0821c857b07846ef42af83c237c2152c1e10c350a660f091e4852f0784368429583c20a92149c1e122f90a3e77d8f1284fb143c28c8ae084af3f74236825684b7000c8e8425596fa000c525424594860cec5ba423580060c62065c23504aa09f40ef8003048a032c032825a84fb015c11a427b815e2aaa12dc33f0851032e122806b0676032c5ba4255846a1c1c62f4245800627f211ac0030bfd08b696281188457198432e84d4844f1adc27a41ff863610220fcc09f116507860fc800303fe07820fcc33f03c307840fc822b0246000c113806b1051089e0f081f90456048c113806b03c108ae08681f8844f0cec43142178a1a432c22e867507a612b492141e183c2000c63d881b03ff0ce440b41f990aa0cec001881a83c3519400188350676219a0a5c0190436007c33085070b41007e0f0809b0436048c3448f2b03f2052c5e08a97175a0dfc2e8866d003e1a3c5ee87e50fd61c6404e84150c022f820a5c09b02461bfc5d5814b140907e609186891e56026c2c08a05010d07de58f833b000627920f0c00306720cfc04d80531392048c37f8ffe8287000c7ff4121a35e013e27e8143009e04820e2c4fb09c106e62a687c32825069651a8a250c4628520cfd27504dd066e091877281a300b42e8855f04aa101c2cb407782aa034403b4199a106424c1bc903e83071424751417f9ba637543554169a62a15ac68b4163a7e2150a0afc0af08a9033609781f9002a03320a8c19911ea0404468411d84de0e5c1334117885a113a08ac5112245043e410887907d20f9c83b4107820e430c85f83e51ea9041e08390bb07ce3d2a083c3e307d2) (ReplayFast.packedGroup 6 0x71ca15872123b204446c58d9f1b260e3421f82a507fa035c08d84b323324b0c6b2411b8cba198426089868223197433083e91d6a132c260898719bd042e06680430c7e162c2e385910aee365c7408ea51d9a396402e80c704ee3adc40487211d7236f48ec80cf283e1d942298ec51d5e10441c6843f07f60abc14c84db1d960634298410388aa3c7c22740438cbe19742d44037806e362c0218d72806708e411281031d12360c02e80cd1cea031c330801d04ea1d9c1a48e8d0822107c06c8e91006610ec0528e27036206cc3a941039b061974330804507d20fb2070c3e500890336070823f00da033206cce89085e36ca01cc65d109100de01c80371c79033606c80cc81c308fc1208d8281b3360c71386a70cc21a94331813b0282068c0bf80e10459033671386a70d4a360c09d81410f6e05fa065cba9174a178c5d0405780ae17bc2f08d4e80e735044968d4280af0c2c6a34045819a519406680cb00ae140c06c869d008a379403980f7821a048a066c0031d0d015e00180cd00ae014a066c33b00a2015e12c8045094203342b180570006075a06cc0cd008a086c001810d1d0d03360018177008a05bc03940cb800605da060c1550e8e22ca043c1c305e101165a180030e6d007e022801e80b3000c3da404580b201140ea85a300ea000c0434045808a000c02c80670976004416687ed0e0a1fac36d807500064e6c485405f8006017a043c0670f6a3ffc37f805f85a20cfc1924059810e01d400f80590a06025c088869b00bd021e00f8e03001a0d6c13d825100b21a6c00f850300bf37946f44059803e004402c860906b600341358aaa80b3003404b86030b96111c2e281eb0a4a1134184401f80ea0a2a00dc50100250046001863f0022006c00f8075268a3a8a00fc67b00be000c3408059003e0d9451e8a1d0c46282202fc01b002218fc02f80c1010e01d400d80110d0618fc9a2801919f103060ef80878d02030400d8087002219ec2e6836500b218fc7cf834312f625740a68637129903060088def010f004487e84470cf600440068681003643f42e586490c0613d41e686831f820f84043922906ca016402b809107860f4c83b9119217615e43bc921101960834566401f803e006a043c67b00220034914868106ca006c02c86830cca18fc5758d05058e151c31487a70e62017c648401b80361a0c04b808721f9006e00884470d06025c0438057018219ec340836503360044006922900b2199404880cb0036264416382dd04be2baa065cb05035e3412060c67b0d06025c04380590006030200dc00d012e0ebc00d92d10ef2484409240c1947a0774530409780ea003a043c67b0022025c001869b05e245da02cc05900d6021a04bc011055a1a6c17886830006384c0aa80cd0232078c01040878cf6000c51680110d36016417891f880b3004400680030cf61a0c3408665008a0d949148a2d197a2b6c6698547058e04a431e86990e821c0c379805919be28b41638cc30fea32241698e191f02437a02cc0030cf600440228a2d0c7e4d148fc404580ea050a00fc0110c7e017a008c01100ea050c3418011003e01d400781870d02199400186ad00b2011434787eb0fda1b6c3828087012e014c52d8a350c3e189429b853b034a177c14e850b0a1a06ec09080ca812f000c00880750d06007c043921f00221a0c00f808706762da436e8010810f000c3328187002201d4022868f00b21a0c0438053001e0b443f586db051218941d58a3913bd021e02c80110cca061c03a80450d1e1f943bd8683001e48940f481e708b22ec4238833f05122f0a022c6830022007c0438075000601142d1883313d5021e0c380110d06007c02c833f0d0601d493f80750d5a1dec0438bc917d64a9c0ed408780ea168c19d8b2a80b31a0c0088075001e09cc00f81870006199402c868f0fda1c14043809701ee380204bc6830022007c03a80032386290a043c0030cca061c00880750d1e1f943bd8683001e09cc04383a7117e445c518834300ca25ba043c0590d06004403a800f0b9e09cc0c380030cca19242ba868b03ce021c04b93990d06004403a800f0d0219ec32486ad0196133c1ef80c1047221f204bc68b0fca1dec04b80f316761a2c3f2878f08b6036419f8189125103660c488dc810f1fb438287e50f1e1dec0018343012e021c06c89cc810f000c24b89e680b300443418075001e09cc0c3866500061a3c3f2877b19d20e9c02c864924b9016600f921e8023004402c863f03890166008844f0cf618fc00185d714520a7a008c1730cf61a041b281870d06199432492290022016467e8cbd19e6324412c83ab03fe4a942398d0f0efe17342d186e30db60bb46894059802219ec3408365030e1a0c332805915b62bec5798acd0a1a09b455e4059802219ec34083650d5a0164043810301960b0464a41038cf61a041b280870a8e158c02c8173058e046a043c1730cf6021c19d8b92810f0044158405982e6004433d92290d020d940c38665010e326402c8547056234d202cc2c7272e20f2008c67b02e61a041b281870d06199402c810b0336040c00880871a6a34ec1508c66820748a465e8aeb19e60b1c908863d107a1de438183a708ea03cc081818912f5004633d868106ca0164085819b02e61a0c0c7801105922a3a008c67b0d020d9402c810b0336)))) (q (q (ReplayFast.packedGroup 6 0x109c2a183df045e043c9f8867b0b4e519405e80af001a000c06c871b0c2a11fc0838265051e3b541418f03026e17842be85f100f60a5c0cb81b11e1504de40482cf096a22b2094c1190041049604281250d52140413485a727ea033c05d892325a50496067811b82ca01f203dc979120601ec4ce405580aa1404216807c80ab440400185a5048619ec2d3869b0786114c067805526aa000c2d2867b0d36046a02ad3f3025e015401040f19b7e0112009c01301e1048e009831a8243004c12b411b8026092202ac01300a9044e009839e8223004c09b410b802604f2081c0130f7d03fe00987b081cb004c0df40d980261682034c01300d1035e00984e0819b004c2d940c980263df2063c01301c9025e009886a8113004c3c5407d80260762033c0130d5501968f6890f0202234a021c00300cd003e00782010031003e00c81e900ca011400c8003001e1544127807d074e07a478282ad097e1a4478d87e50fd61fb43bd86d70e0a13941f7814108f1003e00c800f049e193c17a400f8032166c04b8089001e0b343f586db0f12000c30f868922ea022a007c019008a022400180970b364a3c25f868b0fca1eec00786890086022c1a18d57134226744d38247252d010e04b859b251e12fc34587eb0db6003c1b981e9055a355c12380c700020d0c4d288130086262a063c4bf1a46187c2f181f50dd5025627d80328113168c00c402580264d1200cc013004a02240a58019268a003a047c6030b89022602c8025804a022409191dd011e0cec0288667223e14445b44089802605ec9a28095004a048c03a833b171e495c5c882bb00d2022471940b580264d142ee81f91efa027c0e491a3242e08cc8094095804a023e03a812310b10096009812300ea1aec02289b914c619b40478a5f09961a2c3f287eb0ef61b6c94e80010ba200949a283371266238c51290eb006500960918a5f004a01d40918a6323e20094091926b1371023e02286bb0246025402984cb00ea298c0478772812b004c02286bb024601d4531836d0fc644c426585d7137224cc0198e391469023e00985d7219228a4019c033011e08d2019d4650065023e19f825a8103178c0004079a152474c0ce4033800601e48e88033239501e600180330631016e22a84e3012900ce0018033048a03dc12a40438cce0db43f190d70bd61fb438284c5249e1b7c377853b0bda1454064829280670954151803280734b7c3be9140806f0ebc0224033800600cc19d88de8067244c1a189ce8027010c02280390066004c066865f0cc23a6c73a8279006e3a341f18e8900b608ec1e1861d1c76104404780d8806f004c06980cd1cea00cc74d80450072197c31f865d0cc21a9401b8e89047608c471d801d07be0fcc8848215009615dc748838901fe1af4a16843f10ea16b439084111cc247641fd84db019a39d401c84a30d4e18fc7138543057a0634184405d81a6510a02dc03300b500e600982430071016e009863f0cba08c410e40338066010e1218012807b034c70840338026189c0668e750cbe197411d85a91c7608c42bb801d101205546d9401380ba004c0218033088e00f2009d423002601e46cb401380ba004c01ec0450cbe19841e1803d00b5004e009804500b601e6330803d80f2197401e401380f219743308013007a3aea009c033088e198432f86a50d4e004c3eb807900661a9c3218447083e013401986271d9a01e431f865d0cc2007c08981590b8e1f642ce8e590afa0d9203cc0330d4e197c31f865d0cc2190c021804500f208ac02e805b074e0f0c20f842f0822111c276804b1d763b146de84410722189c2e2813911ae0b3405a87e50dd21ea43858e5f07f9016ea12805a80bb0174019407980f208ac7654079808a010c019865f0cc20fa475883c3088e32ca02ec59d07bd010e32e8661008613546cb40438cba198453840378cc2197c1e186a70d4a1d941434033806e00cc06686a70cbe1974022822b0b5215dc0218d7f1b2e35cc02e8d8b07c6363c2c585911b3e35dca16810310121c846b091d90102033ca0f84531b2610440ad8d7b0522251c2a1405d819a197c33086a50249010e32f865d006608ac2d48577008a010c085865f0cba00cc11585a90aee010c3d58045006e08ac32f865d006616a42bb80430b16164402e83e90c821984352812101ae507c27a8111003e130425a8cbc80bb01740668e811d9a3964063827900f220243908eb91b7a4764067941f0eca114c7628eaf0822056c21f8e6d053206344914043808a033432f8661023604a409d403d8a7e136201bc22b006e010c2bb8033019a197c3308045023600f46cb813b9d023aec1f28eaf078610bc6de8e95101208bc72c403d808a00cc066865f0cc204a46bf8d871b1e09dc03183e31b160f0c20f842f0822364c6b0843b007a030c05281931add04a602280cd0cbe198435283e907ce3aac092c8810785046e6b98e3f07ce390a01bc033008a00dc6b9810b9c860fa43d58e3c806f010c32f80450b22162c2bb8661021600dc22983c3019e046c090c0cd1afe0fa473d4037808a033432f8661006e35fc1f48e7b0726217c0a28dce806f104402186a70d4a00dc143411b81ae0fa46bb88091ac1035e72888091b6d00de0198045283e1d9401b80d71ca20fa46bb40d78d4a190427a863f0b8e15dc330866300c2) (ReplayFast.packedGroup 6 0x302066c0a7000203060118044814f017c00c80db01ba022c2cd80e3001a014c08a80aa8143014c0508511015502860458053008a1ab489180e3014200cc0558105095a4a2c19780928143155c23181a68133135c0534097808a03a4055402380be187c3e68719075a3d7c023820303ce025c05080990566082c01140a18696024a04bceeb0c664482048d03f0d2e413a038c051015e0b1403b40578b4e000c00c404b85920b1c0394019800a037200ac00301b9001600a84471c66005400687ef0576175c2268b3905222cfc0028bd7272500162eb80151b52001435d869d012e00341218128802b00142d185d709b2012c00a816d00aa03240338091078600640c081552095006615d908d1b5201141b98f971f2208dc1108f4720f201c417340158d76001402584d90b46175c06081191bc2019c00a88471fb5005635d804500020ebc044834300ad001608680191b4a1aec15d85d7002a13fc0be80cd000a45cc2bd844705c90016002840b057e3aca00ace3301fa3e5c0aa80190bae189c067822900ce36443d6939d0142005409984d7004103f611c8da880b30d0c02c40f78676021a03dc34d06810006000807a8197000406540f380024e2a076c00102d1039e00087f881c700041b240dd80020bda06dc001053d036600082068123000404840c1800247aa05ec001247502d60008836815f00045b840ab800228f204dc0011439026600089f2812700044ed408f80022702044c0011459021e0008ba88103000468b407f800234fa03bc00116a901d60008ba480e70004547406b80022d8202fc00114ed0166000891e80af00044b540478002011a024c1230811011e5d080030afd001e0008a770102022a000c007000100b602b8072801f118c019400782de001c086800e800301ac00180010ee5001e02c8001800e0434022802d0ba20b343f586db0fca1c643d4800300020eb472d92470a8a055c176859d121500b602282cd0fca1ea40018001264a479a000c0f70001007e6f58032803301543cd40078ac60062000c05f010e000400390db00020d0c16687e50f7615243d48e0b03ce397c1d380db000e244419d8000800f000416687e50f761ea400f8047000e152472f8e0b067e0e9c0f380db0676248403a8908800f007c0438001059a1f9400387e9067600b2003c01f059a1f943bd80451fe6001c043800101e60122023c01f059a1f943bd80451fe6001c04380010f52011c079820f00930cec5ae802d011237aa023c01f059a1f943bd80451fe619ac003808700021fac36d87bb0f521fa419d802d07ae4a7448e8da51e0100b603f891a803f0d0c000400780020cec000809b059a1f9402380f30fd2079c04380070bba0cfc00f8b1f063e023a00fc01f008e03cc00082cd0fca15243f480330fc619ac22e8076803f000416687e5010e007c0168ef0808f0b343f28001010e007c01682d90f5201240008047003e0b343f28087005a0b640b58ead0a92000416c90ef08ae000416687e30cd601de16d8628808f0b343f28001010e007c01682d90f52382c756402d8a0a027c0c5809f0a0a1ea42ee80f30fd2079c809802d24de0e9c72f807e800f0b343f28001000e03cc3f481e7008d01261d38e5f1d59011e0238048803f0b343f2877b008a00cc102808700021eec3d4801f16ba2d8c33383d71e0101262ee8076800f0b343f287a9000e0e9c72f8001010e0b640a98eac800f0b343f2877b008a00cc102808700021ea42ee809303ce01240f98e0b0676001c5ae409382aa000416c85dd18fa060c04385dd24de00b480940078a0a4ea4003408f8566038a044c3a7285d01fe0f3886f05664962000c07f00060b343f287a9010e039c0f387bb0002152472f83a701b63a8a043c00300fe3a8c34e80c880ff043404d406989da00ca030c4810065016e1d5804480ab015435082b304de026403b80550d420acc134925506e60d5c1aa806104ea06d41c291e3241603741494055847601bc02a80050d3e1a74006840b01fa016a02ac6a30d3e1a741b983a906fa088405581b50126027c12e83570256486c90591e304c20f7402a861d08160a5421e837680ab1a6c34e8616801b021c15983851c06015400683631b39015608682b3070a45c402a82b3070a043443280b5004a030403f80691b4a102c91685fb006606b4393407f816a114a02ac8650a060acc1c2832b021a000c05a8019078605c4048835901fe015403f811d0126114a03fc8650656135403f4085894e011203dcb930676000c530403b8bba14040334029a13e426c26e90288027004c0148239220100a6009823b0026080426680030026150434d808926120464006853f0cf60214904810b008a023c34b86270076114c06a838700f6059c0ba81fb03da00a40a08f348077000c00984cd0a821a6c04493090bba006c01d408f80061a6c1e181bd0206177400d81d105ad00ee0e8803a810b03b4904405581124c22009c013056a004c02a823f220101562a0811a8077000c266811925ce1a5c87f4013810a0494213867b04ce01540578543099a212c90485c1001a1a6c1318165024237e4047940708a6004c21c803b25ad02be00685250611015602a84cd001a049421380af04ce19ec34d807d0ba2048203dc4cd028501560568125001a39c4880824306460154022859f024a)) (q (ReplayFast.packedGroup 6 0x1f2024c50b0032013c035801500ae043405d80d925fe03e443985cf1eba0f840998857091204ea01cc131003203dc01c809d00e900e628e80d301a21994324801901ee013c00a8057021a02ec01c92ff009203e203ac51d01a60344324801901ee00541ef804f00ae043400180470196037c163807500930104229808b009101d630980bf0bc201d486184932039011e89180398a16146401c854280330434053801507be021400c8047023e424484083792079011e042935f01aa147402393f1054e32ca06ac05727ea036a042c05701aa114c120808500ae138c06dc1310a39021628081630a39013e06d801500ae000c02780570006050c02b801507be04f404280db021a429409d8d15069a029c849408595d22b6404e8085214904f602b8003027a050e04e8116827b0044068864b091200541ef903f214a051c08f8f3681b7005402b80db07be03dc04e80a1214904ee042807c81eb4f1c00e40ab8156469c06f40918a1a14640434059806e016c07a403b80b200ea000c091000102f602c80bc8027004c000413985aa000209bc059051903be02c80ee80470164011413386be0002095c059029104a602c82e8824b0c9c00040a380b2028a091c0590421048602c898c823b01643da411b80b2242a08bc05911e5045602c8a6a821f0164462410da2020002085d209000104267338000820f44e400041058d2a0002081c67b000103fe02c8c0081f3016460940f780b207da07ac059179103ce02c88d481e3016460640ed80b22ffa073c05913d9039602c89f081c701644f540df80b227d206ec0591811036e02c8c1481b3016455040d78d2e0002068c40f0001033e02c8a9c8197016455440c780b2304205fc059183d02ee02c8c18816f133400040af9a0e143c67b40ab80b246d44d540a780b20daa024c5cf0091027e02c8156813300b401b878881270b8c44a80010d2615bc063408f8002128c34b80910c62038481e4087800608f2040c1b701f23ec203fc323000101f602c814280ef00dc10f40758cee17842a6809d0bed01ce01b863a80e319bc33882ce800f001c1118f3c80d7169400040698bea01ba022c0451b561d8a02fc5190a1e25c202cd4650001012e936844e8053012c01440518c5a045a027c33f14cd0136026804f1e8602dc859404f814e03847a2404da1623d0405d90ae8097086407080fe808f004412592b3091500ee2ca877480330664053935e802b167c00040118002141427f8344800b027428c82ea80030054000801101ca0012003cfd10f6e433a002c003000a02ac0028003000e0cec02f4007800a001c03f810d01da000c19d8053011e026c9c64005800e001400c8051015e021c04d80bf24c6177c06583f11ec5001e000800f000a000c00380db067649ec0258051015e021c03b80f3074e026c29b879d00761c649f6403b801e00ec0268046809700042ee8e2b013e0264159819e803300040088003000e03dc001800701ca038c00c833b00950046008850501ad012e0799122808f003c0344001800203c4001801101ae142406d400185b2036c0008011001b1a6c064400181020054006833b00a2021c03580010b36038c2f480cf015d0006000833b00d6011c03b83b1002a00340438051097a452c3bd879d01e614da023c0010676021c00a808105b2037c0d48046809302247ae4011802214cc02b844e8023000c06e80030022039c02940118676005407280030022024c03b805700ea011c02880d10092038c02c854d0bc21dfc3d0804b00d602bc03884b1001e373429b83f10a1601a2025c101097a387431a804f05f60002024c011008e01dc06880af0d36014403e81030e0a036403585070002152400180931cfa012c03980f50962003c29b850b0091040e00180930e8a0acc73e804b199601ca06cc0010a92000c04992df08b21be49758e7d00e501f605780511bca4dbc02780d924e5016636d941301c5004600a80e50ba2016403e806b0022000c049805700ea014470e84bd0ef6053a03ec0030f96036a02cc5d10006024c03e804f00b103fe853902b09ba428a07ec2cf0a322cca019c03900aa00ca078c003000d03a684880e12125022e045854281cf003406d40e5801a5194068c00301b502ae19d80aa819b3b9c0708fca81830d3c032402189fe12442a1811f27f20082034c03b00d102fe04d80be817b000c4f640818006006203fc0bd00fe143404040498d021a6c0248068808b0fbc02240bb87ce011205bc3e9008902d62608044814f0f8c02240a1896a011204ec3d30089026e2568044812f12e4022408b89b614c2019c4ef00650226201803280ab148c019404f89fa00ca01dc4f9006500e627b8032805f1a7c01940198032039a011c69b039d001e00380190115001e02f80a70002001c019802f0136036c06e800d00a6025c28780472246174406880e3008a008c8a2809d0bbe02243d088b502c214dc2518a9a805f001c019861d014e000402f80db01ba015401d8053012e143c02380a101e20222003c00701361a7c27d85dd00cd001e30e80a70002017c05a84110182024c06d80dd09fa003402980cd0bbe001ca0b91af0ba2094c45a8405009e02ec055815d1cca0614637802f01ca023c08480390111013e00684fd269602dc02740cf894a02fa060c09b014e000402f80e30bd2) (q (ReplayFast.packedGroup 6 0x7c85a86130b56093430c825320fd003600680530026043a006c00700ae001400685332046007449d8533003604ac22a401d800e14cc02b9023001a01ac5318a2f007229d2006c00700fa01ac071801d00a612f400a803701ce00346d580730f3a050429d401d80d6038c01080070039008601080150179008600980df0b1a008a00dc01b020e17042ef850b053500468e680e6801f01f4003c015001e001c002805700261a6c08184e302be1264094400f800e015c009844e800f001400b800f004214cc0128051002200fc003402580220084299802f00a2019a007c01b0022008429980a70912194432c800f00020adc0128121013614347a990bd01c2044c860402582260132010c029024602dc01380210496393c0908015022a04dc0509017004900a60218029004302dc0104029816e029c1258e4f0259009e05b87ab221211943b74025813a02847a6401f8006007a011c05701c9007e2f480570235007601b807c8003090c000401b820a000200cc2390001005e06b8000801708fc0004009845e0002003c02300cd001603f800180d600140038009000a000400181388013001400980571c55001e0098074800b015c004800502a600aa002c005002a00240128613000e005c03580190946002c014802d07721ebc37c801b23de1f3a00dcca7195a17846554009800e005c000800500d60494001811923fa00241e18fc9001700dc09f40098002001409280070032000c8fe8119002e01ac00a841107be002c7e58fc9023e3b9c29f8f6f02663f4487f80091f9a1cac1c88815011a3e92003c017000200140358015024a000c00f80270bba0f7c00580071cf2239436180650586040407d834b01e5001e002801700020054013801907be002c092806b0036104400181191f923f2c031811f1dce14fc7b7800708923f447d88035001211040ca80a521fe09c48f486191f89002e0018001024a046403580371cf203340aa8241047608c4005801c804f000c0028001024a046400b806b004e00dc02d805912aa020450a4027800a000403581250786000c08c80151f920e0473c401f802e001403580150032128c0128613003e009c01b802900623a2c06480330076151c2f785e91ef2343201dc2cf08b248dc19f80f8806701042f4830080630004092804f078600ae03780c8805300040928e9d214203241e14027800a000400a80250c26005c0358125000600b474e80c90786428402d8101193632347e9809d00f1007e0128001024a000c0f78e9d01920f0c85080370501005e0008005024a01f2002c0150009003601b8044801700041798fc3001200c47dd400780da006441f80c5085e023a002c057000201a40028563000638ac00b400580d6001c0008003000a341c461809d002e0f7c7474005800e0004001800b001a001400b8e99012202ba002c027015202c40599449114606747398004801b00642688001000600bc0308083002d002e0008003056e4e8c0178016800f2cc406e400180ae0004097802b0f2a04c4759801925664fc467780072212138c9fa8111016e00cc0d081bd0051001e9f3800180d6000c00a8001000e015c00582cf022e449401b858c801701240008057000e00540388003001603ac005801909461444006831d013a44d49e080370df62c0c400923c801b0064251800d00f62bfa006c0190946007a005c0190946003400580dd003f00dc02a400b8a220c7404e800b01e1003607f800d01d9002e01b9134800f01f400086ad0092001c727811f003e0adc00590430a3209f407b834d00ae207c81d400b800e393c00086ad0092047c00f82b702aa002c7b98f9b201605e49aa805e801700043568049000e047c727801f056e00541ef81351fa2015c118803d001603f440f80f4800f015c00c801507be000c87f889500021ab402484e302be207c30c852f008e3cfc35780068003012400c80770002015c02e84e3020600ec025848521fd01de024807589a2006202ec05700ba00f4085400180020cfc00080490006270c0438003038201d451f4039806e36ac3ce80390a7501d60938fea8003000407b404b8092015c0af84e3020600540948057089e02542e780890095003600c84a300ed000600a80490032128c03a80d9019e032c02b83df013a401c2278001001a03ba03ac0150092006403a80570206134422784e302be07940944075824e02ec04e83df200d01566e09116809300541ef8019016e000c024805500ea401c09a903e80eb239404e90ee80ab01540018019016e012408c80131f8e3e6c1ef8fcb1f62064403a815504760904118800900ae3eec7e1801d01861e5c0e381e11fa501d60018019016e01240e640558006004c00c80b70092015408c8f9b21fe002e0aa8009047609041188fbb1f86002c00e4055a3fa03040a84049802a006402480a300aa000c04990fe80ab0054024806b00ae40140128019016e004c30980991e7d013e00c8155016e000c44a88b90785012600c81550a0602dc00181d2808f03a47994041995232b42f78ca48033042400c4039812e00dc6d5837b1ca5006602b8019007217d428e403980ae006427181308033006407b804f00d6015c086800301a2192c3248665007202e405693f50082150c0d681ab00aa11740248047018e032c06f8547058e26441d380370912) (ReplayFast.packedGroup 2 0xc00a809f000a0004003806b0239001e003807d006e45b43d786f92295001605a800e80030054008800700020034356800500ae02ac05a86cb1455000600686ad000a02ac0048017014e41cc00c905b038e002c844827500023d1400a80571bda1c5c39491b30426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36089 : (runProg 6 (evenMask 217) (s36089,get4 s36089 0) p36089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,Z7244,(R u1 Z5 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z5357 u100 100),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1903,Z5633,Z1903,Z1903⟩,⟨Z2852,Z6220,Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R Z7689 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,(R Z5704 u100 100),Z2173,Z2173⟩,⟨(R u121 Z3055 121),Z6518,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4962,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1373,Z5495,Z1373,Z1373⟩,⟨(R u126 Z2388 126),(R Z5803 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6756,Z3425,Z3425⟩⟩,⟨⟨Z696,Z5033,Z696,Z696⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5566 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z5988,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z6938 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4268 u100 100),(R Z7299 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R Z5373 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1952 104),Z5650,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6300 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,(R Z4594 u107 107),(R Z7747 u28 28),Z295⟩,⟨(R (R Z1204 u20 20) u22 22),Z5438,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2214,Z5742,Z2214,Z2214⟩,⟨(R u126 Z3197 126),Z6576,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4978 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1427,(R Z5513 u93 93),Z1427,Z1427⟩,⟨Z2430,Z5827,Z2430,Z2430⟩,⟨Z3500,Z6802,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z5051,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5582 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2703 116),Z6028,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3761,Z7049,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R (R Z7449 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5390,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),(R Z5668 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6380,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4675,Z7827,(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),Z5454,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2257 12),Z5761,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3259 u128 128),Z6644,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4994 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5529 u93 93) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2491 104),Z5853,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3574,Z6848,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z777 12),Z5325,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,Z5598,Z1758,Z1758⟩,⟨Z2766,Z6100,Z2766,Z2766⟩,⟨Z3808,Z7106,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4396 u93 93),(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1114 86),Z5406,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2099 57),(R Z5686 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4945,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5474 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5785,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z6732,Z3341,Z3341⟩⟩,⟨⟨Z638,Z5014,Z638,Z638⟩,⟨Z1588,(R Z5549 u93 93),Z1588,Z1588⟩,⟨Z2556,Z5954,Z2556,Z2556⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),Z5341,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5614,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2826,Z6156,Z2826,Z2826⟩,⟨Z3854,Z7155,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨(R u86 Z908 86),(R Z5361 u100 100),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1920 u103 103),Z5638,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2860,Z6240,Z2860,Z2860⟩⟩,⟨⟨Z247,(R (R Z4478 u100 100) u107 107),Z7701,Z247⟩,⟨(R u71 Z1161 71),(R Z5426 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z5715,Z2183,Z2183⟩,⟨Z3071,(R Z6538 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4966 u93 93),Z473,Z473⟩,⟨Z1384,Z5499,Z1384,Z1384⟩,⟨(R u126 Z2394 126),(R Z5807 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z6761,Z3441,Z3441⟩⟩,⟨⟨(R Z703 u94 94),Z5037,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R Z5570 u93 93),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z5996,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3721,(R Z6993 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,(R Z7354 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5378,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R (R Z5654 u100 100) u107 107),Z1957,Z1957⟩,⟨(R u116 Z2911 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R Z7753 u28 28),(R u71 Z318 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5442,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨Z2245,Z5747,Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z6600,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z519,(R Z4982 u107 107),Z519,Z519⟩,⟨(R u84 Z1435 84),(R Z5517 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2448 u103 103) u107 107),Z5832,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3517,Z6814,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z5313 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,(R Z5586 u93 93),Z1715,Z1715⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6040,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3776,Z7061,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4354,(R Z7462 u80 80),(R u65 Z64 65)⟩,⟨Z1034,Z5394,Z1034,Z1034⟩,⟨(R u104 Z2071 104),(R (R Z5672 u100 100) u107 107),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5460,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2261 12),Z5771,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3318,Z6672,Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4998 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1554,(R (R Z5533 u93 93) u107 107),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z5858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z6860,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R Z5329 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),Z5602,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2771,Z6118,Z2771,Z2771⟩,⟨Z3825,(R Z7129 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5410,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u121 Z2126 121),(R Z5692 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z6468,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4949,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),(R Z5478 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,(R Z5789 u107 107),Z2334,Z2334⟩,⟨Z3372,Z6740,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),Z5018,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1600 u93 93),(R (R Z5553 u93 93) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5962,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z6894,Z3661,Z3661⟩⟩,⟨⟨Z884,Z5345,Z884,Z884⟩,⟨Z1833,(R Z5618 u107 107),Z1833,Z1833⟩,⟨Z2830,(R Z6176 u80 80),Z2830,Z2830⟩,⟨Z3861,(R Z7191 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4103,Z7258,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5365,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5642,Z1924,Z1924⟩,⟨Z2869,(R Z6256 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z272 u22 22),(R Z4500 u100 100),(R Z7733 u28 28),(R Z272 u22 22)⟩,⟨(R u71 Z1169 71),(R Z5430 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z5723 u107 107),Z2188,Z2188⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6546 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4970 u93 93) u107 107),Z485,Z485⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨Z2407,(R Z5813 u107 107),Z2407,Z2407⟩,⟨Z3447,(R Z6780 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z5041,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5574 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z6004,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7012,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4299,(R Z7407 u80 80),Z35⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5382 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 Z1965 104),(R Z5659 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6328 u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4633,Z7772,(R u71 Z324 71)⟩,⟨Z1217,(R Z5446 u100 100),Z1217,Z1217⟩,⟨(R u12 Z2249 12),(R Z5753 u107 107),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6618,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4986,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u30 Z1455 30),(R (R Z5521 u93 93) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2453 u103 103) u107 107),Z5836,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3545,Z6835,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z759 12),Z5317,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1729,(R Z5590 u100 100),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z6060,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3784,(R (R Z7072 u28 28) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4368,(R Z7471 u80 80),(R u65 Z68 65)⟩,⟨Z1049,Z5398,Z1049,Z1049⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5676 u100 100) u107 107),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2959 121),Z6418,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4937,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5466,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5776,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨Z609,Z5002,Z609,Z609⟩,⟨Z1571,(R Z5538 u93 93),Z1571,Z1571⟩,⟨(R u121 Z2538 121),Z5862,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z6868,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z827 1),(R Z5333 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,Z5606,Z1771,Z1771⟩,⟨(R u126 (R u86 Z2807 86) 126),Z6128,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,⟨Z3829,(R Z7134 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4425,Z7597,(R u12 Z156 12)⟩,⟨Z1129,Z5414,Z1129,Z1129⟩,⟨Z2145,(R Z5696 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3030 57),Z6484,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4953,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),Z5485,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2345,(R Z5793 u107 107),Z2345,Z2345⟩,⟨Z3380,Z6745,Z3380,Z3380⟩⟩,⟨⟨Z654,(R Z5022 u107 107),Z654,Z654⟩,⟨(R Z1605 u93 93),(R (R Z5557 u93 93) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2598 116),(R Z5972 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3672,Z6900,Z3672,Z3672⟩⟩,⟨⟨(R (R Z890 u20 20) u22 22),Z5349,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨Z1871,(R Z5622 u107 107),Z1871,Z1871⟩,⟨Z2837,Z6192,Z2837,Z2837⟩,⟨Z3866,(R Z7195 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u93 93),Z7274,(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5369,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5646,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2876 u103 103),Z6272,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u86 Z290 86),Z4535,(R Z7741 u28 28),(R u86 Z290 86)⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨(R Z3120 u128 128),(R Z6560 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4974 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,(R (R Z5509 u93 93) u100 100),Z1421,Z1421⟩,⟨Z2413,Z5817,Z2413,Z2413⟩,⟨Z3489,(R Z6786 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),Z5046,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5578 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6016,Z2665,Z2665⟩,⟨Z3756,Z7042,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4313 u93 93),(R Z7440 u80 80),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5386 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1975,(R Z5664 u100 100),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4650,Z7800,(R u71 Z330 71)⟩,⟨(R u86 Z1222 86),(R Z5450 u100 100),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2253,(R Z5757 u107 107),Z2253,Z2253⟩,⟨Z3255,Z6632,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z550 12),Z4990,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5525 u93 93) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5846,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,(R Z6842 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z771 12),Z5321,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1746,(R Z5594 u100 100),Z1746,Z1746⟩,⟨Z2749,Z6076,Z2749,Z2749⟩,⟨Z3801,(R Z7079 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4376 u93 93) u100 100),Z7531,Z87⟩,⟨(R u86 Z1103 86),Z5402,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2086 57),(R Z5681 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6434,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4941,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5470,Z1288,Z1288⟩,⟨(R (R Z2294 u76 76) u100 100),Z5781,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3333,(R Z6716 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z623,Z5008,Z623,Z623⟩,⟨Z1578,(R Z5543 u93 93),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z5868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6885,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R Z5337 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z5610,Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6138,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,Z7146,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4447,Z7608,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5418 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5700 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6500,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4958,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1364 u28 28),Z5491,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5797 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z6751,Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z5026 u107 107),Z663,Z663⟩,⟨Z1614,(R Z5562 u93 93),Z1614,Z1614⟩,⟨Z2626,Z5980,Z2626,Z2626⟩,⟨Z3707,(R Z6922 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u86 Z895 86),(R Z5353 u100 100),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1888,Z5629,Z1888,Z1888⟩,⟨Z2842,Z6202,Z2842,Z2842⟩,⟨Z3881,(R Z7217 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4057,(R Z7248 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5358 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1905,Z5634,Z1905,Z1905⟩,⟨Z2853,Z6224,Z2853,Z2853⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4465,(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5423 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,(R Z5706 u100 100),Z2175,Z2175⟩,⟨(R u121 Z3057 121),Z6524,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z459,Z4963,Z459,Z459⟩,⟨Z1375,Z5496,Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z5804 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z6757,Z3427,Z3427⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5034,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5567 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R Z5990 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z6939 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4271,(R Z7300 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),Z5375,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1953 104),Z5651,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6304 u80 80),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4600 u107 107),(R Z7748 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5439,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2242,Z5743,Z2242,Z2242⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4979 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1429 84),(R Z5514 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,Z5828,Z2431,Z2431⟩,⟨Z3501,(R Z6808 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z5052,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5583 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6030,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3762,Z7050,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4324 u100 100),(R (R Z7450 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5391,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1996 7),(R Z5669 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6386,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4692,Z7829,(R u7 Z337 7)⟩,⟨Z1228,(R Z5455 u107 107),Z1228,Z1228⟩,⟨(R u12 Z2258 12),Z5766,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3260 u128 128),Z6652,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4995 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5530 u93 93) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5854,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3575,Z6849,Z3575,Z3575⟩⟩,⟨⟨Z782,Z5326,Z782,Z782⟩,⟨(R Z1759 u100 100),(R Z5599 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2767,Z6104,Z2767,Z2767⟩,⟨Z3818,(R Z7118 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4399 u93 93),(R Z7588 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1118 86),Z5407,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2115 121),(R Z5687 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4946,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5475 u107 107),Z1317,Z1317⟩,⟨(R (R Z2318 u46 46) u61 61),Z5786,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z6733 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),Z5015,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1589,(R Z5550 u93 93),Z1589,Z1589⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3653,Z6890,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z856 65),Z5342,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5615,Z1820,Z1820⟩,⟨Z2827,Z6160,Z2827,Z2827⟩,⟨Z3858,Z7169,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R Z7254 u28 28),(R u1 Z16 1)⟩,⟨Z910,(R Z5362 u100 100),Z910,Z910⟩,⟨(R Z1921 u103 103),Z5639,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2862,Z6244,Z2862,Z2862⟩⟩,⟨⟨(R Z268 u22 22),(R Z4486 u100 100),Z7704,(R Z268 u22 22)⟩,⟨(R u71 Z1163 71),(R Z5427 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z5716,Z2185,Z2185⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6540 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4967 u93 93) u100 100),Z476,Z476⟩,⟨Z1386,Z5502,Z1386,Z1386⟩,⟨Z2401,(R Z5810 u107 107),Z2401,Z2401⟩,⟨Z3443,(R Z6764 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5038,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5571 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z5998,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3722,(R Z6994 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R Z7355 u28 28),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5379,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 Z1961 104),(R Z5655 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2914 104),(R Z6316 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z319 71),Z4630,(R Z7763 u28 28),(R u71 Z319 71)⟩,⟨(R u86 Z1210 86),(R Z5443 u100 100),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u12 Z2246 12),Z5749,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6602,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4983,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1438 84),(R Z5518 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5833,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z5314,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5587 u100 100),Z1723,Z1723⟩,⟨Z2719,(R Z6044 u80 80),Z2719,Z2719⟩,⟨Z3778,(R Z7068 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4355,(R Z7464 u80 80),(R u65 Z65 65)⟩,⟨(R Z1044 u22 22),Z5395,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2072 104),(R (R Z5673 u100 100) u107 107),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2956 121),(R Z6410 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4703,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5461,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z5772,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3319,Z6690,Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4999 u100 100),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1557,(R Z5534 u93 93),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z5859,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3602,Z6862,Z3602,Z3602⟩⟩,⟨⟨(R u1 Z819 1),(R Z5330 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u126 Z2800 126),Z6120,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3826,(R Z7130 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4418 u93 93),(R Z7593 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5411,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 Z2128 121),(R Z5693 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z6472,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u94 94),(R Z5479 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,(R Z5790 u107 107),Z2336,Z2336⟩,⟨Z3373,Z6741,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),Z5019,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1601 u93 93),(R (R Z5554 u93 93) u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5964,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z6895,Z3663,Z3663⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5346,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5619 u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2833,Z6180,Z2833,Z2833⟩,⟨Z3862,(R (R Z7192 u28 28) u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4105,Z7261,(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z5366,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z5643,Z1931,Z1931⟩,⟨(R Z2872 u103 103),Z6260,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4506 u100 100),(R Z7734 u28 28),(R u86 Z287 86)⟩,⟨(R u71 Z1171 71),(R Z5431 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2193,Z5728,Z2193,Z2193⟩,⟨(R u116 Z3105 116),(R Z6548 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z486,(R Z4971 u93 93),Z486,Z486⟩,⟨Z1391,Z5506,Z1391,Z1391⟩,⟨Z2409,(R Z5814 u107 107),Z2409,Z2409⟩,⟨Z3469,(R Z6782 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z5042,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5575 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6006,Z2651,Z2651⟩,⟨Z3738,(R Z7038 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4300,(R (R Z7413 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5383 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1966 104),(R Z5661 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),(R Z6336 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4636,Z7778,(R u71 Z325 71)⟩,⟨(R u86 (R u84 Z1219 84) 86),(R Z5447 u100 100),(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨Z2250,(R Z5754 u107 107),Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),Z6620,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4987,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R (R Z5522 u93 93) u100 100),Z1461,Z1461⟩,⟨Z2454,Z5837,Z2454,Z2454⟩,⟨Z3546,(R Z6839 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z764 12),(R Z5318 u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1734,(R Z5591 u100 100),Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3786,(R Z7074 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4369 u93 93),(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),Z5399,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5678 u100 100) u107 107),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2960 121),Z6420,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4938 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5777,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩,⟨⟨Z615,Z5004,Z615,Z615⟩,⟨Z1572,(R Z5539 u93 93),Z1572,Z1572⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z6878,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5334 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z5607,Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R Z6130 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3830,(R Z7136 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4429,Z7601,(R u12 Z159 12)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5697 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6492,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4954 u100 100),Z440,Z440⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2346,(R Z5794 u107 107),Z2346,Z2346⟩,⟨Z3382,Z6748,Z3382,Z3382⟩⟩,⟨⟨(R u30 Z655 30),(R Z5023 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1606,(R (R Z5558 u93 93) u107 107),Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z5974,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3674,(R Z6907 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5350,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1876,(R Z5623 u107 107),Z1876,Z1876⟩,⟨Z2838,(R Z6194 u28 28),Z2838,Z2838⟩,⟨Z3868,(R Z7198 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4263,Z7275,(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z5370,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5647,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2877 u103 103),Z6284,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z291,Z4562,(R Z7742 u28 28),Z291⟩,⟨Z1177,Z5435,Z1177,Z1177⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4975 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5510 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2418,Z5818,Z2418,Z2418⟩,⟨Z3491,(R Z6787 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),Z5047,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5579 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6018,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3758,(R Z7043 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4315 u93 93),(R (R Z7444 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5387 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5665 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4654,Z7802,(R (R u71 Z333 71) u103 103)⟩,⟨(R u86 Z1223 86),(R Z5451 u100 100),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2254,(R Z5758 u107 107),Z2254,Z2254⟩,⟨Z3256,Z6638,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z551 12),(R Z4991 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5526 u93 93) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5848,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3564,(R Z6844 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z774,Z5322,Z774,Z774⟩,⟨Z1755,(R Z5595 u100 100),Z1755,Z1755⟩,⟨Z2757,Z6080,Z2757,Z2757⟩,⟨Z3803,(R Z7085 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R Z4383 u93 93),Z7535,Z88⟩,⟨(R u86 Z1105 86),Z5403,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2089 57),(R Z5682 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6440,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4942,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u30 Z1293 30),Z5471,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2295,Z5782,Z2295,Z2295⟩,⟨Z3335,(R Z6721 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z625,Z5009,Z625,Z625⟩,⟨Z1579,(R Z5544 u93 93),Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z5869,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z6886 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z5338 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5611,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6142,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,⟨Z3837,Z7148,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4451,Z7614,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z5701 u100 100),Z2164,Z2164⟩,⟨(R u121 Z3045 121),Z6502,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4959,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1365 u28 28),Z5492,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2382 126),(R Z5799 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z6753,Z3388,Z3388⟩⟩,⟨⟨(R u30 Z664 30),(R Z5027 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z5563 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2631,Z5982,Z2631,Z2631⟩,⟨Z3708,Z6924,Z3708,Z3708⟩⟩,⟨⟨Z899,(R (R Z5354 u100 100) u107 107),Z899,Z899⟩,⟨Z1893,Z5630,Z1893,Z1893⟩,⟨Z2848,Z6204,Z2848,Z2848⟩,⟨Z3882,Z7219,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4065 u93 93),(R Z7249 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z5359 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1914,Z5636,Z1914,Z1914⟩,⟨Z2855,Z6232,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4467,(R Z7693 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5424 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,(R Z5707 u100 100),Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z465,Z4964,Z465,Z465⟩,⟨Z1378,Z5497,Z1378,Z1378⟩,⟨(R u126 Z2391 126),(R Z5805 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z6758,Z3428,Z3428⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5035,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5568 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2640 116),(R Z5992 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3718,(R Z6942 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4277 u107 107),(R Z7303 u80 80),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5376,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1954 104),Z5652,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6308 u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4603 u107 107),(R Z7750 u28 28),(R u7 Z314 7)⟩,⟨(R Z1206 u22 22),Z5440,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2243,Z5744,Z2243,Z2243⟩,⟨(R u126 Z3204 126),Z6586,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4980,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u84 Z1431 84),(R Z5515 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2437,Z5829,Z2437,Z2437⟩,⟨Z3503,Z6810,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z5053,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5584 u93 93),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6032,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3763,(R Z7058 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4351,(R (R Z7452 u28 28) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5392,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),(R Z5670 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6400,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4695,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2259,Z5767,Z2259,Z2259⟩,⟨(R Z3261 u128 128),Z6658,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4996 u100 100),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z5531 u93 93) u100 100),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2507,Z5856,Z2507,Z2507⟩,⟨Z3578,Z6852,Z3578,Z3578⟩⟩,⟨⟨Z811,(R Z5327 u93 93),Z811,Z811⟩,⟨(R Z1760 u100 100),Z5600,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2769,Z6108,Z2769,Z2769⟩,⟨Z3823,Z7120,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4403 u93 93),(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1121 86),Z5408,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2117 121),(R Z5689 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4947,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5476 u107 107),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z5787,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩,⟨⟨Z647,Z5016,Z647,Z647⟩,⟨Z1597,(R (R Z5551 u93 93) u107 107),Z1597,Z1597⟩,⟨Z2570,Z5958,Z2570,Z2570⟩,⟨Z3656,(R Z6891 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z859,(R Z5343 u107 107),Z859,Z859⟩,⟨Z1822,Z5616,Z1822,Z1822⟩,⟨Z2828,Z6168,Z2828,Z2828⟩,⟨Z3859,Z7180,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R Z7256 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z5363,Z917,Z917⟩,⟨Z1922,Z5640,Z1922,Z1922⟩,⟨Z2864,Z6248,Z2864,Z2864⟩⟩,⟨⟨Z269,(R Z4492 u100 100),Z7708,Z269⟩,⟨(R u71 Z1165 71),(R Z5428 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,(R Z5719 u107 107),Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z483,(R Z4968 u93 93),Z483,Z483⟩,⟨Z1388,Z5503,Z1388,Z1388⟩,⟨Z2402,(R Z5811 u107 107),Z2402,Z2402⟩,⟨Z3445,(R Z6769 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5572 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6000,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,(R Z6997 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4295,(R Z7358 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5380,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1962 104),(R Z5657 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6320 u80 80),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4631,(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨(R u86 Z1212 86),(R Z5444 u100 100),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2247,Z5751,Z2247,Z2247⟩,⟨Z3211,Z6604,Z3211,Z3211⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4984,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1443 u76 76),(R Z5519 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2451 u103 103),Z5834,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3521,(R Z6829 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z5315 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5588 u100 100),Z1724,Z1724⟩,⟨Z2735,Z6052,Z2735,Z2735⟩,⟨Z3780,(R Z7069 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R Z7465 u80 80),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),Z5396,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2076 104),(R (R Z5674 u100 100) u107 107),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2957 121),(R Z6412 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4706,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z5773,Z2280,Z2280⟩,⟨Z3320,Z6698,Z3320,Z3320⟩⟩,⟨⟨Z599,(R Z5000 u100 100),Z599,Z599⟩,⟨Z1560,(R Z5535 u93 93),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z5860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z6865,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5331 u93 93) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z5604,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2803 126),Z6124,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3827,(R Z7131 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,(R Z4420 u93 93),(R Z7594 u28 28),Z141⟩,⟨(R (R u86 Z1127 86) u94 94),Z5412,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2131 u107 107),(R Z5694 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3022 57),Z6478,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4951,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5480 u107 107),Z1338,Z1338⟩,⟨Z2342,(R Z5791 u107 107),Z2342,Z2342⟩,⟨Z3375,Z6742,Z3375,Z3375⟩⟩,⟨⟨Z652,Z5020,Z652,Z652⟩,⟨(R Z1602 u93 93),(R (R Z5555 u93 93) u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5968,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z6897,Z3670,Z3670⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5347,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5620 u107 107),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2834,Z6184,Z2834,Z2834⟩,⟨Z3863,(R Z7193 u80 80),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,Z7266,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z5367,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5644,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2874 u103 103),Z6264,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z288,(R Z4510 u100 100),(R Z7737 u28 28),Z288⟩,⟨(R u71 Z1172 71),Z5432,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5730,Z2194,Z2194⟩,⟨(R u116 Z3106 116),(R Z6554 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4972 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1392,Z5507,Z1392,Z1392⟩,⟨Z2411,(R Z5815 u107 107),Z2411,Z2411⟩,⟨Z3472,(R (R Z6783 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z5043,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5576 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6008,Z2656,Z2656⟩,⟨Z3739,Z7039,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R Z7415 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5384 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,(R Z5662 u100 100),Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R Z6340 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4646,Z7793,(R u71 Z327 71)⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z5448 u100 100),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨(R u12 Z2251 12),(R Z5755 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6626,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4988,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1464,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1464,Z1464⟩,⟨Z2461,Z5841,Z2461,Z2461⟩,⟨Z3547,(R Z6840 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z765 12),Z5319,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1743,(R Z5592 u100 100),Z1743,Z1743⟩,⟨(R (R Z2744 u54 54) u61 61),Z6068,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3787,(R Z7075 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4371 u93 93),Z7513,(R u65 Z70 65)⟩,⟨(R u86 Z1056 86),Z5400,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z5679 u100 100) u107 107),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2961 121),Z6424,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4939,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5779,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩,⟨⟨Z618,Z5006,Z618,Z618⟩,⟨Z1574,(R Z5540 u93 93),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z5865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6880,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z5335 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5608 u107 107),Z1787,Z1787⟩,⟨(R u126 Z2812 126),(R Z6132 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3831,Z7137,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4437,Z7604,(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z5416,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z6494 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4956,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1358,Z5487,Z1358,Z1358⟩,⟨Z2347,(R Z5795 u107 107),Z2347,Z2347⟩,⟨Z3384,(R Z6749 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z5024 u107 107),Z657,Z657⟩,⟨(R u30 Z1608 30),(R Z5560 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3675,Z6909,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z892 84),Z5351,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z5624 u107 107),Z1879,Z1879⟩,⟨Z2839,(R Z6196 u28 28),Z2839,Z2839⟩,⟨Z3875,Z7207,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4266 u100 100),Z7277,(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5371,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5648,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2878,Z6292,Z2878,Z2878⟩⟩,⟨⟨(R u86 Z292 86),Z4571,(R Z7744 u28 28),(R u86 Z292 86)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨Z2212,Z5739,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4976 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,(R Z5511 u93 93),Z1424,Z1424⟩,⟨Z2425,Z5821,Z2425,Z2425⟩,⟨Z3495,(R Z6789 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5580 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6020,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3759,Z7045,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4316 u93 93),(R (R Z7445 u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5388 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),(R Z5666 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6370,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,Z4655,Z7812,Z334⟩,⟨(R u86 Z1224 86),(R Z5452 u100 100),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u12 Z2255 12),(R Z5759 u107 107),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3257,Z6640,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z553 12),(R Z4992 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5527 u93 93) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2482 104),Z5850,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3570,(R Z6845 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z775 12),Z5323,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1756,(R Z5596 u100 100),Z1756,Z1756⟩,⟨Z2758,Z6086,Z2758,Z2758⟩,⟨Z3805,(R Z7097 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4390 u93 93),Z7538,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1108 86),Z5404,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2095 57),(R Z5683 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4943 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5472,Z1296,Z1296⟩,⟨Z2310,Z5783,Z2310,Z2310⟩,⟨Z3337,Z6727,Z3337,Z3337⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨Z1585,(R Z5547 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2550 121),Z5871,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z6887,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R Z5339 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5612,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6144,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,⟨Z3839,Z7151,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4453,Z7629,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5420 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z5702 u100 100),Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z6508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4960,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R u126 Z2384 126),(R Z5800 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z6754 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u30 Z666 30),Z5030,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1637,(R Z5564 u93 93),Z1637,Z1637⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3710,Z6925,Z3710,Z3710⟩⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z5355 u100 100),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1894,Z5631,Z1894,Z1894⟩,⟨Z2850,Z6208,Z2850,Z2850⟩,⟨Z3883,Z7223,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4068 u93 93),(R Z7250 u28 28),(R u1 Z13 1)⟩,⟨(R u86 Z907 86),(R Z5360 u100 100),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1919 u103 103),Z5637,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2856,(R Z6236 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4468,Z7697,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5425 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z5713,Z2180,Z2180⟩,⟨(R Z3069 u107 107),(R Z6536 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨Z1379,Z5498,Z1379,Z1379⟩,⟨(R u126 Z2393 126),(R Z5806 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,Z6760,Z3437,Z3437⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5036,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5569 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z5994,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3719,(R Z6961 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4288,(R Z7322 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z5377,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1956,(R Z5653 u100 100),Z1956,Z1956⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z6310 u28 28) u80 80),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4610 u107 107),(R Z7751 u28 28),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5441,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2244,Z5746,Z2244,Z2244⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4981,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1433,(R Z5516 u93 93),Z1433,Z1433⟩,⟨Z2443,Z5831,Z2443,Z2443⟩,⟨Z3505,Z6811,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z5055,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5585 u93 93),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6036,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3775,Z7060,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4353,(R Z7457 u80 80),(R u65 Z63 65)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨(R u104 Z2070 104),(R Z5671 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4699,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5459,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2260 12),Z5770,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z564 12),(R Z4997 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1553,(R Z5532 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z5857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6859,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5328 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),Z5601,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2770,(R Z6112 u80 80),Z2770,Z2770⟩,⟨Z3824,(R Z7128 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4415 u93 93),(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5409,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u121 Z2119 121),(R Z5691 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6464,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4948,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5477 u107 107),Z1328,Z1328⟩,⟨(R (R Z2320 u46 46) u61 61),Z5788,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z6738 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z649 u93 93),Z5017,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1598,(R (R Z5552 u93 93) u107 107),Z1598,Z1598⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5960,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z6892,Z3658,Z3658⟩⟩,⟨⟨Z864,Z5344,Z864,Z864⟩,⟨Z1827,(R Z5617 u107 107),Z1827,Z1827⟩,⟨Z2829,Z6172,Z2829,Z2829⟩,⟨Z3860,(R Z7188 u80 80),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,Z7257,(R u1 Z18 1)⟩,⟨Z932,(R Z5364 u107 107),Z932,Z932⟩,⟨(R Z1923 u103 103),Z5641,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2866,Z6252,Z2866,Z2866⟩⟩,⟨⟨(R Z270 u22 22),(R Z4495 u100 100),Z7729,(R Z270 u22 22)⟩,⟨(R u71 Z1167 71),(R Z5429 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z5721 u107 107),Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6544 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4969 u93 93),Z484,Z484⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨Z2404,(R Z5812 u107 107),Z2404,Z2404⟩,⟨Z3446,(R Z6779 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R Z5573 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),Z6002,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3735,Z7005,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,Z7394,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5381,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u104 Z1963 104),(R Z5658 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2920 104),(R Z6324 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4632,Z7769,(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),(R (R Z5445 u100 100) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2248,Z5752,Z2248,Z2248⟩,⟨Z3231,Z6614,Z3231,Z3231⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4985,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u30 Z1450 30),(R Z5520 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2452 u103 103) u107 107),Z5835,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3524,Z6830,Z3524,Z3524⟩⟩,⟨⟨(R Z754 u80 80),Z5316,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1726,(R (R Z5589 u100 100) u107 107),Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),Z6056,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3782,(R Z7071 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4367,(R Z7470 u80 80),(R u65 Z67 65)⟩,⟨(R Z1047 u22 22),Z5397,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5675 u100 100) u107 107),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2958 121),Z6416,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4707,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1270 121),(R Z5464 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5775,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩,⟨⟨Z606,(R Z5001 u100 100),Z606,Z606⟩,⟨Z1566,(R Z5537 u93 93),Z1566,Z1566⟩,⟨(R u57 Z2524 57),Z5861,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,Z6866,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),(R Z5332 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u126 Z2806 126),Z6126,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3828,(R Z7133 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4422 u100 100),(R Z7596 u28 28),(R u12 Z152 12)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5413,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2136,(R Z5695 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6480,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4952 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),Z5484,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,(R Z5792 u107 107),Z2344,Z2344⟩,⟨Z3378,Z6744,Z3378,Z3378⟩⟩,⟨⟨Z653,(R Z5021 u107 107),Z653,Z653⟩,⟨(R Z1603 u93 93),(R (R Z5556 u93 93) u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2589 116),(R Z5970 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3671,Z6898,Z3671,Z3671⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5348,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5621 u107 107),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2836,Z6188,Z2836,Z2836⟩,⟨Z3864,(R Z7194 u80 80),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4259 u93 93),Z7269,(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5368,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5645,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2875 u103 103),Z6268,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u86 Z289 86),Z4526,(R Z7740 u28 28),(R u86 Z289 86)⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5731,Z2196,Z2196⟩,⟨(R u116 Z3117 116),(R Z6556 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4973 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨Z2412,(R Z5816 u107 107),Z2412,Z2412⟩,⟨Z3488,(R Z6784 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),Z5044,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5577 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6014,Z2658,Z2658⟩,⟨Z3754,Z7040,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R Z7436 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R Z5385 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1969,(R (R Z5663 u100 100) u107 107),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6348 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4648,Z7799,(R u71 Z328 71)⟩,⟨(R u86 (R u84 Z1221 84) 86),(R Z5449 u100 100),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨(R u12 Z2252 12),(R Z5756 u107 107),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3254,Z6628,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z548 12),Z4989,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1473 u61 61),(R (R Z5524 u93 93) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5842,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3548,(R Z6841 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z770 12),Z5320,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1744,(R Z5593 u100 100),Z1744,Z1744⟩,⟨Z2748,Z6070,Z2748,Z2748⟩,⟨Z3789,(R Z7078 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4374 u93 93) u100 100),(R Z7527 u28 28),(R u65 Z71 65)⟩,⟨(R Z1075 u93 93),Z5401,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,(R Z5680 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4940 u100 100),Z387,Z387⟩,⟨(R Z1282 u93 93),Z5469,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5780,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3328,Z6715,Z3328,Z3328⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨Z1577,(R (R Z5542 u93 93) u107 107),Z1577,Z1577⟩,⟨(R u121 Z2544 121),Z5866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3641,Z6884,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),(R Z5336 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6136,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,⟨Z3833,Z7145,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4445,Z7605,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1137 7),Z5417,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5699 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4957 u107 107),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1363 u28 28),Z5490,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5796 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z6750,Z3385,Z3385⟩⟩,⟨⟨(R u30 Z658 30),(R Z5025 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1609 30),(R Z5561 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3677,Z6913,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z894 84),(R Z5352 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,Z5626,Z1885,Z1885⟩,⟨Z2840,Z6200,Z2840,Z2840⟩,⟨Z3880,Z7211,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4267 u100 100),(R (R Z7297 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z969,Z5372,Z969,Z969⟩,⟨(R u104 Z1951 104),Z5649,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6296 u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4590 u107 107),(R Z7745 u28 28),(R u86 Z293 86)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5437,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2213,Z5741,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4977 u93 93),Z493,Z493⟩,⟨(R u84 Z1425 84),(R (R Z5512 u93 93) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2427,Z5826,Z2427,Z2427⟩,⟨Z3498,(R Z6790 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z5050,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5581 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6026,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3760,Z7046,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R (R Z7446 u28 28) u80 80),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5389 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1993 7),(R Z5667 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6374,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4666,Z7814,(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R Z5453 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,(R Z5760 u107 107),Z2256,Z2256⟩,⟨(R Z3258 u128 128),Z6642,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4993 u100 100) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5528 u93 93) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2485 104),Z5852,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3572,(R Z6847 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z776 12),Z5324,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,(R Z5597 u100 100),Z1757,Z1757⟩,⟨Z2761,Z6092,Z2761,Z2761⟩,⟨Z3806,Z7099,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1112 86),Z5405,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u57 Z2097 57),(R Z5685 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6452,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4944,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1305 30),(R Z5473 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2313,Z5784,Z2313,Z2313⟩,⟨Z3339,Z6731,Z3339,Z3339⟩⟩,⟨⟨Z632,Z5011,Z632,Z632⟩,⟨Z1586,(R Z5548 u93 93),Z1586,Z1586⟩,⟨(R u121 Z2551 121),Z5872,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R Z5340 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5613,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2825,Z6148,Z2825,Z2825⟩,⟨Z3840,Z7154,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4455,Z7656,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5421 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5703 u100 100),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z6512,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4961,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨(R u126 Z2386 126),(R Z5802 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z6755,Z3412,Z3412⟩⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5565 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2634 u52 52),Z5986,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R (R Z6936 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z5356 u100 100),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1897,Z5632,Z1897,Z1897⟩,⟨Z2851,Z6212,Z2851,Z2851⟩,⟨Z3884,Z7240,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36089 ok36089)
