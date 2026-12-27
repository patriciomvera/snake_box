import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s24427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633913990591875072044) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 9150612001129799385178) (lf 129205167038635) (lf 129205167038635)) (lf 1098999269653250196) (lf 3260675)) (node (node (lf 401441) (lf 8043699249423435006004) (lf 401441) (lf 401441)) (node (lf 1098979476296319140) (lf 1103509463061299236) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6913040483) (lf 3359083)) (node (node (lf 2214797321) (lf 8412724203990356328502) (lf 2214797321) (lf 2214797321)) (node (lf 8338874188302428700867) (lf 5534689831825006821388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1925227) (lf 125353386082368)) (node (node (lf 1351717) (lf 1117012562409111616) (lf 1351717) (lf 1351717)) (lf 44535388921869) (lf 679987) (lf 963853888912883736))) (node (node (node (lf 1597603) (lf 8265096202707324796972) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1103472077786349576) (lf 95119232770189) (lf 95119232770189)) (lf 8120967193) (lf 3244315)) (node (node (lf 1220629) (lf 8486466143189543338036) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 1103496269726875696) (lf 101717107974297) (lf 101717107974297)) (lf 1603338648727339044) (lf 3375481)) (node (node (lf 155035032051730) (lf 1053944574500143162) (lf 155035032051730) (lf 155035032051730)) (node (lf 15369543813) (lf 6051207673089068548108) (lf 15369543813) (lf 15369543813)) (lf 16175177933) (lf 1035945571099918422)) (node (node (lf 99517413499013) (lf 8265096220299510841420) (lf 99517413499013) (lf 99517413499013)) (lf 8707854107422429315212) (lf 2007221) (lf 8412670144302153367576))) (node (node (node (lf 11074183301) (lf 9150666019036560490540) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 1103464382010146836) (lf 12819226795) (lf 12819226795)) (lf 1810651) (lf 3195205)) (node (node (lf 117110136316053) (lf 8634103146174271488052) (lf 117110136316053) (lf 117110136316053)) (node (lf 532539) (lf 1103509465343000646) (lf 532539) (lf 532539)) (lf 131407277777063) (lf 1026904286984699928)) (node (node (lf 14832377997) (lf 8486529196882861523002) (lf 14832377997) (lf 14832377997)) (node (lf 14027382981) (lf 8781370837496880168982) (lf 14027382981) (lf 14027382981)) (lf 16175194319) (lf 774702703086764056)) (node (node (lf 12416508069) (lf 8855401042256591503444) (lf 12416508069) (lf 12416508069)) (lf 132505178595533) (lf 16577781943) (lf 8634085116382599184408))) (node (node (node (lf 13758734477) (lf 8486340042399976734772) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 1103489670912180246) (lf 3959873587) (lf 3959873587)) (lf 1794263) (lf 3277145)) (node (node (lf 118209782145171) (lf 1026920777310011446) (lf 118209782145171) (lf 118209782145171)) (node (lf 860289795624386718) (lf 6493929528659879837704) (lf 860289795624386718) (lf 860289795624386718)) (lf 15638257893) (lf 1026919680147488820)) (node (node (lf 1318945) (lf 1035944469373550656) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 1657386792662138928) (lf 8486313005409049673752)) (node (node (lf 15637881009) (lf 8265123247394833252438) (lf 15637881009) (lf 15637881009)) (lf 14295916691) (lf 2105591) (lf 8264952087519248678956)))) (node (node (node (node (lf 548883) (lf 963864884029161516) (lf 548883) (lf 548883)) (node (lf 1053937981860438178) (lf 8855473106447699329120) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430134423) (lf 3211529)) (node (node (lf 1543675923) (lf 9150503893848021368884) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1103486373450989606) (lf 1499191) (lf 1499191)) (lf 15772459235) (lf 3506539)) (node (node (lf 88520954929289) (lf 8855464076158700388406) (lf 88520954929289) (lf 88520954929289)) (node (lf 11953868503918561476612) (lf 6124985642184786214924) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1630361895557480490) (lf 136348502523968)) (node (node (lf 11611185315) (lf 1080987063388209216) (lf 11611185315) (lf 11611185315)) (lf 114912724082885) (lf 2007251) (lf 1053925882802470936))) (node (node (node (lf 4630585349) (lf 8265105209906579554348) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 134702523547656) (lf 130304007577741) (lf 130304007577741)) (lf 1549304248956256280) (lf 3211559)) (node (node (lf 10182981059645083369476) (lf 8265123228703135580212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622745) (lf 134703329247300) (lf 12416622745) (lf 12416622745)) (lf 130307497435301) (lf 3473785)) (node (node (lf 10671579283) (lf 7896161328929044070458) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 828753600296828940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906480301) (lf 1117012563415990362)) (node (node (lf 161631833481250) (lf 8486529206778466173004) (lf 161631833481250) (lf 161631833481250)) (lf 1712335) (lf 8121147447) (lf 9150539907251877609496))) (node (node (node (lf 1122439) (lf 8043600170231632674868) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 1103478675661520916) (lf 16040583343) (lf 16040583343)) (lf 14832804045) (lf 3211591)) (node (node (lf 117110136283269) (lf 8855473082258443518004) (lf 117110136283269) (lf 117110136283269)) (node (lf 532525) (lf 1103509466014089296) (lf 532525) (lf 532525)) (lf 8781695141208057757862) (lf 1116976279532273688)) (node (node (lf 120957017735308) (lf 8855491099955487916090) (lf 120957017735308) (lf 120957017735308)) (node (lf 14027382921) (lf 6494019608349008805910) (lf 14027382921) (lf 14027382921)) (lf 131407411994799) (lf 8486276976612030644248)) (node (node (lf 11879637129) (lf 8412724220483030745172) (lf 11879637129) (lf 11879637129)) (lf 16174948557) (lf 1153058410315284712) (lf 8855464059666025971736))) (node (node (node (lf 1695879) (lf 918833285130879028) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 1103478676466827296) (lf 12550840499) (lf 12550840499)) (lf 1761439) (lf 3473755)) (node (node (lf 7896026205551489900678) (lf 8265096208204882935862) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4765294659) (lf 828747002958528520) (lf 4765294659) (lf 4765294659)) (lf 16712016103) (lf 100064618348598)) (node (node (lf 123156108132504) (lf 981902372551442496) (lf 123156108132504) (lf 123156108132504)) (node (lf 129206509478091) (lf 936849888703545382) (lf 129206509478091) (lf 129206509478091)) (lf 132507191877809) (lf 819738699360550936)) (node (node (lf 1044936280432230564) (lf 8486511197877514797142) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14698569923) (lf 16577847487) (lf 8855247897879028072492)))) (node (node (node (node (lf 1204357) (lf 1035922479140831276) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (lf 8120885333) (lf 3195157)) (node (node (lf 10403094675) (lf 8412670159695316156468) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1103512761730449446) (lf 105015777091735) (lf 105015777091735)) (lf 15504007363) (lf 3441009)) (node (node (lf 101715631349897) (lf 9150639002936354357302) (lf 101715631349897) (lf 101715631349897)) (node (lf 15369543875) (lf 7010429357724455305228) (lf 15369543875) (lf 15369543875)) (lf 1071986469458493610) (lf 1008922873824018516)) (node (node (lf 125905692565667) (lf 1080989262411497536) (lf 125905692565667) (lf 125905692565667)) (lf 114912724033677) (lf 2023603) (lf 7896125281440327368728))) (node (node (node (lf 4630814725) (lf 8412724198492798189612) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 1103496267042521096) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 190221619118106) (lf 3326247)) (node (node (lf 12147925139) (lf 8855419039062914973748) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 134705745166440) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 3383707)) (node (node (lf 14698373275) (lf 8043744288718243676218) (lf 14698373275) (lf 14698373275)) (node (lf 179227241136199) (lf 828744804740546580) (lf 179227241136199) (lf 179227241136199)) (lf 1648379043718709350) (lf 1035953267681312868)) (node (node (lf 12282290339) (lf 9150621000632472748108) (lf 12282290339) (lf 12282290339)) (lf 16040714443) (lf 2040055) (lf 8486466127796380549144))) (node (node (node (lf 1122313) (lf 8633895980591412068404) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 1103496267847827476) (lf 11879702701) (lf 11879702701)) (lf 15101288655) (lf 3162443)) (node (node (lf 1252047977019793426) (lf 9150666023434607001652) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 174826577150006) (lf 6051162634893771505672) (lf 174826577150006) (lf 174826577150006)) (lf 1908841) (lf 963864887317676076)) (node (node (lf 10805829783) (lf 963882476215304256) (lf 10805829783) (lf 10805829783)) (node (lf 15637979273) (lf 828750302701420570) (lf 15637979273) (lf 15637979273)) (lf 16040911023) (lf 6862999526919656341528)) (node (node (lf 15637733513) (lf 9150593983432754987092) (lf 15637733513) (lf 15637733513)) (lf 1728595) (lf 1153058410180968632) (lf 9150638986443679940632))) (node (node (node (lf 113261375897734) (lf 1008905279020466228) (lf 113261375897734) (lf 113261375897734)) (node (lf 12282388643) (lf 1103492970118201376) (lf 12282388643) (lf 12282388643)) (lf 15101305041) (lf 3375461)) (node (node (lf 13745439023113) (lf 8043744286519220420662) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (lf 16175145189) (lf 1116992772206690358)) (node (node (lf 11208532131) (lf 1053959967663112256) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 936849889374634032) (lf 129207314800843) (lf 129207314800843)) (lf 141303419117745) (lf 8633895965198249279512)) (node (node (lf 1044936280432214152) (lf 8855464093750886432854) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 5704933397) (lf 2105593) (lf 7896026213243641315372)))) (node (node (node (node (lf 1335431) (lf 7896125292435443646508) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1103458883646619656) (lf 26941055082509) (lf 26941055082509)) (lf 8120885273) (lf 3277079)) (node (node (lf 12013723795) (lf 9150539922645040398388) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 134702523875376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8634112179769926238370) (lf 3391859)) (node (node (lf 828746454143238280) (lf 981886979388473402) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369609413) (lf 7674512144379207122956) (lf 15369609413) (lf 15369609413)) (lf 15906726117) (lf 1117009264881107028)) (node (node (lf 15369347237) (lf 1117019159478976576) (lf 15369347237) (lf 15369347237)) (lf 8707854109071898132676) (lf 1108019663920054450) (lf 9150503878454858579992))) (node (node (node (lf 13221568645) (lf 9150611975841031946284) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 1103475376589717516) (lf 11879702695) (lf 11879702695)) (lf 14698569883) (lf 3244351)) (node (node (lf 12147957909) (lf 8634085131775761973300) (lf 12147957909) (lf 12147957909)) (node (lf 104466155454618) (lf 1103509464806129726) (lf 104466155454618) (lf 104466155454618)) (lf 61029942616103) (lf 83571943931928)) (node (node (lf 10403094669) (lf 8265123232001670463546) (lf 10403094669) (lf 10403094669)) (node (lf 15503843527) (lf 828759098391920660) (lf 15503843527) (lf 15503843527)) (lf 132507192090799) (lf 1117019160485757030)) (node (node (lf 15503646887) (lf 8265105231896812109908) (lf 15503646887) (lf 15503646887)) (lf 1712209) (lf 2023655) (lf 8265123213309972791320))) (node (node (node (lf 1155085) (lf 7896044232040197341236) (lf 1155085) (lf 1155085)) (node (lf 131953275027628) (lf 1103472078725873686) (lf 131953275027628) (lf 131953275027628)) (lf 1843415) (lf 3457357)) (node (node (lf 100615985504407) (lf 918834384642506806) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 6124985639985762959368) (lf 12819325103) (lf 12819325103)) (lf 66528037642341) (lf 98965106720820)) (node (node (lf 1302683) (lf 963886874261880896) (lf 1302683) (lf 1302683)) (node (lf 1044949476048404616) (lf 855785095008075808) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 62129856913457) (lf 7896017195049270280216)) (node (node (lf 12416491657) (lf 8855473099850629562452) (lf 12416491657) (lf 12416491657)) (lf 6107586579) (lf 2007277) (lf 810742495222071340))) (node (node (node (lf 663565) (lf 1080962874132135988) (lf 663565) (lf 663565)) (node (lf 3557187621) (lf 134702523777060) (lf 3557187621) (lf 3557187621)) (lf 123709890896033) (lf 3506533)) (node (node (lf 1677910025) (lf 8634040096878999814198) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 828755799051681800) (lf 14161600707) (lf 14161600707)) (lf 16712081641) (lf 116557292929088)) (node (node (lf 11476983971) (lf 1026940568519524416) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173263995074) (lf 1071965575314260038) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 9445818464107209818288) (lf 7896044216647034552344)) (node (node (lf 102816082665643) (lf 9150639020528540401750) (lf 102816082665643) (lf 102816082665643)) (lf 1098999269653364932) (lf 17249018081) (lf 7896044227642150830124))))) (node (node (node (node (node (lf 286725) (lf 8855274919476792344620) (lf 286725) (lf 286725)) (node (lf 129205167055019) (lf 9150666044325327929434) (lf 129205167055019) (lf 129205167055019)) (lf 1761367) (lf 3318163)) (node (node (lf 663585) (lf 8265060178308352278580) (lf 663585) (lf 663585)) (node (lf 1098979476296319124) (lf 1103512761596231716) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7181475939) (lf 3391851)) (node (node (lf 88520954929301) (lf 8486511180285328752694) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 5682263784414951669772) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 126452897726528)) (node (node (lf 55528894275619) (lf 1026943867054456896) (lf 55528894275619) (lf 55528894275619)) (lf 42336231399437) (lf 1666396739890462770) (lf 1008889885857677336))) (node (node (node (lf 873787397950718084) (lf 8486457131592242069548) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130303739125925) (lf 1103473177297993736) (lf 130303739125925) (lf 130303739125925)) (lf 1549291054145634328) (lf 3293467)) (node (node (lf 46732801155093) (lf 8634040095779488186420) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 1103509463866605616) (lf 12416639129) (lf 12416639129)) (lf 13134550210374361710628) (lf 3408249)) (node (node (lf 155037179535378) (lf 1080966172667019322) (lf 155037179535378) (lf 155037179535378)) (node (lf 125908377247941) (lf 6272568601973985820684) (lf 125908377247941) (lf 125908377247941)) (lf 16175177901) (lf 1053959969609433174)) (node (node (lf 125906229502117) (lf 9150539935839179931724) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898083468) (lf 2023543) (lf 8486457120597125791768))) (node (node (node (lf 13221666949) (lf 819754092523339828) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1103469879568367636) (lf 16040452267) (lf 16040452267)) (lf 15101305045) (lf 3227973)) (node (node (lf 12147925125) (lf 8855464075059188760628) (lf 12147925125) (lf 12147925125)) (node (lf 483381) (lf 1103512763877933126) (lf 483381) (lf 483381)) (lf 131407143297191) (lf 1035911486239457304)) (node (node (lf 14832279693) (lf 8634103149472806371386) (lf 14832279693) (lf 14832279693)) (node (lf 15637995717) (lf 6272631657866327261206) (lf 15637995717) (lf 15637995717)) (lf 16175194287) (lf 7822194189957278826520)) (node (node (lf 11208532105) (lf 9150548947436481200212) (lf 11208532105) (lf 11208532105)) (lf 15101206735) (lf 16577650871) (lf 8855446045267516456984))) (node (node (node (lf 112161729912964) (lf 8633913994989921583156) (lf 112161729912964) (lf 112161729912964)) (node (lf 3691405347) (lf 1103490770423824406) (lf 3691405347) (lf 3691405347)) (lf 1794255) (lf 3359067)) (node (node (lf 6715326495144419672198) (lf 1053942375476887606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 828744803935240200) (lf 35738356162593) (lf 35738356162593)) (lf 15638257893) (lf 1035926879402246196)) (node (node (lf 10805829785) (lf 1053958868151468096) (lf 10805829785) (lf 10805829785)) (node (lf 58829979623499) (lf 882806693175001126) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792661942320) (lf 8633886957998994522136)) (node (node (lf 15637815433) (lf 8486484176279750525014) (lf 15637815433) (lf 15637815433)) (lf 14698602707) (lf 2105583) (lf 8412526040109193527340)))) (node (node (node (node (lf 548899) (lf 981879282807078956) (lf 548899) (lf 548899)) (node (lf 1053944579064430763) (lf 9150621011627589025888) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430036119) (lf 3260681)) (node (node (lf 1812111379) (lf 7896161325630509187124) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1103489671985922086) (lf 34638307581975) (lf 34638307581975)) (lf 15369789635) (lf 3285391)) (node (node (lf 101715631349911) (lf 9150611981338590085174) (lf 101715631349911) (lf 101715631349911)) (node (lf 11953940565910645915652) (lf 6272559594774731063308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407411765419) (lf 1080976069815566412)) (node (node (lf 12148056227) (lf 1117015860944044096) (lf 12148056227) (lf 12148056227)) (lf 114912724082829) (lf 2007219) (lf 1080947480969347096))) (node (node (node (lf 4630618117) (lf 9150548925446248644652) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 1103486371437723656) (lf 130303739076749) (lf 130303739076749)) (lf 1794139) (lf 3227943)) (node (node (lf 10182981059645284720644) (lf 8412697181293080428596) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 134703463465030) (lf 16711622837) (lf 16711622837)) (lf 9003074085041039229124) (lf 3187075)) (node (node (lf 12550660251) (lf 8412670162993851039802) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 1044936278015803404) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 1035951068658057312)) (node (node (lf 161635054706722) (lf 8855464088253328293964) (lf 161635054706722) (lf 161635054706722)) (lf 16040730831) (lf 7986798679) (lf 8043744270026546003992))) (node (node (node (lf 1237127) (lf 8264961099116549947444) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 134702523645972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810645) (lf 3260743)) (node (node (lf 7822230218758660702340) (lf 9150620987438333214772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434221) (lf 1103512764549021776) (lf 434221) (lf 434221)) (lf 9076843046387410583718) (lf 810742499986800684)) (node (node (lf 120956615032972) (lf 9150639005135377612858) (lf 120956615032972) (lf 120956615032972)) (node (lf 15637995657) (lf 909828289865531414) (lf 15637995657) (lf 15637995657)) (lf 16040943823) (lf 8855211858086892765208)) (node (node (lf 15637815463) (lf 8486511196778003169364) (lf 15637815463) (lf 15637815463)) (lf 132506252353741) (lf 9445854497302812360888) (lf 9150611964845915668504))) (node (node (node (lf 1433759) (lf 954862082686713908) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 134702523744288) (lf 12148170915) (lf 12148170915)) (lf 1008926177661403294) (lf 3490139)) (node (node (lf 7896026205551422750854) (lf 8412670160794827784246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 828750301493461000) (lf 5033730115) (lf 5033730115)) (lf 16712016103) (lf 954863185621057590)) (node (node (lf 2617548835) (lf 1008923970718318656) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1044936279760633894) (lf 129206375243971) (lf 129206375243971)) (lf 132507057856721) (lf 7822239225953552613400)) (node (node (lf 1044931881714614408) (lf 8855446079352376918102) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14698569875) (lf 2023615) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335429) (lf 1053936877918748716) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9150639028225121796196) (lf 26941055131685) (lf 26941055131685)) (lf 5839167513) (lf 3227925)) (node (node (lf 12013707411) (lf 8486457135990288580660) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1103478677137915946) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007331) (lf 3457393)) (node (node (lf 6789122479188201341064) (lf 9150666024534118629430) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111747289283) (lf 7231790286609372577804) (lf 117111747289283) (lf 117111747289283)) (lf 1062978719843958954) (lf 1026937272333533268)) (node (node (lf 125906229436579) (lf 1117018059967332416) (lf 125906229436579) (lf 125906229436579)) (lf 121510062301325) (lf 1859795) (lf 8265060162915189489688))) (node (node (node (lf 9463472261) (lf 8486511174787770613804) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 1103509461182251016) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558295504352788506) (lf 3162411)) (node (node (lf 14295408787) (lf 9150566944242804670516) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 134706147819630) (lf 34638576050203) (lf 34638576050203)) (lf 9003074085041038983332) (lf 774702707851493400)) (node (node (lf 981886983952621714) (lf 8265105217603160948794) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14430036163) (lf 8781325800401094754324) (lf 14430036163) (lf 14430036163)) (lf 132507192090855) (lf 1080989263955099748)) (node (node (lf 15503515811) (lf 9150639015030982262860) (lf 15503515811) (lf 15503515811)) (lf 1695943) (lf 16712130791) (lf 8634040080386325397528))) (node (node (node (lf 145137145552900) (lf 837768491032854580) (lf 145137145552900) (lf 145137145552900)) (node (lf 132503030849709) (lf 1103509461987557396) (lf 132503030849709) (lf 132503030849709)) (lf 1843419) (lf 3195211)) (node (node (lf 1252047979033059346) (lf 837769590544482358) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015911309487) (lf 6272523563778688778248) (lf 105015911309487) (lf 105015911309487)) (lf 62129454243941) (lf 1008900883591462956)) (node (node (lf 12819112095) (lf 1008918473160097856) (lf 12819112095) (lf 12819112095)) (node (lf 15638077577) (lf 828753601236353050) (lf 15638077577) (lf 15638077577)) (lf 8855513644349823500462) (lf 810731500105793560)) (node (node (lf 12416589989) (lf 8486529211176512684116) (lf 12416589989) (lf 12416589989)) (lf 5839167571) (lf 2105589) (lf 9150666008041444212760))) (node (node (node (lf 106505) (lf 1026919677798383668) (lf 106505) (lf 106505)) (node (lf 12282388627) (lf 1103509462792863776) (lf 12282388627) (lf 12282388627)) (lf 17248821457) (lf 3391845)) (node (node (lf 1677910037) (lf 8265105215404137693238) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (lf 16712016101) (lf 102263641604154)) (node (node (lf 11476967587) (lf 1080981565829988416) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 1071957878195994672) (lf 981897982156300482) (lf 981897982156300482)) (lf 9445818464107210014928) (lf 9150404799263056248856)) (node (node (lf 1400875) (lf 9150611998930776129622) (lf 1400875) (lf 1400875)) (lf 5704818709) (lf 2105585) (lf 8264961094718503436332)))) (node (node (node (node (lf 1597575) (lf 8265060173910305767468) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1103463281693196296) (lf 97318390292645) (lf 97318390292645)) (lf 8120967253) (lf 3293463)) (node (node (lf 14161207443) (lf 8043744285419708792884) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1103486374122078256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3424627)) (node (node (lf 828750302635278472) (lf 1008908577555349562) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758931077) (lf 8559955859918876213260) (lf 13758931077) (lf 13758931077)) (lf 15906726093) (lf 981902375571374166)) (node (node (lf 12148056197) (lf 1117021358502264896) (lf 12148056197) (lf 12148056197)) (lf 8117504253868195217548) (lf 2040053) (lf 7896161310237346398232))) (node (node (node (lf 10000375941) (lf 8855473077860397006892) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 1103478675124649996) (lf 12819243183) (lf 12819243183)) (lf 14698504347) (lf 3309887)) (node (node (lf 14295441557) (lf 8855446060660679245876) (lf 14295441557) (lf 14295441557)) (node (lf 104466155389082) (lf 1103496271069052996) (lf 104466155389082) (lf 104466155389082)) (lf 57731273252903) (lf 954846692946640920)) (node (node (lf 14832328853) (lf 9150566947541339553850) (lf 14832328853) (lf 14832328853)) (node (lf 15503909063) (lf 6125039690877872898070) (lf 15503909063) (lf 15503909063)) (lf 16175194343) (lf 1117021359509012586)) (node (node (lf 127005875298467) (lf 8412679184486756958292) (lf 127005875298467) (lf 127005875298467)) (lf 62128917192781) (lf 2023639) (lf 9150566928849641881624))) (node (node (node (lf 11610988677) (lf 8043618184630142189620) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 1103473178237517846) (lf 1466419) (lf 1466419)) (lf 15101255839) (lf 3490125)) (node (node (lf 118208171548823) (lf 954863182198341686) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 828743704423596040) (lf 12819325087) (lf 12819325087)) (lf 1621357445551800420) (lf 954862086109429812)) (node (node (lf 12819095703) (lf 981901273039798336) (lf 12819095703) (lf 12819095703)) (node (lf 127556637982856) (lf 828753601907441700) (lf 127556637982856) (lf 127556637982856)) (lf 62129856716849) (lf 8043591147639215128600)) (node (node (lf 15637880997) (lf 9150621005030519259220) (lf 15637880997) (lf 15637880997)) (lf 14430150867) (lf 2007261) (lf 7822230229749414133804))) (node (node (node (lf 270345) (lf 1116991671687970868) (lf 270345) (lf 270345)) (node (lf 3557072917) (lf 1103489671851704356) (lf 3557072917) (lf 3557072917)) (lf 141302345375905) (lf 3424615)) (node (node (lf 18143619751945) (lf 8855401025763917086774) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 855785093397463048) (lf 15235342531) (lf 15235342531)) (lf 16712081641) (lf 117656804573248)) (node (node (lf 12013887651) (lf 1035947767908483136) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173398212802) (lf 1071971072872398928) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9445818464106941382832) (lf 8264979098121896673304)) (node (node (lf 129204361732267) (lf 9150666042126304673878) (lf 129204361732267) (lf 129204361732267)) (lf 1098999269653364884) (lf 17248952545) (lf 8264979109117012951084))))) (node (node (node (node (node (lf 548869) (lf 9150422824656682041388) (lf 548869) (lf 548869)) (node (lf 129205167022243) (lf 8855464099248444571744) (lf 129205167022243) (lf 129205167022243)) (lf 5839052823) (lf 3482023)) (node (node (lf 663601) (lf 8412634130898297126964) (lf 663601) (lf 663601)) (node (lf 1098977826827436180) (lf 1103478676869480486) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7181492323) (lf 3441003)) (node (node (lf 84122774184073) (lf 9150593966940080570422) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505150531) (lf 5903624713299868942348) (lf 55530505150531) (lf 55530505150531)) (lf 1630363545429098570) (lf 128651921014848)) (node (node (lf 55528894341157) (lf 1035951066443415616) (lf 55528894341157) (lf 55528894341157)) (lf 44535388872717) (lf 2023669) (lf 1026904284635594776))) (node (node (node (lf 1409359877) (lf 8855392013067104190508) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 1103475376321282056) (lf 130303739125901) (lf 130303739125901)) (lf 1549304248285167640) (lf 3195173)) (node (node (lf 10182981044251920580612) (lf 8855401024664405458996) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1103512762401538096) (lf 16711622839) (lf 16711622839)) (lf 1603338648727093284) (lf 3424633)) (node (node (lf 1270064576834265106) (lf 1116994970222854202) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 117111747289221) (lf 6493929530858903093260) (lf 117111747289221) (lf 117111747289221)) (lf 15906676941) (lf 1080981567373705302)) (node (node (lf 125906229436549) (lf 9150548943038434689100) (lf 125906229436549) (lf 125906229436549)) (lf 14027448523) (lf 8121147495) (lf 8634031073187070640152))) (node (node (node (lf 13221798021) (lf 7822239241346715402292) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1103472078591655956) (lf 12819226791) (lf 12819226791)) (lf 15101305037) (lf 3260741)) (node (node (lf 14295408773) (lf 9150611980239078457396) (lf 14295408773) (lf 14295408773)) (node (lf 483373) (lf 1103496271471706186) (lf 483373) (lf 483373)) (lf 9076870068535266394310) (lf 1053925884748972056)) (node (node (lf 87971266199692) (lf 9150611983537613340730) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277897) (lf 6493992586751244533782) (lf 13356277897) (lf 13356277897)) (lf 16040943847) (lf 7895981166252251250712)) (node (node (lf 15637733541) (lf 8265123246295321624660) (lf 15637733541) (lf 15637733541)) (lf 16174948559) (lf 2039929) (lf 9150593950447406153752))) (node (node (node (lf 1302663) (lf 8855274923874838855732) (lf 1302663) (lf 1302663)) (node (lf 3691405331) (lf 1103509462121775126) (lf 3691405331) (lf 3691405331)) (lf 1794207) (lf 3391835)) (node (node (lf 7895918115861830975622) (lf 1116992771199598646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477601) (lf 7305586267904576503816) (lf 4362477601) (lf 4362477601)) (lf 16175145191) (lf 1053941277911760948)) (node (node (lf 15100813471) (lf 1080980466318344256) (lf 15100813471) (lf 15100813471)) (node (lf 1486237360156401730) (lf 891813892429758502) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1657386792259289136) (lf 8855247886883911794712)) (node (node (lf 15637880969) (lf 9150566962934502342742) (lf 15637880969) (lf 15637880969)) (lf 14430134467) (lf 17248936127) (lf 8486313016404165951532)))) (node (node (node (node (lf 1161964990027153412) (lf 1008900880973955116) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1053944578930204834) (lf 9150639026026098540640) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1108003719927611542) (lf 3293449)) (node (node (lf 1812127763) (lf 8043735278220454035508) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1103490771497566246) (lf 101717107957927) (lf 101717107957927)) (lf 15369789603) (lf 3309935)) (node (node (lf 88520954912905) (lf 8855473083357955145782) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931139) (lf 6493920523659648335884) (lf 13758931139) (lf 13758931139)) (lf 1071986469458690250) (lf 1117004866834595916)) (node (node (lf 15369281699) (lf 1035953265466703936) (lf 15369281699) (lf 15369281699)) (lf 121509793849541) (lf 2023651) (lf 1116976278525181976))) (node (node (node (lf 2483200005) (lf 8265123224305089069100) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 1103489669972656136) (lf 792728653582860428) (lf 792728653582860428)) (lf 190221619183690) (lf 3260711)) (node (node (lf 10268876947) (lf 8486484157588052852788) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 134703731900490) (lf 16711622809) (lf 16711622809)) (lf 9003074085041039229092) (lf 3219847)) (node (node (lf 12550627475) (lf 8486457139288823463994) (lf 12550627475) (lf 12550627475)) (node (lf 179226167271490) (lf 5903633724897170210836) (lf 179226167271490) (lf 179226167271490)) (lf 1957999) (lf 1080987064931844192)) (node (node (lf 1324114369164140578) (lf 9150611993433217990732) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 13893198023) (lf 7986798647) (lf 8265105198911463276568))) (node (node (node (lf 1368199) (lf 8412535051706494795828) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1103489670777962516) (lf 1450033) (lf 1450033)) (lf 1810637) (lf 3293511)) (node (node (lf 47832447000599) (lf 8855491096656953032756) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1103512766159634536) (lf 1564735) (lf 1564735)) (lf 9076870068535266164902) (lf 94567060209708)) (node (node (lf 120957017686156) (lf 9150666026733141884986) (lf 120957017686156) (lf 120957017686156)) (node (lf 15638077637) (lf 1044936278686892054) (lf 15638077637) (lf 15638077637)) (lf 16040943791) (lf 9150359763266782461976)) (node (node (lf 12416508041) (lf 8634085149367948017748) (lf 12416508041) (lf 12416508041)) (lf 16175079633) (lf 1153058410315284664) (lf 8855473066865280729112))) (node (node (node (lf 1695903) (lf 963869282075672628) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 1103489671583268896) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3318163)) (node (node (lf 1253401) (lf 8486457137089800208438) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 7305631303900850290696) (lf 5033746499) (lf 5033746499)) (lf 1908967) (lf 963870384875814966)) (node (node (lf 2885984291) (lf 1026938369496236096) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 1071957877524906022) (lf 129207314784459) (lf 129207314784459)) (lf 132507057660081) (lf 7896026202248525037592)) (node (node (lf 1044936279761125512) (lf 9150593984532266614870) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8043744303020015894674) (lf 1958079) (lf 6863008545114027376684)))) (node (node (node (node (lf 1597573) (lf 1080958476085624876) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 9150666049822886068324) (lf 26941055131661) (lf 26941055131661)) (lf 8120967255) (lf 3277077)) (node (node (lf 14161191059) (lf 8634031088580233429044) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 134702523826218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442819) (lf 3482023)) (node (node (lf 720660063086346376) (lf 954865381221597242) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182403) (lf 7305577262904345001996) (lf 125908377182403) (lf 125908377182403)) (lf 1071985919098699946) (lf 1035944471588290644)) (node (node (lf 12148121765) (lf 1053968763756265536) (lf 12148121765) (lf 12148121765)) (lf 130306155323533) (lf 1859763) (lf 8412634115505134338072))) (node (node (node (lf 10000343173) (lf 9150593961442522431532) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 1103512759717183496) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14832853195) (lf 3195179)) (node (node (lf 117110136283283) (lf 8412724202890844700724) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 1103489673596534846) (lf 105015911276715) (lf 105015911276715)) (lf 1892455) (lf 810731504870522904)) (node (node (lf 10805797013) (lf 8855401027962940342330) (lf 10805797013) (lf 10805797013)) (node (lf 15503777987) (lf 828750302298767380) (lf 15503777987) (lf 15503777987)) (lf 16175194347) (lf 1117018060974129252)) (node (node (lf 12282355879) (lf 9150666036628746534988) (lf 12282355879) (lf 12282355879)) (lf 16040714439) (lf 16712130775) (lf 8855401009271242670104))) (node (node (node (lf 1122437) (lf 7527109350565335220276) (lf 1122437) (lf 1122437)) (node (lf 16174686383) (lf 1103512760522489876) (lf 16174686383) (lf 16174686383)) (lf 15101288607) (lf 3244363)) (node (node (lf 100615582834835) (lf 8633913996089433210934) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911309471) (lf 6493884492663606050824) (lf 105015911309471) (lf 105015911309471)) (lf 66527500755045) (lf 1116987274648551468)) (node (node (lf 1319071) (lf 1026932871938015296) (lf 1319071) (lf 1319071)) (node (lf 127557309087940) (lf 828753601639006240) (lf 127557309087940) (lf 127557309087940)) (lf 1974385) (lf 7527082313574408159256)) (node (node (lf 11879620745) (lf 8855464092651374805076) (lf 11879620745) (lf 11879620745)) (lf 6107603027) (lf 2105581) (lf 6715425585324827770924))) (node (node (node (lf 270349) (lf 1035926877187342388) (lf 270349) (lf 270349)) (node (lf 12550824099) (lf 1103475378200330276) (lf 12550824099) (lf 12550824099)) (lf 15101206689) (lf 3424613)) (node (node (lf 18143619768329) (lf 8412679167994082541622) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 828753600028393480) (lf 15235326147) (lf 15235326147)) (lf 16712016101) (lf 1053944576446644282)) (node (node (lf 12013838499) (lf 1117010363385823296) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576194228418) (lf 1044939579503476798) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 9445818464107210014896) (lf 837753097870065688)) (node (node (lf 1342104577746755618) (lf 8855473100950141190230) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1531270608053633044) (lf 2105569) (lf 837764092986343468)))) (node (node (node (node (lf 1335443) (lf 9150503889449974857772) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1103464381204840456) (lf 97318390292621) (lf 97318390292621)) (lf 6510256153) (lf 3162395)) (node (node (lf 14161240211) (lf 8265105214304626065460) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1103489672657010736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731139018789) (lf 3473779)) (node (node (lf 828750302635262088) (lf 1026922976333267002) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369674949) (lf 8781316788803793485836) (lf 15369674949) (lf 15369674949)) (lf 15906726061) (lf 1008923973335646294)) (node (node (lf 15369412773) (lf 1117024657037197376) (lf 15369412773) (lf 15369412773)) (lf 8707800064226900869260) (lf 2007269) (lf 8043735262827291246616))) (node (node (node (lf 11074117765) (lf 9150620983040286703660) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 134702523580428) (lf 16040468655) (lf 16040468655)) (lf 990912328639266970) (lf 3350935)) (node (node (lf 99516071190661) (lf 9150593965840568942644) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816283967642) (lf 1103512763743715396) (lf 102816283967642) (lf 102816283967642)) (lf 61029808136231) (lf 963853892201398296)) (node (node (lf 10805747853) (lf 8486511182484352008250) (lf 10805747853) (lf 10805747853)) (node (lf 127008023044291) (lf 828750302432985110) (lf 127008023044291) (lf 127008023044291)) (lf 132507192058063) (lf 1117024658043895920)) (node (node (lf 8486322024707295297670) (lf 8486466160781729382484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027448525) (lf 2023607) (lf 8412724187497681911832))) (node (node (node (lf 13758472325) (lf 8264979113515059462196) (lf 13758472325) (lf 13758472325)) (node (lf 3691421747) (lf 1103478675795738646) (lf 3691421747) (lf 3691421747)) (lf 1843407) (lf 3391829)) (node (node (lf 118209782161559) (lf 963870381587300406) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 5903633718300100444168) (lf 12819292335) (lf 12819292335)) (lf 1621361843598311524) (lf 963869285364187188)) (node (node (lf 1302679) (lf 1008922871206674496) (lf 1302679) (lf 1302679)) (node (lf 127557309087880) (lf 828755801064947750) (lf 127557309087880) (lf 127557309087880)) (lf 62129454063665) (lf 8264952076524132401176)) (node (node (lf 15637717129) (lf 9150639019429028773972) (lf 15637717129) (lf 15637717129)) (lf 14698586323) (lf 1941725) (lf 7896017206044386557996))) (node (node (node (lf 401417) (lf 7822338320538517733428) (lf 401417) (lf 401417)) (node (lf 101716973740181) (lf 1103490771363348516) (lf 101716973740181) (lf 101716973740181)) (lf 1153045214430625952) (lf 3309929)) (node (node (lf 2214797333) (lf 9150548930943806783542) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 1044936277747367944) (lf 14161633475) (lf 14161633475)) (lf 1974505) (lf 119855827861568)) (node (node (lf 15235113123) (lf 1053962166686400576) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1071984267011932264) (lf 1679437) (lf 1679437)) (lf 9445818463007429755056) (lf 9150422813661565763608)) (node (node (lf 102815948431523) (lf 8486511200076538052698) (lf 102815948431523) (lf 102815948431523)) (lf 1098995421161226388) (lf 3195139) (lf 8412553061706957799468))))) (node (node (node (node (node (lf 286739) (lf 954857684640202796) (lf 286739) (lf 286739)) (node (lf 837765199746654370) (lf 9150612004428334268512) (lf 837765199746654370) (lf 837765199746654370)) (lf 14430134471) (lf 3178761)) (node (node (lf 1204243) (lf 8486421107193269551156) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 134702523793446) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504023779) (lf 3457387)) (node (node (lf 101715094462613) (lf 8486529194683838267446) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 6051198665889813790732) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098538) (lf 131950455947328)) (node (node (lf 10773132750418740527108) (lf 1053965465221333056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1495239061920104516) (lf 2007267) (lf 1035911484024553496))) (node (node (node (lf 2483101701) (lf 9150539918246993887276) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1103478674856214536) (lf 97318390243469) (lf 97318390243469)) (lf 1549304248956272664) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 9150548929844295155764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297241) (lf 134702926594110) (lf 136901614297241) (lf 136901614297241)) (lf 130307497681093) (lf 3449251)) (node (node (lf 1270064576834265106) (lf 9150503897146556252218) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 125908377182341) (lf 8781325796003048243212) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 1117010364392734806)) (node (node (lf 8412526040113556504708) (lf 9150593979034708475980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027448519) (lf 8121147479) (lf 8855392002071987912728))) (node (node (node (lf 7231862348606289805445) (lf 7896026217641687826484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 1103473178103300116) (lf 16040452263) (lf 16040452263)) (lf 1843421) (lf 3162439)) (node (node (lf 14295670933) (lf 8634112153373526245428) (lf 14295670933) (lf 14295670933)) (node (lf 532533) (lf 1103509465611436106) (lf 532533) (lf 532533)) (lf 9076870068535266394278) (lf 1080947482513244184)) (node (node (lf 120957017735316) (lf 8634112156672061128762) (lf 120957017735316) (lf 120957017735316)) (node (lf 15638077639) (lf 828753600967917590) (lf 15638077639) (lf 15638077639)) (lf 131407411994831) (lf 8264916047727113371672)) (node (node (lf 12416589991) (lf 9150566961834990714964) (lf 12416589991) (lf 12416589991)) (lf 15101206733) (lf 206716307161192) (lf 8486529178191163850776))) (node (node (node (lf 1433735) (lf 9150422829054728552500) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 1103478676064174106) (lf 12282405043) (lf 12282405043)) (lf 1761487) (lf 3440987)) (node (node (lf 7896026202252887867526) (lf 7896161326730020814902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 8781325793804024987656) (lf 1597507) (lf 1597507)) (lf 16175145191) (lf 1116991672695062580)) (node (node (lf 15100813465) (lf 1117009263874179136) (lf 15100813465) (lf 15100813465)) (node (lf 1486246156249423938) (lf 909828290939273254) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 132507192074449) (lf 9150395792063801491480)) (node (node (lf 828759099600830600) (lf 8412724221582542372950) (lf 828759099600830600) (lf 828759099600830600)) (lf 14430134419) (lf 2105535) (lf 8633886968994110799916)))) (node (node (node (node (lf 1106053) (lf 1026915279751872556) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 9150666047623862812768) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6510272597) (lf 3178773)) (node (node (lf 10134659219) (lf 8265096207105371308084) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1103509463195516966) (lf 105015777091751) (lf 105015777091751)) (lf 15772475619) (lf 3408241)) (node (node (lf 101715631349909) (lf 9150620988537844842550) (lf 101715631349909) (lf 101715631349909)) (node (lf 14295802051) (lf 828743704692031500) (lf 14295802051) (lf 14295802051)) (lf 1071986469458690218) (lf 963886877550231636)) (node (node (lf 99517413499043) (lf 1053967664244621376) (lf 99517413499043) (lf 99517413499043)) (lf 112713566560397) (lf 2023635) (lf 7822338305145354944536))) (node (node (node (lf 4630683653) (lf 8855419034664868462636) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 1103490769484300296) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 190221619183642) (lf 3309863)) (node (node (lf 117108257235091) (lf 8634058110177997701172) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116994424628740248) (lf 134704134553680) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 9003056068993060733092) (lf 3416479)) (node (node (lf 14698111123) (lf 9150539925943575281722) (lf 14698111123) (lf 14698111123)) (node (lf 179227241013314) (lf 6124994653782087483412) (lf 179227241013314) (lf 179227241013314)) (lf 62129856929895) (lf 1117015861950873696)) (node (node (lf 11745419427) (lf 8855473095452583051340) (lf 11745419427) (lf 11745419427)) (lf 1695947) (lf 7986667575) (lf 8412679151501408124952))) (node (node (node (lf 1630343) (lf 8486322028001467220020) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 1103490770289606676) (lf 62126769446957) (lf 62126769446957)) (lf 15101288663) (lf 3342663)) (node (node (lf 1252030384833749010) (lf 9150639001836842729524) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 35738356244535) (lf 5460866824533992112136) (lf 35738356244535) (lf 35738356244535)) (lf 9076870067985174806694) (lf 954857688062918700)) (node (node (lf 10805829787) (lf 954875276826345536) (lf 10805829787) (lf 10805829787)) (node (lf 14027366537) (lf 7453367393773962166294) (lf 14027366537) (lf 14027366537)) (lf 16040911055) (lf 6715425574329711493144)) (node (node (lf 15637880999) (lf 8855446078252865290324) (lf 15637880999) (lf 15637880999)) (lf 1080987069898670284) (lf 1121531563521933496) (lf 9150620972045170425880))) (node (node (node (lf 1695919) (lf 981883680853590068) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 1103490771094913056) (lf 12550856883) (lf 12550856883)) (lf 6510223393) (lf 3514795)) (node (node (lf 18143619768341) (lf 9150539923744552026166) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 7674566185375712411656) (lf 13356277955) (lf 13356277955)) (lf 16175145189) (lf 1053942377423388726)) (node (node (lf 2886000675) (lf 1035945568885194816) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 855785096081817648) (lf 129206509461699) (lf 129206509461699)) (lf 141303419314385) (lf 8264961083723387158552)) (node (node (lf 1044936280432230536) (lf 8486529212276024311894) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1744981) (lf 140753999085758) (lf 819749694476828716)))) (node (node (node (node (lf 1204359) (lf 1116987273641459756) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9150666053121420951658) (lf 24741897609229) (lf 24741897609229)) (lf 6510272537) (lf 3162391)) (node (node (lf 10403111059) (lf 8855392017465150701620) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1103509463463952426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772442787) (lf 3359091)) (node (node (lf 828750302635278484) (lf 963872580610555962) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14295867589) (lf 7453151215494289850380) (lf 14295867589) (lf 14295867589)) (lf 16175177963) (lf 1080980467862077524)) (node (node (lf 11611185285) (lf 1080990361923141696) (lf 11611185285) (lf 11611185285)) (lf 130305886822541) (lf 1728691) (lf 8486421091800106762264))) (node (node (node (lf 11074084997) (lf 8486529189186280128556) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 1103472078054785036) (lf 11879702699) (lf 11879702699)) (lf 14698569931) (lf 3244331)) (node (node (lf 10268876933) (lf 8486511179185817124916) (lf 10268876933) (lf 10268876933)) (node (lf 104466155454634) (lf 1103490773108179006) (lf 104466155454634) (lf 104466155454634)) (lf 61029942616135) (lf 837753102634795032)) (node (node (lf 10805797005) (lf 9150548933142830039098) (lf 10805797005) (lf 10805797005)) (node (lf 14430101703) (lf 828753600833699860) (lf 14430101703) (lf 14430101703)) (lf 132507192090831) (lf 1080990363466727526)) (node (node (lf 15503581351) (lf 8043744303011894837332) (lf 15503581351) (lf 15503581351)) (lf 1958095) (lf 16712130743) (lf 9150548914451132366872))) (node (node (node (lf 1253513) (lf 7822257255745224917044) (lf 1253513) (lf 1253513)) (node (lf 16174686381) (lf 1103469879702585366) (lf 16174686381) (lf 16174686381)) (lf 15101255887) (lf 3375437)) (node (node (lf 118207768879251) (lf 9150422830154240180278) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325111) (lf 5903624711100845686792) (lf 12819325111) (lf 12819325111)) (lf 66528037642343) (lf 819754097288069172)) (node (node (lf 10671579287) (lf 1117004865827602496) (lf 10671579287) (lf 10671579287)) (node (lf 114362498449544) (lf 828755800662294560) (lf 114362498449544) (lf 114362498449544)) (lf 62129856913489) (lf 7822230218754297856024)) (node (node (lf 15637815461) (lf 9150611997831264501844) (lf 15637815461) (lf 15637815461)) (lf 6107619411) (lf 2105565) (lf 6862999537914772619308))) (node (node (node (lf 401421) (lf 1053941275965259828) (lf 401421) (lf 401421)) (node (lf 12550824083) (lf 1103478676735262756) (lf 12550824083) (lf 12550824083)) (lf 17248821409) (lf 3457381)) (node (node (lf 2214797335) (lf 8486466144289054965814) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 6494019600652427411464) (lf 13624729795) (lf 13624729795)) (lf 1908965) (lf 1116994971229945914)) (node (node (lf 15235063971) (lf 1008926169741606976) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398221003) (lf 1044943977549987910) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8892402629997261095088) (lf 7822257240352062128152)) (node (node (lf 1342130966965346338) (lf 9150621006130030886998) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 117112149942421) (lf 17249018097) (lf 7822257251347178405932)))) (node (node (node (node (lf 1597587) (lf 7896161321232462676012) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1103469878763061256) (lf 130304007577771) (lf 130304007577771)) (lf 8120868889) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 8412679166894570913844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 1103490772168654896) (lf 12416639157) (lf 12416639157)) (lf 1603338648727339076) (lf 3252619)) (node (node (lf 1269787) (lf 1035930175722225722) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 5903633720499123699724) (lf 14295801989) (lf 14295801989)) (lf 16175177957) (lf 1026938371845161046)) (node (node (lf 15369281669) (lf 7896161338824648720460) (lf 15369281669) (lf 15369281669)) (lf 8707854109071898132620) (lf 2007253) (lf 8265096191712208519192))) (node (node (node (lf 13221601413) (lf 9150638997438796218412) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 1103486371706159116) (lf 11745452199) (lf 11745452199)) (lf 14832853205) (lf 3178821)) (node (node (lf 117108257235077) (lf 8486529193584326639668) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 1103496271203270726) (lf 855786745484361882) (lf 855786745484361882)) (lf 108203214782563847118798918) (lf 1008889888475185176)) (node (node (lf 14832378005) (lf 9150593969139103825978) (lf 14832378005) (lf 14832378005)) (node (lf 8486466157489704943750) (lf 7305631311597431685142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058031) (lf 6641602569237720039448)) (node (node (lf 11879637157) (lf 8634040113371674230868) (lf 11879637157) (lf 11879637157)) (lf 123709085573325) (lf 16577781975) (lf 8486511163792654336024))) (node (node (node (lf 112711552835717) (lf 8412553066105004310580) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 134702523662358) (lf 3959857203) (lf 3959857203)) (lf 1843359) (lf 3490133)) (node (node (lf 100615985488019) (lf 1008906378532094006) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (lf 132506789404901) (lf 1008905281637974068)) (node (node (lf 1564831) (lf 1026937269984591936) (lf 1564831) (lf 1564831)) (node (lf 127557309071496) (lf 828759099599880230) (lf 127557309071496) (lf 127557309071496)) (lf 1657386792662138960) (lf 8412526029114077249560)) (node (node (lf 12416589961) (lf 9150666041026793046100) (lf 12416589961) (lf 12416589961)) (lf 14295916739) (lf 140753864851676) (lf 8043591158634331406380))) (node (node (node (lf 663561) (lf 7896125296833490157620) (lf 663561) (lf 663561)) (node (lf 101716973625493) (lf 1103496268921569316) (lf 101716973625493) (lf 101716973625493)) (lf 1859683) (lf 3342697)) (node (node (lf 1677893641) (lf 8265123229802647207990) (lf 1677893641) (lf 1677893641)) (node (lf 15235375299) (lf 8781541966586139164680) (lf 15235375299) (lf 15235375299)) (lf 2040041) (lf 123154362794048)) (node (node (lf 8338730055520019054755) (lf 1080983764853276736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535388921925) (lf 811091) (lf 954846689523925016)) (node (node (lf 129204227498147) (lf 8855464095949909688410) (lf 129204227498147) (lf 129204227498147)) (lf 9003002017000365523092) (lf 3227907) (lf 8486340038001930223660))))))
set_option maxRecDepth 524288 in
private def p24427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c1fc4ccd862e1002665c593095533261ee8bd6998f0f741fc4cc58a2e177a661c49f0cde1a12660c51f0af932fe21f83dd07f532f61ee83fe9977068c1424cb989de12aa65bc269050932d6098814a9967170c14b4cb1863a1002657c155175d32b62fd85de9957015c08e4ca98bf60f3423e4ca787b60fea652c5a10bbd328e10082bc994312242864c9f80ae0d7a64ec303093d326e06283fe993312342458022992f094c0384c958b0a177a649c54300e132460b28070991f031c1424c8d81760fea645c19d05013226100850e990f12242564c8584020ada641c6590cd1320613482b68d4b1a943424c7f8bd60ae263ec4830a110b4615982d098f705546084c79891e143263bc447029931d629483a098e70a2c0674c71823a038a622c519188931be0a881689853125c6144c6d8896177a635c23b04b131a617d82f90b31307e1458c1f0c3206a25edc28b01122f6c30c80ce80030004029439587b60fe2114c2290729319e33d8667085931961ea842c98c7099c1404c6187660cfa62fc04b02b601c262ec51b0a25316e24484aa98b3145c29a851098af11740384c1b8096306a2b8c5710ada177a62ac15f05c118ce159861d0c66314400381f698a714842f985de98a30acc0904c4f8476057c6084c4382be310a626c3db17ad312e174832c989314dc0384c47811e03aa622c4890a2515be30e81228ad715bc2b585de988709245d64c41803a069a61fc0b10316008a61ec3f3014930ee2898489092e069a61cc46f0f850bbe177833e986f16842cd82ae986b16c42e44c3388ea05a21cac39500c5308e1d4833e982714741174bb982b6023c0714ba189022e425cfc3cd0af91ac6223814a8d5b0f242be46ab8a36177a353c66308590bd617a82f30b311a7e2f88b9e8d3b17d45c6469b8bee2e8234bc0f517f10a6e2e1829485270a4c2c8829a8d2b166c5dc468d809e304a345c3bb070d1a1e2cd8c228cf71a9c34d46758d4e19ea337c6a70ce917fe34f85fe8c271a7c30946518d561942335c66f0cd5197e337865e8cb719bc32d46818d2a1a1a32cc6950cb119de34a86768c031ac4300467f8d621a0231ec63d0cfd19b6336868c8cfb19b433e46618d1619822fec6ad0bf9190635686408c4b1ab431245838d3a160a300c6970b050036300800c8bff17fc00645fd8bfa0032618c5b317a913e62fb84f88ba3166c2e844ad8b3a12b2142c5a105092e260268b88837b01340de45c98b3617221fdc59f07f5038e02580e281d3012c07440eb809603aa073c04b01cd039602580e48957167425544b38b3a12ca257c59d095d12c62ce84b08803167c20043fd8b3e0ff21fcc59f07f10ffe2cf83fe8507168414142878b420a1a140c5a10501172e2cd85ca8b9f166c2e745cd8b3617325d9c5a117652e060268b80985f13b42634c2d8bea177a615c08b024130a624a80229843012c6104c278096054408480e2984b14a41174c238b6a1722610c15d01c5307e1458bf8975311d45d4433f809e0cfa31cc51d046118ae1598bdb05a218ac34f86388c3b1aac30e4c1d82b2304260dc15100e1306606a809e982f0cec2064c158766133a609c3a700e130461d48070981f095403846158d161852606c4fd0af9302e3238606981313b426546538d5a194a603c23700e1301627684c49807013411c807098030dec00d807097ff090c10746af85e20dea34cc6af0d32160a5fec3c708f9190e34f86428c9f05cc118463b8c7a193a311c63b0cda188a5fdc23d0ae52fe604680ce97ef08d41198237041d2fd60bc823f041d199635786648d4b1a9c352465d8d5e19725f9c4d517212fc61c8806297df139c2654bed875601c2319c6ab0c652fae0af807097d313f42ba4bdd8b062f7433846358d5a18d25f3c03f00c52f96019803502952f8e0b781aa97c30e940384bdf89ca15d230bc6ab0c2d189e35586268c3f1ab430f46478d56191a30cc6190d1618b2308c6ad0c212f7635886968c5f0e2c1bb46038c0618ba341c6af0d052f6e0b781a88d27025c09946058c0a1a4a5ecc5f30a7617ba5ebc59f062e11241fc4bd58b3613a42e44bd381ba0a625e8c5a104ce0a0a5e7c7fd0582203a0bbc17700452f361eb842e9797167c1ed844b01760fea5e4c05706b91a6e34d8582978f16c42f746638d62198a27cc59b09f217225e2c5830cce1a9c34d4bc385720aec13a8208978309041034bbf847e08225dec59d095617741fc417582ea05cc15e49b185720af40b989af84820822203c40b080e027a23dc2f708f526ae1d682f706f526a64d489ab09a613644d849ab936a13544d749a9935a26ac26b89a88ba317e42e84bbb8b7610325dcc5b10b9d2ede1d9815d081611aa5dac68b0c312ece134828082ef05d40bb859897630ebc1bd4baf8ae615f411e8bad876e01c25d5c445073d2ea61d48ba782aa11aa5d2c44507452e8e29485de9743166c2e84b9f8b3616c42e6447b875a0dca23cc47b08f2177a239c47308e2177a5cec5a1033a12ca5cdc2f107122e661d28372832706940c98022972f11342ef4b958486082a5c9c179040d2e462e384a1171f1a8c339c6af0ce52e3622285de9717165c2c782a303720a62219c36308652e262618b80970f0f0c038482592ca0b244124b8587be0f840114b83849e15925c0c179047e06f25bfc3d70859) (q (ReplayFast.packedGroup 6 0x39b60f98e6c9cdf16142c384c49cdb047c12d82bc9cd70b1c4074e69859221ea5f9c4810b4a2fca733c25d0b5a1802427c5a5109d2fee5fd857c9ccb170414c4e4d890e17047264e63902e3986165887a9cbf0b1c4624e4f858e393a72ec2cb101d1f9e3f382c910ed17de16487e28b9717dc2e54e5b84860ada2e5c5b709f60a9615285ca9c8316947204d4f85fa353a72cc4110836279a72bc3cd0ae539561638e538596201a728c5c11b95393e16588129c9b06e42654e4b858e255a724c48709be12b2723c2ff05e232e2722c3a5076215e2721cd330955390626a85c69c7f095c2be4e3d940e103c4f94e3b8b7e131271cc597057137961788de49c6f16ec2cc4e35970a0fe41fd82f10166008a719c37b074a0e8a342c6850cde350a718c41b123537ee1618dfa9c5f007c00a80ca9c5b0b0442d4e2b85822182714c85d1c4f0b044384df59bea37de1618df69c4b0b1c161891a9c470b1c16189189c43216c160886e9c3f0b1c4b24c058b76301270ec2c712f1386e163897e9c330b1c4c94e1787ca008a70ac2c712bd384e16389669c230b1c4c04e0f84ae08d2706c41b116d382e0b180708cf30f246c4465f8cbe19e2704c5b9099d34a618c8d289c0f121c27184c49c0b13642b04e038d46171a700cd5106f537fe341868f0abd37f61f385989bf70b1c4924dbf9b7e046a6fcc4d9172137de16389149beb215c6f9c2c110d537c603581689bdf138c2564ded808a0e8a6f5c31b074537a613d8b909bcf19ec3424de5833212c26f1c199096537860cc84ac9bbf090c2bb4ddd89da13226edc0570229376620a879a9baf0d140f54dd589fa1ab26e9c41b081e229a6e8c41b083a1d9a49ac447126931c60ae8c70987f066c61f4d4789aa351a1b2c2eb06c936ae28e8daa9a8b167c6a24d11804e34426e7c23b19cd2e7e2fd8b9e8d5b14843564d89889a362269dc51d1a7535360a88d4c99b7134c66d4ca18a32328221cc159087130d62f88c349a8302e46a04bc78be22f1a5c9c23f172537361db824300e1372e13782949b9313ac34a4dc787f2163c2e44dc58b2a132a6e1c4890a3212b26e0c269057136fe0748c47023906b60b781ac9b7b0b0c16087529b7709440d3494189b2135c4a04db988860fea21cc09d087136de2cc82f51b6b124c0114bbf82f22efa6d9c51b092a0dac2864db1888e36be2fd8d8e9b5b36b44ae8411131536b6207841512cd36ae100822e9b53104c20b841913a1351e2d284811a8e171a6d3cda70e2210543874da78836104438e4da580d2013c024801b001e13dc27e8329079e0d5a6d1c4bd03553686226814c9b3f11241ff4d9d8a4a167434e4d9b8a6613226ccc3ed0b31365e2c78597053936562258ca6814b029430986209b27164c1ff472b9ad61caa6c8c6fb058e1b726c7c5230bbd363600b800f0b42167c0654d5b8262356a6b3c5bd1acd362e2c9858d081913362df8d78899313342c684c887270e4c2ef456b8ad615c40f74d898a5201841d14d6b8b7235aa6c3c5bb1af13616290851706e9360e15286949b030df41944d7f8a3e12aa6bec6410c1135ee25e8ae6965f149c2ef4adf89d20d7256cc04d0096012456c8adf01fe2cba56cc04d009203e40798ad89af3013c02583db081933ce2d88cf29aef03dc5714d7581de2b8a6b9cd7301ea03ec5984d73966a03c459e4d718ad207ba6b7c4410262051a6b6c6db058e1be26b5c04f009a14ec2664d698882177a6b3c04d00960b5c137829c9acb013402582670531358e027804d1ac3121c2654d5f8b26165c0bf4d5d841e356e13782b882d705ac0d54d598196195622583f88c87005400d8021170a0ff21b2c37f06ca0c2432186549aaf0e3c6aac2f106e5354e2de85ee887310e40994d5187ca353e17f85989a9b040c072457b887611ea2bbc5770baa15ea47dc45911f524d60a48c77012204ca47dc5a70b5223ec4b98d4d05ae0b0449a4d4d8b4e168c2d289f50bea17bc22f845d0aa21c940384d4b8d0219a26a4c04b00e1351e3518673093d35161ed85c30b31308e1ad8c2306bd350e241849e9a830a845e84d3f82a633aa69ec5dd0292051c01d80629a53121c6944d3b891207ec2874cc38906330c2824d3984da02d41424d378a5e12142824d358a5201841184d3386220c840114d318cde1a42697c195045934b60ca82869a570c741ad4d2989c212aa5ecc5b917b1349e02b811a96ff0d8c5bf439f889a0e7a692c05709da0cec1ad4d238a6615d2690c4d90b522e4260bc5bf182d347e2218ca69a3b120c2504d1b8b2a0a1268cc3630a09345e1b185089a2b0f7421e4d1387720d720bec5350af105ee0bd817d0b3134460b581869a1f02f41434d0d82aa01c210dc237043605cc1034d0b933a0b244204d0989062e42683c3d5085d341626c84a5171f2e3c2e34d03904e3406164896699ff054c67ec45902d11a96352850699f7158467cc6050d511d3e163874e99ef03e45804ced8b6a33b267ac4bd066133ce2f88cec99e301040654cef8bf233b627f85c8824302340904c3d805e30f2675c24100e133a628d850e99cf054c0384ce5808a008a671c4910b821662670c4b7065d337e0ab809701d508ae115813d0509337622680610299336e24084a099b30aac1414cd7832a0a0266ac0b905520a0a669c2c7123d334622185de999f) (ReplayFast.packedGroup 6 0x3e0c6798c83018e0a14225872f1db23e027c1cf830842105436a8ed91906167c22582cb1e22329c1ed8bcb018a0fe43598db70606351c3a44f11858e20223eec41511491b567c186d5082a108420d8f110fba1f6c5e5873e9e233e0c21086d51e223e1c5e582c90ea53e1e20a8eea9e233e0c20d86d51e213e1620a841b103d3e0e67986d51df139a66798e689c2338444594dcb85ae16f46e546d59906335406382850daa112c653819b0316105421083fb0d7a2e127b8cf7112e91b56063828508963b646798f830daa3e027c1c0c7050a33cc2258ed91f020b243844f818336062c7be8b85061e0ffa7bfc3031d813df60c5819b00453dee2e081b909220cd42654f798672132a0fac5c303e93dde1f28ce29d4b13cc752484d858e2132790c8390592264a730c2c91cc139f62f9853b0aea313c2b94e638186066c14246858d0a141a641cc831cf63c8420d8e63190633cc7408e7c9cc73c8420d8c8319e6398a79cc54108d53c866418ef49e3b0b244144c8384d233546418f1d1e723c827bac41f08221eb2790cc8319e63c8278ecc831e3936b66d689749ee7103c3db4f6f8a422e5a641c26919aa3dbc6414f71859220aa7b7ccf308363dbc20e82c90e993dbe20e878c990709a466a8cf319053db6164881e9a0713f40f54c8399061dfc164874299071084681438799060e1a7b5c6a70ce13a9641882c91305372e1378ea51b953b6600e8ed89ed33aec4384f67858e22ea751c2cb1d453d9602e8da09ec709a473dcebb1cf53d863c18f5f85921d1a33dc25d0b5e19ea1ecc3d904ca1a62343c4e90d0d31060208c40905f20bc4584de79bce141a7aec2c71dc93d6e16387dc9eab3d5443c4f5984d217da283c4830a0d3d5e16389909eab0b2c40a4f53889a031c6664f5185561a7a083c1070216051a7a7c3171d813d361d7846a9e970ef40384f499a9614127a3c4e918693d162688c349e870b645e382431901197e1fa865f1a85397627d8c349a2b112c0988d149c9f0d8c1c345f79c9e0b1c2fb4e4f9cba21ca3f3ce4f0fcd39fe15686949cf339e473f886e9e83393c43b4f3f826238ca73cc2c71cf1394e729886a9e7b105c4ac4f29935e0af400e8f289e7715f40ea83589e5300841f6817a9d17197c2524c8b828e052401d80ca89e73a2c79484f31e3a322c794819d17660aa479ccf390592107c3a34f39883e1e0a794cc8b1e5213cc0ce8bb305523ce416484210e853ce6210877e9e53106c645cf2904d2322c7904f378136039a79ac5b90bdd3ca613484f31e523cd464588269e6b3ca413484f319163402794c269083a3ca427a8cd50e993ca620e8f2904d20b2466a878c9e670f9471b4f3185921e0a797c26919a93cb63848f2b85921b52794c26919170aac6454f27833a12ba792c3e50b313c8e1d283768da70b243694f21906a0b244c54f1f8c22192278ec821059225720d2c0c3034a0a12745c4f51d153c6e77f8f19807e052a2b1c3bb0ac53c5e0e084ca9e2b093c2b04f13864212ba781c3af06e93a2e7818e691e0639ec279841b1d153c46164886a9e0316fc7804f039e063a02787c33b06b918de0d984ca83eb0a8c5e9416d82da17fc31b81f49e1b070c1ad4f039e06106c75d4f0b890e12ba784c33b1c753c1e2e08f009c93147c7244f058a3e12ca781c4f31ca93c0619d84ca9dff018c0a54efd87aa10ca77dc19f09651a9635285c69df33a047344ef792ce0b1c44c4ef59caa3a2e745886a91db16a42d288ec9de73b5c15b4ed1825a26c2279c31d1da217c422584f29de30ebc1bb4ed19da209a4063819d05093b4622583951da2112c20080bb1dce22f445384170ecd3bbe242852f0a0d3bb62d485a7108d1f5616487d49dd71f74774c2c910d93b9e771875d08322272772c7e9059221e2771c421082a1d62719ce330572054c0a34ee188961002768c31d1da13b7e76b82b89dbb1d3420b882a9db73b5c0118ed9825a26ba764ceb9025a3ae4764812b01c93b5e13a827700453b562d485a711b93b4622583f909ea3b42769c7b306c61e42768ce811d820f6c75d82c7082a10843c04e3382d2051a1d0ce3307413b3e0cf84ae89eb13d461a4ecd848617ba765c5a70b5223ca764c26f05ae16f4752829c9d8f17542f74ec580de11aa65cc51f19713b0e17883749b8f0f6c32a44f389e6371a760c44b1d613afe2e081b9090e138c263482f859620ba75ec3d107f12f0e035815f178534a62928d289d770b2c163880c9d7309bc16b82b89d6f07cc75ac26f05ae0ada6dbc5b91b6d3ace27b84aa9d6302ec2004eaf8a5a15d2756c2c713093aae163898c9d5314842f98b969d4f170424985989d4b2efc15b41bb8b26163c0dd4ea188923a82751c2c910e13a8602e8325074526be15e89af057138d62258e349d3f0b2c4084e9d84de35120ddc1bb099d3a6e1818e8c9d3312340c684ac9d2f16fc2cc4e958b8236da723c51f1c8d3a4e13782be9d2315dc747c4c903920d72746cb8f1a853a2e16487da9d130f54743c3d313c939ae1658e6a8cdb19b4326480b858e202a3f2c87505921f92740c2c71d013a16164886e9cd339a43f54e7b9cf621c24ccc2c713313a0e16588389ca306e47284e818596205a73fc2cb101539f616487ea9cf70b243f04e7990de39de16487de9ceb0b1c4c54e73858e260a738c2c712ed))) (q (ReplayFast.packedGroup 6 0x1cbc15486bf1fca1c746bc841f0e2133e667c85c69fd713b46b54fe986060ee41ab4fe59fd23f946798feb0e5d3fa6679872f1fd23fae20c86be9fd333cc39784031b4e3f9e0258049017604627f2c2a90dbf1bfc16386de9b0713fc6c14fd98be6354a7e8c507030207cc1174d938a4e364c2584c898a3a3222077c0ef1f713e962738fd89d9b17cc7664c7580c231d27bdc4411f4932362258c8c9a9b13b47bd4cc78a4e3f422e6c43f198d0e760478d4c854f16dc2fc82a70b990e6e1ce85dd073523e665684f28ddf116447c86ef19e6106448848e3828608d2428c5b90aa217ba3b8c1b7098d1bbe47187710dde0b1c15488509e8714ec5ec84df189e15d26dfce7d17b123562558e991a651bbe3b886ef08b2117c02b8dbe8ddf1bbc488845911f2059c20c87708ddf238c22e86ef19220b1c16088511e862352649c54119253f8e11e8d0c9fc3015c06e81189d9f09cc13885c11ac6121c7bd8d331d9e3dc27efc0e11b153f7614b81c1053937f67b88dfc9fb7035414c4fd984aa14fc2bb4f259dae008c056812d07ce3c9218ac48b062a12aa7ebc5950b1a0a5a7eac1b102fd3f4e2e084ca9fa312340c884ac9f9f053c0994fcd829a05240488cf09f97010c0654fc984e604ca76fc023025a3b7a7e3c3e506013c9606b809e9dbb170c7924ce384ce338a4d0c42113411f5e16087d69aeb3b7441a4d739ae62bac6ba8ada9f8b02ec65f4fc3862a0f7c1ff4fc1825a02c40a5420b846e082a7dfc237047a143a7dec15701c908360b9820c9f2709a414149f982ae025c07149e593ca3e4c4fc4fbb85e2008a7dcc08901a13e8e3bd841b0eed0bf617e83729f330a6414a8c5182b60392311c5970b2a3e62168c08b18a2188c1684e878912147c650851302e63e8a66cc44107d604bc781843c938f336474389c69f6f16446b18ed69f6b050c1424fb38216027a7d8c5c11ee216627d7cc7102253eb614c8fa7813616626fec5c31bf93e8e2898539040d3e762568595091612341428f918162008a7c0c26b04da008a7b8c2711ee12fc601f8bf09ee309cc0114f6f9a720a1413580229e53031c1434bd5936e2f52094c129015a058c0a24edb8b860f9c13985989db3112c5c2802301660fea656c44719593b2e0a6814b02c604ca5e9c5c317a50e7e030839e9cc702e41434de58b2e0a52049c093012a1662693c06d02d131d62268c749a43122428e82010a1e348409885ed05753486690851d040201840cc82329a430804244851d0a26143c1d88de506e52f565ea8966936f26dc20889b7083e1e023cec79d0822107c3d54bab8546349a00dcbab003533361d9835c8f673484208841f0f65300620c87a6936f256420c877e8f3b1e7420c89b693f7277c3e9841313f52f564ba84130f192eae13784f30bea3ad416b8d531ec6090c7c8401b89e6111c00d85fb079611f427985fb1ede162c7c081650b0a0f2c2908ecd08ba30045ea81371755006e666801a9a030b243c54ccd89e6315c66684f308b217d42238ecb1a0237e66fc8411083e1d126fcc81f08321d0a680cdf91a02120c690c9bf08321e92680cd011116270447381851a4137e6208841f05961d62680c5a708321d5c3d381851bf133361348f6309e6398c2fa8447078e11f422e8bd5026a0a0c14281d903b6062c1af835d061a013c76d4c5799923e9a00dc01b19e63be25eac2b9135e3e8c15e4adf99be045200dc4f3078e09a466685a1088e17d422c847d02ce315c00d8adf0933209c41584130e99006e1348f630b4216c47a18bd50b323e7400c801b09312b7e6668d010b4209a462b8ea50b622b7c7944d019a023dc420982c90f19315e7528ed909e6163c62b8f289f1f167c2238f8e9f5730842064fa999be051a464c4d509b223227d3c447062e0f1c5eb840107be17d42238bb188fa04f45d8839a9f4307cc7d04fa5826210f27d1c01919d53e861b085089f3f059c23e4f919f223e762fa8447077e3e6e23e845d19213e661808ed69f2f120c2824f95879a0d727c9c3631349333606384f30b3e111c2fa85df199a14aa7c8c01904113d765ec845d05b201c27aacf5d1ea93e3e2958c2c9f1b3df41404f8b87aa0f4c4b44f898606351a7c3c841030a23427c1c1f30d092f0e0958bc29f0313cc0988f81003226ba7c0c13105720af4228845519d516ce2d98bd58bf22f527b1c2db1eb304ac15c4ecd85b2150c2f74b4f819a2d3a765c16717f933661ea83d713852b7e2d0859909e6336400c801b0092013c24c83c715bd336609584f31e8633641df85f5088e04d423e4c57825617d42c783ed0036315c75dc2d91d9a0ada1dfc3bf00e13a9622984f29d03112c1fd4e6b8f7a10644f344f38e5613cc7524d4b882a352a734c4210f41352e21087ae8dab10544dd44f38daa13cc3958f588dab13cc3958e6b0da9320e0638d948e57320c7b1872a9907352c3958c8304ee09d42c88597089635e41fd83f9018a0c3c0114d4b9cd2352c734872b04d23e1a6a5c2cb058e105440444318a0a352c2184e6999e63a0439582691cd136d62488db48c6f124c31b472b8e563e0c75d4ec9867612442654ebd86063af2395cf891f06320c73d844b018e329c20083031a8e3354063828503020a0c2258f831db23b247658f8103b63414395472d86260ffa395c72b0e593e267c18cf3117a) (q (ReplayFast.packedGroup 6 0x23127f0c2a31fc124ae05080571f52412426884d509ae24ac20d84590b3a174c2ec9054925713442ce858b0ba6167c2ec85a1209a224412a85750486092415b82c312554156502905384aa324c2ba4b7589a214fc02b833716e941362ce859f209a414626b84d913a541362ce859f13b3275426a89d89f53036c0aa8114866f0cdc1d4835c96eb015c29f904901423ea4205805716ea41262c285890096411e027840c9fa3176c0a64fa99c1604525bac4d10b0a1624206835d01b6304229fc59b0a7e25d42d082c7114d27a62e985d9078a15cc1da835c93cf09540da81ee8a7f02847e8841f0bb6167429f89e700ae27a408e811505463ea24f4c59d1fa2107c4f3841b13d213640b38e5893d3059c4f549e78f5e13643da453f9fa2107c20d84d1208e14fc3d686bd1e8d14fe0b384d10b3a161c2c289e70d7e13540b189e916ea0f1429f877100e1411e20d80a10bb632a47ba8057201340d408e81150546337a7e8c59f0b423d7e44582c712b13d1e2ed85d30bb20f346578ca89e63107c3d74e958ba617641e28bae9b7f028c3e94bfb8b3616843e780a3119514fe29f8bec96eb174c2ec8bfb0ae614f47054b4d805e3fea395c5c1053910c61b184308d4b1474247850e8d0f2dac5a6828b16e919ee242852f09ae1a92267c52f201234da071c0e30f82151479887471fca1caa071c7831ebe3a543e290490f7a36fc3e184d90d0e19ec14f876f0b52171c2418b9103021aa43c184cf05821dec13482851e8e3d8c05880e309da0cec6c58e3a9e8f19ec3c182c10ef609a482487bd090636fc3e18e950f8a1364343829f0ede16a45c88181050a031c82344cf8c0a36fc3e184cf20921ef429685451c0a1f04728c24d094131b62cf8c6c8d0f1a1c6e487c48d0f133c34387c10a8a123c287878305821dec1008f5e8d0f1a1c395c77b05821e0a343c72b0b521a1c3b7472b9ca21cac3ae4e51858e1e0a395d0490f7a120c6df87c309b23f445d9468785ae3942267c4cf0a5241243de851b0d0e1cac3bd4687899e14a41628746899f133c3cf85d5209a1f143438f46a09b41243de84cf0f3e36fc3e184d91e8e41343e08c05891e3012826d0490f7a1e4c267879f08c23dac3dc4c058676151460250478f3e3d1e7ba8f470f893a567a8867b8f060b1c3ae44cf8f26175474a83d10b260f6c1ee904d0eba133c3e0851d208d133e3dc87ad20921ef41b184cf0a5a41447cb44cfa0921ef424187b90f5a16e42f7815f08d62dfc1d98667099e19ec0dc876ea0a31a243358b7ea09b3a546df90490d7e031c1ee83db0b2e164c2ee85d508020a141418045209a2e142a2818f0a5541362dc85ef02be070460a846a9d2b17742ec8dbf0f8641243de86bf209641343e2830f063e3a543ae8f811b6e02d41fd4e95863e0c3c18185d91d2a13643b785a905963a343a3851d0f813a5635f8e951db1413e2a284c4a09b1754618504b8bba0fe27b0c4ed03d936fe35f84e71b7e148c7b05049890e138c8228f60a08f0b2c3a3504583323f8e29384ac9e87112419183f89bfb37f401144df8be614ec26f851f1e8615ca2dbc3b71fc50a962db82a4a08707a40f58057055d41062dc8545098d3a56010801d1ee23a521f1c3e305f93ffe2ce8fff072e149c5f34aef80fa02040428aeea07f0f6c2e180dd081939162258e44a07b00cc031503b807a018a7b5c3d509060c1c24f83631ed540e629284b298c70a7c631503784862fb281ac5db028d3ace28c8eb2a06727dc3e7841313b540c61718bd49bcb163c6f2502f8b7e18dc764802281df1014077502d876e154a815c4f11b8540a62248400a04f33e42b24d77820235da570c10101ee2b82046c08d01a1409624485191f7e3042811c17b040d40861d78d549f7b026c0754ec3874a3b0a31ec15d01d1136e04b8fbc875b00d406542f7875a0bdc19f416b897205ac318863d09b519b61788f028a6319b42984ff98a323fe26f7c4871bdd407e2ea822ea03b023c073501b82b603a280cc0dd02352e862d28ba08b6b16d42e7501780ae3c3a80ac3cd06bd404e0638bd085ff164c21e82ff1e0540461d78372a01b40343a3841b0e85403e4138835083a1d32806c421083e208224ccdf90931338e2d08ce2a017157c698cd31093d40261bf855e9c8b2e141fc45379c8a14dc2864fd183022e421f3c3e7081919de261835a8943120c33b86811fa212826ffcdff0a09401e0228fbaa00b0e2c1e745f98bf217225bbc4bd09722dda801c6730cba129413d83f4a003080c0fc84f29fff05042ef423f847e01c27fec2ed06593fee17483f30611321e28c84f7190d3fc62a28ff09bc3147427b84891bc13fe6244850e9fef14d42ba4ff5809e01342af852d0a5e38243814ff38a6a143a6c8cd9119e61afc20a84170d911bce6b386f29fe3013c0268ddc9fcb123c6444e39826238e2369ccf30d7e3f94210841b0b1e3fc436986f917961ae27f8c6bf084210546d38c8d0d791b4e35f8fe50842106c2df82c70dc61b6c35a86d31d813fbe16086f69fdb0b1c3734c7f8b2204c463f4fe58dce0b1c79fccf30e111bce16186f28e5f110479f471d80d2019c28e85230aa51c466c784f28dff351c36046df863a32e2369c303063a351c37046bf8dbe1bfc35f8fe50e3a013c02585bb081a165c66b86d28d7f3f9438e85bb19e6) (ReplayFast.packedGroup 6 0x2b465698af315a2084c56a4af3842a085c5794af7839a132a578c5911b892bbe583849d16252b4e5698af104322bda563c5b9091e413a55fc52509552a860ca8e6294fb06541174a71860e350a496c7c507761e621f8c3f1113124ae2cd859f0b4223446df89de8cc7174c2ec8c0c8a6313543e64457919222fc26b88c287e30c1c444433180fe01f455042e79806131a13dc3af01570edc28640a78a620cc2016c2e70142115c01683f307e2029c05180ab083609ec331845901c61efa331c02d05ce115c1f980a7014602841f880ab12560b0c3bc427b805a0b9c22b83f3014e028c05083f10156106c2ce866304f61eba495c5d30b0a162c75d8f630836176c3d686bd08ba39a2331c59d08b209ec3de40ab814e16742c2858b0ba6166c3e586c90f6e02ac3e78481093e19c4161877d0cc6055475d846700e1198e331859b206a35bc08f842f0f750cde0298c0b1ff90cb6163878c814f166c2d08dd1014e229c22c88bc814f16842ce841f0eb2029c3af42e7805a166c2cf85a105ce1d5c44588990842116444742e785ce166c2cf832d0842384a196c02d0b3e0cb2173c2e70b3e26e405589cb08ae167c2ce89c90902166c4e885a51bd10cb6163877e85cf00b42cf82e708b21e6a173c02d08ae161c2c2859b0b3e17642d080f301fa03fc22c89c3059637e417389bd09da2ac45328a73146605440ef81cd03b20abc1178fd3098e0ce41218d4885cf16742cf89bb0b36270c22b827b84f62e820c3c24902aa2fb206dcbdd093d02ae276892c814f16842cd8767015613b405340ab8b42166c3b3892d014f351c3b0402d8142015c053811d01b6061c0ed80ab004a00b451040ab80ae03b405380a1022a047415180db030e076c0f080ab09da0cdc1ab859d0b3e00fc4958329065a29c42378abf14620b9c605805294e3015c07680a70142047415180db030e076c0f080ab09da29c42cd85db0ba611f42d08a7d158b39d445e4a7d8b3a168453e8aad9ce622d253ec5a11a8e415a19bc5db0ba611f419b4a718bb6174c23e80a1022a0c0c19b835681570d1c1a68a71005e02aa538ca2d00f629b2055c3f314e228bc53e80530c12184413d80aa94e329c40298a97943e02045134a718c0e191c6254a6f8c8e18fa52ccffb1afa014a495c38f12562bbc513492b804a014c303864712563ff403f8abe925701fc562432d807e16742cf8a6f143e009402986070c8e3ff4173832d14e10cde2ed858908162edc66f82f708790cb61c78328830f03b422b80571466009402986070c8e028408a8187066e102c560835b06ba3ff41c8892b158d061e050900881b7029c0508fd0814f015c06d80ed014216142c48167152e41247d480a7081a035c0858aab1452009402986070c8e3ff455683af065a0ebc802818706ad0cb670585db029616142c585d308763aec76542e785ce0cb20c3c6070c8e3ff40508071030e2ab4495c5db0b3a167c1788d55065210ec78c41878bb616142c585d3030e0e3c0a5843b1d761a4a0c3c6471ffa2ab2053ca9700ae03b422b840b014e0fcc0c3802500a6181c30b892b004a014c303861706863ee4530418794660d0c51640a7975a00945d680a1152e0cec7f080db01da115c2ce859f0b42014c304860b0c221894330842511da171c351867314b2224c44b886b014e224466d82c9000e061a52cc05701422a5c205811901da2eb402984570c0e185c7dc8a6503b609ec52c4bad80ae028454b840b0232115c519834703c228c40428a26952f167c2d08f5f02ce166c54b85a10836374c1638974952f168444e82c712d527a62a884c681b7176c2e985d901b6015c27e8b9f079a32a41ae8573009e16da29fc11503ca045a06dc45701da015c27e89e91466009402986070c2e036c29f8a970b36167c0388e951b4e1c9a54bc15112573ee4532453f81da174c2ec82550aea090c1238249152e2a3c0f78ab917b6042c53240db88ae015c27e89e901420454539804b01b601c412a80811545036e050811501b6402222bc53f209213442ce859b0b4224ac4968b7508ae3d1c5d68bfa9e8f16742cd859f20b9115e22b806b209213442e985d920a5115e82484d1125a2dd422b906308d23a568248e9500e1115e8248f4708ae32427a3d0490bb6174c23e845b170d39a66488b8708f92dd6268859d1cd2107c8358f4716ea1f1c836c4d70f9141ae20f841b20ca13543de4e6989a216742cf904d1e8e41a426a8e69139141a64e584210f452eb65d688c509a62342833c767030a1f2a832c41b083e1efa831c59d0b36167c82e859b0b422eb46e888bc96eb413426c84d516e9418620d841f0f8541764eb89df09a6276a5d6c59d0b362fec05187d309a61f2a5bac41f0f9924b682485870b0a162419d84c509961034123815d175924ae29f84d10b0e16145ba892b067606dc265492b8a7e2dd42cd85a1125624b44cc88ca925b4124268859d0b4224b4826841b20ba417e75588bea0bb136422c8a08925b162c2e9859f0bb216847a382550aea090c12482b720ba24b41618892a0bb106c82bcead116d24ae29f8b751256415a82dc2c711c9415e5ba905709a613442c585d30b3617642d0905b10f6234412a85750486092415b82c110cd416e5ba905709a613442e9859b0bb20b1c4ce905984aa150c2ba50578b3616742d090559c32)))) (q (q (ReplayFast.packedGroup 6 0x3582111c19518c504ee294823481c718d431d85ed0bc625dc07185a911fe0b1c16482c1115220b449c82671a823ad43dc8223191e107c4e240e38b5223fc2d389e101c61afc16382c9058222a441689391b8232046718ca503fa04ec76f82a1834232da071c3db0812140c4e2841f058e038c15088a88c7711642a8854f0c75193616b82c1126118ee2fa845f088e169c38d8e688c6b169c2d289fd08b2278a315cda90c56107c21089b88c5f0e943174631a0ca41a2316c3af1a1918ae6d489ed1b5210744e1460b8c161f147b987a88c5305647a6461f84de3f2230dc61b166203fc571461b81f203cc56d460b8c163dd43cf460b88363762301c78f0f26106c3cc45038b1e165c14b439f89a61204805438786c60e1c5bf437b918e135c466433f9aee2b0a197c3db1e8508e613680b1197507de18b9028835b149c25841a9860619e20b7c0c71cf5044600880b11dfd042e28e82010a25034628d852909e5033e294839e812f16542c6829480a3149c0cc8dee8013092467340058bae0532001c41508362562000cb35161a000c0048acf00020012004c11116ad000e0688b1a800301ec582810b0c162c6400180510002012c03d8b0518362e1c69340058c162c64001805100021a3458a8b01080a33dc580860b1632000c02880010d1a2c54608804d161212ec004864d065d00065678b35161a025c001823d047208dc58e8b09161612e45f186310c76000458a8cf5000a100c07680e519ed0006567807b160a000408580970006102c0724001960233dc59a8b0d04722c2411d8b11051608f458e84b9046e2c2c5f186270c0e18b45da8001019d053e28e823481a708f46084097961e01bc0a781ad161205bc58a80971602021c3058b3516322c340d4823d046e034c58e8b0b0c3612f4577414f82de2c5404b814e835b005c001860b166a2c645868239182106a604b8b01002e000c0d4416f8c162c641d9816f012e2c0400b8003166a2c340d4cc4f1622300c1458b0882df0ecc0d48acf00fa05ba0d4c3490c5505be58680971602021c583823d047208ec11b8b1d16122c44585860b16320d1c58d84b9035a180c1a4861b159e33dc6394127851606a204bcb0f012e2c7411e8b351619025e5878b35161a08dc11c8b0b1612049c3148097096a2f8a04bc1270c522c3c59a8b0d04722c2411b8b0b02de2ce45878097013201bc00f8407067d049e04b8b03161e2cd4586823b162208dc58582b304722c240b7806f010e007c31a861f03ee049c280850308560dec58b4b0f960e182c1d48b18960f005c0018070837709c40dd8ea6800b18c4313863b0c0e0cbc002805295df180c0d6462b9632182e03f8083161d000e3058b0d00062d44567460b80062b3c088c11101022c120a7c4051601000e3158b0900f62c140a8814f02a62c045818b1105162bbc5838c1f176a000c3058052841f05ec1074b3d891e142c2634b35810201f4587cb0502222b3a315cb0f039a18aa583c151029e2c045fc8b028c5705543158b0495df33dc0808151160918ae03d8ace8c330ed419f415b82b603aa0d5c2eb06cd044608881cd161d04460d5804916b22c640888b0b048631ea088c1ab16b22c64024861900d60444619461996120eac5f68c1b02a6053c5808b1116060a2c31541ab83560d3c5ac8b1883572cd458d8b09163a186459e81aa8c332cd458d855916ad06ae5838aef02d503460f08b0e801702647d340098012002c068861903551936325864d176a180c06880070355338602480708217042c5874bab85ea33925b7c15d01c904460888b0e96b302145abcb0d16a3077c58740d981b20a5a5a2c3891d852cf60ec8b0e9673368c58a4b3583ca2c3a596c5f300e2324c1d48578851b057c1464b259c962222590c2c312292bee160898c95f3107c21089c895d724bc20e893e95d3205c160880490a7148c12b8a7c8987260c20d895e85ef0b4416282c910a50a36261828d08d20bda561caeb01f22cf2560c0f901fe04045964a0d941a085c1098b24941b2c8410a8b4485c7289c1718a2a8feb0b043fb4775900e203420d88168d5b403480745cb9ee232ca146c5f308d2130c12383b5067e00840de815d02aa2eac14642f987ae2bca168c2c705960b0c3fa428d88d2130c1da8247067e00840de815502b228342e5828905f2005400f84fd05de0a343ba86ad00c629f411781c105a11dd62b4825700c60bee226839885a313f42be83491ab231b416882fa8ea336f43ba82c70ea10b461688b6f00fa2bea168c2d120622ce2168cac105a201ec57c4ac180f62ba217dcb3516a22d5c1688b58851b11a426183b5048e0cfc01081bd0b7a05540ac8a0d02ba0bbc17d8cb9002a0a340df8fdd04ce08c40d3428d88d2130c1da8247067e00840de85bd02aa056450684c3048e0ed419f8021037a13f4177828d0ad207241af428d85f2005400f84fd0afa0d240f8828d053e31a46ac9034941b148c2908d3c93bb283420e89dc95230ba46704a8f959a2b0425e8a8e951b2a3425c84bb15852a3654884b7151935f60c08daa9adf05540b4438d871a10d48104d49888e059c6544c0d837207ba605c29f17a12fee2238c2c97bb0c741ca4bb7888632c25d6c33b1c9926de6fc82c9136d2c4e2f983c90a4215ca579c3631e9210b256ac529172d2b4e2c885950989) (q (ReplayFast.packedGroup 6 0x6040f386e9093e0c0c12685a5009e0d5c1dc90268dd31694149870709ae2e3a36cc2930e0e135c5d046b985261c1c366870309ae17e4033804f009a012435c81ef0302093412c81990e02336c339868f1a261592366c2930e0e17e4033804f009a012c02484ed09922bc429681ef049a096402887010d2a1c243668e650dd11b3626c85a911810a4e149870309ca013402784c90bf201240f7856906b91ae62fc804d009207b2343c52319490a4e27e82930bf2013402481ed03de095c343804f009a239a343c6cd1e7e1354380819d0df50a4e34386e905261bcc36c42938bf2012c02682930bd23592343cf3f0bf20134024868709a213540f681ef0e02095c0ce87048d0f17b42fc84fd009a012c34345f98df232ac35f85f905521c2421086b88df332ac35f86f90e0e3fac381804f00921b4c27c870909fa0d6c1818d470e020c747094cab8df237bc38347058d9a1bee16586d88df317e438486f90b7611646bc86be8df31be437d46fd8a5e157a37cc5f90e12383c2d385c70d5218143518049082a104420c86bf0df21ae422982a305521bf437486d907ae097434c847f1c861c147fa8483090a0ee4380870309c232aa721cff10e0612043808e17863a2fe22fcc5b10be233b42fc4e0f89ae1c0c2dc8e0e9af335e4709c41b0df117e627f82ad055617e46c84e0f809e013426884d91ac21c026fec48109a6127a6f7c3cd009213f465543e98b2e0fa46f4c2050579378e28e820119460aec2c585950bbe17946444ddd8092012c08c4dd98a1a144c121902284830904619409d813a3bfa6e2c52f16ef2ddc2af4dbf8b763b342f98ac30ae60b6c60848219f0a20a420888209b7b007c00b8c0b187e318a6d3cbf5045d10de21b83af05f9368e5c283fe8c573b746fe460b8c56182a6cfc3d712b535fe6bf846a86170fcc017830a90a317d442843eb8b320fa61f583e900452536489899d059e25326bfc5f50bdd35f60aa847c9aef12142978af29ab316942978e4111821aa43028d3d810a157a33dc5a50cf5348e08583b1191130061268d7c8c73080431c4b7d882230025bbc37f0a0905160568144807300e419448e796fa2ddc5b5476d91ce348c3b984110ed9348e209841f11f9239e3b588e7083223ba420c2c917a920f62028b64907320f442084d3107116de2db85ee9a3717742ea8f9e99f716442cb904699f317cc7fb4cf78b2e0f7c1f08f7d191d33d60308529074133be27e8b9e99cf07fc24b8fd499cb139c6914ce381ba0a8c6594cd189ce2d0a65dc3b106e532e66638e429957013c1ae4c6f8312065c0114c5b87b6333a4d0c41f1341283e507841d13bd31560e6829c989309440384c338b22162c2cb820e817f0b1c1bd40af815e02fc0114515891e1452466c7db1199307e0aa8c328a6f145c29b401b8936006a5a1cb4317b106ae1bf81aa96a314a45a8464d88da193247fc5f311fd0bde10882f68e5b11243964aa185522a825fec48f20812fe62448eb297db41347a34be3821231ba5e9c5bf1d912e5e1d29004971b145c7f9423f809a08fa5acc51918b51a4e0ab869296af09cc7d64b439ad639f2467c44517f918a621d862882ef01040bb48b9818a02cc6da48a3888a14941e38319073122565808bd88ec7112c05d8cb086f733cc467837b11721d8c20d88948ec72d0c4518b5717961d8a5abccf3119e0dec21088b8968733cc467837b082a22e259ac24d07721592388c4410e2123562918c6c919b2b5427948af89f639fa43bc35f05de0d72431c3b317911f9e18f83fc86f70dec4678cef06f616c446746e589ee23521bdc453115e116445183d70b4e2cd43f3837b0b8e1a8c332842f023e233444a859f088630b422e845f0dca21dc160886316ae2d0c0a44b57844a01c416c82ba919b116420888a2918333ec2e3437b919a0dec26c88c096a30c645a4c4f71bc52cbe2ce8b2e9687059c20c87629183014446049698b3e25a259ac3cd16692ce616e8d52966b111c2fd847d0bf61b9459a84fd195d2cd629187e696632c345c082b68a2b151463c85150a3a2e4a591c5bd1f312c7622081311dfd2c6e278904496330c6465c4a0d88920fe202cc059141a2c8a58bc40d011e3eaa58ac20502fd2c4616b82d0961f147c25642b396ba0acc5b04b0d848a06f2402c4810f3d1f6e28d8b968eeb13fc3ba841b0fb6201a3fbc0b919551f6e3ba841b08da1ab472a82c10fb63cbc3fb4775961a1fac23687750d5a0b047978804961b11b4163877496170b0c4024b098b4a33e42af4b07812e131a582c59504e609c46998d7e96070c6481c46af875e1aba02cc059141a2d0c10c8b489603091462a4aef818602c46da44eb84fe33c2152c4eb05492b8e0d88bd28cbf0c1c32f4adb812a385a0d1cc99034606b2567c535158716ec2f985ee93fb144c11983b11aad27b61548e6293c7057c5ec49e1993212ba4e2c51d040208ca4e1c3bb0abd26e629085fb171925a62fd8cd08543030c15049398a46065c7074931818632da47fc5350bdd23c62f9905891ab235474c8c991a663bea463c539189120b67c082848f73346c257479f860e127a38dc3251b3d1a3624384e11e25038e2d2864d13fa16a447f85a713c2038c33c464d81c611642d385a911e2168c2fa85ef0c9a25a233cc33b0c7706e46ee463584ae148c5cf45038676) (ReplayFast.packedGroup 6 0x1c8400c8d8708b218c2024c01709da003c00c84190d85005e027804906ba019c027804b009a005c03285b90996362c7f88d63099214b402483b900d2097c391871f0d9a0d6c2af83030d1e19cc6a1425f8032013c02485a708321b14360835b09b23a6a034c01904be1b1a033c04f0096013400b85b90996362c7f88c350032012436487270e760d6c1ae83030772105c35f83c70e1a114c1c38728802f003c00c86c3186a1ce420f8419002e1c52032c00f003213f46b58c350d86186c39c40179b0e1c82007c065186a019400b800f0e6a3cb4024804f067e0d741dc835b0606120425a8019009a019c0f58195055e1b9c1618d670ded019e12682570e7a1b6c698856480cb003c14984ff1e560a4c00784ff067e078400c86c90096012403282e515c1019600784ff09fa1cf419f81db03c212d4149806900ce0e4c03285531b563fba032c0190d92013c025804900ca028407980ff15b235ec572406580ca00640b4844700961ad435986b7166604f40398b268d6f012c297873b0a3a08d4616813d14811ace02580490d662b9a35ac065003205a422386c9009e012407c86b315fe101422c87268d670124297873b0a3a08d4616813d14350e4e00c86c9096a013c026804b00920e4c6c686b316762b7459f8073097a2c7c5a081430e3a178c2ef46b3809e012407c8aed080a1c9c6c384590dd50e4e025804915822b740798ad6802f13dc0078293009e012c024835b063a30d400b87271b16411479540178e32006420986c8801f003c00c8017072613dc3604393802e13dc00786b71b0e1ae200bc5a50526003c00b839309ae171c354860500d2013c024835b06ba0ee45c186b30d6a1adc18b83cf08b21ae620c871e8d6f107c38946b5801e169400b83930526135c2e386a90c0a0124027835d07722e0c359804f00920a4c2d284d70b8e1aa4302835d07722e0c033804d0d6a09640f5819d0d951ad6027804906b60c7402590451b161b62359c4d70032013402486c10d6637840cc86c503d609341564017802e003c00c84fd0c361b0435a831d0d7e106c35d461b8c361ad602780491f290e4e00c804f00921b1c39984f706b60c7420f8716802f013c02484fd06b5003e26a84811c821a8c339800f002e013c0248f8907260d6c1ab84fd0e160f1c30dc4210d7d0e4e72086a30ce6120426a837d0f3e0e4a238c0c71dc10e4e034804f00920d6c1ab84fd079e1c5c62d825f88321c9200bc019009e012436384fd193a0d6a007c293067e39043518673090213542e28019009e012466d849f03020c0c00782af002e0934127835707722c24297825f0d661b146d586b684bf108435f84190bea116436c86d10e46110c28e8ca4802f169436b400f85260cfc72086a30ce6120426a849f0606336c0c085550b4a013c02486d706ae093412783b9053e2c2429780171ace003a00bc01900d2013c026804b0da60f3c6c89049081a165c14e85e7002e14a41c98234802f1b2c149400f809e01241ab8019001e0f1c00b859f0b9a333c1e88c1f08e2018c239851d0dea0dec12f869888e3019449a4017801e006400b80cb00ca307c22984710266051a00cc33f05460062156c5a505591336297837a855b14bc46040198dba0cfc14982a90d720064027861b067e076c024835b099a060415482ad0dba1b8c18186cf0d6a3232367c2931fda0a4c2d486ed0d9e341416386e08ddb1cdc68287308033003c19f82a90c36006436e86e3034e148c2f98c6d1ad91b8e19f82a903b635b402780491a551b6e26c84d30e711b3e6a387328d6b164c2c7804f009a302230dc61b0d9e095c376461b8c361b741498069009e012c02486b51ada02ec7a7844b196204540b383cf06ba13b436d46cf85261b7416486cf191a165c64786cb858e1b2a36dc2c70dc61b8436d8f7f1a8d1b76149861b0d6a106c20886bf058e116436e46ed809a012468146eb809a01240f58da50277018409d46e986322fe236bc4d7009e01246a38fe9204d1b3626884d91ac61c7a30dc2930c360cfc1548fec8d7b17d479a46b585520cfa30dc2ad067d133626680490096059c08a8293058e02e436b44cd8d7e13343768d870dd633cc20d86f0899b1afc20a8cf30de10cfe149833f0c361ba435d84cd058e17e435a44cd8d3e0cfc37486c90c361aec36684cd0d7a169c181831d0d82351c3618feb1fe21b1c36284d91d1913362218c5b099a2f7418186ff0d851b3619f861b0dd21aec6c386e9067e186c35d82931b22031c36646e99fce0a4c30d8ddd01721ae230dc2930d3e186c37486e7067e1b2405c8f931fdd186e19f841b0c361afc22c84110d79186e20d861b0d7d1b367c986b785821ada30dc04b0092059c08d433f8096012400b800f01da0cfc36683ef0196186a366c33f05261ae4366833f1b0e1ba420c86dc8dd30b1c14946cd85260cfc34f8fec8d730b1c36d433f8096012419f86b90b4203b434f8065009e012c0248169088e1b3405086e90e321bcc3938cfb089e0a043948c1f08ee06041ea835706ba177c18184a909a20fd474587348de71a7c35c86e908261c62374c6b90db201940768cfc8db3107c20c870e8d9b012c024861a8d73012c02480c70c3517e606383fd0b2e0a0a149c5f905261a7c38442938d7213dc38082930e0e1b3438184d709021b6402485f9009a))) (q (q (ReplayFast.packedGroup 6 0xc7c1af803508010d660e1835893930f1403846d58daa272267ec2dd00e10b4e16982d500e1017e1bc831b00be0e823fdc2c90ff533ee2ec85d30af933e63868572857f032415f48b9889622e20bbc17707fd20ee41d83e499ef33dc3ab8419111533de208841f0eb132a62238717195120ee0dc84d10a762f6416f82dd09920ecc038454f82be01c21f2c54f07ca136426a899709b2135416388c904460b2441d49eb861e008a2a7c9eb0cf2153c675c55119c711a40384bd389aa2f4a662c26f0b7a330e2fa8f631d76239e38288e699730b1c4644c9b858e1e2a4f5c3e509aa13644f58c9b0f9a10644fa4c9b87ca27ac26a84d91a8223245e9c2c7132d2c1e18f8c9a9173164c45c83fa93d72c1c5e947c3997227ac20c87c29973108420a87b497a70f9426c8bd3197132f670f8896997306e42e08837181b32e416382c110c92c1e2e081b9054632746a684d100ae07b45c38c0d160e096265cc923058621e245fc2c711490f9645f845907c932be02b82a309a232740f68b3b004631a41ad42bf816a008a00ec26f05ae0a7422f84db01ca0afc00e8d5c9957106420887a0960f170411d823d160d32761398fda917f22fc4f883e5195e10643e448bf993a135c4f783e5131a32ac3e382c7117e0a7c80989d3883e274a657c1670546015c08e80bb08222752655c1670546015c08e80bb0822274a64ec3e502c7058c6484c999c2a2242648c8e718df117c3824c518ebe0b1c3c24c0b818a24d241bc26f1d720b5c26d829c87cb0f9441b8d410f92302c063841f13a92f4e2e08d4104ce13446058dbd053e318c0dc8713052a0a645e98c50906f0f9446183e51ead1b0622584d118dd0f966488d4104ce168426b8c0b1b7a088c63180c30e26031c6a6883713a632644f785c307ca0b144a086c109e5326626b84130f8d3246648863b1922325e16382c110bd324e0598baa8c7718ec48e480f858a203a648c4d720be09bc2a78eb51ec631ea637cc6f189d31ee800807098df22e46534c5f8a9e35340dc85c100aa1ce414a829905ba317a31dc2c310e5153e19c854f0c7531665ab8f98989f06e47834c4995b63a5a621c26d188517ee1818c5a879717ec1e5844508f9310e0b38c771b6226e481e8fae987f031c5c68db8985302e41548116983b018422681488d272e341fd4549888e059c0a38693022d151e2a3854900e130461378f58981f2b3c3144b758e2a2dd2033c8d50b3e112c0334ad18a6a15ca02cc05901f22b4233fd02d0bdd19c6338867f0a0d302638183fa980f0ffc00c83e107be06840c7802297f305440744bf188ce01c25f5c45f026515962b2814a97c302ec22585f502ce053423e8bf11dc12cd60638f9290a32cd46c4416385ba214208cc1b31abd03ae08e811902c603aa5d7c0c7181510e62258c8d0176059c21c814691cf111c37643e988be239a007c00f07d12eae0078da29747003c6e643eb801e0faa5c7c00f1b7d18ae007862a82ef003c0bb4b8d801e33da2dbc00f0b6d2e1e0078c6e970b003c62440af801e02ba5c1c00f197122e600788b8830f003c0c34b75801e32ba5a1c00f181d278600789e0960b003c582482d801e20b20d1c00f034518b6007862c95b7003c56d4b41801e36d2577c00f15dd231e00788c6967f003c5f04b3b801e2eaa599c00f200d034e00780d28013003c00445cb801e172a596c00f16592c9e0078fb0963f003c64c44df801e137a584c00f20492bfe0078e4495e3003c8174aed801e40da573c00f1de52b960078b7495c3003c64946e5801e1b9256ec00f1dbd2b660078f2495af003c7054623801e188a563c00f1f392b060078fba926b003c76c48e7801e3d7239ec00f1f010efe00783be8e77003c7b74739801e3dc239bc00f1e951cd60078f7c8e67003c76b4731801e36da394c00f1c691c9e0078d328e4b003c69f4723801e301a390c00f1a191c7e0078cea8e3b003c6e74719801e325a38bc00f19211c560078c7a8e27003c61f470f801e310a386c00f189d1c2e0078c1c8e13003c6084707801e2eba0c9c00f032501c600780708e0b003c5c34023801e008a381c00f17091c0610086b48c5314d464482010b2a316431482bc8dff148c5a146fb8be616f416b8d5b1e7217ba37cc5290d391bde0988eb88deb125479946f384de0b5c67146f18d7e3222376c00f0bea3e6a375cba30fb6006a373c5a119891b8e0c08d1c85230a4480d46e183e6093469a46dd8afe1e7a29bc00f0be62b5412b8d350b0e161447f853703f62faa36dc18113d91b66294806104651b5e3028e510ac11b4e0dc8bfc8d6b316435a8b8c8da30d8c66146cf801e145c29a85f30ae61acc2868c4f0b1a23fa366c2570d651b2e0078c4f1aa514565638bfd08f61452364ce391ef51b1e2cb8f7a8d8b06040508cb68d870c1c1cf46c18b321afe0078c288d7715147f246b9801e3e3235bc2d90a9a17ba35ac49520211ace28b8cf88c3714742ef4145825a05122b2cfcf02990c4e1898a0c8727003c0618f90867f17ec72b42e5811e0392005c00b01c90ab61748308803300641424293818e323c2cb83fc84bf031c034cc8f0b2e0fea033ccc509e5019628e850e809f167c2218c2c809b10fc65e404b8a5e3c52024c4d7055900662cb83fe802f0654647400f801e005c27f84ed0e72003c00b804909da) (ReplayFast.packedGroup 6 0xf840c942f3833a27b2147c45317d5083e279820f05820b24401420f902a0b14491418d8552168466a80b91885037e26886fe813f2f3c164891c809b2134470400b89a20f942ce85bd00160134244851916b20c5419387390b323a64381404d80160f9418e8b4907ca0a3c005820f063a1ee404f818d033e0bcc2e583e50016027c0c6819f05e61c0c4f3828f041e0c742de848b0b2a2c7c7ee808f01be0ffc02685d71d8a19fa245c3e50016027c0c6819f05e61c0c18e87b9051e083c2de859d0b3209bc25342f3890e3534682409f87ca002c18e87b9051e027c10784d11e1612bc25985930bba0ffc2e58f0b195609ce0478b6e841f0c742de84d10a3e137c2f98bbd0d962c1478283150c323cec68989c902ba3f7204fc00b051e16f41f2859d09a20c74245848d03723b3c0cf818d195d002e2de83e50b3a134400584890a32370c5ac90451d32067c04f801f04e616641f5809b1fba0b5c5e08ff9188a152c18c8372813f1464244859d05e5002e1f2880f00160f9439580d9041e06642e585bd051e027c39585f508be114c1f280d9001619fc0da861f041e067c3ff819909a2228c03186b08c3f136c30f829c841f1cac48f83e50e5603642fa800b0b7a17bc33f8243047a33141078527045d083e39580d9041d247e16e8c908fff1674678891f01251cae14785c5013e182a107c00b094d036622f8bbd11cd027e10782730b7a0a8c06a829705ae0f94005809f033e063406c8199094d083e1f2800b0546027c0cf818d01b2066402b84d10dca175410785cb85ae129e16885ca841f16f433f85ef036a08f40f740d98b7a134428f85f3160a1ffc06a8c9d052e06fc6898cc0813f0f9426885bd01b21cac2c9805710760a8c0f681b503622bcc59980d51fae167416b820f161e129c12c80ad022e027c09b8232961f2d2412c4af38dca149c12c472b89a2015c15181ed036a20ec822825881b3147c3658541177a0a8c2de84d1161e165403882df01b1002e1f28ebf09a216f40dc8487051e1674588845f15e6002c76785ed0e552c4614785c50c162bce57983e50b7a06e4243859d05462d5c6a689aa95e70f9475f855109a216f40dc8d6100a2137c7858831868a09640f546cb8be613442b986cb0ae9102e0ae829c851f0f945fa8af308160a3c0ce81990b950a3e1f2880f1996102c5fa83e510622bcc22c8d6306220c8439c85bd16222f2414e8cb30baa06c40e681c7051e172e5c18ee48817332c1f2845908160c8418887390b7a2c447ee85ca962316740708b1f081238da2e5c3e515e62fd4418845908160c8418885cb0e7216f414e81cd038e06c45e485d516220a3e147822e96232efc5d7440b87ca2d245fa8af31622102a6b2c63109ae2c8a6b1c40b19970b7c16e8bf0881720c42de84d11996038437285d50a4a19fc20584ad06a9332e41885bd09a232ac0cf8fdd0b2a1ce455f83331f8e11847784cab895e12cc2ca85d517912fd62348467177a01c2579caf307c92f262de829d036a19fa5dec2dd0a863f625d7ceb505a12e0e26b87e493cf0c7422189e68f7306743dc49e789a2279c5c183f8975b333c4f38b8387be0f844d5448b863a015c611848b07be2ef2246c4d1095e12cc2c9848b091a177405783fe9693149c5a44b3389a216541398727095d2c8e83089cf08421e9a418c5c30b3a134424485191b862d6441890451d320bce4d58b3316760bcc1378dd895e713445d649ab833e063401148a386320f1c4518b5913560d524f3c4af0966164c82547b989a212bc3dc848b091a0afa49ec5271705247e2ca858d163e023c14e44ad80de0f3a1acc359095d05de0088327095a134418a859d0956164c2c6817690bf02cc1fe428f89a207ac0f8828f15ba2fd241dc057054607c2418c59d09123b6a407c19d18c5082610482371bbd1ffe2688727163e12aa001c00312d610444ae44ad89a212cc2568327163d18ae1918ccb1e850f061e08070830f061c08a43e589a20f94315845d079a117c5a18ae10aed1ff62de8eb5177e00723f1c48515e51bee6558f3113751ae635c89bd08321e8a35cc41f08221ec2177c3cd1792327c1d982ee8c5718ac35c8983058e22d4164822310611ae641d862b07ca13543ff86fb0d7224f2315c3e50be620ec3158baf00ce1f8c31dcc970c751f8e26a85f311aa34c443a82c3123d18ae1f28d63101e18ac37d8c970d7316f426885a1053e099c6a08dbd18c61ae4591818b167631a4786462b9ac60f9423385bd08d22d0c40782c705920b043f182230c561ff23f1c7e31aca217a407cd6307ca257c4f386fb101d279e1f2846713ce107c3c24d63907613543ff8d628df70b5c60886fa9a630b1c3f247ff89aa0f9441d8d6708ce11a42de82c905820b1c69882230c561ffa698c5f310c21f9476689c91a61359e1f28467107613542de84691686359c43a82230c56204640882c5123d359e16582c31022247c6b2c5231d9a2cb24f3c4d10546015c4f38ad72031358e20a841b137935761d48572923b0b1448e462b84de168414f8bb31f26088c0cd818b0e2613cc24a862a9ab71ef420d87a0901f247416188730446203a69fc30f126934ce16082c90ffd228616388a0927b22dc161893c9a63134429187190af934ae38185989a270b7c16e89c89a1b167c1ee85989a0b167c3818b269a07)) (q (ReplayFast.packedGroup 6 0x16840708f770e6907b637189ec83470cf426f41a188fa182a0bfccd50b2a13b419d90170b9638ec2a88714828b0b6c16c80708233367c4ac40df863e0c3c15f87031b71027616282cb10c9024e2ee85990126027206bc11901be002c26885c50342035c7aa8c0d0332331c82280511692149c2c98595063a1c9c3eb8b31197a04b415e821d02fe015c05681451f6607b20bfc41f1129035e0d081190016134426b817f0ec6068c0f48cc716921c9c056820b02ce035c08e420b8dfe0b1c4c2841b12c1068e243805105a20bdc22c811d015a1b9468d83c3178601c40db89e882ff135c0d081190b3a037c00584d10b8a0abc0d189e7088e05fc0f48527185907a66988e9f0fc905fe69480510d1a0b440bf82771f6e032c1888335163a2b0c311417f80a234a4243817f1e1626c4105812b02620cd456183010b1e132c0db870506b105fe02884870622082c0bf89af025a1c9a0bfc1b303d205fc11b825884173b444d541a38342046406f82f700a22d2418e8d648343046406f84d10f7227c44ea81a1034a068c412841f1a021d2a0d0c11909a227544f887b909ae06940d181a10e560b243a4841f10450686268811913aa067414280b1034a27843938b1f03461ee41f281b302fe068411c84f283432e541058dd70991046631b820f01be04644c882c70fee23da08cc20f01be18dc4108f55181a1e2c08c8cbd08b210440d0478b81be18dc410891f112a106445f878a9043083c3fbc7f7041e30fc06f863708b21dba31bc63709ae136406f8b17104218dc26c85f7123e05dc491811908223262491c4d90c6e05dc20c8c50923f1164107482189b218ec31bc20f09ae136431b8afb128209a466a87c7187e274a31bc20f001613444108aa1032a30fc31b84d90df518de19d85bf0a0718dc2814821841e136404f826919aa116426c820f187e1bea298c1b31245083e06f85311312208448f8aa1041d2626298882101be083c5508c0d0232262420d8cbc93133d9c4c441199d82323418f830f07c22e1c08c482195b613642988aad10422c3c163841512d92c3e26c8415113d22167a78fc5110a2dfc4554821955a2f2c26182c710412b6e29884d915422bca48fc457058e2642298c0df161e2b6c2988421123d2c5e755845695f7135c26c8afa95b7037c5878b2301be002c3498ada961f2c3c26c8c5108422ab2587c0df161e1e1c5914b11831624d2587c4d915e606544f5861e960b25b4208895e93d7005c1498d3904d60c7c4f54af389e6027a56dc7c309b22812561c4871e460ddc1ac83b10991282622184ae940b352c73547f78552059c3fb43e593aa0674142868d090e16741f281b3189127a62dc89e8847313444f083110b3a1cc422983ec8347331c11c8727034527d60608d1e823b015c22381671bb60474083ccdf020d27c60ce89d505520a023c5c78b083225ca4eac59504d609b43938f26844f089c03147b9863a1ee24c8c99109aa265a49cc0e7203a0f846dc47c993e213544fa45318a621f22499c33506b5248e0fe817e82330464381468d833e1a323b7cb7d1382107c3da476b8ede106c210876a923f281426a8a088c571494315491d9096106c422490d8016242426a890c91f3106c208889c91ef232446148f5914a10643b248eb91d6104447a48e993aa10444f848e19176234e20d889691470c745a4411983fa046244acc9b0ec9068645f897282ef227c163896c81bf05dc0d080df0dbf112c0638c07063e0c3c0ca873a81bf05dc12b80df0342148c00585c509a21b7c44a87d682d712740b5484f909e24d244ac1890e063a040598b87109f0c3c57f41a182ee13440d0852304ae213a0d0c3c5079a06840bb852309a2095c0ca8853046a22542f988f1194a30cc7da489590be0b6c38f487586762bc242fcdc1190204ac63d41a182ee002c2e284d10342095c291805103321f5a0d0c17709a2095c29181a1109f17cc2be41a189a205dc31a80df03421bfc26a884d916a208620d8890834313440bb8635078a068440ac2c70005200e71588748fff0b0c66941a188d206823ebd043170208ba06fc0df02ed1b7e02d89388a7b369c0f541a18be6148c268871915c215d205ec1a1017a32da0bbc53d0dbe05dc3ff844b09a20f34376854304aa15da3d7c4d50f5d1b7e401851f0dca004436f859d0fad035e06b8dda902311a45708ac2900714f44018d4908b21bec26a86b8900714f43ffc4f3013e13543f6cd3310211b5672c86d48fb316a442743158b4a0c5236fc4d10fb105de28f844b0dbe0c740bb859310be2c7a3ecc19d158d1dbe3b7841f11d11f5e47c82d08f0f031c5c68e808ef718c426a861e8e57258420f87868dff3834449461f95f2356a29ec4d10c3e0f3429e469388962f2c257461f8c3e112c17b80c70d2517e6162891a8507031c2fc82830d630c7c187873c895f16fc19d83db162e329a143c2870336062c257461f8c3e0f34268853d9f4a32a429e83391d21187e00584d109e614ec44a84c90676000c30cc2c91041172e15487f68a0727b426f828501862b6c58b44df8b2e09b47d5428785020a1c061873c895f0e4c39e8282894f129c16482c10fd9129e46982c50fdd0bde27982d185a20bdc3eb87d8891b201c1628914891724cc20c877a87cb16fc28143158b4e16a447b425f8896031c7e1825f07f6) (ReplayFast.packedGroup 6 0x347418389510eee1b821e1c0d7009604842d485c70d4619cc332842f12be16a42e386a30ce634746a18303088e059c1e18741828e337c6ed43c3830202dc05c80ad10d63bd41618057078510be2238167191a02ec65f83d1028e3b8408f83031a8610bc4bc45f98bf2203239fc2f305ed187e179804a8bff149c37241218242000a1e1c6eb09da24cc01186eb122a2d043998530824316a402580d71c063b041818fc50ce619946a18f4f0ec625544b68b7f12f1012e1e1804b0bfe04843d2841b08b21f02090c04b07860482301c44303ee33245eb8317078e0f7c5d845ff80960f0c3d9812182421e221e1c04b083e17fc1e1842108b227322ffc3c30842012c3c3837b058e112c1ed83f90606012c4c38a0917ba26546a3898e8787107c20c804b12e226fc090c787017d012e02583c30242012c3b487870e9d12be2218bdc8243048402583c38b8a1db422c876a8243012c20c84210242112c3c383c317ba1e8a1e1c7870896012c20c842102420f0c22c84190f450f0e48088f3095e0e547c489028243237422c88de80970f0c090804b0c0617fc22c84f305823e8a301c3c30b8a048441145ff809604844db43c38096048420c841f07863db4090804b0592116480643c38842107c09085c5103d04861e1812100961e1c2fdc2c9058e1cfa1e1c04b02421d0416587870ea504860258419084204841e185fb08862f740258419084204841e185fb058e30fc77545fb9e3a160618e8dc687870484210841900960f0c2218bdd10120b2c3c3886c8787112c41041218f0e160422c858108320f0c2e282af18ae04822c0c04b05ed0f0e21084190096035c1e187870b52171c35186730dc21fbc62d44a1859620221e1c96b19063da2131c3070da106463bf841b0f05012e0c8874b04c6012c2d4819108b2111c06b85c70d52181435186830f0e1bec2418e8d17220c0c0c0817f0d0e0f0c20883070f210f0e2e287870ede035c3c78dc501d6138a131c04b04c616a406b85c70d52181435186830ce617140c887870e96187c2418e8d17220c0c0c0817f0c060c1c1e184a10e85012e13185a90322106420f858108b2111c06b85c70d52181435186830ce61e1c2d08daf0786012a2c0c74b0f0e108420f80d70b8e1aa430286a30d06187c2418e8d17220c0c0c0817f078626844e58dc50fae273a131c19104c617143c3882284c717140c8878717aa107c2108812832317ec0c882630b02099416385fa8b030b1c1bcc75708361d72131c5a901ae167c2258263058e0de43af84338a4e2fea1bcc0d70b8e1a8c341866509063a345c883030302316c2e6817f0eb21d6c5bf875484c716a42e386a30ce60b1c77383db07f20c741818d430ebd06462fd819104c60b1c132c45919ed098e210841f04c30b1c44741918bf6112c1308263063a2edc66780c50b262bfc0c881ac84c72f743c242618896106406b85fb0b8a0abc4128c5708b204862d480d7058e048444f8261100104862d480d70b8e1a8c3328939058e227c43f848310023a345c8858104ca098c1818031060a333c2e685ff07be226c310837906c610cc0908b4a904b10842d485c70d4619cc3c283db07f20c0c1638d4311691e161638ee68bf717ec2e2878510471dfc5ea841b08b21e0a3c2c5fb0ea609742d480d71046228c40087849047112c3c184150f022f746e38e9b0f0920865ee896a8bf7108420f85c50bf6207e5ea881388b225722fdc4210832228c2d480d71026207c12e887310da17ec746481f900211644b648018b8e1a8c2418e8d0d320c0c4004813930625ac74d8dc690030f4466747f7818a02cc58f47f59b122b04067478b90a204ea253c4f3094d0afe3c582be8fdf0c0c6a185f6857f0afc42147e5929e0d8c4ad47d7832a095c42985230d0e13f411a814311e232dc61982848d0f17cc34344a184ae148c27e85f31d5e12823eac5f31b1d137e2c884df06661cf2375c5c512c2356437589648f7311a45f847a789ee067458147a3858e211a3c5c2c70fa91dde0c0830302fd1d2e0ce84f70e57149c395404b938226f4242804b0cf6012440f81f3049a06546128a7d133e149c6e28d4313751d0e3d187a7090a012c33d80490e8607cc1268195184a29f43c785271b8a350c3d04749939215f2398c2c90e7d1cb63a982cb0e811cae5ce8321158d1bae291825709fa1f5a371c4f306b10cf6279833c8dc32024165886c8d7317cc46a468d8cf61b84024418d9a82063216ac2d5182118de2768c4e8c6b1134375462389fa18d22e5c44119690ad600f8cd884830ad412045bf87be1cb2281c9fd0a1d138e35c9032857f0b2c3f7417f8db23e8463a40eb857e0aa46a08cd5017209b402b817f01d50afe2e282bf0786138c2798c830d5a123416482c51c61138e22c82be891b123416487f481c3038463143e589c63c2a1e1c2bf0b7e065411184ed0676140a15fc2bf0f0e26da15fc2bf0b8a06544f5860a86b30cf440982c512410cf616482c110010afe15f85c5187e2f54160833d0822107c3bc433d8eee106449443018f1210644b842bf84d216e466141e7836e09440f342998602163c265429385ea010c19442598e2e051a11bc5b9046d08e618f830f1a721684358873b07ee1cc206fc0df199d08de5a08d2a841f0a4c3588c8e8417124479940e184ce170414f81b90532))))) (q (q (q (ReplayFast.packedGroup 6 0x76c0e08bfc8c872d0c2bb461f8582251230cc471191e0c3c18f8b108bff266c160894a8a63251416089928927124c29845f99a7e11c2034c5dd00d114fe29f83928ba313b443a453f891e14fa2bfc76f13f5152628e8a7c8a7f06cc58a44ff89fe2ba2284c0630ac914160318c7689ff0b1416489248923134c36b429989220a62261c2f506ad129e4e889df0776268a227c9d913bd11160cd8d0e8867210424c442f878e146c5d243f589a61f4a06fc70301bd0f663c683d385821df20d1c59103450f2e4fc8bb905710f0e19a84ed15a50d662a384c8867b0f5432f432f86aa07741ab431986d6317217fc7cf13b6107450542bf941e1f4a116c4f3040a32020f6c13d045906a60d484b909762de20d4cb65096e2db20c8c6bf0a1d063627f85d082ff13dc18e8bac823b22e474e40bf92a60c1c4ae40bd8322108420f895c8097012c05e86ef017d012e08e80bd057e012c293859d17f602fa08ec61f0095030612385ee809b0f4c32f404b817e116408e80bd11d6013402580d70182120c36d8b90809b035c05e80bf023a063402682bf02fe11640d4418d88b2063435185c703533b541638eec831b0134339818d058e21142088846831b236453888da823b012c05f8bcb023903060758314817f02f4253804b154202fc05e80c1058e2472060c0bf017a012c5e582c7108e105442540bf817a012c46f841b11b62f2c20a88dc817b02fc30f80bf035202f402582c101823cbc4a140c1835216a406b85c70d4602fc02581ed058219cc06080bd05fe03ac4f6818d128e060466d894885ff006c22c83c283db06a406080bd067906a605e898f018206a400d80bd01820d620d4c0bd0352030437181ed12c6104422c897083db030402589f5078506a605e80c11e81064e339865d093e15fc1fa418f888204c417f41218a463342060c04b154202fe06080bd017d03060608459024105b636e9002818302f402580c1024302f44b88415130e012c08e841112c503065e589630836261a05ec0c108b2012c09080bd0e7d0486060804b024202e4797816d089e0c620b6c04b018202f40908f2f02d9048609081a9017b04845a881210182064c06b804b017a2a8406b85a902fe325a05ec061089a07b42d080b91f8209a405e8cb7031e16ec0118b3b1aa231d20f6c5a9058e05fc5e584591099064e0f6804b05e6064a0f6c1930182012c05c81ed089e3cbc18cc2a90a9107b618c804b032616a406b85c70d4619cc0f68af28633012c5508192841f09ac1204193818211640c941a985a2006c2fb419385ee04841078d9d0796035c06081210352083c18c832f00a2064a1e5c46101810c6619789650d1a0c160288960841f030422c804b0182048406b85a90b8e1a8c3418673041e0c142418e8d0eee3472182c41b1305064e2d485c70d42064c346841b1309083e5e583d912bd06a60d4812100960f2c17b41a98352012c18c81208353035c02580c1024216a45e583cb0b8e1a8c26186730352350a0c9c96510f225fc10789968243030422c81210182012c279816d97960536246841b0bf20b043fd412180962a842d4804b01822f2c06b814d0b8e1a8c341866504220b1c160819302da149c23080510dfe1214090841b10ba22a41ea83631dfa1a6473685088243121442b888d06c634dc282812111c1064e43e841b110505b62d485c70d4619cc0b6841b14e22ab20b6c2c1058e16a42e386a30d0632642418e8d172200c4182846102da22320a6c04b01822f2c2d480d7085e171c23080510d42053420d8871032626120a6c6a30d062f2c43587e512c20b0c69b8915029a2592217c5a90986171c24186a30ce60f6420d879f12a50f662418b9103023a341818d250dd505b61b183d902d9083e24283d51ccd064e2428e6707aa25da0a6c46708d216ec7668070824314b42778b8e8183012c090814d0326030422281670172051c66f8c288183035c17980c10c3216a406086d502ff120c5c881811d1a0c0c2e386a30d0605fa0c9c42f009605341e1842f02421864107814d0326012a107c42f029a0484025820f0787059c22380b918ee10cc0a3420f8c3216a406b83c3041e060468443c38b520f0c36a416d82da31f2120c59117fe09042f74433a07a2b7a060c0c103ed10be0258aa102990f0e06080d71d8232341078303061e01141f08e8d00460c9c579414d878610bc02585ff029a17fc2ce85a901ae171c35186650a7e10442198eea8bff1d8c25843cb82ce0f2a18cc4ef06320f2464f442f8242012c06b842f058e17fc44f8411112117fe2d485c70d461a0c33984831d1a2e4418181810bfe10443cf887f02fe3baa2ffc5a90b8e1a8c332853f911612c40b385f5119e114c43e8b7f111912c647c888b082a223a217c121009616a406b85c70d46199405d844b08020c0c74682c7110a05da08ec0bb02390f0e163812082333e2c08c4327831e20b2177c4fd05dd0c8e241849f1d7a18020c9c0c1063a32c41fe86430bba164c1f0819309610486090804b07860c8c22381670e82167405c841110da0b2c21988088647053422381670e8202e405685ff1de905362238167191a02ec0a681471dc2337c1938323022a1c0c81e853f198d0f0e09084470096059c06b85a90b8e1a8c3398665085e0f0c3a085a90b8e1a8c341867301722c1420884831a86) (q (ReplayFast.packedGroup 6 0x116436f814f07a60b045754019888a037c0cd85a1013e0a7c15582a901be1114134801904fe02d422c86f50796030c05883930d7e081458a82bd038e073409c86d7102e01643c64019888a037c00c819b88b213ca00cc22b088a32dc0ec819b033a09a406f80190b421bd439a8329025a101c1ad422b888a17e465b414f8f1a259c20e898a81bf053c06f82ab018e0aa4305414f829e037c063827d05520aac11584470dc60af415b813505b2130a115c0df018e0aa41558432829f037c06382a90556182c229809f0556111415480df018e09fc00c872b17aa187c15582a901be031c14f809f014209fc00c84450e5616846d88bfb0a3a1db427185ad13f6111c2fa827d09a6120402685eb0bfe08ac0f9852f1a5e09340ef85610d1e1a4433986751bfa12fc181832b06b5037e15482ab01be0654142826d029e0bfe3a0860a837b095c29188530d6623c4619414f81be065465b80190e560aa4155809f0b4236c45fd84530a3a30fc2a4806993f6138c269806881bf0aa406f814f088a09a4397414f88a6037e15482ab01be053c2fc860a81bf00642fa844701be09a465b818b03a606f437383cd041215dc2f682b6837b037c65b85a117f6067429582691ec606f40e7c2d911cd06f61348f630a22320206fc447003206f40c5819d03360764284801f01be0ca461141bd888e0064142826d17d6159477f8f1b207a005461140c1837a2c3406040ab973215ca00cc2a90556027c0ed81e10156006413e81cf002e1a1c2ee84590e960afc17f87990f9e24b43d487d10f9614bc36142ff81560aac04f81db03c200640e786870bba0cf409c846108b20aa413e801709a21d2c15f84a7057a14c44ee82ff0a5e2bac160895712ce098c4c0433d803209f40e782ab0552005c0ed81e10d0e17743a5809f0156116405084d11a5e118425387990f521f443e5833d0f75129e0f984d1057e178417f89dd1dde14bc34186850d1e1bf42538307083a269a343c6870a46238a2eec6b100320aac15481cf04fa005c05080ab09a2027c2d089fb0bba04f409c81430c1617d45fd8225057a114c026c04d17aa187c27181a109020ee42ff852f1bfe0b044f286e1882624ba2eec2ab0552073c00c827d002e182c00c81db039e078411a85dd1a5e07cc15586b1055209f400b80ab09a2027c37185eb8bd61b843e545eb93f62f5427185ff0a5e0b042f586848dc73d8c0fc87050dd91b864eb841313e51ac63a581ce8bc3275c20e8a06809b1e643db87a90fa201343e544c38bea31bc0d0420f88be0b820e7c4fd013e02ac15581cf09e613fa0e7c0ab0b422fec27b852a803302ac0ed8cb7003217cc0e78853041e0a1200cc1db196e02ac0f084d105520aac04f81cf050a09ac13680190a9217842308469098604cc0a385dd0bae090453e45e1813e0aac15484d10156076c65b81cf0032182c2a4c5f5088e11642298b2f13f62f5403485491346269420987988a9317fc160893b1ed624ba034c9d7135a28045098a111d1235da00cc1db050a09ac65b81e100d229f435882410bae0062261c46902d1073e0ed814f996e1112055c1e503c2076c2d081cf0a3a15240a781ff17f6016c370827d028602c41c98687194a1afc05583cf0bc231a426146e1855607840ed81cf050a15240fd814f0a3a165402d882d015601c413685a117f60aa43a084690c1517ae4938307125d073e0e781db0b4211141348cb7126202c435f8b1507261bd42f582ab04d2076c64782a91986182a2f5c2ab03b6111465b8269191e073c49880b10d7e2c541c985a10dea0aa43058f630a2217ac15b45118406239a222c2ab06df027c27f42818a1e144424a8372847f15143528465047d027e222809f044606541b782811a5a030c73184de888b027c11185a1009614745fd85c5032a0dbc7948e630c150dbe04f8223009606542d0836f088a09f406180b10dea1afc1c98e3703fe357c0e38548888b0dbc04f84450a0b119c2348b84888b027c0ca82850b2a088c025851d046a152402d81fb105a02ac671436f813e088c2d0804b0a3a2fec2e282a9088a182a055c36f0155111636f809f813e203c04f819d04cf321c025414d85ea3662064c51719a102e61e08398813f02e404f9013019103ae1a883f8819302e406480eb09da1b4a064c0c90172027c6e58445136e11640a640c98172099c04f85a101921bd414340c98b8a02e422280c90302002c37d8ba109c511166a080b88193318c05cc0c90096027c2d0868d01720a0c37040b98172059c22285048cbf16e42a2848f0dc630ba064c5c50cbe03240a646e3891e15142dc8b930a1e2c0476344719212135c48342399322136426b898c8193027c14140b587b6168413e80b501921bfa04fc6e3053e012c238809f0cba08e204fc6e308e21cfc2e2865f013d1d0e01f8508813f0c0c04f8d470fd91d0623880c7061e1ac439a82848e7f30fc37146ff8d7e38da377c4fd16251bae27e833e8dc70aa437085c5029a0aa432f86e188b226da36ec0c301621afc13f82690b4216e42a2853f18d238240e784c48d1b146c34e41c5892a16e42a28c691c120714262465f8d1a32dc2fc826919aa1b5c32f46db825a38ca32fc2690cbd17e60cd818b0bf11a3613480c719aa1a3436bc2c90d591a3613480c70cbf335405e400f98fe04c400785988cbb) (ReplayFast.packedGroup 6 0x1b6409d81e7054207fc1b580cf18ea0ef4601830d063604a21b5c06106d20dac56b8b8506de04a609480228473126c65c823887d30dac01141d3801e005c26c8f54802f005c02581d307cb0a4c226831717ae07dc1cd80c50db207fc38141d383a602f605e82c706790f2e3ff8802873706240cb8c93170d0cfe100863905321c745734017867e074c626801686e30dc42f28320867f0cfc0e9c04b079601840e98f4f07b1074e31c89c503a6075c0ea839a87b30f64195c41b1c4a389c19543d99bee37cc19543d380060b1c25843cb9e9e0efe73d841b1de90e6e57e807316550e4e0628f64812302447e543799c5e3f2c1d043719b6633a4102802286df02dc7b2433f8b8a1ab4165833d86f2107c210888e85fb023c64542218a3a099c2b282210a26143c1d882fc86430c8456e432b90ba106c42b43278a6a1bba190c20515cd0c66304805284b3164c12c43138bea117c0ca8d5308ba33f20bec51702f901a635d80688623145c6724017802e0bfe1658ee685c3002c23842ab8d461aa4341860516ed0aa60dc82a180ae3d8214fcdf9059633da14cc49506310a4e1ef8312851f11643fe401d88b2007211bc59f046d017e00a805e850b16f441b426d8d821a4a133c10b1a460dca0b6c673060e05b20d6c0d500a2099c06a85c11c92121c1f284e1037227a441884ca81ab0a3c06a831d035903561478b4905260a3c293828504ce17141888321190e1ce427b86e51fc6331c2c98bf701aa182c7ef8467068a11a41364293851e149c1338eb9025a1b92147c285001e321c17b40d5854602b406a8c19026e045a143c00f05ed0a1622385f5165e321c1138267001e17d413ec26905a109b65c2853c84d72f541638cf684d316f4137825f85ae354c72d867e84b310dc28642458b261fdc1fe4241889600440628564847f0c841888adc845b003c168422b89ee3f8a0d6c44b035a1fdc6c942278a3e1674656422388ca2b82107c5351ff1082e28b853309ca0cfa0e2c1ff0a0506ce2608676834b16f403582df0cfd068e00b8d74833b19c468e419b92ae266c1b18980822311040978110832b15342a580708317031c603831f061e0c9c011414d807a089a070c52f01870d8c6ff40938126122a058c8271056103c41a409f9c7a275a049c421082a1de200cc01911fa16ac48740198b5a16bc4fb4017802e108420a8744802f1d1c20c8828801f005c13480190b42003c1058093032a124c1c98cb68127168400c801704d2003c1058093196e14fc0cd4093802e0a1c13480190e6a1974768400f803216e400b82690b42024c57780c3013e003c1f5818b09263a9204fc5a1002e00642dc826901262bbc2cc80b1018e05341f68c69013e335c2768af706b5027e0708017013e13ca070c01704d200642d086dd038a2eca04fc5a1002e09a400c85b91a9e00847b183e90bea2fec75d80e1033a071404f40e1802e09a400c85b90bea3aec2d08bfb07d23d8c5d983e50dba027e4d7852b02720efc1cd4093803216e400b82690b423e4c65b818b032a19740ed81c1136204b439a8b3b18d2353c14c40178032027c049801701c20062049c093034a006400b836f19ae068c14341a58032005c2d081a504fa082c05880c3072606cc2e841bd889a33d20d2c019002e0dbc0ca82850b2a13b4784846719d5053e3a18564802f006400b809f85563722049c09f154213fa00bc017013e0dbc0ca8aa11e522f541ec82c10dc224da034c5450d4a1af40fd820e802f0aa400b80691ea6182a034c09f002e16845fd852909fd005e1548069002e09b417f401780d20aa41b780170c1501a600c845d088e01a4049826d04fa114c147856504b2016c2a883c30e79024e03482a9002e2f5404f82a907b2027c1548019053e16842fa844700d22cbc0ca814f002e0a142dc829308a617d42238b2f0a6211741bb863d0bfe0b0449b892f1276249c46b8363060e2d3a034c019053e01a42d08bfb088e197c295819d07ca024c136827d051e3c6a049c019053e01a42d08bfb0cbe14ac12f819d07ca121c2dc81a50126114c0a6414f803216e428e85450d4a053c63c84ed167a0dc411f414f89da1452034cbd908be0b841e68fa480333d4400c404d9686375200cc019029e01a400c814f009a066c1348cd5089a168428d868d0dea1f6c0de87350e261b6a0deccb7126202c41c9822d040a17940c8414f809a09a400c844d1ec6053c0ca82a100c204ec36c8fc1170a07f41de87f4829f01340a7809f037a006400d8f2083db01844e241bd809a168400c868d04d2335430582690c31053e3d38018809b013400c836f00d30654282813a809b013400c85a106de2a84294869d0c15013604f8019018e2e3438d85bf0e76065427f40199ea20064026826919ae0a1c2d080690dea066a034c04d04d2335400c8cd7166a10ca02ccccd10ed01367a88019045634b40618cd704d6065479481bd1542088c0a7809f0e96013426f8058809b028422385f508b2114c12089fb08be11740348b8503da01320a7c0190456088c66b8d2d1542030c26f814e837b335c27e81bc829f09140a7809f1ea201666d682c100b109162d08bfb0a3a08ae04f8f5109fd053e00c828281bf1dd441a40b5848a204202cc937127e103c497401981be006422c84670f720b6442f4019813e0aac00c80df0552))) (q (ReplayFast.packedGroup 6 0x2540b981a7063a2dac5b4805506be0d7478781a9072a2d9c1c08b29027a2d5423787bd0f7e13543e2439588c211ea1afc0b30b6a100c04a8173034e0c3c18e804316d62da41f78055068a2bc45b281a906be2d9c230901086bf01547fe83810c962ca4174c661027a108c2378b5483531e543cc84d50f2d069e5b4805516c617341aa847b16ce0dfc3c9846f16aa05541d98dc708d505ce5b5809516d20154543844917ae313418b862b1a06163c3818b6306be173c0078d890346069c5ad81d502e62d7c5ae855d042a2ca409e8b5518a630e20d3c49d140a107a075c0eb20da1f2a075c4d507e9025605d81a703522d9c17485cd16c6025402a80eb0d3e0e541cb8b2907061e4c20a8798872f015404a81a916ce069c2e682e901d60e54543803b0286018c1fc86b906da0f3c79b83a7107a2d1a1caced30f550ba65b182eb07de100c1ca8143165200ac1c183090c7e191c7fe807316ca0d2457a40eb85d20d4c0758af4835302541d281a70b9a0dcc01080150e51069e04a834116ca0d3c1a6830f16d6069c5a283a5079e36141cb80a715ea055407340a78aaa14045b288c716da06a40534397880610145a3815d188e231c36541a7869a02540d382e987521b3c1e741a7812a0d041a6834f034e0ea41e741a79ae22dac34d84c90352035c15240eb9752039e03d8b54813702345a940958176026c5aa831700aa2a1c506858f0b260f6c04a836d01ce2d1c03d8af5006a0d4c1a481a716d6173c5b284cb080a02a63d887af0f6d026e6268cc91751026623a8b5480ab01545b480ed01d6307c5aa405584da03ac5aa813d166e102413680eb16aa04f459b805501e62d1a02ac0eb16aa2f8c22c8054812f0d440ee8b6316b60ba401783f31896192432086110bfa0c2c0c180a880ab09b407680eb16aa2f8c0c68151028204f454380e901ca015400f8099072e078c27684fd16be15fc2ad8b6d086611dc2f683b70c36025c04d439784da03b40758b55028204f402a847907722a1c1aa8477007305042ef8fff072e00e223cc26d01d62d540768479027a2cdc0798b4702a22f8c22c80e901ca007c62f8c6088f309b40758b55081204f459b440981fe2bd215fcb23057d0a6e03f8af484db01e459440eb88f203ac07e8b3681d7040457a80ed150e00d4047800f075a112c2438c2116de360c2048dc701d60c3c5b5800b04da0a6c152870f0351121e225834507f2371c1b68f368197003c065447981ee2d1a239ca530bbd10763168715019d0fb60988de2834b06640d6409b834a16f40388599036a0b7404d8d9687a30f4421e89c6878b1c7c5d18d7e85371ce414d436b8096266c48882cf12950a964cc82a4803707f4102801a847314a439b82390fe90a9600788ca848b0b1c007837a847f00cc10dc22908e5083621d901084130dac46241a7963e2afa0a7ce8311890446650847b1c0d03260258eb70cf502ae221859f0bea1aac62b4091854a1dac477841d1209010628f85f3008214d41d784f116b215cc2ba8d5508ca2c22020ce471e0500de064804b0b8200da01ec44b197e3a0477083e1029d00de064804b09ce06e445c853b098d00460b980110a420f2404881a7163213bc2448208802313f400881a7006e011480a84790022069c020803d0222172c00a80aa840f0f141f640ab8be602ac367415f801e3be2088c21b0d660832008c59d0a3e32b4277817308f22d642438011200208fc0af89c88023121c81d817309de11e45ac87270a3e09141038e870bae2e6c0888011183e3f32243c47909de147c085447989e60832055c5170a1602aa103c173040e086c10685390a2e15d2238c5fb0e59069e0b9800f034d11162978490854b1dac3b941b18be20a9202ac59f00aa30240d8836d07f5107e833874c86db163c1b64333876e3052122c31d048a12aa057d03f066602ba1f2c3e51bf6219a203c59b0be22b521fec9c907db145c463857284e3165c1388b07109d0f9616082c310f50f0624a812d0d7e2e1c02d89c4876313f43a4439386de213a14fc271053d0dbe06287e686db164c2cb8c58864b0f5c6334293852624d419280c508010dae46884d311950b161b587eb058a219a1b5c2cb1615097e13782a104bd0cfe4ce82c711a10ab645e8dd311310a8613782d719090a7e0c48ce684831064436422184e22b8a0c8c1910a260ec400441e794de0ab20e9c047109d071628e844b01763b047e28c8d063e0c3c2c983e10e0608840e2417d80b60902097c5f302fa23fc0af83c0808f016c0cb8055063e031402340ad888e3e7a008c011025e02b477f410b8be62b4200bc017064e012a048c44d00ba37b200bc0170096146c14f81e7053e005c025810b078e003c6c480cf06d202440b281d2812301842268cdd0122052214fc04b0a360a7c0278016853f042c007801708b20a7a11cc44d00ba37aa0f3c59f0526079c23c8d89019e3a841b689350312125c0e241e7852633741c980b3126a2e1c0ff86d883a71c5c5c281fb1a6904ee0d38173187504a609682bc8217005c0b385f5119d005e0e9804b07ca012c00780170216074c03084d9089a04a40cb8fcd1a4e0cfc60641298096003c00b84d903a601844e28c0c8217012c007801703a613642688239091e042c09d8129038e2ff2085c0610312303431c810b04a20daa094c05700c2) (q (ReplayFast.packedGroup 6 0x1d4c12b85fa807f17ec3a9403b977a3f6429082df017100e622b8208806f016c118403392ba003c130402f93921c64660402b88820fb2012c23d05cd0036006802f15ea00945b1834102e500960158b37005e2bd40128055063200ac59b83f300aa00bc57a803b16ce0bac012803316aa1904308830907062ca409b8043187900be0068345006e2da4006803b16ce00ac59b805516c600bc175837f07e60c241b2863f0c8a10ac3288661035614041a58b6b01ae10a4212846d080606a201bc349001b00cc5aa802b166e01545b28037001a00e401f8109069e2d8c77083f318960d4c3cd864916d616d430887a9187a002c0438c26807f2bd40158b37004a003401d8b6716ca015419b403996d20a6c01d8b67001a2d947fe864b0cc21924320865300662d5401c846d00562cdc04d8b29026e2d4c045814116d200dc0a882ed00aa2f9401f8423084e025c5b183ef16d6021406b800b16be14041ac8c2703aa0d9c06a801f1b0100e60198b5516d200dc03f8be315e90036201800d00662d5401b8151007601047de8cdf0072110421e403995ea100c019803916a901060198b55001a2bd40208de502e60b7438a4041801a2bd402c803316aa003457a8403007604dc0a0843d00732ea40b9400d880600cc5aa803702a200ac543810901d203941b68bd1003e2f8c0c68db908ee307c006809b00722ca2006c03700662d540a880e5010e00ec5b38b6505da00ac59b805516c600bc61e83f30c2a0d5419787a90eae003427b8b5b03061bea01bcb65168e10145a3803b16ce2d947fe802b166e01543258bb51f7100ce081803716da0edc0b0802b166e0154543808300ea02045b48b2916be00cc069856903c608a40ae8b6b03aa045c1a7823f16b612cc5b183cf093a07dc1f987a0806f040c01b8b630106010201bc07b15ea020c03a808116d22ca45af81e316d6025431f8647152200da04ac03b16ce0bac0158b3707e600bc1858309093a0df40a68b5a8087022c5a9403f86fe2d3201dc03b165200fc030802b166e00ec594803f071e2d8c1f99029014a123201fc3af00562cdc0218b53011600ec5948055007e2d8c04a8063002a30f41b9860f085615ba04ac03f16c60ebc0158b3700862d4c045803b1652015461e860f0c3a02545aa8141014e0ddc2158122812b00ac59b804316a6022c02a8c3d0c26020c5b4809902ba0252053c50116a600ac54381470c3618b40fd8b5d0c66179c5b0403f886e010c01d8b2900562f9c01f82f1071a19b41fd8147065218b40aa81951a750296021803b165200ac59b80a7086a032c05283f30151032e0538435008600ec594802b166e00bc054cb63071e2f9c6f1866c814b00ac59b804316a6022c02a80a5014e10ac158802b166e010c5a9808b0249029e15883af00862d4c01d8b2900562cdc02a8d5716c600bc1f9808b014a30aa021c03b165204dc5aa8043015102260ca86f0808700ec594838b08760564106862f003e005424a813300c60654644403b807601d45aa403b808600ec1a4809a8077026c1a78b6300762d1c0848c1e80772d940158b3700aa0224202803b1895026e03c8b6881332cfc1d2802b166e1884615808116be1c8c11d82b2812b040c0158b47166e022c02a834f16c630f4307861701de00da01dcf1f187900de1a48b648057025401b8b29027a2d5401d802b150e086c0654041869e2da201bc02b00f201d404c8b688057041402a80a700820e2c594803716c601cc57a834916ca00ac01a8b47080a01d46258b550c9604d45da809a814f041402083a5079e039c59480a706a6010a053c10500820e941e7802b16d6050c5aa813f03ce0d2401a810d16ca2d1c00784051c5e0554053837483cf0e941e78a870ad5050e01b802b020a01041d283cf01ce050c1ad869b006a079c1f18bba83cf00ac046414382c211ec220857b0291046e25882ac81cf04145438143027a2d542b880cb81022d7a046c0570c15010e0398af4808300ac021803515ea01640158043006a010457a4043820a02341a98042811b2d1c082808d080610145b2834915ea00ac0398b29027a046c34a860a811b2d1c5b3810500aa010c1a48b651ffa192c5da808d16a604d409c8b5500ea2ca2021caf500e62ca4020c13d01cd00de082802b00aa010c1a7834115ea2d940658b47080a00dc5b380731ffa2ca43258bb50272026a01bcaf5006e0bc41d283cf00820ca2065c02b020a032c5aa834f020701ec57a40cb811e010c08180ca834f0edc038410596d20a6c0d381550209069e0548b5482e701fc5b44105821a05a204ac0a916aa02545b44035811e00d408280ca8153020c5b44095827a09b201bc39100b100ae04a8b6907de00dc054817316c6079c5b2835704e600ac0d38b2884e710141398105168d069e01b809516d2069c5b281e786960a6a0d4c46f16aa0ecc5d341a782e62d8c04a8b6907de015462582e90c9505ce0548037012a2da402a83f706a20d0c57a8b6500e62ca409e8b55191a11bc13987ac815300dc04a8b691b8e0d4414d405980e62ca2015cc4b00560e140f3403781762dac04a8b6900aa05cc0d3831d035202a41a2869f00b200dc2378d6f16a900de3de87c509b200dc3e140a996d602545b4805516ca09cc3c887ad07761ed434d87b70152366c06b4273880a09cc5a341a98b6a) (ReplayFast.packedGroup 6 0xea0a1c721029104fe2878cbb0a2504ce6ca8d45092e125460540d9868a0f9a05dca4b0bbd026e0aa81a681270c0c72740838e3a16da027c083009e024c0258cc50871024e025800f0106024c2088cc51be9024e00780830bea020c223804f02ce11f405d809302ee012c06b845301360364445889b1ed6233c43f40d98096020c16182c7122e058c13440bb86f60b1c4b84093810617d40278447165e089c179804b02c609f2041c083001e0f4a041c04b009e02ec00782f7010606940494083801e0bdc0278083026621b416080d910b104ce02782c3058e245c06ccee1191a0c7c38181fd1d69020e20a85a700760b1c4c38ee10606020a049caad082a05da027c09302660364027800f009617dc0a0863a809f013c2fa8443001e06b459784a9199e163c2cb804b05a23aec14740d9801e17145028ee7035a0b2c0cc81a28127024c007837b058e0c02049c00f01b2012c0998093058e0b0400e841902822162049c0d70266024c06c813f0b4e003c025886d0586050448b413f801e110c24185c717221a8c3508673064609e4120801c81b3024c06c8555093604cc62b8f8e8127171409f800f1dce012c099809302830a1475a817903a5036609980d90f861ae406c85c5027f068c00782fe826b16f475c82d71d6a05645d185ee81b3120c2e2813301ae110c06c88fb0b8e2e4435186a10ce60c8c13c800f00b1036606c804a8267003c2e2826a81270b0c04940a38146003c01c8e19054a134c007833e814703ac0078039014604bc050844b194e04cc09a87c909ae27ba09ac41901d504ce007803909b22f4a066c0cd09b204cc48640cd826a0b8406689ee826b135426b82e1026703343e4412f889e414482e40eb81d61f343e384d9054904965a083328247051415b4121858e00ea04ac1310129047609682990fb61afc28d8ae70bca143a08bccff0521042e00782ae820b002c2e341038ce6064c36284a481df111c59740e788960a4a072c4d90abd035615182a881a7112c0c540cb8a2e042a061c2a30441006618a801880b3016446840a795f21782045c481060e036a01fc4851a3100ee01f85f1007630c445b403f807622dc053837b018622ec04588711cf622f406b804b007e032a053ce7b007622dc35d8e28811738a406980a7116a39ec75a8eb904de3d8c096808a81a7029c45a80d3002e22f2069c4071cf5032e02888b4818739ec01d8121116d029e01d88b700a239ea01dc03b09a239ec05388bd09ae035c36688ba814f3d1401dc03b0b62029c27c88ba807739ec45e85a5018600cc2e386a30ce600ec4418805034a22d201dc8bd0b4a171c3518673014e22ec73d852316a2113403088b504ae08d42408017030200ea061c0a711761ae473d403b977a16f42518d1d06060dec29a88ff025e00ec16f83690e31029e67988bd014e22d40d28e7a814f39ec7148cf3117a351c7208bf306061a8c35481810ce6029c44188050066371c7608ee6814f14a40f6844506f5021e2f885b104bd00fe44180a70a5e22dc0d8852f116e140444188bd018622742d38411010e00cc1818ec10b7a00fc71440c38a5e22dc29680c3006611847b588a881870cec2cf81bb07b60e4a053c0a70896360c2cf88bd0186168c2d385a5113a22dc1ed88b904e21662061c4830a02171c1558086814f00cc16483070fc2029c71440b9801e2174163891a81531d343f580a3104d02960258ef8808722cc02188a6813b13344684055801e3842021c09d11110106007832d003900fe0dc8836803b00fc00e875e807f00fc27a8766807f00fc0528264807f029419e401d803a33cc3b3401d8b8a00fc025801d00aa1d4201fc03f00821d9405480428083010422984610c521d42020c0b90eca01043808750817302e4021c5c5002e1d543b3837d00861d840658d4706060c1c3ab8dc71dcd010e3b380430eae106c208875d08b21d62021c7670ea6010c3ad843f0ea217ec0988eb907da012a021c0d30eba0eec3b384d90ea6030c02187511fca17ea061c52d0a8a0dec24180c281a7167c3a985f5003a110c30d85fa81971d4c2fd85f50eaa33cc3b3801d0a3a351c1838c6d0ead02e63a9873101530a843a8405586f6120c16b80550b3617c45e3852d05ae09bc1bd84f30dee0ae456a875b023e10c43aa40558ece01543b080430a5a0b5c5ec87650eba035c1bd82f71d6a029c0f98303033a141c0c086830d1e1e2c4e18754803b1d9c02580550ec2010c2a885c10ea206e400e4043809602a402186bc8153012c3ae833d1dc604743a840558ece390435486050d461a0c1bd848301ae16945c88181010e00fc02a80490cf6133c12681f3184a1d5202ac76500aa1d5418386b90ead029e1508eb51f060dea052c58102fe3b9a04ecb7f06f502662fa82d708b20a9c1378bc908ba354c81684db0486026204dc45f177a1c2204cc2d31d25025e2ef858b056d025636382bc8117006c03ac1f90471016602c889700ea1044452407580ea116445d407591a6016602c88bb00ea22945e584210ec901d602c84151175016602c844300ea230c22c88fb11ea3ac45f08303038a021e1bd808381ae3a3203ac4af0ec623d202cc0751186167c02c8ad50fd218d404e40758a4a31b402cc0590bea22ec62687dc80b317d447040558eca010602085f31ba9010e16b87508083)))) (q (q (ReplayFast.packedGroup 6 0x1a7c2d9809902dd03962d885f10d6e0394648803281cb17c406ec77f19da3cf2064c0bd0be601c45708575047617ba008c011019102f62f985411ab900461078011205502be057804f020a169c05e82cb05860b1c40482a1122d02f608280af009e169c007886d1dd60b041508858815f02bc0078459017a03740728459001e04142d286310de60f2a072cb8b182d038e6b981130081019628e844708a62fec64a858700ca015622e83c48093003c77a401d803a012400bc01d002e397402a40c9844e0a1a026c5f30a86094c2ba4017802e003c7118e20802f01340648b51009a032407189ff0326005a071c32701c6012a026c0c9001e20bc2f9832700960b5c7ec854105aa0132064c0c901c90126007804881cb003c73c40e39d6a07e413782d70be6148c7ec85411ec61c641d840c98192003c02587010091032600781350be6012670d88b0803b012407181a50092038c00e80c90c9a387426c85c70d4619cc71180e503022fcc68e82c712fa1aec4bd40e58bea193422381110b3e030c30d804b01ca0502088c64d01ca11643ce40e589b2171c35486050bea02b464883b9204e0394126852d1672012c0fd8c128193007470e801d000604440c680c905420672064c0c9033b0b1c48c40c980063ad41378eb903fa04b4163897d083603244ad897b008e08da0c9ceb503f207f406aceb904de03520c6ce7100390446161801c81c733cc02a40d59ec604b411c404980920b2c00e4049901600760078cf31166038c4378049049a093c3ef81a511560074001804b0bea116428e81a2803b038c088800f034a22ac437801d115a39046a386a30d521a0c30280d503520dea06ac67b099e07cc6128880803b044400780d5003a058c210803a8223003c0d288ab03022fcc45684ed00d235343698b87009e18dc19d8fde80d3000c034804a81c7003c06b84d909ae063445588ad1a5216e4088404999e6003c45980490b52169c2d280e31092226c4568637037216540fa842100390126007886f19e622cc460852d0326012c1bd85bd009222b427681b90cf2131c75f847f11562e440c080d5058220dc42d4193801e33cc459902710de064c455819d0fbe14740d38881002e06a61508e2c834f003c1dd803b0bea11640d1cc6d11361044446419d801e3a120c9cde11ced063600780d709ae1514456418b8316085c10c8a92831729d410a8a76830700b4525417d82a22bb20bdc4eb04fe31020bcc0eb057e1dec05384d3054905de0bb8b730aba2dea0bbc5570ab22dc20b7ccf30215059e37d89f281a7116402740bf8a6e1c0205ccca3040209dc15d82db0111008e2c983e107ba0f7c09f826702fa008a001c0bf0172000c06980b90096005c0b38415083220340e2878282430b0c43640d3817e02e400180b9017e012c00b8167101207143c0842112d502e605f80170096059c2e281770172034c3f881c502160a0c3d140d38172005c02581770b8a034c0e2810b0506105409040d382ce10543f940b982f202e40078e7a817305bc05c812d02f205dc069812082df05e402581770172060c0bd844b002e05bc77f417b840205ea0bcc1770172012c0c5817902ee02e405f801702ce04b420a881901a60b1c43f4179882a05e20c5c17b040a213c0c1c44b018a0dbc18f85971d8238ca0bdc2bd02f6165c1b7417b857a09d44274179817e059c0bc800f1eb505e62d481770172112c2cf80bf002e012c2e2851d038a0804015810b027e0a0c0bc87d5117d05e626c83bb204e093401b884e817305dc05f804b002e059c2e280b905821fe40e2810b05060b1c42c40b98582105405c4177817e003c163801700760efc0bb841510fd05de163804b002e106c6fa802b0d761c040c54103860e106c01d8103017104be0078df4817f005c025800f180a05dc061812f007605e416380be82f3351c756412f8096005c0bc817702f6030c602800f0306062c161804b002e05ec0c6841b0096126c2e288ed12ca04bc48a896107762fcc6009026831b003c025801702f60b1c0c5c04b0b8a1f6402c88c90776106c813889310d609345f98181058236ac42b41838096005c0bc817702f6030c2e2849b180a003c4d4818310d221f43ec8059110e171c2408bf30d461aa40c086050582215423082011b56220412683d50ac21a64296825b00ca0f0415e418382ee030c00b82c70836253a0bdc53508ce118456784690e3e0a020bbc04b180a05ec007817682f7005c0b3881b1066351c18183071b8e00ca0bcc04b001e147473d800f0096301428e817783d2351c20d83031b8e3bd20b3c2cb02cd05ce226851b05f60e8c02e83e882cf003c0b38421003a106c108817317963bd20b9c00f02ce10547744167801e3a8a0b0ca511492156c52a40c3815e1a4c061414d8c9e08d2061c4590d7205340078dc7063e0c3c18e8303189a02bc1ed8e810166008c0b082c7058200ec06188c50096118409f40c380b2059c1528889077611841cf80c30139059e0258d47027e00ac4304161815e371c18e800f029a0c7c1878303189a24d423080c30096266c152833f12ae264c4c0852f09a61b420a6c5f119d905260079054827f0084061c51d092e07fc09f40af8292365406180ae8293360c2e183db0b3e365464180b306de371c187802308b205ec75a814907ca10843a841499c4a) (q (ReplayFast.packedGroup 6 0x166c020800b186d0096026859b00ca167c012806d00de01fe024804080df28a453585db0ba6167c2ec85a1013a03ec0ab82fd017501b655880d50b0e16140e4800d00da2aac25d84cb0b36167c271406d8bb6174c2cd859f06920682012c59b00ca2ac402680d5004a01bc03681c9001a01fc1528103010501fe06a8065009a2ac4012806f00da16742c385d30bb2002c06b80e91f7e297c67080db019901be032859d0ba6166c02080eb01ae09541fe4025809a29ac012807b1451009601285870b0a07247bc8ce080db29ac2ed85d30bb228a404e80fb05ca02ea026c5870b0a0134036808300de0ce42658e6f03920eac03f8a2880df0134032859b00da2ac407a80d7010601bc1528103001a07245148105139201fe03f8aae820b176c2ce85d30b36176405180bb027a01cc51e4103897612e455583b51565020e069807080db16142e9806d010503d62c385d91f7e03d4038404d80ca166c0e3810b020616142c581691be201340a9829c820716142e9845d010503d62c385d904f5036e036820680cb01941d4886280cb167c02480db170a019206dc59f0092162c2cd85a101b503be2ce859b128a0b3c4c940db9ec60f9204ec09d14bd00962c3858500de009206ac7b901a716142e9823b047a17ba04eca2901ea29aa044c59f009101962d0859b1df1012606980650096027402480030112003c37485f6817309d46f4409d80ca012c04e85190172007c37240b98116019402580d301aa02e40ba809d0b3a12240cf851915ba1ccc16d8599032a096206ac0650092000c0698089001e06b42fb40b980ca012c069812d013a1464372409d80ca012400180d3013a0226025805b8402147402d8233032e022202dc05b011302e4096812b011102fe01580be80cb019406982a10092003c1df40d3825e0124007832a80d304145c2406580d2069403240698092003c1ec82b11d6a3ae437b81f3023e034c0348aad08363262034c0af0d461a0c024800f01aa00cc163837b090601a206ac0d5015e1a8c332800b001e040c683888081ab02bc351800b058e05b420d895281a7003c024806507b23ad40fe900101a90196143804980920c4c06940498092012c22c80650a9a3242032c5f508be0192024c4590092003c20880a59dd60b2c788409d801e17da045c585002217d404e816f014a022c007815f0b76104477540a58116003c2d8887b013a0b0443381131df1022e04e80110b0a1a34052815f0022114c00785bd0b7216ec2d180db0822007404383d501de17dc26a82c711ba254412e808a81df027400885f50b0a05ba06dc09d01b60042052c011013a029406dc5190b0a2fea052c09d014a145c29a86eb002102962d885bd20b6057c00884530b6216ec4e385b9054a02742fa85a30b0a1a3412e8e4b1c32022c269816f1a1502762de804b01de004422985b10b76271c2dc82a502be17d400785a30b0a02942aa80db118a22cc1bd887b013a00e416487eb15aa0fc4368888881b7012c70c804b054a04d4229800f09a6060412e80db060e3be437c814113650606025905a814b00442c281810df202920c0c5b10b7a012c2dc85bb0022057c007818d114e01642098180831b00442de804b0b62114c2dc82a501de04d42dd89c70b4602940c68a171226280c4da825d06c6319a0c6c623002106061778040814b16c400785bd014903be0088227001e16c419f80ef1b3a0042077c181002216c42fa818d01de20fa0c6c5b10022114c0c085bb138e16e415285bd0b46114c0c6905b0283121412e85830d02050469b418d8bea003c07787ea830316c40078e6082bf003c2d8815f1ded05be223861a82bf00442fa85bd0096111c2c2861b0091044e2c6859102250506163819a826b12042428a12823313cc1624113990a17a464440118232044c2d885bb001e046c16380111589046608c81990232163411541198b62057c089c5bb0b62003c40a811a802300442078974822312f40064105876e17ba05ec4ed1e0101366938c1a805f13c42938b1b0b2a02f429384f1009a17cc7b1802e81cb1c2c0ac870681bb17cc2ba8cf90bdd02662de82df0815021e4b7800f114101a643e837b1a2e2232019c08712c2039402880118022259406e894f00d202644b380af0d521814351868300160394043896112be041401989c30a5a003c43582c3122a3f944b18eb50dee07cc3f28c7c820b01a4043816312c1037600780e501ba257c043830481bb21ac034809912ce02bc351867300160394161891500c2037418184a51a8606044e2896281bb00444b280690132259c05786a90c0a1a8c339800b01ca021c4b08d890f160ee40c0855f1a3a037204cc099010f021c4b3800f1dea04140d2895e820b01a4008896509a6021c4b380af0d5218140828d3d1c090416007886b0022259403482cb100e14bc4b182a11641021e0078011096a01a409780871de901a60348cf312cd01a6034800f034a3bd2034ccf312ce257c008896509b2236c2d485c70d42000c007845308b221ac08c825d05961804403848100d2258204cc96109d200444b28e7f013103762968fe512c5004606e89670022257c082800300662fd420a895881bb17cc0828033115e0372008c4f1002230d44b34011834a0042082c62301cb003c7294099801e37d42f8855501ca026406e80328133) (ReplayFast.packedGroup 6 0x17bc1118ef080a7002401285d30bb217b45f4402982b20024570806a8027167c0048045079a0f2401285850ba6166c2ec80290092014c66880c11702004c0b8822f00c601cc05840538012011423480b5139100a6022800917ea0ea400480250bb2174c27e857500f616142c580c902ba0a5c151804c800f002427e8025000e289c1d980090b0a162c2e9859b0b3e17642be8575173e019403d8a1d145600a4511829d0516024407681ef0102287c0aa8aed021e01b45124029800e28cc1d98009004a174c2ec857d0aea01ec03280290b3a16142c5859b048e27245ba828d143e2e241718fdd001601fc4c94029801200941a0834319f5001e01280450682001c03e8a9c800f01dc0228347004a01f452e80f9076600242ec85d30aea01ec54d802900a6181c30b862701062a146398007024d020e0228347004a01dc52e80090bb2174c2ba824713922dd4072828d14d2299c5c482890d2d01ee124854e80ef0024012866300cb057400485850bb20192036cbdb143501ae01280090ba617645f44065868e0322026c59b0b3e0f34305404580120094331403180920fc2013cba3045d00260128009066200945138009010a28c2004c0250b3a166c2cf800900621344022835b004e289c03f81eb009a06cc19d8a350ab223a450a404d8012009401884d1008a0d6c0138a2700fe07ac1d3859d0b36167c0448a150ab228d412385ed18de01ac0bc4027806213440228009004e00942ce859b0b4201f453b8a9d093a0194306867d03d6013401c80891c310136268835b0b3a161c2cd859f0bb212d40d98335067606dc26e804d0e0a035c1e3850d08aa4042022c03106820114036802500ee020c03d871514d1020e03e807780620d04022807700db13442c38585048e1314036407780ee009451383a9079e1c5c0784077804a289c1c88077143101fe510849d145901ce012818b147628dc1098a3880db06bc0da807e80d7091c01884d1001200942ce85870b16166c2cf85d90aa607c441d804917020a9411782b70a2620e40508b97031628fa022c03109a200240224065804a01ec029806514d203fc09e8a4880cb009403e806a808b00940f54031804a034c07483470012011401380250e2a11d4256837d00ca2a7454f8a270062292409e806b80e628ea018c0ff14b1009e0138a2d00622882032c00900ca01f451040658e2a11d4256807700d6018423a859f0092166c2ce85a1029e167c2cd85a100c901ae03e8a1880cb3e1c06f824f030a21ea022c34d00d900260048587008a02242d0859d00ca020c2ec813b0a2608042d0859b07c90196004834100ca076c0e0859b0b0a161c2658089054a007c1d5859d0b16174c2cf855300d6092475d809d019a12ec5178ab70142027c0758179149e03e422c82e514c503360048065038216140ed85870682132c2ce859b013a0224152801f0b16174c1d585531d760924035859f14462a24050809f01d605e406a80f908b20b9452d40a1854603ba04ec06503b601b651980250199007e5468a8e8013167c024809d09a20d6c1d3806d00ca0a8c00f8009059a036c05085db0b16174c2cd85d901e60a940778097057204ac2c285d315da17ba077c59d0b36253426980ef121503ce2c38585098e176c2a88ad70e16051a00fc1c100c9002603281c101b601b404e84d100ca00240798bed054603d400f84030059007e611801f02b503d61f98ab481e7176c2c38f010546041a004c0db00da027400480a109a22a2c54480fb0b0e161407a4009804a002407940fb87e62fb2004c0db014201b404e84d10b0e161400480f5830e131a004c0db00da02745f680a109a2161c2cd85d906b604541d380090e4a143c06b82a509720fcc55e40db80da019401280e9021e036a079ca9b00fa28aa074c02501d22a5a078c081143d03a6012807d00f629a206dca1b00fa292204fc4d10b3a166c04f80a281ab293c25d8a4680db027426880650b3a166c2cf835b074e01b406a80db143600b405180f301fa100c6d48a1d143e058c5fc40db804a16742c2858b0b36167c2ec81c109d605ec0478a1d01ee287c09e82310e4a0a7408540d580da00942cf80f901aa13ac047807d14b90356036810101fe03e42cd859f149a290452181c1022e291c06a84750c1503560a880d50b3a162c2cd859f0b420cec0bc803917da0a941e384b913522954161830702fa0adc4a240d580162b9419d80e8813b009404e834701a728cc066c07d1545027604e835a813f161c2c28f16813b076c03240838b3a167c1788389065101fe2c285d3018101960128a9900fa28a2013c029004e29ea026c6d5013d0096012806500ae0784026806501da00940f080571452075c53c802700a6182431281cb001a13f406a85850ba6166c2cf80490b6e034c6358c91042234441638dac80df04241a5810d14be2aac202818280cb019401280d50b36167c0f181e1145201fc2ed85d30bb203e407f8a5f073a02ea032c02503c2078c026ca2900f629aa012c065009a00940ef806f01aa027450f808309b60332041c02503be02740268a1f00ca01bc06a90350106033607b8a1c813b0194026802500de035404e80cd010603e452b40cd8bb6290c0a380f109b6295a04ec065009a0094080806e8107176c2cf85a109b60bf2037c1df00da29cc03d8a3280db))) (q (q (ReplayFast.packedGroup 6 0x124007805717c21164052800f083211c202bc00f05a2000c17b826f0266003c052800f082a39ea02ac3d7179a16ac5e2405397b217bc152852d0fc500d62918034809b114c22f8054805733cc015403d856a063c49e402b92ea00ac3c0803d12da014c003804d0d4602bc0258003038a2f82026c97500561e040298ec10606001c01e896d009a003c43686730596350c40481c512e1014e0248974807b003c436803d12e900ae0248007005500f616581a5101100ae225804f001e21b42508023160e213c01e813f0056245a01ec2b1084225ac027803d1012008c6dc80c7024100f610882cb10da031c01e404d8016035c26c84d5000625cc1058086800300045fd404580021c4201ac0011ad100b6000869c805300041f54027800226e2012c001164d00860008ad4803f0004700401780023aa2006c00105e9002600085de800f33cc0558449062e100400380e700420c5c224800903fe0e6c36c40098012031c1684007800e33240738021062e031c0de804b023100266648009001a000418b80d1089223341ff85bf0b260f8400b8bab003e01841b884f2803f36841d08321040a064200bc449062e3b0402e8f65029604ac0b4400d8012332400680e68027034480086d91b7608c2006c001018a0c5c0688449004200341d08205023a02e2006c061027202e42794009862e315c0fb83c7085e02cc0b981390171001e0038cc90039001e0038c57062e003c21582f7037a011c010884e800f112418b8007053e011c63a8bab01660fa2003c009077a001c1164009801e112418b80091b120e641b4800705a1002600785290a36175430182f6800f09bc16982b70572080c0958070800316242ec859f0b36174c2c285db000e000402b800d06a60d247378009000e00341a98001069239bc01285d90ba615d402b859b0b3e15fc271801f039a2acc54c8559156100360038057002600042ed85870ba6166c2cf8017006a00a41aa80271e120ce400681a10e2e182a013c59f000e005c01a8029000200942e985d90af2015c009859d0b36009c5528abd15962b34559855d15ca076450a849d1505009e2cf8007002e00d40148001004a174c2ec857900ae16742cd802d057e05e4013402d88b2004c2cf8007002e00d4014835500ae16847178c608053001c02b80010b0a166c2cf858903ca0d2c27681d115662aac206802c802f001c02b80010b36167c00b8403005207941a584ed03a22acc555802d8222138a014c00700ae0004012859b0b3e174c2ec8579002e100c2bf81610c16176c6be80130b3a0d541d98071001a028c56680279546156c5644017800e004c00080250bb6174c2ec802d03062954526816103b207340f28a45148e05ac2394013800e0d4400083451cde176c2c285d30b36167c2ec858900ae004c004c403081a00b401a8a55149e11cc57280088027001c02b835100020d1473780250bb2174c2ba834f0b36167c2bf84e3003e07340bb8ab0801b00042c385850ee1002625b82a48003001c00481d9000200b420180130112002400380250b3a166c2cf85d90b420034020860b01fa104c44c89d703ca2a04539818502ca009c05440138026134400480070b0e161457b80170002001c02b802d080616742cd804d0145005e000801309a2002400380250b3a161c2c285d30b3617642be80170996015c0514017839a001a009c0010112001c1a48345002e134401285d30bb215f42cd859f07e6004c4ef8a770aba29fa00bc02d0806134401285d30bb215f404480070b36167c54e8abb0aba0234056892a802716742cd859f07e612744eb40018012001c0f2800d002617640128017046a00340448009000e176c2ce85870ba6166c2cf847300021ab424c81cd173e02f441c40178b36022400680410b3a167c00b8029008a004c522849d13ae029c209845902cd004e003859f006a004a022c0070bb6174c2cf85d908e604f401a8a7301ee299200bc0070bb616142e9859b0b3e17642d0834f002e11cc09e83ad006a03640d04029800e167c526813d006a29b407b8a60802f001c00481cd011200942ed859d0b0e16142e9859b0b3e17641a783450afa132c0bc82a508fa04f406a4001804a291452482190001004e00480070b0a162c2f68c55186d0026004800700ae004c5588007004a16742c2859b0b3e16842c4860b0806060c1d6808f081a305c1a48cfb02f1004e00385850b36167c2d08589069600343058403081a060c04783ac801b015c0034009801a2abc0128a99000e176c2e9859b0b3e17642d08009156211f46be806f17462a540448079147a04f40ee80bb14f208bc10980a88013009454c800d155e157400480070bb616142c585d30b36176423e8d7d17461c3c04d8aa7012e091c14a894d01ae015c2a38ae4801b001c2c385850b360d4c1a48ab11556004c00684cb09760a9402b8ae48027001c1a98ab1069e2aa42ce859b0b3e16840e1824714f21c1424e845b00ae1bec72f8bd4801300942ec8cee800f014c00488110052002400385870b0a004c5f785db0b16174c2cd859f0b42162402283c900a60ae402488ff0bde018c15283d10a5a2b8421e8099002e01941b587e316490196004804500a616142e985ef0ace166c003858700262fbc2cf8049054a2adc54484bb1571018e0298009008a0f242c285d311fe) (ReplayFast.packedGroup 6 0x3c00485d5004d004e00282d71d6a07f456e80051d72001c00080170022000c007800b001200b40238022800f064c002c007000a179c0104007800e030c002802d001e00240088003028a009400d4007800a004c16d82d9002200b400780090016001c00d80708027001416d81ce800f008c00140058022000c016800f0012002c00f81f903fa007410f821d0002001401480070046005a003c01f003a087c0fc821d03fa00140088003005a003c00480070a0a0092003c013000d00a6016800f0012004400180c30896009400b80078036050a002c02d0a02003c0038021083a3074002812d0e1601ac032401d803e00740fc841d00c6307200ec01f03f200b400780090022000c014802b00360074038402b8006009624182c7004a015c015825d06c616bc19240298016003c0618459011a008e163805700660c1c014401f8022000c0168483001e002404e82bb056e047c095801704b616440118d35004e175480f8037046204dc09c800b0bc600bc12580710f7204940448055003e0172017c1c1038601ca013c5ef0a5a009a011c2b70b220aec09580230baa01a2011c2bb013a008c0e381bf039208cc09b813900e5008e000824d056e16542c8825b0576005c0958011000600b42418251170a047c005800f0e160ebc19987b9019e0224011805500b900b602d8048804f10c404c40119a42003c01780490012009c5a880990a4e00041638051011201d403c83bb0a5e0042014c363010a020c6328669010219643454027802e004c597801b003a179c15d81f900e1008e011803f0d061a3c04285630101008e2978084803f1ee400f852f0045007e24282f9003d008e1638074803f0b1c015401d88ca007200dc4630039005e098801c8027110400e4009801200b4009800708c2046a009c009005a00ec02d80170096022c0118dd116a2000c00d80130d5e3622009c44d0a52017c0308b51005a0ef400f827500261ee200dcc75019e0c3418d83bd15b21ccc00d81228047005c004802d0235005e003800980b60124005805900de005c001802300760eec004801d004e030c03d8417070e3dfc020402780de012400e836300b20eec025803107aa393c35386568013118403d802300760024207804a8013009c004852d00b60f742dc8f7b00da0f0c78140098016016403780230076016c02480170006120c0048f970d12196c34583030062030c03d82f90b9a0072004c0270b7201bc011803b00b601241b08363003a063c3648f7b0882025423085e70b2e002411281fd00f6105c01485cb016e0102013c00b00b201bc011803b0776016c02480170006120c04480390a5e0e7c0708dff006200741b08d148047005c001806f00b60124005805908a600740118089007214bc01f82630d12012c33580c30085008e01185511921008e22e81450d79005e048852700de002c02c805b009214bc000803b0776004400e80171a6e3bbc1b081f30129005e02d804900de002c02c852f0a4e000401d83bb00220074341868f1386134401e4011807e1a2432d80931691002e00884fb00220284005801109a2008c2f9800f002e019c00c84f1006a02fc001801d0092020c7b580968033003c03e400b801e397402780190596002a00cce5d0be6008c04f806700ee022c00b8057006a026c05f801d00920f540294011813e00642f980110a4638fa00cc0110196009a008c04d004617cc008846905b6028c607802f1ec60114033812b04b6164413782bb0bde07cc29685c900920224001808f003201fc6f340a38022028c2b6856901ba16447b140a380461acc2794011804617cc4e48ecd00ce0042050c4fb010d027e72e8086811b118400e404d8be614ec026808d0a462f7a046c04d004617cc007831105ed01ce638808c809b139429d8bd90e1a278c5a183b31d1d009e00782f70047009c679800f004601bc31182cb00e5008e0268453003a33cc0248363013e116403f80a1085a199c337845d044e000c00780a31ed63474011804a81470f3422f84d10c8502866798453003a012404f808b0be6116403f85ed00a5008e0c286230045027e679800f12d2148c03e404d88b20df4229809f0116013435a409f8a2e25a2016c5290059027613b81288137095c16d809a810f003c043409b8a460b645964099858e015a04bc2c700dd0246028808880930914024400380060522029c00300a5023e0018134811b000c071404180060102021c0030085022600182a4810f000c1f2408580060cfa041c0031ded02060018ac480ff000c4e3407d80063be203dc003114d01e6001898a80ef000c4b3407580062672039c003103901be001888880bb000c4d240578006255a027c00310f5012e00188988093000c4cd402580062392011c003104d002e40b800380160124451800f000618ec005805b0092002c061804e8017000c00785f7001e0b440248e1702fe13ca001c04900060f6c02e80570046013a001c00b00ae017403780490096000c1b7851d109e04fc0ff845108aa2e14117400b80ae0124005829f0725002e024836f0092195400580af0d4619cc181849f08fe003c6a1837b1a8e012418782c7004901be02b8189032e213c024406d831e3432012c025132901ae05b87f480cb1134096813106f1018e095812d00c214a469a814d00e90176003804880af)) (q (ReplayFast.packedGroup 1 0xc007800b001200b400285bd04de3ae400b8eb5000e006c000802303fa004c00a800d15fd006e00380051d72005c08f85bd05ae0044001802d0906) (ReplayFast.packedGroup 0 0x33cc00c80870022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24427 : (runProg 6 (evenMask 217) (s24427,get4 s24427 0) p24427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h44 h64 h69 h78 h84 h96 h100 h108 h111 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,Z5826,Z1058,Z1058⟩,(R Z2188 u108 108),Z3323⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5365,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R Z1336 u94 94),Z6394,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨(R u44 Z564 44),Z5488,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1706,Z6884,Z1706,Z1706⟩,Z2719,(R Z4446 u96 96)⟩,⟨⟨Z864,(R Z5630 u96 96),Z864,Z864⟩,Z1928,(R u57 Z2947 57),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,(R u44 Z2261 44),Z3445⟩,⟨⟨Z440,Z5385,Z440,Z440⟩,⟨Z1423,Z6514,Z1423,Z1423⟩,(R (R Z2582 u54 54) u58 58),Z3858⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z5517 u96 96),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨(R u100 Z1754 100),Z6903,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z2812 126),Z4602⟩,⟨⟨Z907,Z5710,Z907,Z907⟩,Z1975,(R u126 (R u121 Z2998 121) 126),Z4862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z6102,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 (R u78 Z2384 78) 126),Z3633⟩,⟨⟨Z482,Z5404,Z482,Z482⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6646,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2646,Z4026⟩,⟨⟨(R u78 Z693 78),Z5572,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1845 100),Z7201,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u127 Z2859 127),(R Z4771 u96 96)⟩,⟨⟨(R u84 Z998 84),Z5758,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2059,(R u121 Z3059 121),Z4885⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5335,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u57 Z1248 57),Z6202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u127 (R u111 Z2439 111) 127),Z3729⟩,⟨⟨Z535,(R Z5437 u96 96),Z535,Z535⟩,⟨(R Z1600 u96 96),Z6753,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u100 Z2695 100),Z4290⟩,⟨⟨Z758,(R Z5612 u96 96),Z758,Z758⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R (R Z2900 u54 54) u64 64),Z4794⟩,⟨⟨(R u84 Z1014 84),Z5789,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u121 Z2119 121),(R u127 (R u111 Z3243 111) 127),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5238 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u69 69),Z5844,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u111 Z2228 111),Z3352⟩,⟨⟨(R u1 Z389 1),Z5371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6414,Z1341,Z1341⟩,(R u121 Z2538 121),Z3808⟩,⟨⟨Z577,Z5496,Z577,Z577⟩,⟨(R Z1734 u36 36),Z6888,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2744 u54 54) u61 61),(R Z4462 u96 96)⟩,⟨⟨(R u84 Z891 84),(R Z5635 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1951,(R u121 Z2952 121),(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R Z5990 u28 28),Z1118,Z1118⟩,(R u44 (R Z2268 u36 36) 44),Z3500⟩,⟨⟨(R Z465 u14 14),Z5390,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1434 84),(R Z6538 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2605,Z3862⟩,⟨⟨(R u78 Z626 78),Z5542,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1763,(R Z6961 u28 28),Z1763,Z1763⟩,(R u126 Z2818 126),Z4642⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5738,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,(R u111 (R u71 Z2012 71) 111),(R u57 Z3022 57),Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z6126,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2391 126),Z3644⟩,⟨⟨Z486,Z5409,Z486,Z486⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6682,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2662,Z4042⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5581,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u100 Z1851 100),Z7227,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2864,Z4779⟩,⟨⟨(R u84 Z1002 84),Z5768,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z2068 100),(R Z3118 u108 108),Z4891⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5341 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),Z6306,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u127 (R u111 Z2446 111) 127),Z3738⟩,⟨⟨Z544,Z5466,Z544,Z544⟩,⟨(R u1 Z1663 1),(R Z6769 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u100 Z2700 100),(R Z4318 u96 96)⟩,⟨⟨(R (R Z809 u72 72) u96 96),(R Z5617 u96 96),(R (R Z809 u72 72) u96 96),(R (R Z809 u72 72) u96 96)⟩,⟨Z1900,(R Z7592 u28 28),Z1900,Z1900⟩,Z2914,(R Z4800 u96 96)⟩,⟨⟨(R u84 Z1018 84),Z5797,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u121 Z2126 121),(R u127 Z3255 127),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5242 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5855,Z1076,Z1076⟩,(R u44 Z2245 44),Z3413⟩,⟨⟨(R u65 Z418 65),Z5376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z6446,Z1373,Z1373⟩,(R u121 Z2547 121),Z3828⟩,⟨⟨Z589,Z5504,Z589,Z589⟩,⟨(R u100 Z1741 100),Z6892,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2769 u125 125),Z4562⟩,⟨⟨Z897,(R Z5640 u96 96),Z897,Z897⟩,Z1963,(R u121 Z2957 121),Z4850⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),Z6010,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3506⟩,⟨⟨(R u78 Z472 78),Z5394,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,(R Z6562 u28 28),Z1447,Z1447⟩,Z2611,Z3881⟩,⟨⟨(R u78 Z635 78),Z5551,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z7043 u28 28),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R (R Z2848 u23 23) u39 39),Z4674⟩,⟨⟨(R u84 Z945 84),Z5745,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2019 71),(R u127 (R u121 Z3045 121) 127),Z4871⟩⟩,⟨⟨⟨Z141,Z5323,Z141,Z141⟩,⟨(R u84 Z1209 84),Z6150,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u111 Z2429 111),Z3661⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5415,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z6717,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,Z2666,Z4218⟩,⟨⟨(R u71 Z736 71),(R Z5599 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1860 100),(R Z7297 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z2869 127),Z4785⟩,⟨⟨(R u84 Z1006 84),Z5772,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2083,(R Z3123 u108 108),Z4899⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),(R Z5345 u96 96),(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨(R u121 Z1276 121),Z6326,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2482 111),Z3775⟩,⟨⟨Z548,Z5473,Z548,Z548⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u84 Z2705 84),Z4362⟩,⟨⟨(R u65 Z840 65),(R Z5621 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,(R Z7692 u28 28),Z1911,Z1911⟩,Z2924,Z4809⟩,⟨⟨(R u84 Z1022 84),Z5804,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u44 Z2140 44),(R u127 (R u126 Z3291 126) 127),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5259,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5954,Z1088,Z1088⟩,(R u44 Z2252 44),Z3427⟩,⟨⟨(R u65 Z427 65),Z5380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z6494 u28 28),Z1391,Z1391⟩,Z2556,Z3835⟩,⟨⟨(R Z596 u108 108),(R Z5513 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u100 Z1750 100),Z6896,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z2803 126),Z4582⟩,⟨⟨(R u84 Z903 84),(R Z5645 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1971,(R (R u121 Z2964 121) u125 125),Z4857⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5301,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z6054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u111 Z2334 111),Z3609⟩,⟨⟨(R u78 Z478 78),Z5399,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6594,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2620,(R Z3998 u96 96)⟩,⟨⟨(R u78 Z683 78),Z5559,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1797 100),(R Z7118 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2855,Z4702⟩,⟨⟨(R u84 Z952 84),Z5754,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2030,(R u127 (R u121 Z3055 121) 127),Z4876⟩⟩,⟨⟨⟨Z247,Z5331,Z247,Z247⟩,⟨(R (R Z1232 u72 72) u96 96),Z6178,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,(R u127 (R u111 Z2433 111) 127),Z3675⟩,⟨⟨Z525,(R Z5432 u96 96),Z525,Z525⟩,⟨(R u127 Z1594 127),Z6735,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2677,(R Z4262 u96 96)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5608 u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1867 100),(R Z7444 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2885,Z4790⟩,⟨⟨(R u84 Z1010 84),Z5780,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2102 57),(R u126 Z3204 126),(R Z5195 u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z5349 u96 96),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u30 Z1293 30),(R Z6362 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2495,Z3782⟩,⟨⟨(R u44 Z555 44),Z5477,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1700 65),(R Z6819 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u100 Z2709 100),(R Z4430 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5626 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u69 69),(R Z7753 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2928,Z4817⟩,⟨⟨Z1051,Z5812,Z1051,Z1051⟩,(R Z2183 u108 108),(R u126 Z3302 126),Z5226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5232,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1064,Z5835,Z1064,Z1064⟩,Z2189,Z3326⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5366,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R Z1337 u94 94),Z6398,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨Z573,Z5489,Z573,Z573⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,Z2735,(R Z4450 u96 96)⟩,⟨⟨Z873,(R Z5632 u96 96),Z873,Z873⟩,Z1931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5272,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1109,Z5978,Z1109,Z1109⟩,(R u44 (R Z2264 u36 36) 44),Z3447⟩,⟨⟨Z456,Z5386,Z456,Z456⟩,⟨(R u84 Z1428 84),Z6526,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2584 u58 58),Z3859⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5518 u96 96),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,(R u126 Z2813 126),Z4606⟩,⟨⟨Z908,Z5715,Z908,Z908⟩,Z1976,Z3018,Z4863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5314 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z6110,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2386 126),Z3635⟩,⟨⟨(R u78 Z483 78),Z5405,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6650,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2658,Z4030⟩,⟨⟨(R u78 Z696 78),Z5573,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1847 100),Z7203,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z2860 127),Z4774⟩,⟨⟨(R u84 Z999 84),Z5759,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u100 Z2061 100),(R u121 Z3060 121),Z4886⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5336,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),Z6206,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u127 (R u111 Z2441 111) 127),Z3733⟩,⟨⟨Z540,(R Z5439 u96 96),Z540,Z540⟩,⟨Z1614,(R Z6754 u28 28),Z1614,Z1614⟩,(R u84 Z2696 84),Z4294⟩,⟨⟨(R u78 Z785 78),(R Z5613 u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1879,(R Z7589 u28 28),Z1879,Z1879⟩,(R (R Z2902 u54 54) u64 64),Z4795⟩,⟨⟨(R u84 Z1015 84),Z5791,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u121 Z2121 121),(R u127 (R u111 Z3245 111) 127),Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5239 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u69 69),Z5845,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u111 Z2233 111),Z3355⟩,⟨⟨(R u1 Z392 1),Z5373,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z6418,Z1358,Z1358⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨Z578,Z5497,Z578,Z578⟩,⟨(R Z1736 u36 36),Z6889,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2761,Z4542⟩,⟨⟨(R u84 Z892 84),(R Z5636 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1954,(R u121 Z2953 121),(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5283,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,Z5994,Z1121,Z1121⟩,Z2295,Z3501⟩,⟨⟨(R Z466 u14 14),Z5391,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u84 Z1435 84),(R Z6542 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2607,Z3866⟩,⟨⟨(R u78 Z628 78),Z5545,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1765,(R Z6999 u28 28),Z1765,Z1765⟩,Z2821,Z4654⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5740,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R u71 Z2013 71),(R u57 Z3032 57),Z4868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,(R Z6130 u28 28),Z1177,Z1177⟩,(R u126 (R u78 Z2393 78) 126),Z3647⟩,⟨⟨Z490,Z5410,Z490,Z490⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6686,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2663,Z4190⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5582,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1854 100),(R Z7251 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2865 127),Z4781⟩,⟨⟨(R u84 Z1003 84),Z5769,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2070,Z3119,Z4892⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5342 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R Z6310 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u111 Z2449 111),Z3739⟩,⟨⟨Z545,Z5467,Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z6783 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u84 Z2701 84),Z4330⟩,⟨⟨(R u1 Z814 1),(R Z5618 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,(R Z7595 u28 28),Z1903,Z1903⟩,Z2916,Z4803⟩,⟨⟨(R u84 Z1019 84),Z5799,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2128 121),(R u127 (R u111 Z3256 111) 127),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5243 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5858,Z1077,Z1077⟩,(R u44 Z2246 44),Z3415⟩,⟨⟨(R u65 Z421 65),Z5377,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z6450,Z1388,Z1388⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨Z593,Z5506,Z593,Z593⟩,⟨Z1743,Z6893,Z1743,Z1743⟩,(R Z2770 u125 125),Z4566⟩,⟨⟨Z899,(R Z5641 u96 96),Z899,Z899⟩,Z1965,(R u121 Z2961 121),Z4852⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5293,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),Z6022,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3517⟩,⟨⟨(R u78 Z473 78),Z5395,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1461,(R Z6566 u28 28),Z1461,Z1461⟩,Z2612,Z3982⟩,⟨⟨(R Z651 u69 69),Z5552,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1793 100),Z7052,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2852,Z4682⟩,⟨⟨(R u84 Z947 84),Z5748,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u111 (R u71 Z2021 71) 111),(R u121 Z3046 121),Z4872⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z5327 u96 96),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1212,Z6162,Z1212,Z1212⟩,(R u127 (R u111 Z2430 111) 127),Z3663⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5418 u96 96),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1590,Z6719,Z1590,Z1590⟩,Z2667,Z4226⟩,⟨⟨(R u71 Z739 71),(R Z5601 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1863 100),(R Z7322 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2874,(R Z4786 u96 96)⟩,⟨⟨(R u84 Z1007 84),Z5774,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u57 Z2086 57),(R u126 Z3200 126),Z4901⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5346 u96 96),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u121 Z1277 121),Z6342,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2488 111),Z3776⟩,⟨⟨(R u44 Z550 44),Z5474,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u100 Z2706 100),(R Z4370 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5622 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u69 69),(R Z7696 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2925,Z4811⟩,⟨⟨Z1023,Z5805,Z1023,Z1023⟩,(R u44 Z2151 44),(R u127 (R u126 Z3292 126) 127),Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5261,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z5958,Z1103,Z1103⟩,(R u44 Z2254 44),Z3428⟩,⟨⟨(R u65 Z428 65),Z5382,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z6498,Z1392,Z1392⟩,Z2560,Z3837⟩,⟨⟨(R Z597 u108 108),(R Z5514 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u100 Z1751 100),Z6899,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z2806 126),Z4590⟩,⟨⟨(R u84 Z904 84),(R Z5648 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1972,(R u126 (R u121 Z2992 121) 126),Z4859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z6058,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u111 Z2336 111),Z3611⟩,⟨⟨(R u78 Z479 78),Z5400,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6610,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2623,Z4010⟩,⟨⟨(R u78 Z685 78),Z5564,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u100 Z1799 100),Z7189,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z2856 127),Z4714⟩,⟨⟨Z958,Z5755,Z958,Z958⟩,Z2044,(R u127 (R u121 Z3056 121) 127),Z4881⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5332,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1235,Z6182,Z1235,Z1235⟩,(R u111 Z2434 111),Z3677⟩,⟨⟨Z526,(R Z5433 u96 96),Z526,Z526⟩,⟨(R u127 Z1595 127),(R Z6738 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2689 u20 20) u36 36),Z4274⟩,⟨⟨(R u71 Z748 71),(R Z5609 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z7491 u28 28),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2888,Z4791⟩,⟨⟨(R u84 Z1011 84),Z5781,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u121 Z2112 121),(R u126 Z3205 126),Z5198⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5350 u96 96),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u30 Z1305 30),Z6370,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2500,Z3787⟩,⟨⟨Z557,Z5478,Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z6839 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u84 Z2710 84),(R Z4434 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5627 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u69 69),(R Z7762 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2929,Z4819⟩,⟨⟨Z1053,Z5814,Z1053,Z1053⟩,(R Z2185 u108 108),(R u126 Z3304 126),Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5233,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1067,Z5840,Z1067,Z1067⟩,(R u44 Z2198 44),Z3335⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5367,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R Z1339 u94 94),Z6406,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨Z574,Z5492,Z574,Z574⟩,⟨Z1718,Z6886,Z1718,Z1718⟩,(R (R Z2740 u54 54) u61 61),(R Z4454 u96 96)⟩,⟨⟨Z882,(R Z5633 u96 96),Z882,Z882⟩,Z1937,(R u121 Z2949 121),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,Z5982,Z1112,Z1112⟩,(R u44 (R Z2266 u36 36) 44),Z3489⟩,⟨⟨(R Z462 u14 14),Z5387,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1429 84),Z6530,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2586 u54 54) u58 58),Z3860⟩,⟨⟨(R (R Z624 u5 5) u14 14),(R Z5519 u96 96),(R (R Z624 u5 5) u14 14),(R (R Z624 u5 5) u14 14)⟩,⟨Z1756,Z6906,Z1756,Z1756⟩,(R u126 Z2815 126),Z4610⟩,⟨⟨Z910,Z5723,Z910,Z910⟩,(R u71 Z2007 71),(R u57 Z3020 57),Z4864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z6114,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2388 126),Z3637⟩,⟨⟨(R u78 Z484 78),Z5406,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6654,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2660,Z4034⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5575,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1848 100),Z7204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2862 127),Z4775⟩,⟨⟨(R u84 Z1000 84),Z5761,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u100 Z2062 100),Z3071,Z4887⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5337,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),Z6226,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u127 (R u111 Z2443 111) 127),Z3735⟩,⟨⟨Z541,(R Z5441 u96 96),Z541,Z541⟩,⟨(R u30 Z1620 30),Z6757,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u100 Z2698 100),Z4298⟩,⟨⟨(R u78 Z788 78),(R Z5614 u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z7590 u28 28),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R (R Z2904 u54 54) u64 64),Z4796⟩,⟨⟨(R u84 Z1016 84),Z5794,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u121 Z2123 121),(R u127 Z3246 127),Z5203⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5240 u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1074 u69 69),Z5848,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2239 u108 108),Z3357⟩,⟨⟨(R u1 Z398 1),Z5374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z6422,Z1369,Z1369⟩,(R u121 Z2542 121),Z3824⟩,⟨⟨Z583,Z5500,Z583,Z583⟩,⟨(R u100 Z1739 100),Z6890,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2766 u125 125),Z4546⟩,⟨⟨(R u84 Z894 84),(R Z5638 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1955,(R u121 Z2955 121),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5285,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u94 94),Z5998,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3503⟩,⟨⟨(R u78 Z467 78),Z5392,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1440 84),(R Z6546 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2608,Z3868⟩,⟨⟨(R u78 Z631 78),Z5546,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z7038,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,Z2825,Z4662⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5741,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,(R u71 Z2016 71),(R u57 Z3033 57),Z4869⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,Z6138,Z1182,Z1182⟩,(R u126 (R u78 Z2394 78) 126),Z3649⟩,⟨⟨Z503,Z5412,Z503,Z503⟩,⟨Z1553,Z6710,Z1553,Z1553⟩,Z2664,(R Z4202 u96 96)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5584,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1856 100),(R Z7255 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u127 Z2866 127),Z4782⟩,⟨⟨(R u84 Z1004 84),Z5770,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u100 Z2073 100),(R Z3120 u108 108),Z4895⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5343 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z6318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2454,Z3756⟩,⟨⟨Z546,Z5468,Z546,Z546⟩,⟨(R u1 Z1672 1),Z6786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u100 (R u84 Z2702 84) 100),Z4334⟩,⟨⟨(R u1 Z817 1),(R Z5619 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z7596 u28 28),Z1905,Z1905⟩,Z2920,Z4804⟩,⟨⟨(R u84 Z1020 84),Z5800,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2131,(R u127 (R u111 Z3257 111) 127),Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5244 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5860,Z1079,Z1079⟩,(R u44 Z2248 44),Z3417⟩,⟨⟨(R u65 Z422 65),Z5378,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z6454 u28 28),Z1389,Z1389⟩,(R u121 Z2550 121),Z3830⟩,⟨⟨(R Z594 u108 108),(R Z5511 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1746,Z6894,Z1746,Z1746⟩,(R Z2771 u125 125),Z4570⟩,⟨⟨(R u84 Z901 84),(R Z5643 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1966,(R u121 Z2962 121),Z4853⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5296,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z6026,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u111 Z2323 111),Z3519⟩,⟨⟨Z476,Z5397,Z476,Z476⟩,⟨Z1484,Z6570,Z1484,Z1484⟩,Z2613,Z3986⟩,⟨⟨(R u78 Z679 78),Z5556,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u100 Z1794 100),(R Z7072 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u127 Z2853 127),Z4686⟩,⟨⟨(R u84 Z948 84),Z5750,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2022 71),(R u121 Z3047 121),Z4873⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5329,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1215 84),Z6166,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u111 Z2431 111),Z3665⟩,⟨⟨Z522,Z5427,Z522,Z522⟩,⟨Z1591,Z6720,Z1591,Z1591⟩,Z2668,Z4246⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5602 u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z7413 u28 28),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2878,Z4788⟩,⟨⟨(R u84 Z1008 84),Z5776,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2089 57),(R u126 Z3201 126),Z5193⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5347 u96 96),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u121 Z1279 121),Z6354,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 Z2489 111),Z3778⟩,⟨⟨Z551,Z5475,Z551,Z551⟩,⟨(R u65 Z1695 65),(R Z6808 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u84 Z2707 84),Z4406⟩,⟨⟨(R u65 Z845 65),(R Z5623 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u69 69),(R Z7739 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2926,(R Z4813 u96 96)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5808,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R (R Z2161 u46 46) u58 58),(R u127 (R u126 Z3293 126) 127),(R Z5222 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,(R u44 Z2255 44),Z3441⟩,⟨⟨(R u65 Z431 65),Z5383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z6502,Z1393,Z1393⟩,Z2576,Z3839⟩,⟨⟨(R Z598 u108 108),(R Z5515 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1752 100),Z6900,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z2807 126),Z4594⟩,⟨⟨(R u84 Z905 84),(R Z5650 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1973,(R u126 (R u121 Z2996 121) 126),Z4860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5305,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z6062 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2346 u125 125),Z3613⟩,⟨⟨Z480,Z5401,Z480,Z480⟩,⟨(R (R Z1498 u94 94) u125 125),Z6626,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2632,Z4014⟩,⟨⟨(R u78 Z689 78),Z5567,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1805,(R Z7192 u28 28),Z1805,Z1805⟩,Z2857,Z4722⟩,⟨⟨Z969,Z5756,Z969,Z969⟩,(R u100 Z2057 100),(R u127 (R u121 Z3057 121) 127),Z4883⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5333,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u57 Z1239 57),Z6190,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u127 (R u111 Z2435 111) 127),Z3708⟩,⟨⟨Z529,(R Z5434 u96 96),Z529,Z529⟩,⟨(R u127 Z1597 127),Z6749,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2690 u20 20) u36 36),Z4278⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5610 u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z7568 u28 28),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,Z2897,Z4792⟩,⟨⟨(R u84 Z1012 84),Z5784,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u121 Z2115 121),(R u126 Z3207 126),Z5199⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5363,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1317,Z6374,Z1317,Z1317⟩,(R Z2506 u108 108),Z3799⟩,⟨⟨(R u44 Z559 44),Z5479,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1703 65),(R Z6846 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u100 (R u84 Z2711 84) 100),(R Z4438 u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5628 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R Z7768 u28 28),Z1924,Z1924⟩,Z2930,Z4824⟩,⟨⟨Z1054,Z5818,Z1054,Z1054⟩,(R Z2186 u108 108),Z3319,Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5237 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u69 69),Z5841,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u111 Z2226 111),Z3351⟩,⟨⟨Z387,Z5368,Z387,Z387⟩,⟨(R Z1340 u94 94),(R Z6410 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨Z575,Z5494,Z575,Z575⟩,⟨Z1729,Z6887,Z1729,Z1729⟩,(R (R Z2741 u54 54) u61 61),(R Z4458 u96 96)⟩,⟨⟨(R Z885 u20 20),(R Z5634 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2951 121),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5986,Z1114,Z1114⟩,(R u44 (R Z2267 u36 36) 44),Z3498⟩,⟨⟨Z464,Z5388,Z464,Z464⟩,⟨Z1430,(R Z6534 u28 28),Z1430,Z1430⟩,Z2592,Z3861⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5540,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1758,Z6916,Z1758,Z1758⟩,(R u126 Z2816 126),Z4614⟩,⟨⟨Z915,Z5736,Z915,Z915⟩,(R u71 Z2010 71),(R u57 Z3021 57),Z4865⟩⟩,⟨⟨⟨Z87,Z5318,Z87,Z87⟩,⟨(R u71 Z1174 71),Z6118,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u78 Z2390 78) 126),Z3642⟩,⟨⟨(R u78 Z485 78),Z5408,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6666,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2661,Z4038⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5577,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1850 100),(R Z7217 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2863,Z4777⟩,⟨⟨(R u84 Z1001 84),Z5766,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u100 Z2067 100),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4889⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5338,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z6250,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u127 (R u111 Z2444 111) 127),Z3737⟩,⟨⟨Z543,Z5464,Z543,Z543⟩,⟨Z1659,Z6763,Z1659,Z1659⟩,(R u84 Z2699 84),Z4306⟩,⟨⟨(R u78 Z797 78),(R Z5615 u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z7591 u28 28),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,Z2910,Z4797⟩,⟨⟨(R u84 Z1017 84),Z5796,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2125 121),(R u127 (R u111 Z3247 111) 127),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5241 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u69 69),Z5850,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u44 Z2243 44),Z3412⟩,⟨⟨(R u65 Z415 65),Z5375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z6442,Z1372,Z1372⟩,(R u121 Z2544 121),Z3827⟩,⟨⟨Z584,Z5501,Z584,Z584⟩,⟨(R u100 Z1740 100),(R Z6891 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2767 u125 125),Z4554⟩,⟨⟨Z895,(R Z5639 u96 96),Z895,Z895⟩,Z1957,(R u121 Z2956 121),Z4849⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5289,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),Z6002,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3505⟩,⟨⟨Z470,Z5393,Z470,Z470⟩,⟨(R Z1443 u96 96),(R Z6550 u28 28),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2610,Z3875⟩,⟨⟨(R u78 Z632 78),Z5549,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z7040,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,Z2826,Z4666⟩,⟨⟨(R u84 Z944 84),Z5744,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u111 (R u71 Z2018 71) 111),(R u57 Z3034 57),Z4870⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,Z6142,Z1197,Z1197⟩,(R u111 Z2428 111),Z3651⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5413,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1554,Z6713,Z1554,Z1554⟩,Z2665,Z4214⟩,⟨⟨(R u71 Z733 71),(R Z5598 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1857 100),Z7266,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z2868 127),Z4784⟩,⟨⟨(R u84 Z1005 84),Z5771,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z2080 u72 72),(R Z3121 u108 108),Z4896⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5344 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z6322,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2472 44),Z3763⟩,⟨⟨Z547,Z5471,Z547,Z547⟩,⟨(R u65 Z1689 65),Z6788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u100 Z2704 100),Z4354⟩,⟨⟨(R u1 Z823 1),(R Z5620 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,(R Z7688 u28 28),Z1909,Z1909⟩,Z2921,Z4806⟩,⟨⟨(R u84 Z1021 84),Z5802,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2136,(R u127 (R Z3259 u125 125) 127),(R Z5209 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5245 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5869,Z1082,Z1082⟩,(R u44 Z2249 44),Z3422⟩,⟨⟨(R u65 Z424 65),Z5379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z6486,Z1390,Z1390⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨(R Z595 u108 108),(R Z5512 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u100 Z1749 100),Z6895,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z2800 126),Z4578⟩,⟨⟨(R u84 Z902 84),(R Z5644 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1969,(R u121 Z2963 121),Z4854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5298,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),Z6046,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u111 Z2332 111),Z3521⟩,⟨⟨(R u78 Z477 78),Z5398,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6574,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2619,Z3994⟩,⟨⟨(R u78 Z680 78),Z5557,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u100 Z1796 100),(R Z7097 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2854,Z4698⟩,⟨⟨(R u84 Z950 84),Z5753,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u111 (R u71 Z2023 71) 111),(R u121 Z3048 121),Z4874⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5330,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1221 84),Z6174,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u111 Z2432 111),Z3671⟩,⟨⟨Z523,Z5429,Z523,Z523⟩,⟨(R u127 Z1592 127),Z6733,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2671,Z4254⟩,⟨⟨(R u71 Z742 71),(R Z5606 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7424 u28 28),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2884,Z4789⟩,⟨⟨(R u84 Z1009 84),Z5777,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u57 Z2095 57),(R u126 Z3202 126),Z5194⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5348 u96 96),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u121 Z1280 121),Z6358,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u111 Z2490 111),Z3780⟩,⟨⟨(R u44 Z553 44),Z5476,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1698 65),Z6818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u100 (R u84 Z2708 84) 100),Z4414⟩,⟨⟨(R u65 Z847 65),(R Z5625 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u69 69),(R Z7752 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2927,Z4816⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5809,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,Z2171,(R u126 Z3301 126),Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z5970,Z1106,Z1106⟩,(R u44 Z2258 44),Z3443⟩,⟨⟨Z436,Z5384,Z436,Z436⟩,⟨(R u84 Z1422 84),Z6506,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2581 u54 54) u58 58),Z3854⟩,⟨⟨Z599,(R Z5516 u96 96),Z599,Z599⟩,⟨(R u100 Z1753 100),Z6902,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z2809 126),Z4598⟩,⟨⟨(R u84 Z906 84),Z5708,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1974,(R u126 (R u121 Z2997 121) 126),Z4861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6066,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2380 126),Z3632⟩,⟨⟨Z481,Z5403,Z481,Z481⟩,⟨(R Z1499 u125 125),Z6634,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2634,Z4022⟩,⟨⟨(R u78 Z691 78),Z5570,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1817,Z7195,Z1817,Z1817⟩,Z2858,Z4768⟩,⟨⟨(R u84 Z997 84),Z5757,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2058,(R u121 Z3058 121),Z4884⟩⟩,⟨⟨⟨Z292,Z5334,Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z6194 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u127 (R u111 Z2437 111) 127),Z3713⟩,⟨⟨Z531,(R Z5436 u96 96),Z531,Z531⟩,⟨(R u127 Z1598 127),Z6751,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2693,Z4286⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5611 u96 96),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z7578 u28 28),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R (R Z2899 u54 54) u64 64),Z4793⟩,⟨⟨(R u84 Z1013 84),Z5786,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2117 121),(R u126 (R (R Z3210 u94 94) u125 125) 126),Z5200⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5364,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1328,Z6382,Z1328,Z1328⟩,Z2507,Z3800⟩,⟨⟨(R u44 Z561 44),Z5481,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1704 65),Z6868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u100 (R u84 Z2712 84) 100),(R Z4442 u96 96)⟩,⟨⟨Z859,(R Z5629 u96 96),Z859,Z859⟩,Z1925,(R u57 Z2945 57),(R Z4828 u96 96)⟩,⟨⟨Z1056,Z5825,Z1056,Z1056⟩,Z2187,Z3321,Z5230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24427 ok24427)
