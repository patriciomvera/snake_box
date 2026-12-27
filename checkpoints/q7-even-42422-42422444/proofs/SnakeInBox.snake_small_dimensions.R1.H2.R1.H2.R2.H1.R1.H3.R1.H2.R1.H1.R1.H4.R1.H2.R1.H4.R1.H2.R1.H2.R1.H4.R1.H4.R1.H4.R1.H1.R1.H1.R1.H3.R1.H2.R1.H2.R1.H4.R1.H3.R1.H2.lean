import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s26684 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 123154631262304) (lf 286731) (lf 286731)) (node (lf 12148170915) (lf 1116994970223149114) (lf 12148170915) (lf 12148170915)) (node (lf 999920078253801626) (lf 114362497499206) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079)) (node (node (lf 46731190509587) (lf 8265123215508996046876) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956091) (lf 1035944470044786772) (lf 69823350956091) (lf 69823350956091)) (lf 7047258181) (lf 3227975)) (node (node (lf 35736342732817) (lf 9371927868729675431980) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953868501719538221060) (lf 16443113520) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13503521126143398363182) (lf 3539321)) (node (node (lf 12550774955) (lf 7822257256844736544822) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 114359544709146) (lf 13893198023) (lf 13893198023)) (lf 17249018103) (lf 98965375549492))) (node (node (node (lf 2483200005) (lf 136348770959472) (lf 2483200005) (lf 2483200005)) (node (lf 134153036538034) (lf 981890278594658368) (lf 134153036538034) (lf 134153036538034)) (node (lf 53332690001999) (lf 8560181067388035842110) (lf 53332690001999) (lf 53332690001999)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 6715425585324827770924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 126451354222678) (lf 140200686117039) (lf 140200686117039)) (lf 108203214782563847118569510) (lf 3293521)) (node (node (lf 11476983971) (lf 819754093060210740) (lf 11476983971) (lf 11476983971)) (node (lf 15436669122) (lf 8191048000041778364428) (lf 15436669122) (lf 15436669122)) (lf 7584161873) (lf 85766739034123)) (node (node (lf 103915728511117) (lf 9150539923744552026166) (lf 103915728511117) (lf 103915728511117)) (node (lf 15034097870) (lf 91270471270436) (lf 15034097870) (lf 15034097870)) (lf 141304358756543) (lf 981886979388424203))) (node (node (node (lf 80999653353768227677749252) (lf 810733702350274588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 116555749425224) (lf 1531963) (lf 1531963)) (lf 1144037465621479630) (lf 3326251)) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 123152819322976) (lf 35738356162593) (lf 35738356162593)) (lf 57731273498697) (lf 3318163)) (node (node (lf 30239724199971) (lf 1008905279020531764) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663171) (lf 11140382740) (lf 1663171) (lf 1663171)) (lf 2023635) (lf 837764098019508268)) (node (node (lf 7449600047) (lf 1035927977370370102) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647172) (lf 8560145025396877279270) (lf 186922681647172) (lf 186922681647172)) (lf 3162371) (lf 123151745351691))) (node (node (node (lf 1695919) (lf 864776897073512476) (lf 1695919) (lf 1695919)) (node (lf 855786745484361882) (lf 1144050653250650184) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859683) (lf 3391803)) (node (node (lf 120958896808076) (lf 1144008871808401452) (lf 120958896808076) (lf 120958896808076)) (node (lf 6644342851) (lf 9372063008604333998182) (lf 6644342851) (lf 6644342851)) (lf 15973761194) (lf 3342703)) (node (node (lf 15637733541) (lf 981883681524891700) (lf 15637733541) (lf 15637733541)) (node (lf 120959836651660) (lf 15570108438) (lf 120959836651660) (lf 120959836651660)) (lf 8523800631) (lf 1116987273641295883)) (node (node (lf 11216124835161333661712) (lf 954865382295502906) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1794139) (lf 7453340386469849055280) (lf 1794139) (lf 1794139)) (lf 3195149) (lf 1117009263874179083)))) (node (node (node (node (lf 548899) (lf 1144037459110920203) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 1144016568390123578) (lf 12282388627) (lf 12282388627)) (node (lf 1810651) (lf 114362765934666) (lf 1810651) (lf 1810651)) (lf 3195163)) (node (node (lf 46732801122309) (lf 1008892085149630492) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823216705591) (lf 9372062998708729348180) (lf 69823216705591) (lf 69823216705591)) (lf 13134550210374361710628) (lf 3424585)) (node (node (lf 10625756950164884652048) (lf 9371954890327439704108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 16443326538) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 3359103)) (node (node (lf 1417261) (lf 864791188845625398) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8191291202118238208026) (lf 16040714439) (lf 16040714439)) (lf 2105565) (lf 864791188308672523))) (node (node (node (lf 319495) (lf 6715389547731715719196) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 8486511185782886891584) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 8781650087062056714310) (lf 52232909938767) (lf 52232909938767)) (lf 3309861)) (node (node (lf 102814874558611) (lf 810742498443296812) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866551) (lf 1144050653250650198) (lf 140200551866551) (lf 140200551866551)) (lf 135805726941383) (lf 3424597)) (node (node (lf 1351717) (lf 9371765743541136310324) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8191147079233580695564) (lf 57729796874311) (lf 57729796874311)) (lf 13577312605488242360368) (lf 981870486713761803)) (node (node (lf 846771849111306380) (lf 100063075024950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 127554355527716) (lf 6107619411) (lf 6107619411)) (lf 1153061708850118878) (lf 102263910432826))) (node (node (node (lf 94568470126730) (lf 7084369465202851627036) (lf 94568470126730) (lf 94568470126730)) (node (lf 1414164371814629402) (lf 1035947767908483144) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1144037465621381278) (lf 3309873)) (node (node (lf 18143888187405) (lf 9150422824656682041388) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 9371981940512506298464) (lf 175926222913568) (lf 175926222913568)) (lf 66528037642341) (lf 3490145)) (node (node (lf 10847144907794593103878) (lf 8043735278220454035508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 13959299092) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 954857688331354156)) (node (node (lf 11745452199) (lf 9372062982216054931510) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 111062083518506) (lf 14295916741) (lf 14295916741)) (lf 3227907) (lf 126453166161992))) (node (node (node (lf 5435957261) (lf 9371810766343270563868) (lf 5435957261) (lf 5435957261)) (node (lf 12685107357) (lf 116555749441620) (lf 12685107357) (lf 12685107357)) (lf 6913024067) (lf 3350935)) (node (node (lf 4228128799) (lf 954857686519414828) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 134705744510996) (lf 14161584323) (lf 14161584323)) (lf 925797) (lf 3391859)) (node (node (lf 1450149) (lf 1008905280094470196) (lf 1450149) (lf 1450149)) (node (lf 5436465223) (lf 10335027226) (lf 5436465223) (lf 5436465223)) (lf 17114800375) (lf 819754091852234763)) (node (node (lf 12953460909) (lf 981886979388653626) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 111063425695806) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162383) (lf 9328951382)))) (node (node (node (node (lf 1597579) (lf 7517011979) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 105560633049152) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 130855843250256) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 47832447049751) (lf 85769423978524) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216672799) (lf 1117012562409111638) (lf 69823216672799) (lf 69823216672799)) (lf 57731273252903) (lf 3244363)) (node (node (lf 2617548835) (lf 1144008871808630828) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 16443621486) (lf 56630687899719) (lf 56630687899719)) (lf 140203773452463) (lf 3506559)) (node (node (lf 24741897609229) (lf 864791191529979958) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 13153894432) (lf 53331750412361) (lf 53331750412361)) (lf 1810621) (lf 100062269456395))) (node (node (node (lf 221195) (lf 774704904525938716) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 105560633278528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825364418639) (lf 3260711)) (node (node (lf 120407194820755) (lf 819749695013699628) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551833759) (lf 1035947767908565082) (lf 140200551833759) (lf 140200551833759)) (lf 9076870068535266394278) (lf 3359063)) (node (node (lf 55528894341157) (lf 8486340042399976734772) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477237857751474246) (lf 8191210129628363997196) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 811059) (lf 85771235917852)) (node (node (lf 3288719399) (lf 981884781841825846) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 104464745218086) (lf 6107586579) (lf 6107586579)) (lf 1148553160883421374) (lf 105558888153099))) (node (node (node (lf 253963) (lf 9371765730346996776988) (lf 253963) (lf 253963)) (node (lf 105015911276715) (lf 126450683117640) (lf 105015911276715) (lf 105015911276715)) (lf 193520556818512) (lf 3424565)) (node (node (lf 1279039888305586188) (lf 8043645201829859950636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620231151792) (lf 126451354222692) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13282160193960349040712) (lf 3342691)) (node (node (lf 15503515811) (lf 9150539922645040398388) (lf 15503515811) (lf 15503515811)) (node (lf 14832722061) (lf 1044939574134423572) (lf 14832722061) (lf 14832722061)) (lf 2007221) (lf 981879286095626284)) (node (node (lf 16040452263) (lf 864793389747929146) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 7453340383171314171946) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3318163) (lf 139646433034251))) (node (node (node (lf 1204243) (lf 954848889621086236) (lf 1204243) (lf 1204243)) (node (lf 12685058221) (lf 981901274516242516) (lf 12685058221) (lf 12685058221)) (lf 15504007363) (lf 3506497)) (node (node (lf 6375596059) (lf 94564711579692) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 2007072) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 3539315)) (node (node (lf 127555161342116) (lf 1116991671688265780) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731147) (lf 7453250302382673575962) (lf 7449731147) (lf 7449731147)) (lf 17114783927) (lf 954862082686615563)) (node (node (lf 3959857203) (lf 1116994970223034426) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 130854635290686) (lf 122610379350219) (lf 122610379350219)) (lf 3293455) (lf 1008926169741606923)))) (node (node (node (node (lf 106663500726410) (lf 139646433263627) (lf 106663500726410) (lf 106663500726410)) (node (lf 1387137825643986964) (lf 954868681635692608) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7305793463174249873470) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 1269787) (lf 9371981903129110954012) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 126450683117654) (lf 140200686117051) (lf 140200686117051)) (lf 61029808136231) (lf 3178833)) (node (node (lf 3422871587) (lf 1144008871808729132) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 1103512766159634536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584210993) (lf 810733698323546123)) (node (node (lf 97318390292645) (lf 1116992771199664182) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 14898937888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1720444884563640382) (lf 864793387331960843))) (node (node (node (lf 1269899) (lf 7084360458003596869660) (lf 1269899) (lf 1269899)) (node (lf 135252682399922) (lf 1116998268758130752) (lf 135252682399922) (lf 135252682399922)) (lf 140202833862863) (lf 3195179)) (node (node (lf 8043492070650799079562) (lf 819749697698054188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588751483038) (lf 1035947768579670106) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9076870067985174806694) (lf 3391835)) (node (node (lf 12148056227) (lf 864790091213045812) (lf 12148056227) (lf 12148056227)) (node (lf 12175256455500754599946) (lf 8781650055176219508748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007267) (lf 810742494416699403)) (node (node (lf 4228243499) (lf 1035927976699265078) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 114360350015526) (lf 14698569923) (lf 14698569923)) (lf 17249018081) (lf 105559827677195))) (node (node (node (lf 1433739) (lf 9150422815860589019164) (lf 1433739) (lf 1433739)) (node (lf 855787295844221098) (lf 126451354222664) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101321425) (lf 3408183)) (node (node (lf 120956816408716) (lf 9150449846254446313516) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441906352) (lf 139646433362020) (lf 140750441906352) (lf 140750441906352)) (lf 16040878251) (lf 3228009)) (node (node (lf 127005875364007) (lf 98962758090804) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 11140382742) (lf 14832672909) (lf 14832672909)) (lf 8121147479) (lf 94564711235595)) (node (node (lf 62126769446957) (lf 102262098165818) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843413) (lf 111062486171696) (lf 1843413) (lf 1843413)) (lf 3514795) (lf 116554944118795))) (node (node (node (lf 5570224147) (lf 9371900838335818137628) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 1035944469373681748) (lf 1564735) (lf 1564735)) (lf 7047258211) (lf 3227973)) (node (node (lf 14966579355) (lf 8265123224305089069100) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 16443031590) (lf 1613893) (lf 1613893)) (lf 69826572574799) (lf 3424633)) (node (node (lf 102816082665643) (lf 1116991671688364084) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 8191147086930162090010) (lf 14027448523) (lf 14027448523)) (lf 206716307161192) (lf 98962757812235)) (node (node (lf 3959840803) (lf 1008908577824047162) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 122058944790596) (lf 122610245001371) (lf 122610245001371)) (lf 3227925) (lf 1117012562409111563))))) (node (node (node (node (node (lf 548875) (lf 123152819290119) (lf 548875) (lf 548875)) (node (lf 12148170899) (lf 1144016568390025274) (lf 12148170899) (lf 12148170899)) (node (lf 990912328639266970) (lf 122059079008326) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 46732801122323) (lf 981870487385358364) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 9371981933915436531796) (lf 35738356211759) (lf 35738356211759)) (lf 7047258149) (lf 3293511)) (node (node (lf 53330676293661) (lf 1008900881242652716) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 1103509463866605616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 110621361578709332299202606) (lf 3187075)) (node (node (lf 12550791339) (lf 837769592960401462) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 122056126218266) (lf 14966972619) (lf 14966972619)) (lf 17249018089) (lf 1116991671687872523))) (node (node (node (lf 4630683653) (lf 139646433361931) (lf 4630683653) (lf 4630683653)) (node (lf 134152566751396) (lf 981890279399964736) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701911) (lf 8560226103384309628990) (lf 69825498701911) (lf 69825498701911)) (lf 3178789)) (node (node (lf 87421711769747) (lf 6862999537914772619308) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117023) (lf 1117019159478976598) (lf 140200686117023) (lf 140200686117023)) (lf 131407277777095) (lf 3342673)) (node (node (lf 12013887651) (lf 8264961099116549947444) (lf 12013887651) (lf 12013887651)) (node (lf 15436726471) (lf 9395503116) (lf 15436726471) (lf 15436726471)) (lf 7584161841) (lf 85771235688476)) (node (node (lf 846773498580123812) (lf 9371900852629469298742) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 108862657576996) (lf 1728595) (lf 1728595)) (lf 140204310388959) (lf 102261292744711))) (node (node (node (lf 9887580933094851559428) (lf 9150395794262824747036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638576050203) (lf 6711590984) (lf 34638576050203) (lf 34638576050203)) (lf 1008928926708908190) (lf 3178801)) (node (node (lf 18143888236565) (lf 8264979109117012951084) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 1117015860944076896) (lf 175926223028272) (lf 175926223028272)) (lf 66528037642343) (lf 3375457)) (node (node (lf 56628540137507) (lf 98962757976116) (lf 56628540137507) (lf 56628540137507)) (node (lf 1794251) (lf 11811553300) (lf 1794251) (lf 1794251)) (lf 2023603) (lf 864785690750451723)) (node (node (lf 11879702699) (lf 9371981917422762115126) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647124) (lf 8191246172719034187814) (lf 186922681647124) (lf 186922681647124)) (lf 3187075) (lf 6711476231))) (node (node (node (lf 113261375897738) (lf 8486367050803601473564) (lf 113261375897738) (lf 113261375897738)) (node (lf 12953559227) (lf 981901273039814740) (lf 12953559227) (lf 12953559227)) (lf 6913040483) (lf 3440955)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1144050653250650224) (lf 5033746499) (lf 5033746499)) (lf 15973564586) (lf 3482023)) (node (node (lf 1450151) (lf 981883682330198068) (lf 1450151) (lf 1450151)) (node (lf 120960239304844) (lf 15972810774) (lf 120960239304844) (lf 120960239304844)) (lf 7986798679) (lf 1116987274916986924)) (node (node (lf 11879702701) (lf 954865383100809274) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 8560145030894435418160) (lf 52232909905947) (lf 52232909905947)) (lf 3244301) (lf 1144030862041055243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450683117579) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824099) (lf 9372062984415078187066) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 127556905664586) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 10182836931262867980292) (lf 1008892085954936860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705583) (lf 1008926169741606998) (lf 69823216705583) (lf 69823216705583)) (lf 1892455) (lf 3457353)) (node (node (lf 10625756967207516225564) (lf 1035922479141126188) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 47833655337027) (lf 16443375696) (lf 47833655337027) (lf 47833655337027)) (lf 17114718415) (lf 3383707)) (node (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8781650062872800903194) (lf 16040845519) (lf 16040845519)) (lf 2105533) (lf 100061329932299))) (node (node (node (lf 581639) (lf 7084324429206577840156) (lf 581639) (lf 581639)) (node (lf 11437260579116744491030) (lf 1008911877164236864) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451415) (lf 8191291228506517274698) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 120407060603027) (lf 9150395803058917769260) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866543) (lf 1008926170010091610) (lf 140200551866543) (lf 140200551866543)) (lf 131407143297191) (lf 3473749)) (node (node (lf 29140078338083) (lf 7084387492795500675124) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 111060070252556) (lf 57729796874309) (lf 57729796874309)) (lf 974947) (lf 1008892084880637963)) (node (node (lf 846773498580074636) (lf 1144014369366655030) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151171) (lf 130852890460196) (lf 5839151171) (lf 5839151171)) (lf 1153061708850118846) (lf 1116994970222805003))) (node (node (node (lf 139275) (lf 819740900799725596) (lf 139275) (lf 139275)) (node (lf 1414164371814563866) (lf 119854284357704) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1144036915530023070) (lf 3326257)) (node (node (lf 1279039888305635348) (lf 9371783753541599313964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421873) (lf 1117015860944175200) (lf 106115691421873) (lf 106115691421873)) (lf 62129454227529) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 8265096207105371308084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027415749) (lf 14898937876) (lf 14027415749) (lf 14027415749)) (lf 1108019663920054450) (lf 94563771711499)) (node (node (lf 12819226795) (lf 864793387868880954) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653364932) (lf 114360618450986) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3252619) (lf 7516782599))) (node (node (node (lf 3288604689) (lf 85768618442780) (lf 3288604689) (lf 3288604689)) (node (lf 12953559221) (lf 1117009263874195540) (lf 12953559221) (lf 12953559221)) (lf 6913024035) (lf 3375425)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 2007062) (lf 15235326147) (lf 15235326147)) (lf 925741) (lf 3424627)) (node (node (lf 15637815461) (lf 9371954894725486215220) (lf 15637815461) (lf 15637815461)) (node (lf 7449747535) (lf 91269800181786) (lf 7449747535) (lf 7449747535)) (lf 16712130791) (lf 837768490630152203)) (node (node (lf 105564995961004) (lf 1008908577555529786) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558297154224209946) (lf 114361960628286) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211535) (lf 7516897291)))) (node (node (node (node (lf 1335443) (lf 9329049700) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 1116998268757803072) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810645) (lf 127558247841886) (lf 1810645) (lf 1810645)) (lf 3391773)) (node (node (lf 10256632915856606773254) (lf 1116978477548732444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405495) (lf 123152013983830) (lf 106115691405495) (lf 106115691405495)) (lf 61029808365639) (lf 3260747)) (node (node (lf 2885984291) (lf 1035922479812231212) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1103509465343000646) (lf 56630687883331) (lf 56630687883331)) (lf 1144045712428351662) (lf 3539327)) (node (node (lf 3020251173) (lf 9150449851752004452406) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 13288128544) (lf 62127843434569) (lf 62127843434569)) (lf 140753864720572) (lf 100063074762763))) (node (node (node (lf 352267) (lf 774704905331245084) (lf 352267) (lf 352267)) (node (lf 11437512784544503480342) (lf 1116998268758032448) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 123710025195727) (lf 3309863)) (node (node (lf 120409073901723) (lf 8264961094718503436332) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 119854284439642) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8781695141208057757862) (lf 3424599)) (node (node (lf 55528894275589) (lf 837768494254080052) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477237857751474244) (lf 8560145011103226118156) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 679987) (lf 85769423388683)) (node (node (lf 4228259887) (lf 9150566945342316298294) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 107763280150566) (lf 14698586323) (lf 14698586323)) (lf 17249067257) (lf 981890277923356683))) (node (node (node (lf 647179) (lf 7084387479601361141788) (lf 647179) (lf 647179)) (node (lf 105015911276699) (lf 7517012040) (lf 105015911276699) (lf 105015911276699)) (lf 193520556818464) (lf 3506485)) (node (node (lf 103914386186381) (lf 864785693166534700) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441922748) (lf 1117019159478976612) (lf 140750441922748) (lf 140750441922748)) (lf 16712016103) (lf 3391845)) (node (node (lf 12282355879) (lf 9371900851529957670964) (lf 12282355879) (lf 12282355879)) (node (lf 14832771269) (lf 1044943972181000212) (lf 14832771269) (lf 14832771269)) (lf 2023543) (lf 1008900880973791243)) (node (node (lf 16040583343) (lf 864793390553235514) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 8560145027595900534826) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211) (lf 116554004594699))) (node (node (node (lf 1543675923) (lf 8486457122796149047324) (lf 1543675923) (lf 1543675923)) (node (lf 12685058205) (lf 9150566961834990714964) (lf 12685058205) (lf 12685058205)) (lf 15504007331) (lf 3522881)) (node (node (lf 4228112407) (lf 94565516886060) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 134705744511008) (lf 14161633475) (lf 14161633475)) (lf 69826572574823) (lf 3252619)) (node (node (lf 1400875) (lf 1144013269855141940) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 7674611231267590848538) (lf 6375989319) (lf 6375989319)) (lf 16577781943) (lf 98961818288139)) (node (node (lf 3557187619) (lf 8265123232001670463546) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 108864805060676) (lf 122610379350171) (lf 122610379350171)) (lf 3326223) (lf 119853479051275)))) (node (node (node (node (lf 1409392645) (lf 126451354222603) (lf 1409392645) (lf 1409392645)) (node (lf 169328347742228) (lf 9371900858127027437632) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 7674728344649111994430) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 32437673631771) (lf 1116978477548830748) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372719) (lf 7517012054) (lf 106115691372719) (lf 106115691372719)) (lf 108203214782563847118798918) (lf 3211601)) (node (node (lf 11476967587) (lf 9372062976718496792620) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 9395404812) (lf 127007486173379) (lf 127007486173379)) (lf 62129856913489) (lf 819740897712504843)) (node (node (lf 97318390292621) (lf 1144014369366540342) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 15570108448) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1720444884563509310) (lf 102259413696523))) (node (node (node (lf 1400971) (lf 8043591149838238384156) (lf 1400971) (lf 1400971)) (node (lf 135252212596902) (lf 1144019866925006912) (lf 135252212596902) (lf 135252212596902)) (lf 140202833862815) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 9371765739143089799212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588483047582) (lf 1117012562409291866) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1908841) (lf 3440987)) (node (node (lf 12148121765) (lf 864790092018352180) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 180244) (lf 14698537163) (lf 14698537163)) (lf 2007251) (lf 819749693805658123)) (node (node (lf 7449468971) (lf 100063075139638) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 122056931524646) (lf 14698569875) (lf 14698569875)) (lf 17249018049) (lf 105560632983563))) (node (node (node (lf 1695883) (lf 9371783744745506291740) (lf 1695883) (lf 1695883)) (node (lf 855787295844221082) (lf 1117019159478976584) (lf 855787295844221082) (lf 855787295844221082)) (lf 17248821471) (lf 3424567)) (node (node (lf 120958896808090) (lf 9371810775139363586092) (lf 120958896808090) (lf 120958896808090)) (node (lf 1597507) (lf 1144050653250650212) (lf 1597507) (lf 1597507)) (lf 16040681643) (lf 3178861)) (node (node (lf 1035927981531652258) (lf 98963563397172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960239354052) (lf 13288128534) (lf 120960239354052) (lf 120960239354052)) (lf 8121147447) (lf 94567328940076)) (node (node (lf 11215908654132681342992) (lf 1116994970222919738) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040021) (lf 114361021104176) (lf 2040021) (lf 2040021)) (lf 3547567) (lf 116557561495636))) (node (node (node (lf 12013756563) (lf 85768618557468) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 116555749556308) (lf 35738356244535) (lf 35738356244535)) (lf 57731139264549) (lf 3293509)) (node (node (lf 14966841503) (lf 981879283478380588) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 1103509463195516966) (lf 46734143692867) (lf 46734143692867)) (lf 69826438291535) (lf 3449251)) (node (node (lf 11745468587) (lf 1144013269855240244) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 104463939911706) (lf 14027448519) (lf 14027448519)) (lf 206716307161192) (lf 98965375451188)) (node (node (lf 3959840787) (lf 1008908578629353530) (lf 3959840787) (lf 3959840787)) (node (lf 120410684874907) (lf 127556503011396) (lf 120410684874907) (lf 120410684874907)) (lf 3162391) (lf 1144034160575987723))))) (node (node (node (node (node (lf 286739) (lf 123152819290123) (lf 286739) (lf 286739)) (node (lf 12550856883) (lf 1035930176393625658) (lf 12550856883) (lf 12550856883)) (node (lf 15101305051) (lf 127556637229126) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 46731190509573) (lf 981870488190664732) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356211743) (lf 1117009263874408532) (lf 35738356211743) (lf 35738356211743)) (lf 57731139018789) (lf 3342663)) (node (node (lf 53330676293649) (lf 1008900882047959084) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295802051) (lf 16443277380) (lf 14295802051) (lf 14295802051)) (lf 17114718439) (lf 3219847)) (node (node (lf 12550758563) (lf 837769593765707830) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 127553684439066) (lf 16040714443) (lf 16040714443)) (lf 1153058410315284712) (lf 1144013269854748683))) (node (node (node (lf 4630814725) (lf 1144050653250650123) (lf 4630814725) (lf 4630814725)) (node (lf 134153036538020) (lf 9150566950839874437184) (lf 134153036538020) (lf 134153036538020)) (node (lf 53332690001951) (lf 8560289153779092930622) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 102815008792731) (lf 8043591158634331406380) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 136347495825494) (lf 105015911309487) (lf 105015911309487)) (lf 131407277777063) (lf 3375445)) (node (node (lf 15235113123) (lf 819754094939258932) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 91268860657676) (lf 44535120453701) (lf 44535120453701)) (lf 7583965233) (lf 954848888546885643)) (node (node (lf 792728653582860428) (lf 100062269718582) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 114360215797796) (lf 5839167571) (lf 5839167571)) (lf 140204310388927) (lf 102261292744715))) (node (node (node (lf 9887652990688889487364) (lf 9371756723147742019612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32439015923739) (lf 7516897352) (lf 32439015923739) (lf 32439015923739)) (lf 1144037465621479582) (lf 3211569)) (node (node (lf 18143888236557) (lf 837764095402262572) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 1144037459110953056) (lf 175926223028256) (lf 175926223028256)) (lf 62129454243913) (lf 3408225)) (node (node (lf 56628540203047) (lf 98963563282484) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 13153894420) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 94562832187403)) (node (node (lf 12819243183) (lf 1116992771199991862) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 8560289140584953397286) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139) (lf 6711476235))) (node (node (node (lf 2214731789) (lf 864776897878818844) (lf 2214731789) (lf 2214731789)) (node (lf 12685107381) (lf 1008922871206690900) (lf 12685107381) (lf 12685107381)) (lf 6778806339) (lf 3506491)) (node (node (lf 2214846491) (lf 954857685714108460) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 16442818572) (lf 13356277955) (lf 13356277955)) (lf 15168258218) (lf 3506545)) (node (node (lf 15637815463) (lf 9371927873127721943092) (lf 15637815463) (lf 15637815463)) (node (lf 1695823) (lf 1044939574134423574) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 1144008871808172043)) (node (node (lf 106114751783085) (lf 9150539925943575281722) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 107764890763326) (lf 52232909840411) (lf 52232909840411)) (lf 3260685) (lf 119852807929867)))) (node (node (node (node (lf 1204363) (lf 126453166162020) (lf 1204363) (lf 1204363)) (node (lf 12550824083) (lf 105559827742784) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 122059750096976) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 10182981046450943836164) (lf 9150593952646429409308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705567) (lf 119853479051350) (lf 69823216705567) (lf 69823216705567)) (lf 61029942616135) (lf 3162443)) (node (node (lf 10625756967207516225552) (lf 94565517000748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 16443490398) (lf 56629748359235) (lf 56629748359235)) (lf 17114718383) (lf 3408255)) (node (node (lf 26941055131661) (lf 8265006136212335362102) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 11140382752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007261) (lf 981884780365135883))) (node (node (node (lf 1138699) (lf 774704903586414620) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 9150593972437638709312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 8781695136252470034526) (lf 69825364451407) (lf 69825364451407)) (lf 3211559)) (node (node (lf 120409073885339) (lf 6863008545114027376684) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866527) (lf 1008926170815397978) (lf 140200551866527) (lf 140200551866527)) (lf 135805189808295) (lf 3490133)) (node (node (lf 55528894275619) (lf 8043618184630142189620) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532530700077023300) (lf 114358605185036) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 974931) (lf 85768618082311)) (node (node (lf 1433647) (lf 8265123229802647207990) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 93469628776486) (lf 5839151123) (lf 5839151123)) (lf 1153061708849987774) (lf 1144016568389681163))) (node (node (node (lf 253969) (lf 819740901605031964) (lf 253969) (lf 253969)) (node (lf 1414162721943142426) (lf 123152013983816) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843297) (lf 3375413)) (node (node (lf 1279039888305635340) (lf 864785691287486508) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744817) (lf 1144037459111051360) (lf 141300197744817) (lf 141300197744817)) (lf 66527500738633) (lf 3539297)) (node (node (lf 10847144912193109417990) (lf 954862083760619572) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027415693) (lf 15570108436) (lf 14027415693) (lf 14027415693)) (lf 2040053) (lf 94567328825388)) (node (node (lf 16040452267) (lf 7822284280641524072506) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 122057199960106) (lf 47834326425623) (lf 47834326425623)) (lf 3260675) (lf 7516782603))) (node (node (node (lf 5436088337) (lf 85769423749148) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 8265123246295321624660) (lf 12953559213) (lf 12953559213)) (lf 13060754226330580041762) (lf 3408193)) (node (node (lf 2080595991) (lf 9371900847131911159852) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 134705744510998) (lf 13624729795) (lf 13624729795)) (lf 827437) (lf 3473779)) (node (node (lf 1908901) (lf 1035926877187637300) (lf 1908901) (lf 1908901)) (node (lf 5302214727) (lf 6494019610548032061466) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 864790088797028363)) (node (node (lf 1466419) (lf 102261292974138) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 122058542137406) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244303) (lf 136347495612427)))) (node (node (node (node (lf 1597587) (lf 136347495727115) (lf 1597587) (lf 1597587)) (node (lf 169328347856932) (lf 1144019866924679232) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 130856782774366) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 10256777031044682629126) (lf 1144000075715608604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405487) (lf 123152819290198) (lf 106115691405487) (lf 106115691405487)) (lf 61029808365607) (lf 3293515)) (node (node (lf 6644080675) (lf 9371981911925203976236) (lf 6644080675) (lf 6644080675)) (node (lf 98530627489893313900199942) (lf 1103509465611436106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211049) (lf 774704900767711243)) (node (node (lf 26941055082509) (lf 100062269603894) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 13556596768) (lf 62128917192777) (lf 62128917192777)) (lf 2089087) (lf 1116992771199516683))) (node (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 104465887019174) (lf 1144019866924908608) (lf 104465887019174) (lf 104465887019174)) (lf 140202833862875) (lf 3326247)) (node (node (lf 120409073868947) (lf 819749696892747820) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751548590) (lf 1117012562409193562) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9076843046387410583718) (lf 3490135)) (node (node (lf 10773348923200854310916) (lf 9371783757939645825076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 8191291194421656813580) (lf 1663051) (lf 1663051)) (lf 1666396739890462770) (lf 1116978477548142603)) (node (node (lf 7449485359) (lf 1008906378800791606) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 108862791794726) (lf 14295916739) (lf 14295916739)) (lf 17249067233) (lf 1008911876090232843))) (node (node (node (lf 81605370723245044590002182) (lf 837755299309240348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911211163) (lf 136347495727176) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457250336) (lf 3522869)) (node (node (lf 121506572230797) (lf 8486367059599694495788) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151792) (lf 1144040757645852772) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16644907238) (lf 3457383)) (node (node (lf 15503581351) (lf 981883680853770292) (lf 15503581351) (lf 15503581351)) (node (lf 14027366541) (lf 10334978070) (lf 14027366541) (lf 14027366541)) (lf 8523817079) (lf 1008900883859898412)) (node (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 107763951239216) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3350935) (lf 981901273039798283))) (node (node (node (lf 1812111379) (lf 954848890426392604) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1008922871475208276) (lf 12684992669) (lf 12684992669)) (lf 1859779) (lf 3547567)) (node (node (lf 6375596055) (lf 1116987273641639980) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 16443015204) (lf 15235375299) (lf 15235375299)) (lf 62129856897103) (lf 3375481)) (node (node (lf 90067113590792198824411146) (lf 1035926877858742324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8191120065332397817882) (lf 7449731143) (lf 7449731143)) (lf 1144050661371723958) (lf 981883680853491723)) (node (node (lf 3959873587) (lf 981886980059775034) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 111063828348996) (lf 122610245066955) (lf 122610245066955)) (lf 3178773) (lf 119854284357639)))) (node (node (node (node (lf 2483134469) (lf 126453166243942) (lf 2483134469) (lf 2483134469)) (node (lf 103915996995749) (lf 105559827857472) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690034767) (lf 8560172060188781084734) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 50031738724379) (lf 1144000075715706908) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 136347495727190) (lf 106115691372703) (lf 106115691372703)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 12013838499) (lf 6863008549512073887796) (lf 12013838499) (lf 12013838499)) (node (lf 13826056386) (lf 6272586616372495335436) (lf 13826056386) (lf 13826056386)) (lf 62129856913457) (lf 837755296490422283)) (node (node (lf 95119232770189) (lf 954863183272247350) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 15972810784) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 141304358887647) (lf 954865381221548043))) (node (node (node (lf 1663115) (lf 810733701544968220) (lf 1663115) (lf 1663115)) (node (lf 135252682399910) (lf 9372062987713613070400) (lf 135252682399910) (lf 135252682399910)) (lf 140202699612367) (lf 3260715)) (node (node (lf 8043618171440365453450) (lf 7084387488397454164012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371806279240076607646) (lf 1144034160576168026) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 62129454243941) (lf 3490139)) (node (node (lf 98967590576290) (lf 9371810779537410097204) (lf 98967590576290) (lf 98967590576290)) (node (lf 1695947) (lf 262164) (lf 1695947) (lf 1695947)) (lf 2007219) (lf 819749699509993516)) (node (node (lf 4228243495) (lf 1116992771199893558) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 127554489745446) (lf 981901281160872082) (lf 981901281160872082)) (lf 17248821441) (lf 1144019866924613643))) (node (node (node (lf 1433759) (lf 864776895194464284) (lf 1433759) (lf 1433759)) (node (lf 855787295844155546) (lf 136347495825480) (lf 855787295844155546) (lf 855787295844155546)) (lf 17248821457) (lf 3522871)) (node (node (lf 990895282651873420) (lf 94564711465004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4765294659) (lf 1117019159479058534) (lf 4765294659) (lf 4765294659)) (lf 15235375275) (lf 3285391)) (node (node (lf 11879637157) (lf 1144013269855027252) (lf 11879637157) (lf 11879637157)) (node (lf 114362766885004) (lf 13959299094) (lf 114362766885004) (lf 114362766885004)) (lf 8523800679) (lf 94565516541963)) (node (node (lf 11216124826914795126800) (lf 1144016568389795898) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2040033) (lf 127555160834096) (lf 2040033) (lf 2040033)) (lf 3383707) (lf 116555749425159))) (node (node (node (lf 14161240211) (lf 85769423863836) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 1117009263874310228) (lf 35738356244527) (lf 35738356244527)) (lf 6778806341) (lf 3162439)) (node (node (lf 35736342749213) (lf 981879284283686956) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530236715075) (lf 16443064362) (lf 55530236715075) (lf 55530236715075)) (lf 69826438291503) (lf 3473785)) (node (node (lf 102815948431523) (lf 9372062981116543303732) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 107762474844186) (lf 14966989007) (lf 14966989007)) (lf 25233924214) (lf 98963563118599)) (node (node (lf 12282405043) (lf 1035930175722520634) (lf 12282405043) (lf 12282405043)) (node (lf 999920078253867210) (lf 130855037943876) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543) (lf 123152013983751))))) (node (node (node (node (node (lf 548883) (lf 1117015860944044043) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 1116994970223247418) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 130855172161606) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 46732801187861) (lf 9150566931048665137180) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 1144030862041284692) (lf 69823350956087) (lf 69823350956087)) (lf 6778560549) (lf 3408201)) (node (node (lf 10625612834976808796176) (lf 9150593961442522431532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14228693186) (lf 16443293766) (lf 14228693186) (lf 14228693186)) (lf 16040911055) (lf 3416479)) (node (node (lf 6862972516324592599178) (lf 9150422830154240180278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 130852219371546) (lf 14966972615) (lf 14966972615)) (lf 2105589) (lf 837769590141796363))) (node (node (node (lf 188423) (lf 6641602571436743295004) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 1008911876358930496) (lf 1499191) (lf 1499191)) (node (lf 69825498701903) (lf 8560289158177139441734) (lf 69825498701903) (lf 69825498701903)) (lf 3227941)) (node (node (lf 120407194837147) (lf 810742497637990444) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 139646433362006) (lf 105015911309471) (lf 105015911309471)) (lf 127008828350631) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 819754095744565300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 93467883945996) (lf 57729259987013) (lf 57729259987013)) (lf 62129454063665) (lf 85767678558219)) (node (node (lf 846773498580123788) (lf 1035927976699150390) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107603027) (lf 122056797306916) (lf 6107603027) (lf 6107603027)) (lf 140203773386943) (lf 102262098051083))) (node (node (node (lf 11611119757) (lf 6863008536317934354460) (lf 11611119757) (lf 11611119757)) (node (lf 1414164371814629418) (lf 119853479051336) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9371954918371161129118) (lf 3260721)) (node (node (lf 15944730714125) (lf 837764096207568940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 1035951067114553440) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 66527500755017) (lf 3440993)) (node (node (lf 10846928735012479320070) (lf 1116991671688036404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 13288128532) (lf 14698537163) (lf 14698537163)) (lf 1859763) (lf 954857684640038923)) (node (node (lf 16040468655) (lf 1144014369366868022) (lf 16040468655) (lf 16040468655)) (node (lf 186922681532436) (lf 8781650069469870669862) (lf 186922681532436) (lf 186922681532436)) (lf 3219847) (lf 9328951368))) (node (node (node (lf 3288473613) (lf 9150449837458353291292) (lf 3288473613) (lf 3288473613)) (node (lf 12685107373) (lf 116554944135252) (lf 12685107373) (lf 12685107373)) (lf 6778806307) (lf 3522875)) (node (node (lf 2214846487) (lf 8486457131592242069548) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 2007060) (lf 13624713411) (lf 13624713411)) (lf 130857051963562) (lf 3359091)) (node (node (lf 1908903) (lf 1008905279289163828) (lf 1908903) (lf 1908903)) (node (lf 5436465227) (lf 765696601867157530) (lf 5436465227) (lf 5436465227)) (lf 7986667575) (lf 1144008872681259052)) (node (node (lf 12953460911) (lf 9371900854828492554298) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275530) (lf 108864402407486) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326221) (lf 123151745466379)))) (node (node (node (node (lf 1335435) (lf 7517011975) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 1035933474257174592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843421) (lf 127557308317776) (lf 1843421) (lf 1843421)) (lf 3326235)) (node (node (lf 47832446984211) (lf 1035913683048103964) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823216672815) (lf 119854284357718) (lf 69823216672815) (lf 69823216672815)) (lf 61029942616103) (lf 3195211)) (node (node (lf 10625756967207516209168) (lf 1116987273641754668) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834058006599) (lf 16443572328) (lf 47834058006599) (lf 47834058006599)) (lf 140203773452495) (lf 3441023)) (node (node (lf 3288703019) (lf 864791190724673590) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 11408850976) (lf 1712209) (lf 1712209)) (lf 2007229) (lf 1008906378532012043))) (node (node (node (lf 106507) (lf 8043555121041219354652) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1035933474257403968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364451359) (lf 3227943)) (node (node (lf 102815008776339) (lf 7084369473998944649260) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551833775) (lf 9150593986731289870426) (lf 140200551833775) (lf 140200551833775)) (lf 9076870068535266394310) (lf 3539285)) (node (node (lf 29140078338053) (lf 837768493448773684) (lf 29140078338053) (lf 29140078338053)) (node (lf 1477237857281687620) (lf 127552744914956) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 974899) (lf 85768618082315)) (node (node (lf 3288719403) (lf 981884781036519478) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 96768163708966) (lf 6107586627) (lf 6107586627)) (lf 1153061708313116862) (lf 954868679756480523))) (node (node (node (lf 385041) (lf 9150404801462079504412) (lf 385041) (lf 385041)) (node (lf 11584834533905444192282) (lf 123152819290184) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53332689952801) (lf 3391797)) (node (node (lf 1279038238836817932) (lf 864785692227010604) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624304816) (lf 9372063005305799114848) (lf 106115624304816) (lf 106115624304816)) (lf 66528037642313) (lf 3309923)) (node (node (lf 12282290339) (lf 954862084565925940) (lf 12282290339) (lf 12282290339)) (node (lf 13624713357) (lf 15972810772) (lf 13624713357) (lf 13624713357)) (lf 2007253) (lf 981879282806915083)) (node (node (lf 12819226791) (lf 8265006138411358617658) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 127554758180906) (lf 52232641372183) (lf 52232641372183)) (lf 3293443) (lf 9329049672))) (node (node (node (lf 5436219409) (lf 1116978477548503068) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 981901273710936148) (lf 12953559197) (lf 12953559197)) (lf 1892579) (lf 3440961)) (node (node (lf 4228112411) (lf 1008900880974135340) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 16442933274) (lf 14161600707) (lf 14161600707)) (lf 200118633267244) (lf 3506547)) (node (node (lf 1908913) (lf 98963563511860) (lf 1908913) (lf 1908913)) (node (lf 6375989323) (lf 93468823470106) (lf 6375989323) (lf 6375989323)) (lf 17114783975) (lf 98960878764043)) (node (node (lf 3691421747) (lf 102262098280506) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287405265141786) (lf 127556100358206) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260687) (lf 139646433148939)))) (node (node (node (node (lf 1597603) (lf 136348770959460) (lf 1597603) (lf 1597603)) (node (lf 169328347856916) (lf 954868680830386240) (lf 169328347856916) (lf 169328347856916)) (node (lf 1810589) (lf 130857453863016) (lf 1810589) (lf 1810589)) (lf 3490077)) (node (node (lf 84023517546408279781031942) (lf 1035913683719208988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 1117015860944044118) (lf 106115691405471) (lf 106115691405471)) (lf 56631493189671) (lf 3342667)) (node (node (lf 2886000675) (lf 1116987273641852972) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1103509466014089296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211025) (lf 774704907143184412)) (node (node (lf 3288703013) (lf 100063074910262) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 13959299104) (lf 53331750363153) (lf 53331750363153)) (lf 1720444884563640414) (lf 1144014369366392843))) (node (node (node (lf 1155211) (lf 9371720694350722990108) (lf 1155211) (lf 1155211)) (node (lf 1107989974220161190) (lf 1035933474928508992) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025195679) (lf 3162411)) (node (node (lf 6862900449933387776138) (lf 8486322023603420708908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751548574) (lf 1144034160576069722) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9076870068535266164902) (lf 3359067)) (node (node (lf 11611185315) (lf 8043645206227906461748) (lf 11611185315) (lf 11611185315)) (node (lf 1486230763019452426) (lf 8560289126291302236172) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023669) (lf 1144000075715018763)) (node (node (lf 3154468903) (lf 1008906379606097974) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 111061815083046) (lf 14295916691) (lf 14295916691)) (lf 17249067201) (lf 105559827677191))) (node (node (node (lf 1302667) (lf 837755300114546716) (lf 1302667) (lf 1302667)) (node (lf 102816351084699) (lf 139646433263688) (lf 102816351084699) (lf 102816351084699)) (lf 193520556703776) (lf 3359031)) (node (node (lf 103364630364300) (lf 864785693971841068) (lf 103364630364300) (lf 103364630364300)) (node (lf 140750441922736) (lf 136347495825508) (lf 140750441922736) (lf 140750441922736)) (lf 16040878283) (lf 3178857)) (node (node (lf 15503646887) (lf 1008905279020646452) (lf 15503646887) (lf 15503646887)) (node (lf 14832771213) (lf 262166) (lf 14832771213) (lf 14832771213)) (lf 8121147495) (lf 94564711235591)) (node (node (lf 62126769446959) (lf 102261292859450) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950549) (lf 108863462883376) (lf 16711950549) (lf 16711950549)) (lf 3449251) (lf 116554944118791))) (node (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 1812127763) (lf 1812127763)) (node (lf 7084401006900703232156) (lf 1008922872280514644) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1859747) (lf 3178821)) (node (node (lf 12819095707) (lf 1144008871808516140) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1103509463061299236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856897071) (lf 3408249)) (node (node (lf 10994466657705893576714) (lf 9150620987438333214772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 96767358402586) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 98962757812231)) (node (node (lf 3691405347) (lf 981886980865081402) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 114362363281476) (lf 122610245066907) (lf 122610245066907)) (lf 3195157) (lf 119854284357643)))) (node (node (node (node (lf 4630618117) (lf 136347495825419) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319574692) (lf 105560633163840) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701915) (lf 7674737351848366751806) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 9372062967922403770396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117047) (lf 139646433263702) (lf 140200686117047) (lf 140200686117047)) (lf 108203214755541699262988326) (lf 3260753)) (node (node (lf 15235063971) (lf 7084369478396991160372) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250626) (lf 84671790792716) (lf 126457663250626) (lf 126457663250626)) (lf 62129856716849) (lf 864776894657298443)) (node (node (lf 97318390243469) (lf 954863184077553718) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1044939574134423584) (lf 15101206735) (lf 15101206735)) (lf 141304358887615) (lf 102260353220619))) (node (node (node (lf 1155085) (lf 8486313007608072929308) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 116554944118856) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 140202699612319) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 7822257251347178405932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1035951066443448416) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 3539291)) (node (node (lf 1368103) (lf 98961818452020) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 11006148628) (lf 14698504387) (lf 14698504387)) (lf 2023651) (lf 837764092583575563)) (node (node (lf 7449468967) (lf 1144014369366769718) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 130853024677926) (lf 1744981) (lf 1744981)) (lf 1157564758855778496) (lf 119852807815179))) (node (node (node (lf 1695903) (lf 8043645193033766928412) (lf 1695903) (lf 1695903)) (node (lf 846779546229620890) (lf 139646433361992) (lf 846779546229620890) (lf 846779546229620890)) (lf 1153045214564942032) (lf 3359035)) (node (node (lf 990895282651873420) (lf 94565516771372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033730115) (lf 1144040757645934694) (lf 5033730115) (lf 5033730115)) (lf 15973761226) (lf 3309935)) (node (node (lf 1368229) (lf 8265123228703135580212) (lf 1368229) (lf 1368229)) (node (lf 120960239353996) (lf 14898937878) (lf 120960239353996) (lf 120960239353996)) (lf 8523800663) (lf 94567329038380)) (node (node (lf 11216124835161333678096) (lf 8265096210403906191418) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16644833492) (lf 130853695766576) (lf 16644833492) (lf 16644833492)) (lf 3178765) (lf 116555749425163))) (node (node (node (lf 115460667555987) (lf 1116978477548617756) (lf 115460667555987) (lf 115460667555987)) (node (lf 35738356244511) (lf 1144030862041186388) (lf 35738356244511) (lf 35738356244511)) (lf 6778806309) (lf 3211591)) (node (node (lf 53330676293663) (lf 9150566939844758159404) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 1103509463463952426) (lf 55531042054213) (lf 55531042054213)) (lf 13503584177088541540430) (lf 3506553)) (node (node (lf 11611234467) (lf 837769591081353270) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 111061009776666) (lf 16040730831) (lf 16040730831)) (lf 25233924200) (lf 98963563118603)) (node (node (lf 12550840499) (lf 102262098395194) (lf 12550840499) (lf 12550840499)) (node (lf 999920078253867162) (lf 111063962566726) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927) (lf 123152013983755))))))
set_option maxRecDepth 524288 in
private def p26684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189a2fcc6f30bf11a363818ce08b831c0c2e046758e061a32339c6750ce5199e33a86668cab19d432a46198cea1862364c6cb0d911af636586bc8d6b1b2c35a46ad8d961ab230bc6cb0c2d1b3e37186d48d171b8c34546698e161b3a236c66908d91b0633486e08d4719a435145d38d82174a36ec6c10dbd18a636086288c431b7431045c58e0a1712312c7050c4914d637885348db71bbc29a46d18dda14d2367c6e70a6913be36d84ee88db1b4423645d38d9e11b2005c5d30015173e2e7800a8b9b173400545c98b92002a2e2c5c5001517062e0800a993b00a46734c9b80ee009c677442981ca10a2641c265193531e61328c9c98d300ec6414c678a9a31e2111c5510445061e01d8186989b00ec62643cb8a9e0f2a110c551044108962a88224843f154410f45858a9a161261fc039187d02e601c80b8816f00e405b40bd807202f231cc55118d118de1768c668c1b16d42c945ff8c3e041a2f5c63702ed10a601880750186027a06cc4750031035e06c859101ad015631d86390de61c142ff85eb012a10a402a42d79a761832167c2d70b160b3a34bc6690d2d181e38186068c67002c69b86329abb01cc0494d5b807203e46ac41df80aa147c0ef4149805205222f7c5ef00a935661be80629aaf211c14388529aab079c0314d5385c60ce2679ccf300a9339e0db8ce69aa319fc347c7050d1d33d602a8cf5012917a602a85e90e06354242ec2c110b9354634c839a8be717cc02a4d4f84f6041a670c5e900a9077e67081de99d333a40a446e98e0e1ba429a4d4d8582077a679ccf3029918c600580550c62171231fc6c10c7d352e03083a08cf31bcc33c46858cd21a126a4c5eb00a933b6121805519da027a6a3cd39059135161d4841b07d1350e20d8ac49a83071415c4175806605d269fc281058534f638686618e0e198269dc6dd0c79179e35186690bcd067e2aa841f0cb9012601b819f009134e637c866e8bab17543514d378d82173a2ecc5d90d5934d663d84529a6715542bd4c738e1a1ae638386b88df31bec37c45f18be20152353c7070d4d19ae0f882168c6f18dc63981da8cbf0b0c335865e9a63332410a4d2f8abe108c2cd4d2d83e20852695c0f7057934a632a86750e0230f2693c6550cea1c042be4d2583ea0a2412447098e161c246664d2383e23486124865f0e161bd42bd4d1f86fe018a68ec38b088d346e0bb80550c6218e268cc7030c6d18be379862e9a2f030c0834097804e015467a80969a2b1c2c32f4d1380be0af2688ccc90af533ee31c8cfb03b9332e665857a8bc31c142f04ce399c60772680c0330052045c68081771a1f18b4686c7050c7133ce679862e9a1700a468040c581ca031402a80430bd21c0c2ef4d0980ce06540ee4d07806e01222eac0550baa17ca2f6c5ed00a9341602a83170bda1a0637986809a0718cc36086829a03045c0a44cff8082076c67ec5e119f71c143224cf9807a0de403146498c92015267bc6f30bfd33d62ff8cf38de617b2324c5ef18d6024a2e8c5d10c9117ee38185fa8b87009c2e14cf18dba1832677c0ed012518ae381862a8c131c14304467d8e0619f2676c6090c631c142f545cb8c36042205dc0390175171e15e81c505b1170e03b80550bd217ac2f685c30b8e172c30d86090bfe0424050841b0129180630086dd0c6117de38285f699d717443194ce98c6601542e885f099cf045c0a34ce583b6338e02a8ce18c861c0c2f44c49988a15e205fc039017d0ade2aa8c48856b0adc02e82b499bf017c15c465d872a133c63f45db8bb61972650cca10cbd33761e18cdb8d5a15f42ecc5d90dfd33662ee8cac99af155466685dd8bba1c2266ac2490a660fa2669c4cf1219334604e80ca999f1ab40f885d90ca6085a666c5550b35323e647865e9997085c664c6f70c9f1c1c3274cc78dee15f265fc551197d175e37c85d70cde0b0a358c6b10bbb177437a857c998b07541614cc3874a0f0a660c56306220f4265fc1fd044132f607d82b9197701842244cb98a66085a65bc5550af932d608184528cd717743354cb388a60e943638cb18d520f0a657c3a707d132b62b0859a99570b14117866b0caf1c2c32b4c9b8a9a326a654c451194f1a9c38386c4994b040c16246518ca20b142eb866e99471c24650c70b0c99327e0f78216993b153c64dc1ff0441326620485928dd71bac29a46a98df61aa235bc6b70e16184264bc5690b55325635e86cb0cc9324e3528c918e161ada647c70b0de9323604e883099170f443528c898e161ac2643c6fb0ca1314629c8c50990b09bc2c94c838396061a640c40906860d6a63fc57918fb114463dc6f90df61b1a63cc5b30b0931de2b08287045931d61d283c098e71c0c3214c7184ce097a637c5b718db09b42c94c6b8dba1802634c26503fe087a08fc05b0031047608e811f0a95319e1c0831c98cb0e2c0314c6386fa0e82630c67d0e061a6262fc5690ade1352222c1c70a251106222805f088131761bd83a098b70dec18e4c598a76315e20b8c5584ea164a629c53b18a309bc627c4170b25313609081868da71c1c3694c4b8a9215040ab823a989315ec623c599188b1bd4621c70b0e1131062ac857c987f01f405c4c3d8ab615f261dc3b5076e006261cc52f042930de0fa827b048d30d609081c902b530ce20d8c3187520f9a617c3110659) (q (ReplayFast.packedGroup 6 0x33ee2da85570ab2154c5508cfb151e10d47254cfb8aae1564550855b13523a1c13c82a913de3a2420c85a708de14bc2968cfa9d1316d42a98e4a99f73634270833502e633ec1234e859d0a1992743c5590aa6155c55085b50a0a16aa742c6bd07d1033635b80cc9d07098c2c94e818ade16a273fc5570af131b62de8c6c9cab14b42978e549cfb104422f4e498ae20a7c7244e7b86860d8273cc41f07cd39de13a8047034d39d614382c49ac700f401d8d629ce715ac738c5bb0b0939be38b8037007607a409d81a49c8f04ec1124e29806e00e406b47638832115238bce291c8e0f7438b87629c8f1c5c73787639c8e1d8a737c03d07b600dc00883071cbb39741ae4e6d882e09bc735c5bb0a9a164a733c2e30c61397602d83a09c73016c01e80371c71391601e80370022399a36dc6db0d5a0f023a8c4ed10011d2620b835e8e2f391438b473d89e2166238bc73d0e2e1d240fa855b0ea138fe2028e5c8ea300f401d857d0dee38fc01e803907460e9c6c987508e2f1c5c39e474d8dee193c3354717882600dc01c874d0e2e39a613780de8e9b39643a8809d187a1bdc35c83d90eaa35143a64e67860e0d82732cd27042d398e1378e349a5334a410b450386e2140c36e85f09cc30a2415b4e5f8dee193c6964e5d807a00e421a84009cb70e9c1e14e59807a00e42038e4c9caf194c3568cc29cab0f0c729c2171ca319543574e4f806e00ec0d34e4d8766100a725c5050b5139262db85ac9c8f13ac4104e4589d613b44094e4383d2069a720c03b007a016c02c8e2e9c7b156c71e4e3f8dd211842724e3b9c7608ba71ec22f0afa38ee2ed87009b9b15446e64e3987420d7a71bc41f07d138d601b803908220372719c4f109c538c62ec83c29c5f35942714e2d8daa1c3a6f5c26d1bd538ae2c882d89c531d0427587a89c4f048c092854a9c4b106c711c6b90d8a114a710c0290222170270fc55d0b3138761c483228333070c0cc8e1b8236061a122c2450dd1386626684c914b1385e56a84e915bd385626184c7097e294a384c7090de9384e70580630072097a708cdb1187908ce63983e8845708ac29782329c1f0f9419c46418d821902706c5b90b25382e01d81cb00c533d60138cf49c1316d42d44e0788e215cc2a54e05870e0c8a6f0c3811bc1380e0fe8e0184e608826ffc0f704aa072c1594dfd990e19ba66cc28919b137ee20b8df9808e03826fbc38b088937d613c82d29bdb0e946f64df3884634bc6f8c4531bdf1b243884ded9a5e0f0c354870e9bd707a416c421f8276087a6f4c40d0b25379e30986c49bcb072c15d4de38716144a6f0c2ed063d377e02381aa9bbb107c2294ddb83fe097a1f7c42b07dd37661d28dd78d4e0f026eac3b30795374e140824a9ba3108c2294dcf83de0a1c1174dcd84d6164a6e5c1fd044537263318c870cd5371e0c08c709b8b10641ff4dc384f2096a6dbc4091b6d36ee2058dba9b831a9c2118dbc9b7f1ae420f8dbd8d8a11426ddc0ad07fd36e620f83ea996300c401a8d2b074e32c435d481b83960ae2405c81b101536de1a183fc9b6b0ecc1fe4db384ce164a6d8cd39058936be37c8c3c9b5b185c067c087019d36ae29c84de9b5334543084da78302138240dc4e9103536960c082589b4707c41264da183d20b426cfc031005e367608180cc9b37351435d8d998df215f2127c1f50512093a695c3a707d91a0e0e582551a55000601486830d0233ac2f680010291365e20b826f00c6365601b80dc9b2710242014d9185ca0c72368c6cf0da1363e00d802700ca363c36f85fb0bbd363e06480409b1b11bc26f4d8b882203826aec0411aba04226c4c0f30452024a6c3c0b7017601f41fe4d858316044c67040d988ee03620d0c1a10b25360e20a85929b0307140f542f185e20bbc2a54ced806606e46764d7f84e6087a6bec40f06b535ee31485ce9af308a40398c9d0c02024a6bbc6d50d760f9a6bac41701b535ce20d81089ae3071c0f54d6b85720aec1348d6a9adf104c2c94d6d857635ae102825e852f0a5c0314d69838a356607d8d589acf03ec6324627822605dc31381349acb144c6b1c46f09c9358616e83149abf04240218d5d8bc218726a9c6f3060d348e1c58d2298cb074c6324d4d8bf2178a69dc46f096934de1c3831c9a47169c6794d0383e2091a680c2150c9e19b41614cff812a31ac2e64cfb8cca1af41f345f5811a02542fd85f48b971a342e54cf383a6144a673cce7056533be2728477027933a6334864c99cf074c2d44ce1835e33ec0bb470b84de036a383c02109d204d2382c6b50db51c0e17283068bd700cc0c581130bd51bee33982c48de70bac174854a8b3f074c2cf82ba8c4f189c31d46ef8d92114211ec067003a06543774235846a150c11e46f19a060c5a02ac0f500a9170e07885c28bd706bc2f546ef805e33fa376c02919d11bae0148cf28dcf156c69140c580ca0312371c1b31a991b8601a8d528dbf039c6ae46d9836e340204fc031013d051e0148146808b00bc0224177806605da050c03101410c5e0158316808300bc0204337806a0cda18ac02b06290c660158318829700a40a5414d8052053204ac0270129024e0138092808700bc0214339806a0ce236ac6fb0dd51ace37d86b28d131bec344465b8df6196a309c7070c25172637985c88d971bcc36c46278de6) (ReplayFast.packedGroup 6 0x14e42574d6d817235b412e4e539ca60f1a7e8c4230b2d3f3e2b682369f9b118c2b28ce89f9707bc2b28668998b09e46624f618d921ad4356855f074a108c7b04fc9840a3f1e2b9823a9edf0e947b78c9e9f7315cc7dc4d319a6230f27e2c5690b513f0e4758fc182623c6e0f7821485eb102c1348f1a85e70bcc17a4e6b84c639aa7dfc53b0b253c3e2b98f0e9f7b021c7ba4fbb86ee338a73fc4bf1cfd3ee60ab84b49eeb39547ba42c78c3219cc081826718e2096404c82791b3a0b1c01f81d5034d3ede094821499730aa42b885ac878b32e41e24cb3884632ca37dc6fb0e2535b605c8d6c9e233c442d64fb5840a0a9c12c4fb384b203dc05c4d3183de34c26d4c0cf1b523c62658c08719613ec637b86b918653ebe335821703de260a7d6c1e902e13d061368f409f5702744354fa98a320b0a7d3c4c9099a25127d2c05f057531ee2298c7b0af13e8e2118a8c9f43040c7114f9f8cc63e762aa8d989f3709b47354f9982063e5e1ca84569f2b09ec7084f338b663cca7c9c2871c213e4652f8adf09822b627c7c09d1b453e360e58f8b81ee0ae26dec6b91b793e2600980be9f0f14cc1f64e0d8a9a38326a3cd470af93e162b082870b313e0e2da8e809f0316dc2d44f7f850234cc6478d02992b32546954cc98cd633246994ce983de33a464f4f7d993e3dee65185989ef3133c2bc4f7789e6130c15b4f758afa3dce37b864f1e531a9c7944f718a660f0a7b7ce510785324e6198c9319853db6698857e9ed71be42bf4f69820603427b3c55d09e6165a7b2c2a704713d8e2b584ae94c7107c2118a629eb3021c7ac4f6187820f4419284509ebb0e9c7ae8d2a9ebf39e47aecc9307813d6e20f87089eb3040c64f8dfd05913d5e03785e89eab0b2469c857a9e7f0e9479f4f5399221b0a7a8cc870d753d3e29b859299bb0e9466e4f4d88ae31ec2bf4ca19b4632846964f4b8dfe1c04364867308ae14941644f49850228027a3c6b307a13d160438cc29e870bfc63a4f4183d206aa76ec08702063b746614f3f810e33762ac8cdc9d6b3ad461e4d2983de021c6944f3d9136021c5424e1f89e6387a79dcc87193d3ce63308c3690df21bc264886c9e6f2d2459e844f16953aee0438ebb078d3cd608180ca9e6715a42d64f31820628e2797caa51e5b13a454e4f2b9a7a1662794ccb9078535e62aa855b12511a561b8869499b3158466c4d5d80ca3572676c0ef19d90106035804098cf01946334c6581e635e2022c03718c9007600e80449d8b00a47624e7b881239ea70cc4bf1c313c9e034804287df0ea41f746e380d61b8a370c36d0dc13c762058f1c9ddb03e47764ed781f23b5a761c01b1d853ab620b8eac9e4b103c7224f2384d60882790c28719591b7e01386de9e1b16dc7864f0b83fe3c2a1fbc0f907ed325e2d98c96989b07246264f1f9e321e9278ec0ad08013c6e05683ff0a92097a78cc0310066368a78bc38b1e2b07340314f13870e3642788c54304b13c3e10282369e1b0a7c7444f0b84ca0962784c54904753c1e1c580fb0b4e111a782c5b50b593c0e26484c313f93c062b185590abe2b8277fc4cb098a133c5694efd928628fc043886a9bdb021c6f64a5b897a132c2648a5a9df7295470a8a5087ef01f41fb4ef9822206f40a34ef787660ffa77ac54b0de63bce23980189893155462485969de30b9462d4eef89463a321fdc07d07f602fa776c38307f2111a775c4750682137a774c18103451b5e13786cb8b6e0b4a268c3690a421244241811109a21b5c365862b0d3a0524027839a9dcf066c6834c4f897e313a748c4991d213b9620b80e09dc7177c33a8336808303240204ee188260f2a76fc3a707813b7635386c508ad375e1d38dd68bbb17742cb4c678036319a76dc62d02913b662eb857e9daf0fe405c4ed586e633d2769c0e700d633d2768cec107413b3e1de854a9d9b0b2422b86c90ce1050600d802f00e6039c76180650bc6177c67b85c90d1a050404946298c5204d2765c0f5079e0252020c19500813b2607a80929d8f076416446b18ab21ac41e84ec1881e3b02761c0c91d853b1601981170b893b0e03280429abf02342fc860a98cf03246af4009803601946334001892206c403580010632000c0048e949d8311742c94045832a01122eac5d507393afe08881469d7b13cc1438e1e9d771abc32a821a9a1706dc68547098e1234ca75cc55b1d6f344464f4d279a4e19aa75ac6f70c9e327a759c3d9060d313e2bc86690de912de2a88c4e818b00c406244b3896e14fc2594c678192319a2ecc5d918e906861ac81a09d6315542cb4eaf8686137a756c04706c53aae0888e949d3f34d42bf4d4d85023332680c64f04291d363a6857e98cf010c6a6808c985b15a46334c2984d23a7a613c56d1ce12f1e0f78d00978b09e411f4bc3984e2f145e1848d178d309e6168c27091e30a2616c491093230b2754c59b0ddf1bbc3884ea7850e32b4752c2c31d4719cc3894ea184ea37ea74fc40b015a036a627c273189d3a7614c826305a93a6e20585928e0b158c3828cc09d33114474bcc890d853a560d886ec995703b40778caa9d2715142a481269d2306fc0a44e8f8cf21a42746c389063d3a2e283846f095d3a262b885aa87ef0fdc05f4695866e140436e86949d0f09a462745f1804e03d42f842f585ea152a725cdb10afd))) (q (q (ReplayFast.packedGroup 6 0xcf41b0512b82e6340a894c29d059d449e0f48ee8a24b0d241fe488b911213a444551238b16162484d45d98bb232da351c499091e3012325c06f03ba0e6c351864a839300ec0e48062a24301d407280a0824b061c09284dea21f443c3364ef7880e3bda343c6a70d0d447e2db911d84de153c6c1511b9cae19aa811c279204534d669a8c40a2331564693511788de369a88acea3214d0eb603983ad07a5444e134825a8de30dd408886f0a2230cd426f510f8cc24412886c3431b25442e04e8d44a213021c64f510788163212882c1f10491440e1d283d0a203026469250ff8cc2091a87ec5470a7e08ea334c1f10cd143ee20385929c6338c42bc50f983ea09ec1164da584ce369287bcda703023f8a77cc271197d18ce08886331df1010600d8040a02316dc808508b808e422a83ec40b20f942c62de8e7c808b03ec0224ee984ce3ba200ec0670039421620590849d2309948584503806a140a324c0270c9132ae0728caa80ab009c02a45c38062170a378c4990de23a4287ac0e7215107960f28062a1d716d420290ea843f09c410f45118ade14442d550f3810e19aa878c2710b2536c66d8857aa1df0cec1fe4de98b6a37a2876c2a30542018a875c43508bd40461319010a07740ec85350e9883e32b2873c4e1189a12e2872c037007a0d82871c039007a100a80cc269007200ec02b80591ad64062870c57302ae401286fc5470a7e08e286ec14f024d2a8e2aa8aa29b1709bc6c550db81f60ae286cc5730969428e80990a2a1af0ecc1db80bea14730ec85180189393272451e50d5803202a480b4e0783fa381a7bdc2811ef634b20c8cba9165e06445e750d3871e30ba868c18b0585433e297859aa19b062c68150cb807200ec12f50c98b1603827c4cf89030d42b601e90aca18f111c77690c581f6096a861c27b049143061438281115942fe1408248a17b0df422450bb8a82401285cc637096542160559084a16f112420050b58386071c27050b38386061a793c279056d007e00f8f26a16307fc11050af81ee02fa856c2e7003142ae0308186a15301cc04a46518ca20852780c6610dd20f8c1244aa39e022a8a6e7c5611b9d2726505827b1391429e14082c49523409c5488a72a14b029c1ff50a3815201fa71dc5551c7632da4c9c573213e152a4c3c987132525fe140897ea14308041018018a13f081c84f48f79212240420d88f6a13f082400c4c478aaa311a2eec5550bb9298e0e8815a932727541448992939b298c4e6509d8502166c69e824aa137110422480a701b542661d4842b1981425e20c8c48a12b011c3a450938a9208da795c2811e56092a848c281048d2736532842b14d9262e4e682891315261e1438281130d423e20580a70805423632d870ea117105c1b050899cbe34ca843c2811c3d42161dd83fe852f0a5414b508389920a1c15b50818aaa156c4e3507f897e13244ba507d815a100a83dc51f0ba92a8e2ae8aa2a0f3053c11d5077882209a4306507585ca0c824a3c9790996251a839c4c115b92f162af8bc4a0e30e9c1d28a8e9b9b16f46e6506f838a0aea836c47f1fa941ae14382c2a0d309e470842338abe10ac1d482330b2d419e13482ad014a096a813c3a7075229aa807c2ab201e0962779c39f00c511c62388ef288e711cc8134feb9fd600625e2cc4308562f142cd5065815a096a831c42b11dd41861d3905f8856370a82ec3050795370e37b86f50d72310c6e183e8a0b713a45384f9d9a5e3e7438750598272006282bc1d3039e12ca82ac1ef0ac21b52829c41f1c6e31cc656505186ce18c2827c6750bbd4136037851f209706d46714fd58ab63f52819d0330c9940e61d4903907d141262af83a9085608cc2cd4df19be2166a711ce231865411e29683e8a08b02641f45043883e108c5475041957a3514553503f9e42328c78d503d85fe3b7a81dcdfd042d40e67f983d2a06f0e0c2214e4d882a02b472644538836114a623cc470af9366e2ac8d9aa06b15bc2d5503399220fa26e0cdc118e940c62118f668dcb1b243724de584be379412d502f84f2387a816c6fd0d9e1272815c38f08321142814c09901b5409e0a884b4a04b170433b8302a04710642d6502183de08ba66dc55b19b63b7a63ecc7d0af938de1d38e36a03f07642eb501d83de156c116501b8706112280cc039202d3d4e8098258938715542ad8557138536f66a2841b1b793d1e1c183851f890fae2288f5307d525967a386c692bb40644b2841b12b94066211841f12a9405e12d825d0076404a80ac03900760972809c20b041a00626cac0391b29404614c82d2a01f07342d544d984b213642a5500d883636f4619500b88461bbc758500987460f2a752cea50b31401e2158eb0a00b12d4258900387120c72800cf85050e3a927ffc42318913ff604c83ec9ff7134c2c24ff989a639ca7fbc2050552096a7fac205055209627afc3a71ebd3fce35986ba9f8b16cc7e24ff181320fba7d1c41f1f453fbe1438d2e9fdb058c2594feb8ae611cc2a54fe98856107c54b4fe783de39927aac1031ea93f962158a929fc7151c12c4fe19a6a15f27efc06b1d55370e66680991b85175e2eb857a9fbb31f46994fdb840a09825e3c287178d2a461d28a909fb316441b14141805205027d8cfb10af13f5e17f83c09fab07bc3748cc69e1f055c7874fd38a6e) (ReplayFast.packedGroup 6 0x150c555842b196e335c897826912952736134901a929729d48308aaa91c72a4c16bc55305ae331a233c06b19c50b5e9029201018215bc2a9866109da238c4a581f5051227341d28cb71c76335c62386e90dea0244047842b08ce195c11681bf22ba34940bb82d70141273627689cc929715bc900920509da238c4a589cd9d4223ba4a5d1672402150c1d28cb7129623e4461842b04d2370a4a5c6a70d7248042a18275240e0e944f9842b1dbe0f9c17c83352115238e35c864f14ca238c13a920d14da27341d4894b13be09d429f854303023fc24a5c5530a8607d41448e2d0e1211ec6968e011295483633085430a82102c80d89df0512482c4a5910501320ffc201909b8706426a905c5431c01482669282890132371466b5207a22e0604278825904f2311a902c573136e15cc901c4e91369459e2b78541221a36dc0539166a03736ec80d907ca2cf459c22452018ade47fe56284e91599406e862901aa3fb03ec22451fb830213928fcc01908ee06148fbc34309c947d6182915ea3e7162468383609fe3139412f83351fe147c62a3853f046d47a603591e8847b032411e50c980e608a4319414d84521b7c300814c9df709bc16a4e198b12432252dcefb1c32296c52e51ef8a260e1427250d584d243528f6c33d1b1947ae0318011063d47a60da85eca3cf128c26a4eef85ca3bba8f2cd4923c71a3c19c44a7894e12b42a551e188960fd41fc910ca3bf16a429f84dea3bb071c68f4fed82de3fb2672c2c119c9476e1928d6086cf0d9c16f83369eaf147c7ab51d981d206cc3464005800a051a320c1bb02ee190428051d783161b628eacdc922092e3e2278b8e9e933d2451951d3942e0a044f051cf9392473c27691d1937e28d413d8a02a39f13b4860d0c1131e0a244e850c1850e0a044c149c9939222bc45e828911b5272686088bb04f6232a4c3c987139142de61e89be9247099c49150a5881642926b9c41706b5353e0358d8498e311341ef45e781da31ac6788621012a35cc05043158bce0e6a003c0070629248e63880f704b122ce49188b3026226d2128c54b04a2139264dc1291dd1111e22390b700c5286e03d80b692ff0a1c4bf46079346279c13d8a1a813f01dc2f185df0bca33dc30386211936353c04f51cd87ba11028e5cd5f0141207600b830684c300f401d803904ba09842c8854908051f266b187c9103a204c261880c903b20743e44c8f987a323c61b51c9806e00e420a8e68a38f1044306481d897e132440e5155a2aa3c828e2c413238700f401b835ea16f016c02b803d007242da737c0370076162c0d44ddb9bb639ba8e0c5430a8e12ba717ce4300b6016401e8037007600e413780dd0b120b648dd8e2ea07707c481d4e6786da399a8dfc205219546f601d8039040a31c28ddc29903d21c5a8dcc05900ae1c5c15951b78ae6055c69d4fdb807600e41548fdaa36b00f401d84e4a36715cc8d74e43806e00ec8d8871704da390a8d8c03b007246aa6d0c26d1b4146be0ab84b50a8e08da8d6c03b0072099c12e51ab84c609728b6c45918c5376e01d803904ca376a410c56f08de45b23e4cd630f9246ac40b84bd104146ae01d803d00b6016425d8c2d1c5d1f2640687c909962072107c017002a083a8d4c0150772469e6c9914307f9218e43288691c3e218a8d2c2670336071412f91a381ee018a0bec267086605f47a94433803202d480b433b867610cc1fe51a1870a33ca8cfc4191b6d467619e84dea33712e426a493f92b60e5449f507fa0fe25b4261896e9a031b4c6808531091104660888119042934462ad8d111e3545ee8bd8970a33313a453e519794ce13a45345195950e13a453f519389d22a028c8c4e9150d463e088918d836205228c5ca4109d228fa8c4c4631f9529de53b84e914e945e68bc8958a30f156c6d851858a9e1c0a8c1ca55230313a452e517f947e13245204ad389d22b4a8bec08712dd45ee2748978a2f3021c43d41df80de077a8bbc46f09c145d65de8b6104522fba8b9c46f0a0a13828b8c3351b19360e2a782751b0545be2db826d053e36828b6c505095d45ae2828f0ca2d315b42c24f1d86863c728b3c38b07063632862c0f9218945962b785050961235646d88d51c3e235a11ec2c1036608f28b1c017001e09a47a951618766081405a807ea1f7153c87d4eb1883e3ac263fc559083631fa747c2df066e3a3c1814c8b98ea0e94645515d851207d41234b238302097412c854700f63b5c27240c7a2ba031c591515f882a0f2a8aec0c91645456e2a8854a829b06f40a650938a82424a8acc37b0645197e61b827b0cbd411e20f8c431922411c2cb51578b6e43b42d651559d4639d25b4cd3b0a252c8e59180c3163d031e0638b688c8f1884323515380ee02528a8c0770141453e7138186a29b03dc12a8d8698d3389c634514b85c60db418b514989d613a446e514783ea09228a2c8a90cd6231a8a1c0f9016d2c7601980311639077e0da81de9d8b06dc7625141802e005410786f299cb00cc0d7818b19c942a61bb836b08a13b6e261849e8463009c01482309d8b3b1476d43ab99ee17241d590a8a27f101421a83fea27b120c698513b874a44e67ea847b1a6144de1b3839aa26b4284110513388320ff2716ce2d0b35381e2a88e06a26313cc2618e60a25f27e414489b48da31b4424d512d8742)) (q (ReplayFast.packedGroup 6 0x15e26b7c54f1add311661e8c451f091a8e60b86a317794a4e48784e9122d4a461b58f5695c32b8457184bd15b54a3e01981af0bd94a3614f86ca8df71bec70f528b8a86151c25852899a0e0d7a86ec17f08ee4372943c3431b19144615785108e0b0ea420d8704a50b082403f412788ee049a93bc27524ed4a0e2748ab4a5032ad42748abaa4ff044c68d4e519ca2396a93ec93710720274495527b81f202ea93cc6630d52396a901d203136d49de44984e9113534265068cfd89d2284200ec1b3003a33f4684527593f613a44fc527389d2278a938c4e913a527764bf89dca4df106465a4fa19f4232ba936c4e9108149ae2748926a4d3285c2748a18a4cf2674274899e9a730a0469c526589d22272931c88309d22212887d10f05893d361ca84cf1e9949860db811702ed497e2748984a4bb13a4504525b83a60ae269cc2c51a7234ca92cc17322ed495e2848d8ca0670274819866a9d0b02741d38e85228d073e4f981cf1e11211e48e8847010e26026abc8491aad493609b80188c8f01ac0ed864702192126926886905122122667cccf1cb549564958d25123d494e1bb81b501d60404671525184f208e2867c281219e42fa927cbc10db22f4a7d3c27b228d251e7d38946a49b0a0413d8850a4970bfc1e35249871e3f727cfcf9f1a15491e4b3883d020624e2880c661220149164f18857010e24ca79dcf3b0c29490e4f0910910a906e60de81b917593cc65658f311135490606190a6a47f22444b78a7b1f7a2b5a8e8ca7f1f7a2252860d0c123a1371604c8dc49a170a04882462fa28e091c31786011a153df61448f7c817b01ec05e523d875210ac1e8523b851234ba91cc289195948de31b90030a8e137a4d5c55b0aaa26aa8ddc05f00c2016c809909f056546a655684eb11f13f462af8fd09c8746ec721433f867e46a2591c267164542ee2a290ba89a30ca42684eff8a723bfa8edc36923b54176209905ca2cb101419d515388de4592890c0c322412a8e2ca8aa2a033004480c50a58b6a42926dac4071b692c760178b1ca18f0e0c863504d86d6413285dc3b921753c5631b8ef106bd362626f84e507123c52532c3f914c918be0769152800b33dc31780051b1148d6134827521650b2e16582cd0b253c262a08f089dff14fc2a38efea46711441f3838f066a35ca766c1031d9948c62098db2a45f108c754522d8cb608b27f0c4231fde37bc65a45ff8a2e3f721e9c46308d640921d6c40918dd022e1d285590afa3f8437b86f50dfe1a9c64486c9198631d41e983ad08a2008c073808b00da17e42ff515582064552751c55f050234fc751859aa457103c30652298ae20814913c2a9047148961d388e2a447055c11a5221881e36ca90fc27b228e030c70842d583ca0b52839c09d050241ca90ecec5186a0962065c0870195486e1ca8c2e957b2af404e889ca4330dfc1d052178c5a178400e521586864852432c86109d2219290ac58909ca138c2a2859d07f9484e9098063087e455a909c43d0a163e02908c5051b19483e27284df039a144a68dc0331a350bc610782f0a41b0614093421983e20862762c1cf02b5379e08b8ec499a333446f38452a417106477b52098b06164a74ec5b71d39481e0fa86e88e7b11fc374452b88c214ac39e84e0a40b47dc900c5452219459e72f8cb6a25f1c4c2cd5119a3e212c2705c2811a5d298626584c914c135ae1d285591c6134762d380fb03a60e2c6b38e0b007235ac7348e6308163472878c391084e3f72852c56f0872143c2d45073999a41863868cd58cc21ae466a505f816e02f407c83fca08b0bc418e501b89a645a27f5c5bd1d05339e67385ac942b09ec1448a149c1f0dbc7074e67806a399a703c1fd1c0e3faa77fc2f1064124fe49f895694b7296c77f901b099a131c568501b9dfe406c56b5037886e429280dceff20e53fc600b8187039a3baa7f3c25507ed3f060c082670351328e78d8ca31f093d961028f649c4709ac1124e0189d22aaa5e7c27501b5090e5f78bcf04862e12663ccc71579370e20d8e229aff107c54a4d2788362a9a663c4e9156d29d65569043157929b613182d294cb03e481b49f38a82152411c49eb8b7a277e13782d2939f11bc26a42d18b76309c7e7816505a127361c391fc878f021c66783c69297102416bc55121e1023e2a085432402023c16b894b139e15bc4e684ed1555252e16b85410a8615bc04789cd2402277c4a588f893bf48042a1808f04d2481a4e7c42b075209a46e18cb6929732dc2a182690beb0ea482f42d78a86023c16b895704d2088216bc543011e09a490285530afa1bdc37a864f05ae09e412c818111de3f0454942d7a40a07bc16b92010aa63f9c69885530cae08bc6218ccd01ea0efc06085f4811f0b5c90292010aa6150c04789eb129632dc37b864f1a5a38044ab494b877e03040948d7f12ae0a240fa8cd71c7a349c07a85f5804201cc2fa408f811e0b5c20a92052402459c65b86f518861bdc35c89f3075210ac79089cf04de238e82280da811f0b5c1df9205240203040fa828911c632dc71e8cd70dee0244047842b0c9e1984905895f2232441469680a10042357a471c2d70a8210549009205196e1bdc330920885af238c2a092010a8615cc90282d70ade273420589f9225e32dc66b86f70832198488083fe91c7238c16b92010ae6) (ReplayFast.packedGroup 6 0xb5225bc5b3096d1f3e6c3840085ab31648c08c5925ba021466d8a411e7216dc7d0843d087e29147fe8997053e1f3c27688df04da0b527fec559074a07d47fe847909021b6a7fec559074a15e437b86a7240e11f463a4fa19e72336c62c8085081213b446f8c6f0a7636da79cccdb18b24b740428f39083210d452285591ea2265c7b58a4f18f613b494c8f6d9d42237a7b5c4bb07a6296a79cccdb010a4b7479c83de9ea3284461e827b0dee1c04708866109da19cc94c8c3711be0b0c0b981d51ced3ce650887cf1e72265c2b88e091e0a074c1588ef321d53ce661e86f70cc23a3e7d38c371d0b02640b992049baf13a45204cdb89d2316604283df18b2294a668c27b0ab61b9c2eb809903b22f3c46e4c598b6a10d4204914906864b046db840123ee150462c914d1e091b2e2a881fd2089092676f82f92465037e13a80472116037c19a8ffc82ef11bc8734085a31605dc042824914a6292c4ec89990b6615341368c57245621b45278a450d96106c13c829f1d0a265a124c249229132be0b984e0849305dc04285b30a9a09b462b8caf1c8e13a452389431dfa21ac0f8809d24f24aa41244caf89d2275a0bbd18b010a4b740bb87c4989f26645294177a5ae16cc2a68c5702ee313c4a2886d010e0f74527929919a22912627c54d0b6605dc62b84e9141a3bf443583dd149a290c0818cd082ef05dc3e2c7c5142713a44ccc4ed11bd1f168a48a5282ef4b5c2a68271245616cc62b817709d228444368a4f013a3e8420d8a4482ef28344358a4d013a3e8420d8a42810b462c0bb80852306296c10c87c50992292c4cc894722d644f44cb49998b6e09ac94689970d9609e44cc886d1d0a106474049998b6e12da3e2ca530f87452433dc5b71bd508664eb84c913b10216042918102ee021496d87c309d2292c4a283a70cf6265c14f8e4908321b2c136826f11be21b4098809d010e0fa47a882188f874b6c13584e914964a344cb867b8ab618fe1d385790dee1a9c20ed20708fa3b7a042c177148e275c52a8a53229209b4042894303e210749468994883b250c2ad8ccb1d423bf2042c3a70b6e154494684b7245626544358a4d0ab602747188579010a1bdc35386b91dbe32bc695841d1d1d05de0bb918a8353011c0d4417782ee4b540bb92db09d22974508863f0976296c240915302ae336c4cb463f89d2297427688df074e18fc4cb8ef9128a07c42bf8f6d0dee121c6eb463f989e156c52c857b0a0a45dc37b81731e7113d64cb84c9133107ee50884c9142505de52389d714aa294c50692e1132a05dc528914903f60f9e25d83d382ae454a0fdd211066a0e9c0fd841907ce3dac35d41fb8a0a48441a085710f8e3a042d8858b04f244d44a181f125be15fa0bbca4713ae4b844ca857114a629541d387c50f8638542ab81fb1c6215e437b914909d61a9c35c81771dbe13d40118e8f07ce0fb420c8099013a16a443585890b160c0e02380de83f729544eb8a470f8a1f0c27884eb02ef155c1d38e310af21bdc37e86610d4e1b3c76f802303f614c4235846906060f4c33d80750c7e0924126827d02ed07ee374849b03f607e416e9024a5c3294c52a81f504f613ac46e8c3d25bf1bdc38086610ce6092412382c3013a05cc0ea8e7710d5313e2ab846303ea313a96ec9d725b713a44ec52d988de141427352d7948e4b562748a4aa5a713a44364ddb84ce376a968c30523f13f8e0c08fe323f54b3e85a81eaa59b0c1c64052cba58e095488652c987161122963c34323ee138c2378d22a58b36dc78e8545258710241a191f7229a1002892d2a3224a0062960c405086a151429f83fd09ae38228fcd10d016a47e295fc0d90a954af628291169c1310d47044e818a0a3a0205bc409068636dc2008c53077602da95dc0471cf54ae62de82d29b9b103c6e652b78b7a043e13782d88217107c912404d821e01340854de98a9e37a26eac4071ba9434613d90d1186d4ad613a81a29bbf09d46ef50358b6a40d2959c4e906052d2e59d8b47079e2d2a832c1ff20c940b6231902ca5633abc2a28db6a55b177428b8c7c9e4715249518e23830a097a6edc1811b8e097429e8547040a03ec2c9859f1b4d080e1d98c3e82bb3c8c7118ddb0406057482c4199813a36f20aece231c8e3c8c2a485470a8609ac6ed8c7925620b9c1e5815d255e0e0c1c28f8082bb0bb41a2858902ba38ac0cc844509c105762c490e71c564ab40ae816b16d14ac67238f230a92151c2a18c790a9e4aaa957d0ed0d95376e1358cbf1bb505860b0919aa55b16240e38e2aa557137c27281cd229d4aa613c86caa46f13c46514c2b882e0d8a256c63718b605446be8637095a316c0a8816706b61624209858507bd257e2c580da92bb281c26589da92af25744ab895e83bf0dac0ef44a7965e03245cd437186d60ddc1b88c2a82a341d48c282e5060e364402d8151187648dc25352a7813a41224d5c55913554a9661d83ca9a0b00ac1ba8d04a5470eec1dc8018a543495c907529fa3f60e146d34c9b83aa326a94ec9ff1462353456c529b95822a6c2118ad8a53328444368103149d17ae16085ea82ff11dc0bf84e0a52f30d4270529584ce06040d34e4784e2391a78bc03b1e2d355e07b8253143525ae02f83a09093355c424885a92af25ac21589569fcb3f94562502b990240ac6db4e5f9cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x460a23dc56108560ea423d44f58512310c68a8cad0832451c04c8ef6843f18bc10f8219133613d414485c309920f645278f9d1489170e10f821909ea266c144862f07b229347ce8a4286071034636421f8606087c317808525ba170c3738a150512262438486f7083219848a3809914911b9e96e90690b87021452b899512860a2437387090132482c4e54303843e0c0c10c899b09ea336c89e894688f738b423d903e860718bc20a821f010a170c13792dd10de41a450a828909d2251437384ed01320c0c46f48e1a4b2340a437c26f082a021452b899512860a2481486e68b8718bc20a80c1043e02143e189db13121bdc37a86610cae4b6c437855b03ea451c123822f045a02640db88e11cc21c241bb84e91422461c2eb806b0b8523862768bcf11c121be4c486f70cc2265c49084eb220a22c404c8bce843f18bc96e821f21ce27744cd8dd710de13241448c3d19a233626ebd0e725ba27744cd8cdb94a60a246eb49dd8c5e05744ee4cd18dee106433091470132027466849dd810a1f0c873855b043e4b7431785790dee19848a3809913ba2854384841914933bdc274886d013a292a4eec3d919b5087e96e89dd149212ec52d821f13352926317815d1491334677b8a4a9493277431792dd04e602143e1855b082a15e437b86612052451a4eec62f25ba41a40428a57132a29241398415132a021452b8d330dee440406d470b8b7a3bea317d18323161c2c96e8cd114c22774834862f25ba33443858a6113ba41a40fa85551d0a21b44a2808719953a1666892dd0e1613a44ee4d098b7a0b624eeca610aaa294c4ca89431dfa3df428a8cc88e17462c96e8cd114c21c2c74289dd1a1218be4a38e15051207d42aa857d1c761bdc37a86610cae44ec317901c9a13342453049dd99a23a1438589dd128e132452583a722713a16834870b99a24b74530899505123a14205870b1bae294a385c99512860a2437389db01321c2a742c99525ba294c530828913ba375e28a8c469493292452d4d099a661bdc3308d251d0a4572668ce470f8929860428a1514ad292625d821f8ac20a240fa857d188e1bd42788657045a04fc945821f0f89277604290e70ab615e44ee92db14920a2450a4a499bae07d42ad85790dee19841238173010a28547308cd909e22984525913122ee2922530c5790dee1a9c76f847d1e0128562748a5e93bb1bdc35c86a7147e291c1d38edf05f21f1406fc41701bd272e7d58a4689eb13d44ca499b810a295c5308a5e931315ec699855b133525fe0ec906a9297141c28480628f871f0c4c487c3142a272a1c0c5071d160e046c647c393ba09ec4bf899a819b252c6c640cb819a0fb2042c7c30196284c13680848f87294c3e180ca810b032c2db8d6f010929661d491888197021452c80cb19a216cc50982671add33460658a5918b202142a783d919a2297494c8a45149e34d4509841b04ce06042098a4b242a164a668c4e9019729640428a53019616cc2a792312291032e52c80cb18b2294c7a58a5b257a452252cc08507b634240658c59229a460462c80cb229a33447b58c5901964534969857f0dfe1b242749299149e2e6c52c8cb509aa16c613c84190b61453652a8a5310d629345218f4b020615642918d469e9729545298a0d10d629342bf81031e95336e4eb8a0d10d629344ca827b0206336a410c505104143b60f1806290433bac18e8820a1cf2654834c4e9132d16c62b785050b61079605281e4a01f0a7c8dc90ec9f9b09bc9464e4d868639327acc34324213d4684f823a98b331647508a129b3331348b94cd189d2276452e8f51132d06a613a81a893b7275c52a8a53141a26546688942843308644ed4cdb94aa28348c38994994f083c8224a599422392c52e42d581ee036a065c3d9010b032c808808481a3329c22940cba316342416a85b30a9a021466d900f0196294c4368945010e284c1338c9903024af45258ff514b20e9c7e68996819713a466d900f1b320214526886b12863bf408190690c2a032c0689149013200fc13392951fee07547ac8994a0d31aa46618a42a01f0b5464180849cfb06041634d9987ba0b5266dc2d50b66153474380848c7303646d3413b827618e216ac2d519b636642048e7d23023ce42748a4f253237ec5254e7d94aa28345218a4d10d6291c0818dfb88a645343634d99881e0b5266dc41705ab021466d8dfb05aa439c2748a1314222974436929903023ef47fa8945132e41a478542d599b637ec0428a5514a628345218a4d10d60b542ac81031b321b1c2299149148e0b5c0c092149bf7021473e82691bf6284a73ec08504d2294c6fd914899b7021466d8e7d21ce403a8a6c5591b31439e1338a12a01f16d42c98f390aa213a452e89451e7e21b27fec4351b6d39f62da808504d23a1c29e85372196419c8078ef30b6a39f47d0c43900c53ce62748a4499b7021462c82d50aa209943064c5994a63a848a44c4f874a158c23186da9333021c88d494b8c6e12e216aca5514863bf466e4085a316021420482d512963e6c79c8c4e92970b542d9808518b2336c79c8a53149e4a644cc8a1110da10244a58945010e29146618edd0d5e0e3c30c80d1068600fc1af4f3989d2452466d808505aa16cc96e894b12863bf488d8a4299b70b542d9854d18ae313c16a85b30a9a315c8a44c5987ba) (ReplayFast.packedGroup 6 0x37f62da8dfc87570ed482e407980f20eaa864c029219118ce01486329ccf00ac73345e780ee179a87bc1b52521405601b91a4813f03bc04f443380d64762130c26108653b6e2ab8eda82fb46b40be4f53a02a3d4a873cbfb180a0c94607450f8a1e4aba1dbc549076e0ed482c8222a1c3076469f50d9855a0aac70950cd940a12fc4ff40df85f2037a5e7c415179d431672d8ddd085238da85dc58b03452b7e56c84bf15bd41ce54d84bf154141a685292aea0cb05644dd84bf138140fe81f899ea0c309b40f48d08a09726744928fbd109540fe7de884ca05f15642ad89a8a05707bc4c2501782b2267c264899c9f4703dc2cf4cfd9f4633f2805c0a50306018a800c55b0aae26e27f2cd2d1e36260a059c0b31fca10042a490c49fcb02cc201417984ce00547a9901702f202be05780629f5710fc6da49a78aae269a7cfd27d24a93df613991348dcf098c37349a78ab2156c4d34f6b83de3d2e0438e52820315dc0804cfb99f6420255ecabd14113ce687f870c9b2715542cc40b1a54602c46c94e57810e395a793c40505ad119e61e87010ce631141bb8f9320d603ac2334f2394ae133c56c4f0b9bca22d2780c47109613bee1d486b09def071c0b84e8b856208e2642c4110b7a3212742c29d046938ce07b925a9593106c5644e07884632d26fec571056210ec2d64de5996e1c0433986f70cc20a048b390cd1a7d375e20285929b8b229c7de88e49b7709bc0704cfd9fca2aaa63ec12509c50abe157806294c30a94153806285cb0b948014a15889203e420149cb9aa60d6a4cdc555083e31f2240c4ed0ffd0f4e07d806282b3056426484cd148a0f4c1ec8159099a15dc4cd917f09021762365ce4907163c321e9c3d317890f9e276891287a7056426484cd149e15dc0ab8a45133612ec530408b8846022a10cc4ed106505662bb8a5b07a61f2425d86cb02b208648528e490876018a10cc2190d960f4c2de8a1513fe12ec0ac857315360f9c4488ad902ae336c67e8dbb1566027411d89cb046536ee20290bb234d33f631b84b3070a2da2365c21907ce0f4c2bb8cfd214a1b2c1ec923e8d9715cc0ab8cdb0f9212ec365847121b133f610c8a310ae62a6c1f3889115b2055c67e8ab3085608ec839820513fd33f610c8a9b02ae0f9c44883d30f9212ec85d8dc512de3cfc5e3c3d914f508665e284cf010a133c10c8a42942b0a4c53641598536056467e82ce939713c49454219978e285426783e70aee266c10c8dd7148e272c6dd4dd787ce0f4c2b9815719b6285425d84052176469c31b84b3235e45940e98b689b8b15cc0ab8cdb0aa2381a6ddc515046533f62b981c5038e446266dc209047533466968dfd1a7d0f9e1f38bc58aee296a1f3c3e719b62b6454d855907a61f2425d81571c0625bc5e2826f142a16f416989ff04f20a6c14e81f100c6334455983a9085638b423090e1063643625e2ccdb02ae2a6c2b98c410dea310c5e28cfd15652f166218ad908562f14102929c99fb380c4b7815707a6104425d90bb1f9228c456c89ff253a37147cf4a498502292266dcbc707a64adc0f484cf2291334620890bb06752f1e2678a0d099e15dc4cd8a4904f20a0478789d694c315cc7ce89dd04f213c488c4a49996e1c043398c470a3a0b0a50ac2931e1d283e290851520150f4e2bb84bb14b6055c2b9846f096213c450783d3099e266c4ee8a4287a715cc2378157096213c41e98ad913ba2a6a507ca4d099e2b024eec4230bb9276e27588f0931313ac488494789d620c2466c4eb11c921be17c902a8f972b0427589028f8f13ac485447b9b32454a09dc26721ed040610f810104c604ec3e48a5b0f961f1209dc7c50276265c0428a6113121bdc3278101043e1f1c23d89448f8f060413181ff1e16248c13c82951c260adc19e8e32827713a409d8101043e1f1452d87c70f9b098c3e5c181222e11bc272850706821b9e14b8f52890731b4526413b843e040409d87c5128602144c486f70c9e265423dc1ef042a07ee0949126827702145308989043e1f1437a8c4314a6060409d8f0b205e294209dc181222e13c47938f0a8203087c873847b027629840808a5b0dce07ec4a384c909da237c2419237222d1b9e0808a53141a148c28a9000820334cc37a87011886195c33986e709d21f343e58a11128a21b41438f851e4213b46e78e7505860ddc07a810120951b9e52986e7141904ee10f813b0f891b9e1438d33056e1c0427884f30ce62944835911703b2237223dd0e7010a087c530886f0dce2334264894703f611ec4ed8a4a88f70a1c0f784c908f62912466c86f14c2439c042821f119a277467e49db93b632da466c0ad04d234cc4ed8a1109d62334507827903020972507cd330dea310c15b8e1f09e2445c50749db8dea310c056901904d23c8420c8f231b751b9e10f808504d207fc37389da93bb4b5469986f518863c842158f3893b7087c0ff886f14c209a44ed84c9149632dc2fa8a4493b7087c4378a6121ce33f469986f51886021480c8f8509e21f140ff8dc7015218e2437ca6121ce087c506886f1286294c27588dd13b6148c0238bc702523f024edc2870ab60adc28c85d690df21bc10f46e7815a1b9a437ca5309d604ec46e46e7a0ca379407d8f1c8c5f0a24874841f013a418220ec3a70839170e13a80dd808e105c06e421f843e)) (q (ReplayFast.packedGroup 6 0x14fc11d823902a6436a111cdcb0395087e0c78c79039615c40c78e0302b207f42bb8c25082612e4111821f02520be426a857f0dee0f24369915b08c212246468d99170912e62b881fd1cb212e41114d9984720ac405d4bc18ab2155c54c418f8396380c0c7464b929613820c7ce91031d0f9e27483e6831f072c0fe818f04e7055c7e3418f8396056413582730afe1c0433986f518861bdc353866115ba30943258bc114f6224454d890d15b2330c8538d3f0186063c6e94bc1984a13ac93c90871215192e27484ed11d223cc7a187c484e7072c0ac85770c9609cc6fe80bb184a2f045f18c8da31613ac6464be3843213a4276809d11f92f0626a8b8484e7192c0e581590afe09ac56e82731849269e4a3889084e71bdc35c82730f96269c2758ab31122442c54d49a791f620c488588f08c97072c2b881fd068610241118139246612e42a290e289730d0c09c92330aa24a8c86f8db718d24b1a139c7010ce61bfc36486f70d4e08045e084e9043213b465a8e4b08ae0b2447488f3084209f47a1864a83973a440588be30aa2072c13991c6839709ac0588be3134e15bc282846f1f0640d46cc843b09720acc31b81cb25b1269e1358be301620f6460c8add184a269c2be86f70e0219843398e1b2262323c13d8fa70586063c646cc8d11f5386e27484ed11d223f420e88b897c73a445f18273082e36547384be38162386c2b7826b0a0a11bc7488d99096212ec2bf86f70cc213840b98add184a2f8c61b91309c3709ac7488e1a9dab26ec26189b89c7b23942758a7a984b309427484ed118d386e71e89a70afa1bdc3808add0cc22f8c33987cb1c3644c271ecadd17c6309270dc27b186e3e541618103031e20c2612c8c509d627fa610cf032199307e2b785051b1a18dc0bb4c1d83ea09ec71e4c19886a4b047fe92c322712f8e27484ed1782231c7ca88b897830864081820095bb2f042758adc9783235c27488d2973f10646da4add89da28c2569cad315b926264c48ad896cb242c2758ad096a313b42748918966740dc0314a6384b20aec12fc25901ee097a4c0c4ed11d1056e030815a89cf243c2758ad6877326fc132c4e9138d089643d8311111d087e872821e843b1f2c100c4ed09d224120c6d0ad1302016623b80588163089405882710f8902c6135822504ca08041388139031a139c2a8821d183e307413980b107ba0ad48e784d514b62d446108c191a0e057c0b48b3317822f8c017806708b206c45cf8b65184a01cc1e780e71da9080605883dd031a1354111822504e2099413585470402061c85a8a63252e05c210fc3b707950636112826504e211bc60f904124b20c1c0af818d04d608941328271239e3e920c6c26b044a099415a80b10772087c82082711c3618dc13991cf1a0e122c0b681692172136c0c6832717cd06360c6924ea08308946b182711a86088a7d2c2b517c9307e1ec80b1844a307c10e827104e609942a880b117db2fb460ecd53060e14fc92c4bed9a0e3072058c22504ca09c460f81390b2238e4135827307562f4c82c91cf0162110415a8fa517d902c61a18db7016242f49444fa594ea13a42758cfd24f130660b68c1889cf4a7423a84e69efb2f4c1e54c238b220d8c1b0896b19f1307e11182250b2238e41388d42843313a410c4c1d8b2244b41b1405980b20362531cd7114c605c21dcc5b923590d26056840b07720d242014c1b80c23e92566d0411599306660e8c1b18320cac60f4c1d984230746114f6389a63d8a738cf7d131711d492c4981a41e01840c346078ac21664916870e844b3a44723811e8443181c4c58281050e260208fc2210449016601d8059023d088609c8e712466151c110523389ca48cc26f4ae195be2b825e9c545236a30ea0c6cbd317c606345994c1d864a307260dc329064e306a850c40f1c19350e0ff90a11fe2350a94ec31f1d1a37840308c7ca53300542038349234d42ae02e81ea89cf0c8c85584e69a87151c92090a095bf2b7c26184c915a92ade6a18ab6a52703d45c1411f88ea48c408f85129c3711bc92b8e1aa5234a4c93ec4eb09da2b5a93cc91909d224420c3c18723dd245e48784cb122d397601b803d1cb9496e71c80d8a4b33fc4920c34109c948f65ae8beb04522ee291bc015060d44d617f8dc084d705741354e1b9c361392273c63709cd3426209836084d709ac68482249ce300f41a091349a1309ac0b48d091ce11236246848f0922301a246cbb5091a2efa273ce1d09cd47be8f784e0a46707340c3523189c2138c01e80d8a42f12ac70e520b9c3a0bda738c3df04d6482c7388543044148562bb83dea41709ac0b68224a3b32a7455a842b15b5463608892172319349e1e78c0694eb349c53a50439c0a38747e24a75952a2b342158a749a4f410c6938a749a27018468951af81f647f403082bca35b15ac7fd51a58ae238228c5c891013a2aca685cd0b248219aa20ec6a70839460e28c906aa303149422b517f81be3b7a8b5c4e91445459604e8f5ca2a70e9c7e5514d80ea379a142c3a91f9502461428091045d452613d8fa70186461a89ec93910c2442450b513b883648ca89cc5411e0944c64dd912789d622d288cc87d09d221ea0bcc311180900360068178a20315dc10f500f8532403a87fc55f24793f8e1338fe2867f102419f505d8b76368252bc08514ad) (ReplayFast.packedGroup 6 0x480231fc1fb0c7e15ec37b86f50e02193c3308c430cae19cc45084ed139220a475c88ad115e22f48a48e61119522f641b8715106622ee75e907a915f3a3c61248ad91b622f446a88a388de32ba414c8bb105222bc68588ac914307ec31f857b0e0219cc37b86611142247453188a317c63e9a48ec66115ba3a3c451c933114625fc49a48a1923e24a4493891d21c2228264cd01319892af61d4906c94c73e7c49e49c78302298a4d1c1ef08c61c12437c1851ea5214620c92b08c7f15542ad9152883b0ecc9688c8083f707ec130c4cd020107ee058841d0a9e40242098c6f04c2460431f84e903f6271a31fc261201209b420e854f082631bc181918109d242044e38a090af6344437b812908fe198435c920703d20e8c55e81a3221a05cc04c8cbe883b402420e826d10a216dc31f84e910de156c81f486f84da21442db84e90af6391c37b92450c9e1984696812903d2368486981a290a321bc130885103f707ec688486f84c213a45439081113a021c723485190a23b3c4d1441da01209b46e685b7083a18fe14c8b22883b37342db863f04da13a44a7892712d224cc2ad857b0dee1bfc353841d0d92258c64c895b0a7621bc63a4dcd84c2460231fc40f1e4a31b429e85391b9a09848c08c1909d2253c4938cfb126618fc4b1518189d225ea804d18122b609845a884ed0b6e153c2098e830aee13a481588b90ab634442bd847f0dee1ba48048101183e23cc83a891309aa05e28c0d15b09da13a44748ecf1065456e27484ed1151454e27688baa27313c46c64f8189e2445a73cceb11f0239e270dc34323f63f8c2a28f109b9b369494f829684c302c470d82611b9a34cc37a8c430dee19842aa84e91cc209b489c8d1103de04a423f86e903d23ba40d1817322ba27be4fb83a913dd44e6420896312d218bc75890e9206e24ca730c4e91a661bdc2768555115223f468881ef08fe1ba41d488f29c3709846e6912b09d222de69986f518861bdc35c8555136221344db8eb1083e13c42cd8279027626a4885898484c334cc37a8c430dee19842aa85770686098445b83b31b6a44347308419013211bc2cd8c4904f213c409d84e302e630d427484d5197e45d44c248b784c222dc1a18d330dee1a9c32784e9227215148fd8caf1266491470d51399a661bd462186f70cc215548868db701321064692859b189209e4278813b10ae24cc7de89e2916f13a442689271d9e267a130c26108de39841d9913884c3102469986f5188615542ca8d990a8a11d423b8db70832166c13c9139116e34cc37a84f5184a098c13048b79a661bd462184ed11723d9c45b5139a25634cc37b864f09da13a474588a8a25713b427488b89b9b41846e6512592c640f44a75097876639867578db709e2425a657cd330dee1984730915d09e232ba6e6cdcd09da13a469986f70c9e22e445483d91d1514260c091170a12298a815c1f12055444619a8e78a1b709e476c50d384f244aa866c6f70e02193c33086731a1543263898f849d13081466242af8b6a37f42b8850d0b523a2421c82aea18715c42828157019933166d28cc51dd10f16043821b090e0f124c9c46f132504e695e8138a14705cc848507b9a2207bc8418dcf20d60a1c7908c7709f203d47ef91869dab056476a46458d1e1912721c1e71c86018a114c3b3253100161148004a0b311d49204079804e01e2828c02121913f1e7e391249e234b2c96241bd8abe48ba002c1bd00092cce01c9012964706045918f108677398c208833b16650c0e2a7830283cb06047f191ab02760e140f250418302369c491894b23dd40de13c903589e204ea7fec1b520f5083e10782f29f8f00e401e84009f4b118c8a94f8384d23fd27c0c4f122213dce0a7920c9eab3d5408191809b770ea43344cdf80c2337a55ecabd15991d3620a8dba81df1d346968da31a06008403a80ef23953dc60c290a29e9324d44988ebd12553c0e4748edf11f93b3e0438e551ee615e2745c8e9221220ca738c2f921a5391e6658eb703e2261270dcc9f042e3dc44cf4e039c4e31a485982ce9baf02744b147cf86863abc20491fb241e0e2c02f87ce8b2316440d54dcb836e189a6ccc3431d5e483c6a1c37f2511343e5408a690622290265fcda3049a07d44934c9d8b7a375a646c40507fd308e6838c2285630ac41574c79993a343c93040cd88de03325f6c33d00c526061a784e30a1b14342858062843f15bc282821f24211b962db856f0a0a484474085ab07060a8c221421f843e31ba2cec3430812443420085450b3a3aba25bd10b13510fc65618893020628ca10fc3f11f0104e62da850522ee3a0481a817b043d02c674880b0823f13a44c040b1823e380c08f8139096e02c208fce47023d14a61ca84510dca14a208fc11f027216441ee8e391a8604e41ee83db0aa22fb25e9c5711d1504e67238139252127ee1ec8e388de727ec515827b136d12e64fd8a2b218626da1dbc15f04690ace7a48ada830f053c0a9818684472a746618a7c843f10ec15941fd817603dc07c85ac8273391c09c41cb806a41420c7c6f31d9d063606c9259003104e60e581fd0aa2063c09c857308de152c6b183b682733a4410f81cb031e088c09c84b917a6380c0fe8cbf0b223df40c6807f0176017407b90df030d12e60c783b3044604e410f81cb03fa09ac1a18db72466))) (q (q (ReplayFast.packedGroup 6 0x9bc20b8439052a472415e83cb254a150402f898b082e44044b5831d06b6439c0bb84a509b60b3c0b58e928aeb026c137841701b63b9442d84390a9e15fc37b86b90cc247242bb85750d060d3c42992ab241e017c86b48538132036427480ab184a44ac6928acc8d07026c137843913161a0c15e473d89d229d2341c57722021354190896b21cd0b5661d92be857b105c42980da852b10e404d91c9082e09bc06d82d5052a0af4054925b0e790af604d826f082e10e416a80db0e9a216c15e90d707960d3c92b429590b6026c137841701b61a0c43180a9052a496c8f7486390b6026c13784170872036c34182d50e9a0af486b81d307960d3c271485b8872447c04d4853a1ae3b8221cc09b0872043c4294857a15e3abc2d38db6821f16dc0f4810e81e303c49498b5481e303b40788b5e90a710e4429809b10ae0a8c7218299237216dc62884b890af10e42db810f0135214e21c86d7013510e604d8439008e105c73488530d0607a473b4853909210e20f2c1e5252921260f482ce908b1a0c73b48399dd613843afc18500311cf64a5875e88731cf404d841704de15dc21c85470a7211dc237921d10720b2c09e89cf02e120e61378547219611dc23a90d490530d0c83e44398e7a026c20b826f0872029406d44398e7a13b421c857f0dee1a9c37a809b1c5e09bc059875f09e2252c8ad8829059e09e415b9153120224547d288ec905311148ee84e9067a35cc17c8f028ebf138426f818317d902ce20b83431d5e3c7405992c88e7b10e404d841704de20a4689873d0a8a14e429f846f18d2270c679857b09c61bdc1a1875e90570d0c75780a71296483a414c09b13be161c21c841704de20a439e85450a7e11bc1678e031bee426c2714829813610e420b826f0e7a15142378db7138615ec3af86f6814f105c1a180a708011d7e4e1809b22b61ae435384ed0ebe397c27484871e051cf6276873c8ebf230446188cb021622fa21cc09b0ebe10e43bec0471b1510e604d85bd082e09bc2c985370efa10e421d8e43201e1c2a3bece6321620e7c8ab475fa0c2026c2de841704de314c2bf86f70d7213b43af877d083227ac13c8f110e1223b491289008efb398c858839f052e27aa3afc4ed013616f4628873d89d230948958caf12311bce814910489f321bc86a44b98a1a4672244c09d1c6d10761d98e590a9e098c6db8c9d18c6107204dc0b1013506de17c84888137098404d41a584ce060431f850920b21bca07ece8f1d5e199c27890c8813713a404d81a5036e03f4688812904ca156c2bd86f70c9e13b43af8e8b11e607ec55e88fc83f70eac1d991f8834b13a407e855b0af61bdc33084f9036e3ae468881ef03f6069439e84b9229227ba25cca230752287a0d2c0fd0ab615ec37f86c90dee06dc6888eb909f2026c0fd8c1908121984094808703de156c23f86e9074636dc88690e3083210fc21e8099097232d456e89d3143243b46d18dd502e626040d244f9836e03f42ad81fb0af613b468886f7025a19842ad84e910ca215c61b827b230e175c0358ce0896f04a413241b781fa156c0fd857b0e021bdc353809b036e49b425b84e909da1e0449d88a90302099482c84f912d20b1c379c20d249913e627484ed1152099c6f49125010912de27484ed1c3622a20dbc1fb01fa49b42ad857b0dee1984274893b12663a3c6eb8fa681fb49ac04d80fd036d099613381811f82416401b90131ea6097c86c850d067a138a07ec1fb09da22842748991117203f413392bd1362270473f86f70c9e1a9c1e2899f1bd226dc0818dfb135106de04d926b09d207ec4c880fd136240bc4c2884d013a40ac0fd857b19961bdc04386610d72499c88283d9096e1bca07ec84d18320d0c4db902f1f7a040c4cf8b9f18f5026e0fd809b01fa06dc1328d11025218fc5a8426583f6026c07e81b70ab607ec2bd86f50cae07bc11884ed0e0219cc6218d11025218fc27c84e911ae1d74132463f84ce06047748fc120b200dc8098f531836405227cc4ed0ab615ec38086730dea195c62188bd105506de2ad857b0e0219cc37a8c43036e46042ad857b0e0219cc37a8c4322b613a40c4893b0efe1df4132cf2120d63e149298e74836f20e4422884120d63e1475e81d909e220fc88b882681fb09940fd809b24d6228427c8d330dee1c043278673225603f42748087133e386c1ec88b681fb085c10d81ed0252331204dc1fb0c7e06240db88290ab607bc75c857b0dee1bd438086611886195c33988490136452492e855b046241ac7c28e751e4231dc03581b106ee03f427487a719c5026e2ad857b0dee1bd432b8eb91a2204b40999271013613a451d409b8cc23c640f7855b051232bc8ae8d25203a08bc230926101361ba403c863a909307ec2ad857b0e0219cc37a865718861bdc3308d110312212480e8853058a0b0c035885b186e1b646c28e1f24c9216e42d88570e3a22ea429c55b0af61bd4621886910a6228c4314829836e20a4450925f04ca433469948a189d22132414c1fb09f313a44c841b78c7e06240fd8d790af61bdc37a87010cc2310c32b867324d620a445088ad186e3e9c13d90f903ea32ac16282c30052045c0db806b1a3613e404e88af89d2258a27cc845108213e47c248ad89d224ca450c3431d1e24cc49a908322723d22414c93d125649545318caf0132) (ReplayFast.packedGroup 6 0x162406d48b382c605bc0f38387116603ec45888b68487090c4f58c62848703ec1218d68916f47ac6aa928b04e638ba459c38704de27ac36b912305a51bc6184816f02c605a42468ba9177a1bc460b48b19ace00dc68e47419bee348c36b439b8a360e6a365c03d0706355407d89eb0dae0d0c22045bd9166023c1ca88b11329023e4e2808f13750286050829d87c21102121c03900b6365a0c8c019213e41e2007c00f05360a7c14990610322016c01e803b1aca31f20c8d061001e0a7414d85bd0526090c0c8899118fa1b2c6b3845e8d97347c63e4191801e0a746aa824320c20a6c2de829318fa103c0c84243801e0a7412189910b7a0a6c14f8ef308be0e0c8f04243801e0a7445b400f8b7a0a4c6d082cf001e1b2c4614191a3ba0e2c22f400f816200e4007803b006e00f43e484e5027a47c40b2824303221d0246fc4d514b62d32461c293046a437c91181869157230c455429391be058c149823491bf0a4c16748b7867a3552436c197059121264368c9d14a6030445b8a5d013602140ac8a5f1a661bd46218849149e237c6c98ccd09e210649588a4b0856248246fc8b7010a030452e809b14be056469986f7148a290427688df04f20c0c4518cae909322dc04280c114ba026c52f81591a661bd462184ed11be265c13c88a313b20a044248a10932f22dc52e8d93199a13c420c841f2562292a45bc8b710db320443648b787ba293c4cb808514be22dc4a2826b1422040c6f98920916f030404283dd149e265c10883db116e29024cbc9970f89284e1d4842b1aed265e0428a5f1426265c1438caa942709e465489d914a6228c5094ca984f2021452f8281142209ac4a285bb13be0f6c6548920995f284414089d8845b1584116908d195932ae13c905d142132a6520899910d9329e88a8e0a993b02c44a24c8194a613b47b64a458d4e193c1e244bf850212fc69c8f7f09da0adc38485d700d603ac0dd84f31f75290e13c88a2924329142748a429163248409888b098ff19cc32a86671a15314e0398ec8985f108c7514bed80da0e621bac49906ea3a525f1c02b006a0db42f64b9f83623afa5aaca311122040c5604b519062240c08188d2959b153c4c949ef93de33f454f411b823602c409e4abd84ce16dc14c81e516451f3e20487cf1b312ade6e3854723f514ae29890a30a552a8e3898e0a94c718dc8ac907506b52866653831c8cfb128c70e40078bf619f41e78373000e3b2a4f7ccfd156d033628280cc93a70ddc1ba8c02939f16cc80d45a99c0a38742d449c98a2613824e1c4e313470dfc289499fa1be47ba4c8c5891c5526160ac82b6930301fc95f497f95b60acc9538a0092ef220c55a8fbd12c1255e22185a89297107c6548e5a8bff17fc7ff42b988123e6a0e7c1cf057120a62a68828927b066453748298b66315a250c5591ef21bf4367815906223ddc2798829094124d6417882d085620da495cde122b241d46b949299e721662493c4090686469a48fc2f9185d247621184511bde3d9a48acf610e21240652b841f148d23b644a8973010e29fa1afd0ad06bd23ae3898d2e91ab38946a248cb85f239ea461c8eb010e20d2460d0a500c520a613c8828917f13c494348bd840a36944378dc7054a410445dc0a901b121a619e8d4318f90b46102829304c60b42103caa30b35049e103886880b30164431411d840e053c08e8e27024d016688680ab00b122e64bc84bd12ed22de522894514be37b443648ad872a06f2451c2051b4915d62ba83a11901228631b8f1506c11d7e1da875e90df08141548da490d304dc86e48659a0e3422431cdb71d5e47dc88680f91e2d1b2e14f86cb1bfa3554167485b81863512429c33d18f920e61028f7290570e5463f4829827e08d23afc3051dd60d0490542b9857227ca2cec269082e20e2266c6610de5098604d8ea104c11176052894a886f04f408d8cee84c3098404d882907b20d0c7928349259a0e7c22e846f0ebe3634415843712951176130884501360404266857709aa0f64966839f1e4a0d0c2ce845d08b209a46db80a70a8215147798ce725410d261a4898a8ebf358c20b8c1f242245cc13484f906821d7a414c26107b20404266826109d233ec2bc86f70d4e214a2cecb0f1d810f9e6a8914a84c302c413083e68167167405943e781363a841f340b384d220a42a280b287cf0f9c422857f0dea310c27484ed15ba44ac5a882011fde23ca1f3c09b1d42026c20b92151c720eac42b83e722e63dc460f48578a9e0ecc7268343221a36dc05580d91d5e168c95543e7820213a4276915b225608041f388fd134623ca429c4ed11fa40f4474459d882e09a42ce8fbf105120e627c88388b3b02b42ce48458162023a341c40b210a3f1a047c261011d171e20b80471cd207a44228848857b011c15e457580c20cf414a8c7c89f302a406d416ba0221c5c0b54439887a43ba15ec26f1dc90a5619e837f1ae505ae13785b720220b4c16c8c5118a60714151816b10ae004c5f6923282d716dc62884b91b2d03be2e382d2811f026c750843907b2026c137843923920a5404784f9076a47d2047c85b0872026c8e4841704de15fc37b86f50c9e198477280db013215d40b5834f1b1a252c07c80a7079211bc27281731b1a13c42a783bf01824aac0478b511892411c4ee895701de27a20b5c5750136)) (q (ReplayFast.packedGroup 6 0x2edc00d8bb305be2d04006836f21ea17f434780071481006e5ac800d008a174400d4045879e3bc45da401b86aa2c92006cbbb000e2edc01a8b41001a2ed4015836d05c6006c0508bb9003e01b41928329164a283c5d98bbd02de05b45d78ba116b2008403980c5176201145df81b50a3e192476986310ace0c441e681f7022a38b428140c580da001c5db8035039a0e5437184330c8502868b68bba80372eec062800d176a2d04507801b1772039405080c316d603e40428007176e110422483e107161b8406b83e681cb0f640ba40a18036007c5928bb900da03145078007176e00345da82e306da00ac01a80a116d603e4072838b177e04945d7816f0de22ef48a58681073504960da8f5681cb00dc0368007176e0b8c1b6802b006a110c03183e1035a4792050cbb916822d640398007176e0db4015835901ca028406b8045176221746768ee7175902868a5867f0c12021405040e581322ee40038bb705c600d484a80db04de09a40728bbf01ae34140d681bb024a2eb2072c045176208d404287c281af001c5db82e3005600d45df86f121ee2eba00fcb410192007a00dc0c516b2001c5db800d176a0db45a0837d06aa2c9403280c90bca006c04c80d70e4503160038bb7001a2ed4171836d01ca0c5c0ed82ab018a01ac5d792190de10316155837d000e2edc0068bb506da0b8c0ed80c50c3a17f45a0802b006a283c6a481ad16b201cc0498315006e018c6ac80f917622dac1418d16862b0aac1be8b41000e2edc0068bb506da2d6459283610192179420b872300350aae0038bb7001a2ed41b682e303b6031434d80e5062e00ac01a8bb900da44dc508848b035a13dc5df838b010a144a0edc00708b235f2072c007176e00345da82e306da19fc340869d018a113422c8bed177103163478007176e0ce41f08085088101a650a8440801b38141c3831d001a3c4c00383ab14be0f7c2b5835b0b123fea006c38708b20e82003c007164a2e345a080c9003e0de40ed4007862a2d045c6800d16d60394018834b000e0d345dc8069176600f415581ad00c603ec0628bb085570c941b482dd005601b4011868d0bd219dc959400d86960d4457c800d01a6164c22d8a64801b001c01e834b01f2018c1fc8ed724f6341c00682ab08950d2e1a68bb900d22ecc1928369171a01b45dd844f07321a74340834a800f0d345dc806917660c941b48b8d00da0e0c5dd844f07321a640038b5886972bdc8ed43158c6e2ed2062c1c1149606e204fcecb079e18143428d6080d32d041a78b250696007c0648b8c808701d40618d5f085100fe1068dc71a0d007e5dc8b41171a2d6400f8bb506d200fc5db804301ce319a021c03d177201a4226844f17760e0c5328b6b0037009c5a0801b0086031404f81ad07a62ec201fc36900d2006c1718ee30085007e00f8b8d16b2039c5dc8b411e262eec2278c66803f2ee45d9801f0bbe19d401f832506ce2ed201fcbb917662d0400d803f062a2ed431b835c862b007c2f18679062a0b74959431586d20c9418a45e596820e3c5ac80e70ba23b0c63385df089a19d46de86e118ba2ed22e8cb4121ea27642fe41db96820d340ed8b250bca019406486210ba20e8230dd0f516b117462268459021203ac5dd41db96820d347618b24839b2d0411e82c1164a04341a78a530c3505d65dc8ae902de2ebc037816d14be2ed41b4844d12422bdc5dd8afb149e05d4245830705b60e64630831682eb11346918bb102ea073478b843b0a2505d65d7806f17420da40158bad0226062c1cc803303661a6c35086991a1a1744346817504fe076a527cbaf149e2ee257dcbaf17720e2c5274ae994be2ba45da4af7879e2d62574cbb9177a0c1c1738bb707ba11345c6806d06520da452d848b073231848a54a5f8e0618dc6be439b8f921a745f181ad00c60e2c1cd8bbe86cf18dc1b34a5d89d2212218ac069062a010a1b3c367176d21765d78b8d17620b3c42e4a53976e00d42194a4f977e147c424439b86d60e6a525c4db177d290619b8bb694233524507c0e716b127ae1b7833693b31784761491f872a247a4cbc54d0b663a1a17ac0ad03020bd20d4c0b1129903760f88275035205cc126809901b90eee0ac8708815702ac1dd910c930f3cf44bc4927874e021c67448c388264a9217acddb05e922e678390c709c522de1d98926884f109c32048b384da36940c0905916660972458cc151a4e2d8a3a0c98704c2430206fc3a718821bdc35386b901be31d2377c4eb114e24e462087010ce616f449281590dde146415b86cb84f20a0436546ef89d6229c1618d3f04f21b2e451892e8b7b460c62245578846283c2ff450f88461bbc7e8407f8a8a151c03f449992da13a44ba4439917225c21fbc3c9060d0b362ab902d1cfd090e4bd80b109d225ca05fc1e70d9609bc0b78163116638a405f838b0e8222c42878b691aaa27ac2a0908f088102fe05881e703d2090c0b7816311663fb40b4826f017e27ac16982350b76296c60791750b7a2ea205fc16f116605a43658fed116e058c461899704de105c16680bf202230a412a91cd14b6164c5898ae9162a2bb457b8afb15fe2c64171849900e600846f340bf859a017c20b81e7017e0fdc21c833b1a2645a488e83de932f079c0f486cb118602a463e48c384de35d245bce2904de355407d80f905a6) (ReplayFast.packedGroup 6 0x264c26a8975128a05640bc895a81270f644b4400b81ca13a404980df001602c40dc892480170394005916f09d2056406f829320c20424562826b12ce27e476780a102910426072800b02b2418414984e90afe1bdc3308109153e27b408685552559043620c89ef1b6e10241a1854509ca100477c81730132368c4ac410981ca002c0ac906109d215fc37b86a701be35ac63a82f91df2042421189ef257623b2084c0e51df2056427485ff1d4223b206fc0e5001609b404984e914ce405c4ce928d14fe41840868a76801713a400580b1129a039404981cd02b2299c2ac812510de27842bd86f70cc2193c696812901ba21c437f86c9142e1f6c1578f5514ed002e27480e5012602c40e68159024a04242bf800b0dee24e450e8661010e21bc2ac886113a2397c040c12901b9002e27480e50162002c7509178801713a40728093016207340ac81250ab215ec37b86a70016020402380df03750206274886f125e1dec0ac85590af61bfc364883d010232d41578966810313a441e80810eee1de40ac85590af61bdc3538c7500461bd464486b9074a15c42bb8419022a04d40ed896d1d023d642da89772216259a0edc4e903b60b74188902483b715640ac857b0dee1ba40f686fd0d9e3b6c24d813f0a32436c11f413580460b842e285cf204a174c2fe831103b5045627481f90dd211ac861896c801713a40728093016207340ac85590af61bdc3538c7500461bd464483a5024a3cfc0418ea10e5e1cb443781351cbe19a408a82e100161734812846d18d60c4466081db98a60f52092c4e90162024c0728125039b24944ce81b9934a3cfc750884a824b03942748125142e29fc04f82791146474a092c15909d202c407281cd024a23b469986f70d4e45e43778f4510c2027c13c8281114604d2092c15909d202c4084cf750211024e05881cd044e04942ad80e509d215f437b87010c9e198435386b90ce607dc2de81b9012620f44a6895919860e9490f81db04ce060482c822f1c2209e47a9422f9c362584133883d248e030c207860d07da14e419a91fa8127156c2be87010ce603942748eb51a6204a4132813504f6024c16141f789d244f20edc92f026a3eba0e6cea101c906ee4ac8961119631d2092c12501ca13a405882bd0cf606e64b988ed1d6905d60438888824b03942748125016241840ba8967035b29dc694888882eb13a42ab8a6712b205ae7de887a829313a443d810d111104d64f0808710a904962ca80e5044e171a084cd6b12b1039627484eb0eb21d5c47280b1114e0394418810911e20e9409288b502d63f546988eb51222045404480830bb204d41708d7a824b13ac27481591f9a003c4888903021b108c2ff410989d613a405888a711ca1d5c3ac8109116a23c42ad84e909d633741d2808901063f542be8d31022a1bdc09a86a70c460f0417085c0821313ac27488d30aee0f7c27584e90eb61f144788109055e2442084c4e909d6027c25082790502242c7878c2481cb13ac27480b11b89035e1d3917e818b0e8c6db40a1a2ce32dc09486f70cc2037204fc1591a661c043398fa91309024e2918519056e075c275855b03de461c75b857b00421bdc37e86f50c4e193c33086cf0cae091c80e822f0462046403981350c4617ec31590f50292024c2e088190eb209943d24093862611a424d404f802e04f2024d07f087101161408984803f102c17a401b850e3a92006c4351c12074c7824007971a001c0138b58800f003400d8bb9089e01b40038bb706de03ac01a801f0bda175467b801b17722d640228517177d007e5ac801b003e2c940068bb9089e01b40758b41009e2ebc04980a1177e01142fe8cf70c4a187c08480c11a0e3b9c0248189175a2e840898706808b2d0403980451766027c00640a1835a006c00f8b25008a2ecc57c81c103762ec45d6819b06b20b2c0f54093968201cc0228bb3003600345dc844f00da001c5db836f01d60e7434e86a10d3e33dc36e862101263b2c0868227176a0afc1418d9120ea2ec41c48c1b09162efc2ca84fe809f2d0403980451766003400d8bb9089e01b40038bb706de03ac01a8ffd177e013c1ce869d19ee027e76582e51769013e5a08073008a2ecc006801b1772113c03680eb0a4e075c5de810d1dde187c5da8cf71d95011600d800d1772113c0368007176e0dbc075803516820b7c022832b064a2ef45da816f16b22ebc0138ffd0cfa2efa022c0b100460be403683990d3a1a7c33c8621060204240438d7d1281006e00680eb1682006c0228b251d86319c2f1841b19ee186a022c045001a03ac0038bb7168202845da804f17c633dc04f40a18142031200dc0c5000e2edc00d8bb305be2d04006836f01ca2c940508bb523c6035a050c00715f20282072c2df1d86413c19c40a198b60bbc00a837b06ae3b442c580d30141035e0228007176e00341b780eb006a00ac0278d48818b001c5db801b17660b7c0068b4116d60f94890860f0d2e383a050d05f1b66341a04fcaf70c35013e00d8bb3000e2edc006836f168201ac5d7816f16b22ef40398327013d011602280a1176a316c0d6837b0022018c00b8007176e2be40278b6b0bca03dc5928bb1036606e40e08baf1dce48d45df8ec12431013e0068b59009e001c5db801b17660b7c5a080c30bce1a4c70740a195ee0032022cb59000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40443d544bd89f2145c2bf815d0f061fe401880351b72107c35f86bd0cce1c4478c87ab05261e542b090e90b2e09e4278813b097915fe058857e8b57372478c457f87b615fc3ba87e50f7e1f541d285ab20221e8478c86630d523f5c3f945ab87b61f543df87e50b761fec7b086650e223c6469787a104f229b22bfc3db0b761534018802f0a761afc30c86670b563c642bf85af0fa6033c74387268b5f16ec1ed853b0d7e199c78c857f2022098c01885af0fc637d482445af875216ec1ed853b0d7e199c78c857f0c321aec3548031005e033c2a685af1d0e1c822d7cfd71d0e1cba2d5c53b0d761aa43b9876f0ee20ea47eb87788aff14ec35d86a90f3a1e6c1d38fd70f4914ee01880351a5630cc3e9451789f2201c3f887e7075200c401a80b107da07dc35f86671e3249d480888090fce00c401a83ef0d761aa41ed87c114ee3d0c3ff44f989ee13e42048e6a8a0f0f6c53b44f989f213a415c850389d61d6227cc5bb0a9a1e9c05884f909ff0f6c3ef44f9806200bc3bf8f19220e19946d6873289ef2054274881e898302c43c144bd8ec213b440a448d89d61dfa244c4ed0e5d120e856846d83023f8c55b8fa309c5116e6cd8c3301320cd455b417f82fe1a0a189cd3308461bd46448fff0e1207042aa90ff0626426432e844b86161a5221cc06110a510d66cf871888672f5c5f382c117250fe6573859282b70c84191801702b50fde55f84e9158d0f9e44c808715050f4e492808710950f3654e897f1569037652e80dc873f12f42608848873b15c41338ff705523fd465c80f91e2e16aa1cdc0b105050e6605881f6870f41942648ed486fb128c69b8fc4837734b493a41b989d2288205ec4e9017a0df40dc823f08de03741ca850f09e206ea0dcc34b07b613a455880dd14f20e540dc437d817a15340608595089a10241a1837d0f9e15142a3853f1b6e318c1ed89ca86fb0d0c204854d08de08fc2b588630a920ecc1d089ca817b0d2c2ab8ad308de02f42048343250e218c278853b0a8215241d989cb071e143a05ec5570846157c2ca844d08820df4386859b247213a413c80c104822ad44de809d0ae62e0c05e823886fb155c35c84e922162ad21a5c4e9069603721b3d105018619aa1b0c85b08a50d66297835782b215ea1a8c34300d236da1a5c39512390076081808719861abc33986190caa0b241628f69003a086a19dce51193d0ce611f8820863b156c810431585d20fda189c5591f610c0613484f885eb11dc41c40ed81da4542141c0df12f108fe28391ec8123159c048422f810e0e9c04e9033204647520bbc2810a5504060ac857e81fb056469940dd81fa283413589430202265406e8a5505a2275c0bb8a3f045e333c14187c4845f03f4506826b02ee316477e40dd8202265406e823f13ad03760bb8a570aaa04044ca81590af61bdc33080fd141a09ac4a19089199204a406e8efc82ef05dc080899514ae2124490855f07b629540ac857b0dea310c11783d9149908be52b8fff206213c49438a5082ef291c1ed8a5514ae15544248101132a05642bd86f518861bdc35c854f01fa28344909007075213c42798a51052611bc2b984131b1a18dc73c848302ed040617a82270202295407e8a0d04d6250c189830113ae08bc4358efd23aa1f1404e82838572291a117c0fd141a08bc113810114aa16ec2a68283149a441c4804283844e0404141431394ae0a244eb830181fa2834131822f044e040452a87c521420ae44808a4c845f03f4506826b1286295c2b0822f10d60bd451f91090c9a1f146219239195a165c81b89d685eb089c08083db14a908be07e8a0d04d6250c52b822f13ae48e4386864f0cc23c6c09480dd81ba1f12117c0fd141a089c0808a550b76153474340fd81fa29341178a57132a212449082e5850e15842118ea70a4a3aa207ec22f0202295407e884909d62374155c267214108be155822e81fb212452b89d7050203f4172809f14a90b961ee822f01fb275c4ca8a5718b221ac1728a5108de03f4523809d03b62482117c0b1045d0b9652b8849210e1c4c0588c7f128508be4a18a57109229343e282e513ae0a041178ea114aa21ac081903b07b63bf2172ca57040a386c4518dc7148e09e404c904912410aae3e282ab13ae08fc13390a114a90aae4248a570502027c141c3dd14a908fe4248205047e295c0ac85550af61bd46218279056e387c2788a5109d6445c46e423f9b4a1f12117ca570aaa056415b857b09e213cc37b8a510cc2238206bc6a70d72035a114c267138d07de0fb896883f30a7c7e741f789d2259a0edc2892091042657182811471029e2028e0c801b10d400680a7183100360068e3f0a19003621a800d258216d48d28e090b5e150489f8dff09c1003660c84350b6a00343858f050b5e071c084400d801a403c1cf90ea801b10142da8e3f04da164c29b800d24250736286863883773d8c775831c837336fc24441498526211209ac8c912360a0446c4125891a1a8a08ac5930a7a0962086ca3d159e040c44f41098a820cea072c9151fdd037e4b7895b0126253c62086f70d4e3d0c4a24093812625bc2768ea11151028605580d9212d024e049896f013602844b181590afe1bdc37f86b90d92256c42084532216040c4998293127502861d9854f0aee1e048ad809b1c3636dc1148dd51e26) (ReplayFast.packedGroup 6 0x340fb8da914ed092e0698031005e1f8c12586650c2e033c16b424b81a63c6416b41c381a6070c27b80310066367c3088d151e32092c13c827085e702c43b8427184e20b5e058878484e3367c30c86cd04b749bc79941c389ee014c0018031005e1c7c05881c30ed9034e00180d3046f1eec27487b881a7096c018803301a608dc6cf86111a2a374c70d87a684b700c401980d3046e367c3088d151ba613a470d87a4846f386c029825b01a507ae029827104ce07ac11b825b8e3a03943938667154508de01880331b3e184430c8d150d9a374c703879e83d713dc0298003006200bc38f876d0f32070e78c86650c2e048e06783db0f5d034e27b854d00a6000c018802f01a61c7c3da85b9080a36cc16b87990eda3c643328617019e0f5c3d740d39c3613dc06983dd24e9034e27b8053006200bc0198dd30cca185c069812300961cac0c7c0cf0a0d048e01880331ba6199c3899087101613dc1cc85b9080a0b5c3b9855f117e3caa069c6650c2e13dc06981230efe3c9c402412389ee014c018802f0e66201406783d70fbd03960298003006200cc38e8dd30e3d034e2dc880480a713dc00183dd00a50166143805880a70f6c0294059806200d46dc8c7321d1014e029854d00b21604743405982461204750805304d2153402c8279031e15142a384d9192e034c227873a81a70a1c0694059824601642408053132e00c407288090fe241243f340e5806203943ea87e320921f4a072c031006a03946958f5d0d761acc0e187970fde1f4420d856722060c9480641c380624124829878a81cb1e343fd87e501ca1efa0c7c05900a600c401a81c316fe13940c184df0a9a00b405280a904ae063c14a806283870d04029854d04d201640e1820b041a08da0e1c54b04b60bcc03e83bc8247070c2a68053040a15b41fa812300a60fec12a818309023a8401a81eb08872fa45ca82c117b10fee018803516fe070c2a68053040a15b41fac2f30246061411bc02d0031070e029812300b23a841348031006a00bc0548ff70882070c2a28b7f163e2e0c26d834d170e2e049678a750a3e2dda0e1c0a92509048e0298059040a09a47c1803500662f248638bcd006600d45e4802f164e0d341fd88090fe210ac3f340599852014e24080590ada014c1fa8ea1006a00cc0e18279179231345ca82370582048c8598bd8838700c401a8b7f006a00cc0e18f8d1791070e01a8be880b3014c1fa8ea1006a00cc15a805908861cfc3d68787050e2f443d381d917c2070c0f544439d420fd40698ea107ea110c02c444f89d61e4a221c0310066374c333871308861e3c705878a888700c40198dd30cce1c4c1bc87531fde1d2a1bcc4eb09da204202cc0310f321ef43da87891a4a199c389923b0f61014e018805908320de422180530f321e246928d3d2471014e750805908320de4221805307ea0ad47768031089e1e1c1438b7a889f00c40198dd3213a199c2b08713089e1e3a029c0310066014c39f444387ea016420c8ea10902110c25e44819d4213e2221cea109020de47508443189a0fd402c8eed0062124c336870d089e1e9c0ec82c304f23f3c5bb81232165113e705844e892700c4019866109d6374c3d3444387ea0164776844280b3124c0198059179912f601880330e861cfc3b2909d0abe1d2a249c3f51d42034c2498753083e0d0c3a744939d42120475083f501a6108c227c4eb0fd50fee5c78bca86f30fd475080d38eca13ac4114059889e3a8426d8c4d097a016406990b9101637845e140d381a6153406a920880b33a841fa84db097a0de42278f8d005e2cc459c8b350926146c28f8b371652070c85584d307f601647c4437986f20e8225ecea107ea120426084bd084613ac3a544bd89d61d92227c44f09b6113c1fa8ea1006200bc01984dd097a2c845c5834d17124b3c5bc851f10461eec3d3909d0abe1faa25ec44f09ba3a841fa8481097a130641184230fd512f627587651d5e107c3a7444f806200cc58e8b75069a2dcc7508481006200cc227448189021d4a227c44f16cd0fd67508031006612f426083f51f8a135c26d8b7516ce2c740188033069a4b3c5b98b6d089e1ed43a981d9100913e63a184eb0f750fd625e8ea109820fd4221c03100662dba1facf470ad2153426d8c9701f631a41fa8442898312f42b48ea10a9a130426d8fc5192e3f9c63444c189f200bc0198b26897b16cc2a684bd098200d40188b7e89f316cc2a684c181a603542c944bd805e00d459544938f76208c14087a6855b371c0c0820d04ba0ab40e6448d806200d401987b50fe249d453b8c951ba5111e07d844687d7199c47543179f4e1da20aec75909d62042029c73b0ac24272028c48d0e71000e001804b87ba13da001c031006a00bc27c85170afe1fe40ae87e11a561afc30c84c10f56000c05882990f06033c36b8734800713e428b857f104a1fb428b84f90afe13043d584bd006a00c43fc815d0fc234ac35c86c50d7e186435d86b30d520e9c15f804b0006014c028802f0466157c6498c7507d6114c87f9039064a3a443c180cf020e187c3408cf7062e1b7c2499054898300d401884f90a2e15fc3fc815d0fc234ac35f86671e32130225ec4f90a2e15fc3fc841b0fd9057628b84f90afe1fe401a815d18661fb20aec4f90a2e15fc25e882502ba1e0c35f86671e32)) (q (ReplayFast.packedGroup 6 0x2c4028802d000600c4017886f01fa0d5c2ac87ee805f00bc09480510062012c15f82650c7d00c6330804b006200cc01a83170ed500d6019802d0cc2000c78c8c3d0f0d00ce016866100060d5c2ac87731e321e7a017c033006a193c017403580a200b4327800310de03f41ab8c390f0900ce016800300661984327804b006200d2019c03306ad0146058802d00060144029875d0eb213242bd85590e95014e275877f02622042028c379005a193c00187391e3608541ac873a806b00d47d38f1901a900d63b58f1b0f0d00ce330864f006200cc297824d042a1daa017c00304c20452016c0b1005e00b4028402f805e00b402986f518861ae4309804b057e000c058803503ee10d400f877308b61dd201ac2670302012c00185771bd21dcc14187850ab2034c13c828711461da2017c0b10cc2063c0168123000500b601682110cc2039401686611e3213a43d3402d814e08440178033005a00d421b811b069e2c9a01ac0530c9e00b409482150a66029c6ea803480b30cf414a84de806b1ae4018803500b213b41f6874e805b00b402980cb014e153c0578017002a0ed4775834108ea0c1417b82d510ca12a449540cf800609843c840af814e014c01680af18760bd4001826102b902be029802d08260f2c0678185003202bc1a7804b006200d45bf825501523b9c22140af805a061400c8183006200d40178b2b163e0cf405740cf80a6104c1e580a7005e00cc593802d006200d4019834f16e2139406c80a91a0d032e1d59012814f012c02987010ce6193c016818120b2326413384130096060401a8033025208540f68dc71b4a097c13c82c303aa3a8494a820307960d3c5e44059806200d41f687f280a71984029805901961e7470d80a70fb1032e78c82f2814f016402987010ce61f5417986b90c9e00c401a823702523e1c10a405980a61c0433986b90c2600c401a802f006634ac0f580cb0162016405380cf03021ca40238b26819704a406580b10385032e70d83430cc2193c36980030422085406580e504c214c48458159036d07ae01a80310d7234ac0f587f3046e02c402c42378006012c10880a71d1209820f5c035005e0d0c70d80b10386032c0238b2a8387000c3bc812389d2037a029c15d024605742768053006a00c435c8d2b0e9e1984309802f1e32033c39f8c290e29063e05880e4824713b43a340d581621da2025c003046e0354422804b187a1e4206ac0030202012e11b86f70cc2012c06a40cb8cc2184c018802f1e32032a08ac7911e361de2072cf1f0ef1029e35c8661006200d402c80e51e32029a072c6b90cc21e7478c805881ab000c2bb881102921e9c78c839a814f34ac3d04059806200d402c404b8dee198411b80030096211405380e50b6e02c4136802d0ef23c643d28299157a060459191ab01aa0452072c6f7014e000c42286f51886198401687911032156c09187a5030203940698279008e0792069c5991c3e034a091c0310066093a072c72f0dee1ae43098031006a00bc0588779019e1f6418187ff1c3636e43f940d389e245dc40540cb819e1c72053c003108a140a02cc7711a561dd2025c23709d21bdc33080b10ef23c6414987a48007000c025805909f1014e05887388097029c02c805300961d4c6cf86190d9a040c3ae8f970e89029e27580b10efe012c402805309ee367c30a8c87014e086c04384fe814f014c6cf86170ce2040c436405380a60164244871480b313dc1ed804b0162029c0298003006200d401780590eea1db438c81f705e60e9c08180ca80b3039402584f700b2029c001812301a6063c0438cb10b561e82091c0e50096029c0018123031f1f5453b87af0a761adc6cf4123806200bc0678cb10c2a1e34643910881cb016427b80a700a600c401a87290e4a34ac35d86bf190e199c78c871d01a61c6c25b8f1a81a716cc1ce405989ee016406983dd1011034e02c804b014e034c072824b14ed03963f8800309ee00c401a802f077e34ac24686bf0c32033c64181f681a7039435e80d281cb029c0298729006200d41f7872681a7014c02c872b09ee199415580e480b3029c0298003006200d4019844d01a61c7c39b872903d636e420f80590d7e1c6c33380e5040a06046d288b91799034e00180a7006200d401780d30ff61ef408180cb07521fba069c0b1006200d40698d9f0c2232446dc80a70fee13a43f940d3814e13dc0018031006a00bc3b687b31b721afc30c8122814f034c05382d7014e13dc02980030162003438c876d04b607da053c1c309ee000c018802f073209c405385b3031e1e6413390fb0f5e033c0438f3a831f0e640c784f7014e096e6cf81030c32185c3668671058a09e412d418f89ee029c0068271073200c401783bd0ca6185c0c743bd801a442428340a784e20e6406984f700061ef41de80a710110ef66cf8615190e44241ed87e284e3070c06982711c361eb2053c1c301a61eb413380a709ed09c60e184f70a9a00342d9827124ea1e3c13383bd1b6509c627b83db0732070c00182710f321e746cf80870c2a1aa4661879e84e313dc2d98270877b3fdc1f98cb88733014c069873709ee16cc0e1871d04e315342048db28387014c0e180b10e32092c3928f190cc61aa40298031006632843938c75090e1cba125c3db09ed070e27b83db038600c4017824b0162) (ReplayFast.packedGroup 6 0x10de9218846855b082c71141cd84d2073455b803d0559073601c80a9014a07320f3c1e724290cee19d88e9070f13b453d433b89d22332157c50b10a50a8e02580ce854329dc81e8aac83cf079c15082af02b215dc15142af80ae079c15082af0b6a104462a81390aee135458742af80ae04e45e242a384ea38d42da82a3161e315a151cdfd0b6a135428888c085430a8c00582af0162037c02b82a104c227fc48689bb1462110c68842af80ae02c406f82a1097611ec6108261070e24342298a308547079c79290770a7a14e4833850d0b390a8679282ae850b11ac234824b8c52092a0f3cf25055e026c0588577089105ae0b5843b02d615a4058800b050505ae29b81e70546015c14285b5001a15c42a984370312315c150809b02d6119c510898f06762182233c09b18823cfc37a884b10aa002c2778657191e346493090f882d7026c0b544378a6e079c1518057050a16d42b8856f04c210dc47889a5143a119c43d80871d72002c83944679d0e27b4229cd310887064c6474437854615c41308437001626ea21bc2a3050a14dc2b881e70aa616d4130844318821c0433986f50cae1bdc3308d31086e114c7438c2508b7323c8688dcb21f1114e15185710ad209840588449801648fa221c05711a613ac51842a38ad24a442b482850ade2b4c0428c5f14b60a8c0f3840f14c614dc915831124ee021c5a942a38ad23cba142c4430ad215bc1518ad303ce00345398571134229ac058895114fa118c142864d1f85110e058856903ce00341518a910aa625442b889a103de29cc53e856f15a6118c36a86630b6a14dc15089e5087e21dc04e8fa720c249a221fc41118a90a8e2b8805704c202c44a6899d24d2154c2be8d311d6a1bdc38086610ce60a8c4f082a11c790a8e90f90d110e23a8447241e78ae215bc2a981e700ae098421f8a7724d215f437b86f50dfe193c35c86570d92110c4ce8a7914ce327c78d8021054629bc20d84531a8a0a141d486b10086125c87c444383ce10fc2b88261035110fe2b881e704c202c42b48553087e110c1d3857d0dee1bfc35386b90d920f0417c8ac1153644ec91f444385462aca21fc00b03cf0a8c0f342a18a7e150c15041e783ce15a421d856f15a615c456589c5154a2b5c55d81ef08c61c1442441e78ad246642b48f2d0ad24a442b484e9158615a42748ab5087615a42b78ad30ae202c40f384530cf63a841f841e78d8a1b0c35380d71e8a079a21dc569016245ea151c53f0a823abc2d18db6854336942d28da68533309c2528f0c83cf224c421887f14b2213a07cc05f097102de0b782ce80af16dc0f3826f082e3d3c0f380b7082e09bc02b805f22ae03e406d40b783ce16dc05b829913bd02de0f384170b6e09bc2c9853718a210ec15082a3016e1c5c2db850d0972255a21dc10f03cd0a860f384111cc609bc2db82a100be10ec7a791568543079c2db89df1cc60a847798fa121610a8e7e681e78cf6079c2248845088615dc52d82a3112202c406f8ecf178d0a8e0f383d90015079e05883f508862f140f341f589d6023a0f3c57707be1124042844303ea16dc21f845b0826153c0f38e8310d20e84151445b908a1f2a0fac449108a07d43e5444f89d62b020fac43f08862f1422480b1010a07d474e83f50547211480085790dee193c7d78c0f1a0e0e54253889083eb1124422844320022f142bc86ff0d920e3c22b82cf016e11244228443200202c45e28e9d0af21bdc330864f04f207d41518c2506ce340c0c9883088930a4c224829f0ae2262c84f82388893003c7868011006e00f490c835d238a0c1a221c339087f10fc33d9011183d10fe2bb84d483eb24944b0883d125e07d404e8d20854734b46988982816f02dc01c803b240902de05b9011087a10fc6aa83430b6e37ac16782a10b4e31f205bc5b72022110c2d682a3016d110e2a08db6819b15bc066443781123ad221ac1ef1ca509f613e81c280b7015c02d8448858f03d416341bb837607da202c09d11a90c5e7c28f2106ee0a1c0f786730caa176c16182c51e3631dc03580eb062d0cee043833a87f72a642748aa087eb456c1f9c8a709d6037a1f6c7510ea90fae29c919a8007000c67f43d7800612fa1bac00306e90ef60018466876b000c2e5439d80063f7a1ccc00323d10de6001905083bf000c0ef4079800601e21acc0030c650d5e00186308683000c826431780063aaa181c0030ba90bd600185f085e7000c32442d780063882163c00319e9015600180548557000c2e24295800617ca138c0030bdd096e001868c849f000c2f6424b8006173a11bc0030b91080e00186ec83d7000c37540978006025a0e1c00319c506de8bb8ad2831f306c8fe418387d6340a0aecff32215046e2ca801c822b395c88440fd95660076274801d07ba2ab200ec4e9198e02c44b180e507b629c427688fd1052221400e8a8e81cb13a407284ed11f903962748a23198e02c44b1916f136207bc05383db14e20bfc7fc8ab908c6159483886da81ab3ef453840d394de3ef444140cf91fa13b455940af853222ca053c085198d014e27488fa80a313ac47f404b89d213ac47d403589da2582019c0b109d22582018c03117be149c60840318a3614745ed402f9b4a060413c82c7225d00b605d805d00be2722001c003005a1bdc080802d0dee000c61e80ce805b))) (q (q (ReplayFast.packedGroup 6 0x5e466342039c923c3414f841909e20b3c0ea852882f3012416884e9033a05e436288830d4e193c04390f3198627a20bcc3dd0b2a03741ca84e913de1142069c9f7110a29c49258ab2809301240bc928302f2026c06941d18aae2a32069c0b112c2015c66380d3151a155c1ec8aaa82f3012455d809b156501261ee8048822b13a44d7404981ba0afc05883db009204544a4895512c60e544b0913501c904560bc819d03a22a3c4d881151109074606e804902f20e540e88a8d110622b428780bd09d609e427889f5027623ea0e8c179151a331c8088179033a220c4cc89f4833b0f6c537417987b6416c06e82ff09d222147a581ef136101261ed80b103ee22044d68a77022a2a2a00dc0b1044e026c00d8a1d10c2156c49c8d2924d201245138c411d6a1bdc37f86b90d920d8406e8a21076636dc20c81398cba28c2024c2270036026c43089391a520f64934402388ee004c0c2820b055a47dc7d9401b8046122c2bb84d5044e008c00d8e1503ce02c409c809b0092256209cc55b044e026c011801b1c2a15ec37b86611a223ae40948139153621ec8a489ed04ca276a09cc01b004638540f380498756122c06e832102f1006e00d80230916156c2bb8ae10af61bdc058801b044e026c4b98049112a008c245855b0c9e198478d81290c7e43045018adf06ce36c2024c2270136006c4c440238036089c04d813913120624113809b003604e40248bc50f9202c40d28022833702c44b94139809212ec19c8bc48093006c113809b0ab615ec37b86610092344475c81290272223c56a914913fa09945b24139844e156c04d857b0dee1ae4330819b03ce45cc7ac921102e60cd461b819d13ea30944f68139186649d20cec01722e615bc6b1846f0196061461d854a8337089c68881291d72156c04d857b0dee198400d88952292280c31f89888093089c00d80b1013625cc41e896d0092110c0fb404982720fca00dc55b050e006c0cd857b056e1c246d886f50e020ddc07586570ce60b0c28c81b500d601220cdc19b20d636bc337419b80360a1c61e8c4519ae3e4c37a851d036a03ac1bb806b0cae012628086c10dba0a5417a80290455006e24582870ab615dc058819b003641ac33786f90cb634cc247901d0091066e05882871eee156c06e84c7056e1c246d884fd09f603ac0358227013615dc40782830386065c68840e181c2099c89340e18aaa263c27588b50302371c12e854704f2369c27882b70a463a92027c595218215dc14189ff2056013c2bb8a31050637944ff404f937628c470a855515a211bc0278c8f02e613842788f7b23ae181a027c5551d4a334432f8ea706ee044c32040258aaa130c29185151d4a364c49c898f13a21c340f786610c0e1b641234023a18225cc56c8a35137e280c26185230cbe0b0c36c866f0cb6407200bc04f01c200948b680231fa6005c2a6854f14b62c645768b03162e06d41b580270a3e01bc57980e718e20c0a012c02501c3008c1bd404f8336013c01185390a6e15345878a5b095e12c40af80e08337153426a848b02da008c00b816715ea2c445758b0d1602001c1bb80f5073a2bc2027c58d0b0e15342a7845f07bd009601185370a9a059c1f540238336153c0118b0b01ba00941958329160a1c0c5834025802e2c040118b0b00de153458784d502ce05b424584a3000e2bd458381b102220da41018af101ce2baa011c01716021534011816d004a135457a8b0702ce122c003918d231e2b9414b8635069a0b743428b0906da116423583188047153c2c6837f1c8a113429c85370b1e161c2a68b0f14b6008c5828297230a12d40e8806301c60fe46338af0804715345878a5b0916037400b858d0b1e161c2a88327160e12ac003817107f2008c62d88a115d60b6c027819d00e6379c57e42bb8b4e074c22341fd87a626720e3cf1b137903862a68a5b095614e40e3854d14b6055c06e80170b1a163c0d580e103fa245c1308cd283fb153c00b858f0356153406e8551086213b4267923e838f0d3426f40fb81f60aea0cdc54d0a9e0f7a012c54d23cd005e246848120060b6c1c48d911c3a122c31b8163038e11ec2c685370a7a163c2c3816900c611a400b9219211622840cd8d65124600340fe8b05000e2bf457a8aef07f200948a644699616123424083891b22122423480dc8903058c24484bb0a7214dc2a68480891b12342a68a5b091112360b78fd306f718dc6d54297960a0d54572401782c605bc23d85390a6e163c62d863706f6456400b84b1038e35c490c90692572359414b90b2891305bc587435fa46e20741af4481896a296a23dc54f0b1a3912235cb0d079e2baa234c32b160910c62a69290834f05ec85a81a681230a1c32c866d0e1a31dc04882c31e423e140df806b08620ed2213c6371b1211bc77f43d78aaa040437a8c430dee193c0ac8d2d1a9a3dfc02283d7025a109a124c3a7083e0922233c2810de5114e75e8316812f03d41e78096866313a415cc2b9010a29ea15cc1e707ba29f2042ca77010a13ac47281e714fa0ae49348a67072a30b426984bb14f20c4441488710206115c363868906610ae62dd854d09d613a415c88e518ae21c215cd01114ee0214274839509d6278453388e5057224f2224c1010dee193c1fa8d2d1849110e0818e4b0b623a7a091c0b1024510ee4ce83d31ee9) (ReplayFast.packedGroup 6 0x2fe65b90b6811f005c642404d817e0f6404780bf07661024062804d00ae10741a880e980c221a205fc105017e156c422804d0afa1bdc327800b14f6442444840bf84d62114026843b0209023e1358845009a0414047843b01ba015c4228105011e013405f91d10aaa045400e841f0cba07bc4cd857d19b2335c1c883970dee1bd437f828f05221a9c35c86570d9208c41388cf1218a29ea05fc017081e0134422808f00ae007413580c5020a26ac05f88ed03fa34c42be86f70dea3fac3278661188610dc692915d247202740c98934811f0f6404740bf908a15dc75a81f51169023e02680c5020a09ac06e884500ae27bc4d5801d011e3ad42be821d0dee1bfc32e86b90d9222441b08a9a809b0414422805704d60afc06e80c104de105c07483bf07b2036c04c80bf003a27bc220808f16be2e646988eb5004201cc04685f70bfa187487a8d9b0099023e42280570aee26fc04789a5136a133c18940bf8e9a0f640598dd5069e36d405f91af059d03a6062884500ae262400b884501ba155407484cf14f615f464286ff15823d8454d40e9802e105c13780c51a661bdc35c8c85043a0cec085801d01660d241838574818b07a44c880e904da07a472782bd20c2041402b826b01ba03140c090590dce0c1c030823f067a270c1ad40c58aee015c422826d022a046c4df808f133a0f4c2aa84cf072a19744a58e310832031400e411b9a623ad48e88cb702521bdc0d1864f0cc205cc8ae8436822b21140d689b481d309b40f48e4f00ae2114830810501ba03a44da8ac51582133c6998d110dea04a47748c4324ea48e408a89ee81d3104c06e8179023603a400e411b882605e42aa80dd04da07a47278577108a09ac1d9811b011e467c32e417981ba0af402b8845020a26fc44a855b03de15f47328d310dee1bfc09486b90d923d0454f8361003a0ecc6ea8ad9069e44cc32e411b996e1bd462184f50756046c0fd89ec823734bc2ab827902fa27fa074ccb70dfe1b2437a8c430aaa0624422841f1bba266c0cf8eb10b3601b41c881c101d2203c12d84ee822b13d40fd9274820b09ac06e810520c221144b789250ab6015c4b981f70cba108c4ac410584d6211407ec8a709d625ba072c1a5253e369c0d38512819f131406e408583de0a1c7ce8f751c763e4c6228cd7010604141bb82c6809707c4042401d8096033c750801c80970074750804a81ab055c7848acc814f09a41028a6104b2402c8894053814a018a017c4f109e606da00ec02f25020f7400e403585fe0372017c0a7005e00d4080805303ce331c93190cd0dee0354274804b01a6290c4fa40d595662914538403582b2029c029803510be3b3c93440d38dea1c0462186731f52364a053c0b112c202c445740858e0219cc37b8661214e34fc6a7909080a70f6400e40519dd2099c13281810c7e3ed4876403380d6070a017c0350036014a00ec03501620074069802f1446258c44287f513ee040c0198abb019e2acc0c4809b02021bfc38090cd151e1b2433980a71a6a115c65282c9084a10841cb827c806702c44b189f7006a288c442810301fa40ec043811a805f00d40dc802f006501261408c471492146476c402f803a034c028810309d200bc66380a7072a3d3455a84570d8a193c4fa90f307b60ae2012c0251a6500be08189f5194e2a3200ec01d155600742748aac803b03540248035016200bc49b8963003a0a1c06e88ad12a90076058801d12c100be93180d5009200d40178cc7003a03f40728103022a193c88483db010900be2ca80d524c600d40178a2113de4552017c1790b2a03540f79263005e00d408182870ca213a427681290c7e23f20bcc03522d503960728a20822b19b436281150589046e1ed8a70822b09e41438cc7014e03f479983950ec5035601781151361012601a802f009226c400d8aba809301244d98053813626ba024c03500364a0a017c049005e01462748882809300bc01a81b9005e3804024802f09d6014c00b91bd04ce040c6638205006a228c6e3818104f20a941538d6d0df630fc274801513262ac2017c0cf040a09cc0248cc71572157401a8a23155a22141028a75005d0126024859500a203f455d405180920144557811b1555014602480d5055205e408181d1114601420e8c595014e0e54154811b1e66106422a86cd0ce63b1c43788fa82f3221c08d888281ab00d4512811b14410126024886f0092033c2ca80a702021bfc364803509d6234447c8f99105d01261518017006a15dc08085bf24c61c0410280b11b66012406f841301a9012601a84e9144239f45554035806a05e48d4800f0091067600b922082f3005c0bc840f18d905e601a80d39c022ab201ac179089a034c940805714ea0124069928102b2015c6638c49077607040ce8035031205e408086ff0d921bdc33085550162258c4fb88850fea07c46649089051a3f7463d90a9018601b493f824c833b0a4c024403580920a4c0bc80b1006a23f402480d32502040437f86c90dee198402b8cc702b213b44fa8883151a07c466490891ba2030c0c9824c806b00d4452417981a64a0402b8cc709d20742069c0490162309c16884bb07ba0374069883b125a07dc4aa8963040602f466340d387b6037402482d101a60f7402482d109d206740bc888124ea2664545417981ba012461384bb0406)) (q (ReplayFast.packedGroup 6 0xcd46d384611425013e1d48fd104661c3404c86b922222ada017c1f52522003456d804f11260454017801c809f003408a8adb153a47642af804f121e02bc2cd87130ce60b0c0ec8ad6815f00341058ada809f003456d820b001a2b6c54e855f022a47642cd870d0e26193c33982c303aa013c40b8ee9025222f40e3404f801a045415f8adb14020acc0f88a9d23b2157c751859b03aa1c34389864f0cc231fc6969091112604a40b9818b256a243a006c04f0b6a003405f84e6801b013c006801d0b6a224c065816b015e2802065c3d9009d02be0ce9290809f02bc56180cb009e0fc406880dd15ae0e5422b86c70d122a747ac8ad314b6247c6ea40d1809e224c058897114fa021c9488e1b153a446c50040cb821e078c00e80af158602c44b8889307e2032c53e8087153a034411140cb821e007454e8893015e2b0c5198817083632d43669291019639f2087c01d015e2b0c500820f11260fc42028a9c815f4a44057810e82d702c40b58970821f065c0588971140209b42db801d021e224c6b7816b94fa05ac1174115841a0afc56d804f14020acc54e811515860fc465341158abe013c44980b112e231fc389859b083207f46468099022907f6027889312e231fc38981f107460ecc29a8a7d21e6193468a852a822b07f41ec8a7c809f102c027858b1bf24a42027c04f0229083e7509290841b386c948420ba5220afc2ca820d0565080e2df8094807f22ec8fd402f857e0f8406082031402099c56b8817030200bc82c820d041607540d19295249a00fc04c82331539083613c8287114626f2105cea50abe2a72101c59504820f3444941fd810e47520fac0b112e1078e0e684e683a32fe45fa83e516f906e627682b8836f22a404388e8827315a40589043203604e20d6c04703024a5445e905903c6404c11441a7834e287a040c0811a59069e2748a1c802f005c21f41a1802e083a0cbc017075905fe00b82d482fb005c1784179802e31520a2c0170341050e00b89808273005c50c411d802e0472097c0171325046e00b92be8233005c10f4117802e272a08ac0171d35042e00b922a820b005c16540f5802e4112076c01704a1038600b914081af005c63440c5802e453a05fc01718ad02ce00b8d52812b005c7434085802e3bd203cc01718dd01de00b859280ab005c2a5404f84ea4a42026c73d13dd010e4a988791f1e279a019c4090039007e130804d003e2874026801f131e156c06e8085144e15f437a86fd0d16006c0198043003a02cc6ea89d105f213d451a8f59145e131c90d8a308087106c09c401f80660f6400f80dd22623a844da884b02063d344dd401f809a037400d855b0182010c00f827b0afa323c60e8f950dee1bd4380802701ce198432b8673228e43e416180770362045c930806b0c7618f468d8cf719e203b404a8055061e3bea00fc043010a013400f80dd0036013c75088c4809f0734059890311e2243400e84cf1055010e2ad804d01620214019857d0e0219cc37b86610c9e007c06e8043048209ec86880d71fca024a021c01b0312113c1df8043003a396442b4043831213ac1fa8a9b1d6a34c40978dfb0086366a00fc01f1312013c0588085018a02fc37a87011886195c03c40c5850e07dc7ce8958810b0f64019404fa262007e02680b10066007c00d884b124a26fc0278983219a32da027c01b134a005c133801b137e310437b86f50d72310c04289b5081a164c4dd846d01c20cd404c8e1b07de007200fc04d016200cc06e841504ea02fc37b86f50cc2310c644804f124a26fc4d284671306007c00e9099200e3e044dc40859a5e277413c90352181013e019804d01ba0214267804f003e2b641438cd707b227ba027c0dd010a133c02680b1009e3c8a042c033135609d420a804d016215ec37b86f51886031404280f5020a25cc2668a02820b32b415b8419085613c40bf801c81eb256426689ec810b15ec37a8c43003e007407a8973010a256207acd111936175a062c033009a360c13c90c11b4a1524105820d0906457a042c42b195900ce02680dd016200cc00d904a8067079c01992690f6e263c49c8a3503de02fc75a86f70dea020c044864f0d4e195c06290c1203a335c6238e3b0232106407a8084818b02fc37b80c515b9021627880851dbe10ac17d8002810b4ac400e40338182079c0198777124a25cc1438c3d1c22335c62386f50e0203ac1bb8c430ce641ac03581b5076a3fbc4ac403383ce00cc04280bf0dee1bd43808c430cae44c435c86a70482079c2ad81ef1d6a34c4118802100f229fc4888083025630a400e83a71dbe0bec11b81970c161a446a384291a5627ac1f440799d6a34c401081ef0ab608c43398f93188a0a1c66b8e3b062e41ac63b8377036a03ac24a814300d6093c03c8fd481af133c80f4085806603040f390c1017e1bdc37a87010c9e198432b86731fca3ebc0108213010a26fc7858982810b0b14161806b03ce156c18e901d0462039c0d8845b13c2280c0428c4519ae0ddc1da403383ce062413a8033218202fc37b86f50e02193c3308c430cae19cc7f282c3025207540d181731a06260c3d18a03062e114c80e8cd7028a0ef2019c18903ce02fc37b86f50e02310c32b8673018a26743eb8a7f03de373c18b906b1f0a3e4c790845318ee03d40a284fb0065031600f80d70039) (ReplayFast.packedGroup 6 0x28401790f1003a0a34145819f083e266c4868ad111c60e5c095830d07620d5a009c045003a003c00f81010dee002c33080b1116e0fd4612801300590116007801b00ae0374024800f003e040437b80b10cc2002c00484eb012601140c98c251f1e2242024c009043a01c40cf890c808b003c00f80b10891009600d800b082638e200dc3d90015003e00f8ea1024e006c83081010dee1984005802d001e49d200dd0610016015c058800912b2066c0fb85570125003e02b800913da280c2ab89fe8017002c750800e8017009400f80090036002c448401b82b23b3c00d40258012002c53d400f8676007c024800f004a006c02780890106040437b864f03ce002406e8045146a234c4e88d2d0256069c2aa80090f6e040437e868b0dea056411383a50cd2022c5178157000e052c31682ab05c20c2c197408b801212845184045804a309400d81e700e2040437b864f1a5a1c0433981591a7e01147bf8d3900d614646c24025804a012413491bf02021bdc35384111852036c00e80a9074e036405383c105f20162027c1010dee193c794801a8093007c0f380091312040437f86c90dee1ae435381e70012009410e802f0492012413c801d015e13c42ee800b2535012620b81010dee1ae40048269185200741d389ef11c5009600d80b10012013c012808709d62242012cf75003703440128049016200244b780b10012006c83081f70aae256200dc0b10012006c49c892502021b2c069404983ce00240cd402583ce02c406080090352066c01281f700920afc0458958809300240cd80b10aee037c2df8095001202c449c8049125d00960f38009033602c406f80bb125e02f449c828109d6034c04f8024817b02c43be83f48177079c05d800f003d02ee05880090ef606b41fa40b99a7e1464022407180122622037c46f236a01740bd864a80a300242bb889105064334518404b82021bd464486fd0d9e056411383111982126c24f83d5037e051c3008c528087104c7be40098012012c130812701ba056408086f7024604a468082ff05f2193c696804309d2278c3d488c280870374130815902021bdc09180090252340417f82f90e0219cc0258189237a099c102886f0292386c0c08dc7114622f400e825f04f230fc770926923220b1416184e9130a0eec217806b0fba02f2004c1230086098402581010dee05642bb812708260efc11383ab00a2006461d92a500e204bc17c84d514c634046028b61026604b45cd88df0056002436f8b2f0bfa0d3c15582e31815014620989fa805b01448da8e590a8a00b2028c3ab0032427c61d9285005a04bc04c811524a24412016c3ab08260f6471c812f0032427c94280990176368c5e980f702e6437c016404380963a8402581e71c8201bc06e826102b215dc0218267040a386c0c08dc700a2416412f80b9067a08fc91b84e309aa3a341bf90e6808701bc06e812304c2012c08f8043024e05fc934826102b2040437b86f51886048c0bf81770686079c72092a322da0ff20bbc1e70cc20074939919103e2155485f8f7f1a9a05dc1f1824482ff0e3c06e826102021bf4345815905fe0cca021c261024603740378043023f079c08086f70d4e012c0c4840f08120074274903d0fba278c54382a107ae49a2021c06f024608440f380dd04c2040437b86a70cc2047c00e903d24d249cc0bf8eeb20b213c40b98045008505fe13081e71c8205642bb816b02fe0c1c1b1417f867a03741a7909f04e6135418f90e682d70c1c1ad411f867e4b32037c04b04da07a40d1817b1e82098402b85771c820afc0ac912900c60d9419e823f09aa2ea47d68c0b17ba09840ac857709aa012c0c484e9090e2fec1aa8151181e301403782e303c2191419b41158a7e15c43e7410fa37a22f2017c1010dea310c0ac8985199a3d6c278802e809713b4025805709d224642aa857701620a0c42281010dee198432786f502b2003c0a48905118e4514696810f027e31340ab81871226151c29f82cd09e2138c1a1801d24a23d6a087c021044e001c63c8da31a06026403a827906b2424c232910d0cd20ebc00e409b87fa0072025c4ed15ba012c04d83d903cd032e2ac8dba8137026c612804b019600740f382610162026c1d98e590ae2215c1a18db7221a09dc7d58a1b1ade168411c40cb8096080413080b1013613a4224915b08fe07c406e90c312261c14479404b84c20404058809b09d21124612915b0096246205ec42d036a070a04dc0bd023e032c04d8205021e15c4913410f8196026c1ec84ed022a07ec27680dd0136040437f86c90dea322462186f70d72056408784e902d6242441b8cb511b505ae00e810f199a31240e0816b105a233c65a88ee82d70ea487f8cc1089630c208ac41302b23f6c72c83ed23861d9c924810f803a23dc20f90628197032c05e811e81970f6413080cb040a09a420a8d950ae23fd47fb8185015205fa05ec0bd0136040437b86a70c9e03441e2821881a302c41fa40bd877e079c1348c2904c20074080820509d213b405e8918819715dc10140bd8bea23ca027cdc5106100be428801c801b00340178a3320c24a42006d29115862a7456b804f1402003456d80bd1d42224a057c3431d5e138c62691f0809f4a440588971153a00bc5198293137a07bc1069061003a06040068adb0abe2b0c02784f109c6)))) (q (q (q (ReplayFast.packedGroup 6 0x104c20780df01aa0fa435d86bd0d521c44103804f0162015c0248cc280ef01dc1ad8eb30b7d008e0c0801704ce008c82c80188087005c02181811c820024133802320b2404c00c8dc7028e02d408e84631d2204dc27480b9008a04ac00740438302046c2a384e51c82099c02180e4823706041148da5124641bc0e992950086138a087c4e900e10416019818506b5003620f813519aa14b400640ad856208d2054c1931915016606c801902360ba402c403f822a005e0e681050efa170c05280a9007e005c08790190b3e18e2055c4e901a500fe082877d007e170c0549019082209a40c0825922c6081400b8483254900fe6d281050b86081405680990efa40640a286bb0e1e00fc09d833509e234ac02792691f0a02aa0a2cc8703fe04dc0f68fb7008e3f02082c181008e105c04a8e770b7e04140a241d983b230220f2c09309d601c20f1c0b1026d048e0cf819d169245645a3408f87ba023a08fc035189d012602480870049023e1ec808f0162418409184eb023d07865968bdb032a2e920eccc0d07ca2e0203dc177030e01ec8a1417782ee026a0eac3fb073e2a6a0bfcc1b0741035606a80510836015a0bdc50b02fe05ec8ef40dd865e03720e3c32d01b9070e18580dc83830c3c06e41bb864a03720dac32901b906b61c880dc83530e4c06e41a385fa03720cfc32b01b9067619380dc83370bec06e4197872a03720c9c31101b9063626580dc803b0ffc00e418b880200720c3c403003906161a1801c82ff0d1c00e417b887a007205ac0b5003902b6056801c82ef101c00e409786e6025a0acc4750ebd051e95e8146829f0e2c15d40f9a36a03e20a5c061055d052615c8a7e8007009c001414784ce14220a2d1b103c9046608c86e4826f04cc141413587d21afc35e86670e22433a099c4e9001104b60438cb281230a1c3368091058904ae2b289268087099c011834f008501fe03f80d88103193c3308080801b1c342cd400980120032094c0091e5d04260048108824f002409a4123801222aa086c0090219047e0048986823b0024569411580124a42085c00924f90406004895c81ef002479840df8012409a06ac0091fd1034e0048aa481a300244f840cb80122a5a063c00913a9030e0048a2c817b002451c40bb8012223205cc009113502be0048834815700244d040a18012241a04fc00911b1024e004891a811700245654085801228f2038c00915c5019e0048a0a80af0024554405180122b3a027c0091511013600488c8809700245034049801225f2022c009138900e60048866805f002442c40258012227a00fc00911e9006e004887e801f0024542400b84aa3e32004c01f02021bfc364800f007200bc005801b043a2b749148009009a32d2004c009005e00944d3400b801600e472c81fa8073007c007800901ba04043808673004a00bc058827700722b74224810b008a2d54436890c808b00bc10e8025001e00242758b511e9900e600781010e0219cc0178025016201c456e8c2501720142017c02f00720264022402f8016007c027820507b200bc09481010dee193c06e80b1001207dc549821b042a1564298853303e6012c1398abe8073015c0278039001e00bc004800b07b2007c09481010dfe1b2437b86b90c9e184c02483ab249a48a48b0801d13de0d8465a81a680af013c01c800b07b200bc00f81010dee1ae40128009111221ec6a2801d07564584926404f8072002c1ec8025003e00bc09b812902021bdc32780dd031202c400483ab0086011484f82f9013209cc027883d1a5a2152027c009178202c408086f70c9e06ec38086730dfe1b2437e868b0c260564024804f1a5a08544f689fd0a6214cc0f9804a809f003c004802501621ddc49c9247125e25644b682c91c96115c6ce921b00ce06cc13f83910385012600780b10012086c79a8938808b00bc09b800b007230ec00f83ab250a493201cc01f005e04a408086f70c9e00940588009007200dc398877b018e086a017c00b0826007c08086fd0d16056406e8009009200bc87287e9238639c4406402f805e058c005801f005e053c007800907b2009402481010dfa1a2c0ac80dd0aee010c17c84d517ba0ccc5cd852516a900be0248577005e13540b8402f8016007c20980250092298c022815901ba00242bb84d5005e30140a28225094e237a024c00b003e358c02483ab213d0126139801e808b002c00f8e6f008a0c1484f80490ae6055c18a8cdb01090126005801f1cde0114182909f0aee002c26a82f9003e040437e868b02b2009406e8413001e002419783d9044a237c5cd85bf094e030c2b8922917a60d3c5c282390b42361a022ce6f005f002c00f841307964a940a78f08804b007c0ac80090aee00942a0853f0ae215cc00d8863088227bc26a8c12804b002c01783c91d42002c00f802f060a040437a8415016200240128045213e02ac02a801d08c20c0402488a7118a032c478404989d6002c00f81010dea02c4004809313fe032c54d4045823a046c102818c805f002c8af800b082a43942a48541003e41e461d402d87660072012c0090eb613ac4094013840a0152007c00f0526007a007c00b00ae007c00d801304de002400780b1004a05642bb844907ea309410e898b01aa4a7426a8c05131200ac00580dd02021bdc327866b0042105435c81590012) (ReplayFast.packedGroup 6 0x1545a6816f016e059c0b682d91686001c59f8263036206548d78f370c8d015609181b5168a41d45a34047801200e401f85bb00aa011c8ac826305b20b4c631816f02c6486413c812507f62d2c00f803f00660114017804d037a0f9a02ac009008a16ec6f58d07057e2d245cb8b5d165a039c0648065020e276430e405180120b44613856d007e00cc2dd80b702ce37ac87e8f090536035c8f7404f82ea29da026c08f008a00bc00f8a77010e222a023c03907420024022804706a63e6c0744047801225ac01980450b760e84030804705b203bc0b78c26808f09b46114033808e007c019867b037223a2023c009006600bc0238c2d097640440438e55009a14c429981ed03e240ac1e18f0d03f21aac278813f05321b3c24e8a04809b00bc023808700663d2c10b80350ca61ab46618a9a806700242dd8deb001201340cb8ff9008e007c1ee901109d213ac61282b91216052c478819900fa00cc0c282f907420d6a023c04500a2011c4488009003e21d41d283dd005e00d463a86a509da20cc8b78119109a462444b40478012014402a804d07ba011427484eb1062013c08c8047111d015600f833080a3011488c404d80120f748089275008a222c00483dd003e29dc2b4802f0b7608bc1e382f9020a05ec1d0404b8aba157c1fd40459cda0022017c0091cda00ba01fcff9001100be0048ff90096011401f802f016225644b68973069641840fb404b805e02c44b74045805e02c44b7800907ba404405881f7007e013c022802f032e012c41f83fb033224c2025c00907ba02c40fb804f12b2011e0cb841b0ac6064c74c9102808b00bc058801f129900fe01780b101f900e61ee8008805f13a400480b107ba07dc00f894f006a00e426980b1003e253c01a895b074a0f04355868b005e25d40c980dc8073002400f80b1129e256c2dd8c2d1ce616144bd89750aa6108c054402f801202c425d839f031a39cc4ba402d84322242012cbfd182206ec603401f87b6002200dca9b16aa37ca00aca9309d22a52007c4d30011003628785191d9900260048045001a00fc006804b001e042c057400f801a04ac023800f003e002402a810b012602847038e9721fd00360258047008a0054006801b007200b40128281005d00e602b828101a100b60228047002a006c006812b001e0354025801f075200b40288067021a1012016c2810abe49d44b28e06803704ac023800f01aa012c00f8045034e00e404280c3018e0ea42af815d07a100360228047002a003c025800d034e00e404292a7018d00360228047002a012c05881370256003c06a801b009a00b4068800d019501360228067021a0274887402da54e157c93a80771be1006e0228047002a012c05881370256003c06a80090036009401780bb0752157c0f88e0b1c5a1c3423e847908fe3402007c00f008e01140268015005a04ac0258413030a03940c3805d1ab64a22026c1150256011c004804509d201c405e80d280973a8408a403f89da027a00fc0470096007c095800f008a10542df8178803f00242768045009600fc0f180470182003c093809f009a007c049806f07b20282037c02b001e0efc6538c2f1c16060c07f806b0e1a193c3308d2d0cd644140108075011a07042fc928e8097012c08a405589da007a025c309008e011400a804b0976296c0458009031a011c0388045008e0054004818d01a6296c080855f073602e40f892a701bd012e025807900de01140238015001e002404c80b1026e07c426a80b5015600b4209846f01be06142a9807b00a902d627480b881574a9c0554099808e043c00440798096011c022800909d20422025c047008a0054025406f808e0c24022801500de047403c808b84f246cc3a04079861201bc08e8bef008a011c00a91b7056901be0c98128808f0024023811d025e011c00784d514b6104c5318c04809702d40044047801202ac2b7800f0826012c08a804711420ce42378505019a05840b28dde80970114004812b09d2022c07b9211066a370c0c24045801e011420980790229011600783d90252012c0078135008a014403881971b7a026404e81e5179e0092022c04b026a01bc08d8115008a04cc045404582760514022413b8c5e0a240ed81bd0132065c2e180b8809704d409d811b009649d40688067028b065c287900d09e245c209ac11b001e08fc09a413b8236003c08a84131c721f32037c1150236055c00784131c723a1411f806f00c504d6209802d030a01a4072411b82360c8408e800914b61354602812f832602aa072c18501c904ae1ec800e8237056400740e5805a05da02ec05d1975037e0c2846f1b1a13942788173125101de03b9274801b02740064017866a3d7c0c2400f81ca0024099800f022a00d4095826b026e046c025801701be02e47b58044823704cc0048115025609ac09b800f006a0f1c08d412b816204cc08a80e5002a3a8405c804b0012003c01a83c7026d03960048133016204dc0078115006a039408dcea1017103961e38ebb096e012a06fc293002902f6025808b017a3a8407b8ca680fb31d4343807c816b13a4025407d8326033c0e34077820600ba027c03300f1012631b8c5d06b5010e2698fb880470fec2158ac8802b39040218023002a08146e3807d025e02d4451809904f20604133801714c20cf4271837f00ee)) (q (ReplayFast.packedGroup 6 0x6e7569095103a48dc856401780a6003c04980b1002e006c00f808100c2001401a804d1b82256c43e8f6b1351013644e804d12f63b7455340818072003c0298001012625ac62e90bd09d202ec0408b5717262e641e789da8103040c4a3401b8126065c030801f0035018604080768037065c00280b1006a006c44e897b123204c475d401b832e001405884ed115223cc03080f71065005e029800f012600e40488017015603ec0cb801b15b1005e00f809100a6021400780650b12024c05880fb071e065c002803501fa0cd400b8185113a459450440fd86b603840b540fb80720004066c085001e0e041d040918072021400780650b1238e404980cc810322444dd8a9b1fc22b62029c039001e024c00f8a77240602c40fb80fb14ee021c8ff81ef00a613a403a87fd10022a4c0278091043a0204066927480a7200c0298ac1152a00d46ec809081f702c40fb80f509d200d421a89b681ef040c09640f5936a3dbc54940f3a32629e2077c00514f613b475088e881d32f945ea82c11721019e033819700f5039602e8de281bf07dc0cb897481bb18dc702809a807f035402084e9007d035620d842b23fd00360068872815302140078472805b02a401a80aa803700b400d4043805a05fa004c0430011034e09c800881a345a400440cd805a0692065c02d19bd03260168e32801700b400540c786fa0022061c02d16a903064148008817b00b40e740bb805a2b7205cd043001102de0168d40816b00b48dd40afa0360022055c02d218102a60168220814300b47c5409f9e8e002204ecfc500110266016881a812730b4004408f805a32f2046c5b30011022e2b68008810b15ac004407b805a28a203cc02d034d01de0168a3080eb00b45134071805a24ea037c02d145d019e0168a3680cb16140044061805a235a02ac02d1319014e0168a2a809b00b451d40478b060022020cd7f154d00fe54f841f152500160068874800700740c3838323f90006004802d000a30040308bdb00aa011c00381b1000215b4113800307ba05b45ae83b704762d246168073012e081465e8c0c800b00240008227008e001c00183dd0c6e30240308bdb036201540b68b5d076e2d245cb8c2d00e6273407382f306de3032000c009005a011c003800300c200140b68b5d16922e5c6168001091615ac0a6858517d6162415a803f0c6e03d42a48253008100fe004856b0966415c5b44001801200b45ae8b9701ce000c0b68c0f185a01845ed8055000a011c00383dd009a0c8c6048c0106da1244000803f00a501860b48002800b00b4004836500062f6c0028beb183605b4616400580aa011c00381b100520184127800516b901860798b5c80ab01ac5cb4053808e001c0d8923d03d5011e0af8002807f0f3c0c78c0c800700b4029804718122e9401f811100522d745a48b9701ce0084039805500c2300417183790556000c5f585fd079e071436f8c0d044e03ea030c009005a01540b78c0f16ba2d240398ba500422e5c0238c09007e044401483db00c2122c0a6870317d62fdc6c0848505be0624125406180aa05bc60787c900af0c8c02f842680ab00245ae8b4900e62e940108b9701ce011c604803f022204fc0148bdb02e206c403584d31cce300470e8e05064230441b882db06ad014e004804718122e9401f81110ad216cc61684d30b5230040b78b5d16922e5c5ed80e7004201cc03581b11ccd011e0048ba5007e04440238c2d0c6e300401e816f16ba2d245cb8bdb00e6039c03581b106ea304426d8bcb18ca2fac6b38c0d06e60f3c16340478c6e30045d2803f022204fc023804d02de2f6c5ae8b9701ce01ac1ba8c112342136c5f585eb1795013631b8c01181e01342488b2d07f62d745a48b970382070c0a04047801215ac2698d3a807f00245d280b1000e058c0b38b5d16922e5c5ed8c2d181e039c010803f0ad616142c58047009a2cb40f08e19035608f40648d8f104e20dc6ae882d03de108c1164047801200b40b3803f0ad616142c4815502ae303c3e48c2d02c62f6c5cb8ba507ba02c40238bf7090a06746009217095a00c4177831b02fa2d540298040808f00240168c0902ce15ac2c2858902ae2e5c0358b5d01ce009c6168ba507b602c40a88307062a02cc60080e123820db40208fa304ae2fac6728bca808300241ee8187053a076201fc009005a058c5ed8b9700d62d740738b4900e6009c0b38c0f185a2e94023822722d2054c36f85890bfa33dc2f08041165a0134604805520ea30041b68be307324a3c0d98c1117962fac6f1800b007d015602680518b120d6a026c34f0c6e2fdc0ce8c00808f00240358ba50042303c1ed8c3502b62f2c6008113035e06747338bf7181220741a78ec5165a08f45f54045985648dc40e90ad0e9100fe0ec818a806700248218193172500368cb800d007200cc0168a7724d23f849334033805a00248ca9269007229dc08182b909d230b4269803e801b00241ee802d001200349348a77020600cc54389cf007f410c6878b92801b00b49348a770206465c653803f13c6065c006403f94ee465c004802d040a49a4081856d24a237ca019c4e9029100be27489b8805b00242dd8deb008a011c019804d032e00b400f802f0162021c1c381b680670024023838f008a16ec6f58d0700a200e401f8033057e2cf459d8b1b01ce) (ReplayFast.packedGroup 5 0xa426f800b069a0d3c078800106822f540dd8bd6805b0084019800d217603440b3802c806700dc0068d07006600b420b800d02a6059c0688019007602844cf403b860248c2019c417001a022c0198121189a08141808059014d00ce006808b21fa3c2411a801301ad008600f80210066164401d912d1dd60c1a01dc01f06be0d8a019c03b001a022c00f8033008601146268ff11ea10116006808b003e08147b280b304720d747ec82a5067a384a021c00d0116352c4b58cf900860814059823b23e6059c0684043801a022c05e80c48067386404a804508720e82017c16704690086006802102a600b687e84e0804300340108e5d23de138c86f807f067a468a010c01f060e0bac8f740198b12257a00bcb9317320f3c5ab4015982606d4601400d8072005c0068021003216541fd801500f200b454d89a509e6065c14380011a96010c4d18bf0805b02c401a84e91352256c27681ef11e63d2c750887c803300e40068021002e012c0588019005a07dc1fb920303de0e940c9811f240607bc56087fd01ea033c27984eb0112020c65182850da100b600c8423005a0d2c0c98c8b220600d435a89bb0e223fba016c02d15a20b944dc402d874a02c401a8c751b821a94357819701be00b44e04019803200bc033806f006a3702017c4230696064c0178076803301ec03a801900a900be01a8c8a805b310c8c483168043003400f803914ee005c8cb80f3069603ba006c01f0019006e21981bb01d1003600d8039001a0084000400d8072003400a800d003600e40cb80b1127e26a45348a9b03de13b401a88f31e96030443e400d803600e40068021a2da486404e400d801a064c00d801701722d6c049803301ce00e400f8027000201b40b3816f02da001c5eb8ba3168e04440d8802100e600b45f9802f0346066c15c402f8362044416b83570c8606b40d48ac109da0772016c81d246e0c1c85682db03962ffa00dc01b153e13a4553401b803e0ee48ca801b03de00e4006819323fe005c7b78087005e01240cb807d09d2000444a9159008630145f38047012a00b2024c11f15b100be0678f90803702c4121400d802e006c02483fb001a00bc4e0404981621262006c01f011a003453c8ad11ede021c44780c10f8d00360248035150213ac006404989da0124006c8e7017e0032024c4ed03de3d2c27488971d42244a00dc0171c2d00661d280b108c600d42748c7500e23f2c3524017803e00e400b80fb071e006c0588085001e01942c48e390b160124054813d009a036c029835b047e018c05180a503420062029c085060e02cc070845d2381013600781551dee12ca024c7030091))) (q (q (ReplayFast.packedGroup 4 0x81411d816701a202cc0284013800e003404580e500b608e4775909e801700340458c630002016c02e806323fa038c4f98239046a009c104816302ce0644068858900d20b9c01280290036077a003c007001a022c005816721fa3c2411a8013019633ca005c00b001a022c00f80d10b12005c0a989a30a260e1400a8205022d005670e800d0016005c0a989a300020054289838500be03442c480bd007e026a00bc00d011605c487e8f09046a1114009805f016d002e006808b076e057c67991a121fa3c2407680ca800f00340458227001605b41db815f21fa3c24003801301960c8c1d0812500020fec458801713a606fc03681eb01d6039c5af400b80160034045816302de001c87e8f09046a034400980b7038a02842c480cb12d600741918001024a008c5d38c1309a2300a005c00d044e002c5ef8c1517562d8c5a78b9d00e6314c035860319d62e7c003816701a2305c2c4802118ba0c8417780dd006203540204021801a2d8c60a8227180e22c404b807903ae0752005c021006600b47748189006e003404580570016059c0688589005600044b5834d1d423bac05e8d87213e050a015c027071e00ac071834117ba06d45eb402b801a022c04c81c904720e341a2909e804f009c0158b5a80532f740cf8bd48017003400390fd046a) (ReplayFast.packedGroup 3 0x34a002c0030002024c006808b02ce0ac487e8f090476027c17b80b480070004049802f0019000601c8007000200340578157001e09cc00c82351f92032494540018002033400340018162007c00080050012000c8be88908007007c0008005006a001c00f800b001a022c0578157001e312c139858921fa08d48028fb9029e355c176870303a2000a004c007003e0004002800d167a030c01a8b451ac648dc381847100110006003801f000202c40cb81f709d2013c290800f1699002e00f800b002200dc01e830706b9002e003800d0116055c0078cdb1e01001e0038e05001a022c072800b0706318c00f8013011e)) (q (ReplayFast.packedGroup 1 0x600f8001000648dc00280d901f1001e0008093001a059c05640058006004400f8306800700e472e80010126023400680030552001405c80c70636) (ReplayFast.packedGroup 0 0x8005000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26684 : (runProg 6 (evenMask 217) (s26684,get4 s26684 0) p26684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26684 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4652 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1270 121),(R Z5575 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u125 125),(R (R Z7749 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩,⟨⟨Z447,Z5029,Z447,Z447⟩,⟨Z1557,(R Z5780 u120 120),Z1557,Z1557⟩,(R u54 Z2572 54),Z3645⟩,⟨⟨Z772,Z5291,Z772,Z772⟩,⟨(R Z1734 u38 38),(R (R Z6494 u28 28) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2848 u53 53),Z3864⟩,⟨⟨(R u117 Z1058 117),Z5421,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),(R (R Z7357 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u108 Z3103 108),(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4724 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5626 u114 114),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2406,Z7780,Z2406,Z2406⟩,Z3472⟩,⟨⟨Z621,Z5193,Z621,Z621⟩,⟨Z1588,(R (R Z5808 u107 107) u120 120),Z1588,Z1588⟩,Z2638,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5315 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6929,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u54 Z2890 54),(R Z4075 u100 100)⟩,⟨⟨Z1116,Z5471,Z1116,Z1116⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z7491 u28 28) u92 92),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,Z3247,Z4391⟩⟩,⟨⟨⟨Z268,(R Z4949 u120 120),Z268,Z268⟩,⟨Z1447,(R (R Z5669 u100 100) u120 120),Z1447,Z1447⟩,(R Z2448 u107 107),Z3525⟩,⟨⟨Z652,Z5227,Z652,Z652⟩,⟨Z1614,(R (R Z5840 u114 114) u120 120),Z1614,Z1614⟩,Z2669,Z3756⟩,⟨⟨Z928,(R Z5356 u100 100),Z928,Z928⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u121 Z2956 121),Z4200⟩,⟨⟨(R u7 Z1149 7),(R Z5500 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7603,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3317,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4985 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1499 u125 125),(R Z5707 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2507,Z3591⟩,⟨⟨(R (R Z704 u74 74) u80 80),(R Z5257 u100 100),(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨(R u1 Z1669 1),Z5868,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3825⟩,⟨⟨(R u84 Z1000 84),(R Z5391 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R (R Z7255 u28 28) u75 75) u92 92),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z3031 57),Z4247⟩,⟨⟨(R Z1208 u20 20),(R Z5545 u114 114),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2295,Z7699,Z2295,Z2295⟩,Z3373,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4671,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),(R Z5585 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z7754 u28 28) u92 92),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3443⟩,⟨⟨Z460,(R Z5036 u114 114),Z460,Z460⟩,⟨Z1566,Z5788,Z1566,Z1566⟩,(R Z2584 u58 58),Z3654⟩,⟨⟨(R Z780 u12 12),Z5297,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z6546 u28 28) u92 92),Z1765,Z1765⟩,(R u117 Z2864 117),Z3880⟩,⟨⟨Z1076,(R Z5431 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7389,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3202 126),Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨Z2412,Z7831,Z2412,Z2412⟩,Z3495⟩,⟨⟨Z631,(R Z5205 u120 120),Z631,Z631⟩,⟨Z1592,(R Z5816 u107 107),Z1592,Z1592⟩,Z2656,Z3710⟩,⟨⟨Z864,Z5326,Z864,Z864⟩,⟨Z1824,Z6989,Z1824,Z1824⟩,(R Z2903 u64 64),Z4091⟩,⟨⟨(R Z1127 u118 118),(R (R Z5478 u107 107) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z7529 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3258 u125 125),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4953,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5682 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2452 u107 107),Z3550⟩,⟨⟨Z663,Z5233,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5846,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2677,Z3762⟩,⟨⟨(R Z940 u20 20),Z5374,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),(R (R (R Z7132 u28 28) u74 74) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2963 121),Z4216⟩,⟨⟨(R u71 Z1167 71),Z5508,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),(R (R Z7646 u28 28) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3321,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4990,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1536 126),(R (R Z5758 u107 107) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2521 57),Z3613⟩,⟨⟨(R u7 Z713 7),(R Z5274 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z6162 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u54 Z2783 54) 62),Z3835⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R Z5400 u120 120),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3045 121),Z4255⟩,⟨⟨(R u84 Z1219 84),(R Z5551 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7735 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3382,(R (R Z4600 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4683 u114 114) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,(R (R Z5595 u100 100) u120 120),Z1288,Z1288⟩,⟨(R u126 Z2390 126),(R (R Z7762 u28 28) u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨Z512,(R (R Z5044 u114 114) u120 120),Z512,Z512⟩,⟨Z1572,(R Z5794 u107 107),Z1572,Z1572⟩,Z2623,Z3665⟩,⟨⟨(R u1 Z814 1),(R Z5302 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z6566 u28 28) u92 92),Z1773,Z1773⟩,Z2869,Z3885⟩,⟨⟨Z1082,(R Z5440 u120 120),Z1082,Z1082⟩,⟨Z2035,(R (R (R Z7445 u28 28) u80 80) u92 92),Z2035,Z2035⟩,(R u126 Z3209 126),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5640 u114 114) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2418,Z3503⟩,⟨⟨Z638,(R Z5210 u100 100),Z638,Z638⟩,⟨Z1598,(R Z5823 u114 114),Z1598,Z1598⟩,Z2661,Z3716⟩,⟨⟨Z882,Z5335,Z882,Z882⟩,⟨(R (R Z1843 u4 4) u44 44),Z7006,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u57 Z2946 57),(R Z4100 u114 114)⟩,⟨⟨(R u7 Z1135 7),(R Z5485 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),(R (R Z7588 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3263 u125 125),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4965,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1484,(R (R Z5693 u100 100) u114 114),Z1484,Z1484⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3566⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5239,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u92 92),(R (R Z5854 u114 114) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R Z2689 u20 20),Z3774⟩,⟨⟨(R u84 Z947 84),Z5380,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1959 102),(R Z7143 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u126 (R u121 Z2998 121) 126),Z4224⟩,⟨⟨(R u71 Z1174 71),(R Z5515 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u44 44),Z7654,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3326,(R Z4511 u100 100)⟩⟩,⟨⟨⟨Z387,(R Z5015 u114 114),Z387,Z387⟩,⟨(R u126 Z1544 126),(R Z5765 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2547 121),Z3618⟩,⟨⟨(R u7 Z720 7),(R (R Z5279 u107 107) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,Z3841⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5406 u114 114),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1993 7),Z7337,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3057 121),Z4275⟩,⟨⟨(R u57 Z1242 57),(R Z5557 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,(R (R Z7740 u28 28) u92 92),Z2323,Z2323⟩,Z3388,Z4623⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4691 u114 114),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5614 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,Z7769,Z2401,Z2401⟩,Z3458⟩,⟨⟨Z599,Z5050,Z599,Z599⟩,⟨Z1583,(R (R Z5802 u107 107) u114 114),Z1583,Z1583⟩,Z2632,Z3689⟩,⟨⟨(R u1 Z825 1),(R Z5311 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,Z6710,Z1791,Z1791⟩,(R u54 Z2882 54),Z4059⟩,⟨⟨Z1103,(R Z5452 u100 100),Z1103,Z1103⟩,⟨(R Z2052 u38 38),(R (R (R Z7450 u28 28) u80 80) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3233 u61 61) u64 64),Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4939,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5650 u120 120),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2435,Z3519⟩,⟨⟨Z647,(R Z5219 u120 120),Z647,Z647⟩,⟨Z1603,(R Z5829 u120 120),Z1603,Z1603⟩,Z2665,Z3735⟩,⟨⟨(R u84 Z892 84),(R Z5346 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1897 u53 53),Z7035,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2951 121),Z4191⟩,⟨⟨(R u7 Z1143 7),(R Z5494 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z7592 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4977,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1495 u125 125),(R (R Z5699 u100 100) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2485 108),Z3574⟩,⟨⟨(R (R Z700 u74 74) u80 80),Z5245,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5861 u114 114) u120 120),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u117 Z2758 117),Z3795⟩,⟨⟨Z961,(R (R Z5384 u107 107) u114 114),Z961,Z961⟩,⟨(R u102 Z1968 102),(R (R (R Z7217 u28 28) u75 75) u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3021 57),(R Z4231 u114 114)⟩,⟨⟨Z1197,(R (R Z5529 u100 100) u120 120),Z1197,Z1197⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7691 u28 28) u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3337,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5020,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,(R Z5774 u114 114),Z1553,Z1553⟩,(R u54 Z2561 54),Z3635⟩,⟨⟨(R u71 Z746 71),Z5285,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z6410 u28 28) u92 92),Z1712,Z1712⟩,Z2833,Z3860⟩,⟨⟨Z1051,(R Z5415 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z7350,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4291 u114 114)⟩,⟨⟨(R u57 Z1253 57),(R Z5566 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,(R (R Z7745 u28 28) u92 92),Z2336,Z2336⟩,Z3415,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4661 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1271 121),(R Z5576 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u125 125),(R (R Z7751 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨Z450,(R Z5030 u114 114),Z450,Z450⟩,⟨Z1558,Z5782,Z1558,Z1558⟩,(R u54 Z2573 54),Z3649⟩,⟨⟨Z774,(R Z5292 u114 114),Z774,Z774⟩,⟨(R Z1735 u38 38),Z6526,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2850,Z3866⟩,⟨⟨(R u117 Z1064 117),(R Z5425 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R (R Z7359 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u108 Z3114 108),Z4307⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4727 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5629 u120 120),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2407,Z7789,Z2407,Z2407⟩,Z3488⟩,⟨⟨Z626,Z5194,Z626,Z626⟩,⟨Z1589,(R Z5809 u107 107),Z1589,Z1589⟩,Z2645,Z3696⟩,⟨⟨(R u65 Z854 65),Z5320,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z6936 u28 28) u80 80) u92 92),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u54 Z2891 54),(R Z4076 u100 100)⟩,⟨⟨(R Z1124 u118 118),Z5472,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,(R (R Z7524 u28 28) u92 92),Z2083,Z2083⟩,Z3254,(R Z4397 u114 114)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4950,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1461,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1461,Z1461⟩,(R Z2449 u107 107),Z3545⟩,⟨⟨Z653,Z5228,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5841 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2671,Z3758⟩,⟨⟨Z932,(R (R Z5357 u100 100) u114 114),Z932,Z932⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z7118 u28 28) u74 74) u92 92),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u121 Z2957 121),Z4203⟩,⟨⟨(R u71 Z1158 71),Z5502,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7615,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3318,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z4986,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u126 Z1530 126),(R Z5753 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5872 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3830⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R Z5394 u120 120),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R (R Z7256 u28 28) u75 75) u92 92),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R u57 Z3032 57),Z4248⟩,⟨⟨(R u84 Z1209 84),(R Z5548 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2308,Z7703,Z2308,Z2308⟩,Z3375,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4675 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1279 121),Z5586,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),(R (R Z7757 u28 28) u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩,⟨⟨(R Z461 u12 12),(R Z5039 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1568,(R Z5789 u107 107),Z1568,Z1568⟩,Z2613,Z3656⟩,⟨⟨(R Z781 u12 12),(R Z5298 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1767,(R (R Z6550 u28 28) u92 92),Z1767,Z1767⟩,(R u117 Z2865 117),Z3881⟩,⟨⟨Z1077,Z5433,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z7396,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5635 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2413,Z7834,Z2413,Z2413⟩,Z3498⟩,⟨⟨Z632,Z5206,Z632,Z632⟩,⟨Z1594,(R Z5817 u114 114),Z1594,Z1594⟩,Z2658,Z3712⟩,⟨⟨Z869,Z5327,Z869,Z869⟩,⟨Z1830,(R (R Z6995 u28 28) u92 92),Z1830,Z1830⟩,(R u57 Z2939 57),Z4095⟩,⟨⟨(R Z1128 u118 118),(R Z5480 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z7530 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3259 u125 125),Z4415⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4960 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5684 u100 100) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2453 u107 107),Z3551⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5234,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1634,(R Z5850 u120 120),Z1634,Z1634⟩,Z2678,Z3763⟩,⟨⟨(R Z941 u20 20),Z5375,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1951 102),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R u121 Z2964 121) u125 125),(R Z4219 u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z5509 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u74 74),(R (R Z7647 u28 28) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3322,(R (R Z4501 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4996 u100 100) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1539 126),(R Z5759 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2522 57),Z3614⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u54 Z2787 54) 62),Z3837⟩,⟨⟨(R u84 Z1009 84),Z5402,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1987 7),(R (R Z7322 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121),Z4259⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R Z5552 u107 107),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7736 u28 28) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3384,(R (R Z4611 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4684 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1296,(R Z5596 u100 100),Z1296,Z1296⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7766 u28 28) u92 92),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3452⟩,⟨⟨(R Z514 u12 12),(R Z5045 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1580,(R (R Z5796 u107 107) u114 114),Z1580,Z1580⟩,Z2625,Z3666⟩,⟨⟨(R u1 Z817 1),(R Z5304 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z6646,Z1779,Z1779⟩,(R Z2876 u120 120),Z3886⟩,⟨⟨(R u54 Z1083 54),Z5441,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2036,(R (R (R Z7446 u28 28) u80 80) u92 92),Z2036,Z2036⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4934 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5641 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2429,Z3505⟩,⟨⟨Z641,Z5215,Z641,Z641⟩,⟨Z1600,(R (R Z5825 u114 114) u120 120),Z1600,Z1600⟩,Z2662,Z3719⟩,⟨⟨Z884,(R Z5337 u120 120),Z884,Z884⟩,⟨(R (R Z1844 u4 4) u44 44),Z7007,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u57 Z2947 57),(R Z4111 u120 120)⟩,⟨⟨(R u7 Z1137 7),Z5486,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3291 126),Z4439⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4966,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1485,(R (R (R Z5695 u100 100) u114 114) u120 120),Z1485,Z1485⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3569⟩,⟨⟨Z686,(R Z5241 u114 114),Z686,Z686⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5855 u114 114),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u84 Z2701 84),Z3776⟩,⟨⟨(R u84 Z948 84),Z5381,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1961 102),(R Z7156 u74 74),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3018,Z4227⟩,⟨⟨(R u71 Z1175 71),(R Z5518 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),Z7658,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5016,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1545 126),Z5766,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2548 121),Z3619⟩,⟨⟨(R u7 Z722 7),(R (R Z5282 u107 107) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6342 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2830,Z3854⟩,⟨⟨Z1023,(R Z5407 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z7338,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121),(R Z4279 u107 107)⟩,⟨⟨(R u57 Z1244 57),Z5559,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,(R (R Z7741 u28 28) u92 92),Z2325,Z2325⟩,Z3390,(R Z4627 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4699 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5616,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z7771,Z2402,Z2402⟩,Z3469⟩,⟨⟨Z602,(R Z5054 u120 120),Z602,Z602⟩,⟨Z1584,(R (R (R Z5804 u107 107) u114 114) u120 120),Z1584,Z1584⟩,Z2634,Z3690⟩,⟨⟨(R u65 Z843 65),Z5312,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R (R (R Z6891 u28 28) u74 74) u92 92),Z1803,Z1803⟩,Z2884,Z4063⟩,⟨⟨Z1105,(R Z5453 u100 100),Z1105,Z1105⟩,⟨(R Z2053 u38 38),(R (R (R Z7451 u28 28) u80 80) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R Z3234 u61 61) u64 64),(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4944,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5651 u120 120),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2437,Z3521⟩,⟨⟨Z649,Z5221,Z649,Z649⟩,⟨Z1604,(R Z5835 u120 120),Z1604,Z1604⟩,Z2666,Z3737⟩,⟨⟨(R u84 Z901 84),(R Z5349 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z7043 u28 28) u74 74) u75 75) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2952 121),Z4195⟩,⟨⟨(R u7 Z1145 7),(R (R Z5496 u114 114) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126),(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4978,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1496 u125 125),(R Z5700 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u108 Z2486 108),Z3575⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z5246,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨Z1659,(R Z5862 u114 114),Z1659,Z1659⟩,(R u117 Z2761 117),Z3810⟩,⟨⟨(R Z969 u67 67),(R (R Z5387 u107 107) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R (R Z7250 u28 28) u75 75) u92 92),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u57 Z3022 57),(R Z4232 u114 114)⟩,⟨⟨(R Z1203 u20 20),(R Z5530 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7692 u28 28) u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3339,(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z5023 u107 107) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R Z5776 u114 114) u120 120),Z1554,Z1554⟩,Z2564,Z3639⟩,⟨⟨(R u71 Z751 71),(R Z5286 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,Z6442,Z1714,Z1714⟩,Z2842,Z3861⟩,⟨⟨(R u117 Z1053 117),(R Z5416 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),(R (R Z7353 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4292 u114 114)⟩,⟨⟨(R u57 Z1254 57),(R Z5569 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2339,(R (R Z7746 u28 28) u92 92),Z2339,Z2339⟩,Z3422,Z4647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4663 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),(R Z5578 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2377 126),(R (R Z7752 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨Z458,(R Z5033 u120 120),Z458,Z458⟩,⟨Z1559,(R Z5786 u120 120),Z1559,Z1559⟩,Z2576,Z3651⟩,⟨⟨Z778,(R Z5295 u120 120),Z778,Z778⟩,⟨(R u102 Z1743 102),(R (R Z6538 u28 28) u92 92),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u117 Z2862 117),Z3868⟩,⟨⟨(R u117 Z1067 117),(R Z5428 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R (R Z7360 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3119 u92 92),Z4311⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4731,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1340 u74 74) u92 92),Z5630,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2408,Z7794,Z2408,Z2408⟩,Z3489⟩,⟨⟨Z628,Z5200,Z628,Z628⟩,⟨Z1590,(R (R Z5814 u107 107) u120 120),Z1590,Z1590⟩,Z2646,Z3707⟩,⟨⟨(R u65 Z856 65),(R Z5321 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z6961 u28 28) u92 92),Z1819,Z1819⟩,(R u54 Z2894 54),Z4083⟩,⟨⟨(R Z1125 u118 118),(R (R Z5475 u107 107) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z7526 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3255,(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4951,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1464,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1464,Z1464⟩,(R Z2450 u107 107),Z3546⟩,⟨⟨Z654,(R Z5229 u114 114),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5842 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2672,Z3759⟩,⟨⟨Z935,(R (R Z5360 u100 100) u120 120),Z935,Z935⟩,⟨(R u117 Z1909 117),(R (R (R Z7129 u28 28) u74 74) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2961 121),(R Z4207 u100 100)⟩,⟨⟨(R u71 Z1163 71),(R Z5506 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7630,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4988 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1533 126),(R Z5754 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2515 57),Z3595⟩,⟨⟨(R u7 Z707 7),(R Z5271 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z6062 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3831⟩,⟨⟨(R u84 Z1003 84),Z5396,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1977,(R Z7263 u75 75),Z1977,Z1977⟩,(R u57 Z3033 57),Z4251⟩,⟨⟨Z1210,Z5549,Z1210,Z1210⟩,⟨Z2310,(R (R Z7733 u28 28) u92 92),Z2310,Z2310⟩,Z3376,(R Z4591 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4676 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1280 121),(R (R Z5592 u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),(R (R Z7760 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨(R Z462 u12 12),Z5040,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1569,(R (R Z5790 u107 107) u114 114),Z1569,Z1569⟩,Z2619,Z3661⟩,⟨⟨(R Z783 u12 12),(R (R Z5300 u114 114) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1768,(R (R Z6558 u28 28) u92 92),Z1768,Z1768⟩,(R u117 Z2866 117),Z3882⟩,⟨⟨Z1079,Z5436,Z1079,Z1079⟩,⟨Z2024,(R (R (R Z7413 u28 28) u80 80) u92 92),Z2024,Z2024⟩,(R u126 Z3205 126),Z4339⟩⟩,⟨⟨⟨Z194,(R Z4928 u107 107),Z194,Z194⟩,⟨(R Z1363 u28 28),Z5636,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,Z7852,Z2415,Z2415⟩,Z3500⟩,⟨⟨Z635,Z5208,Z635,Z635⟩,⟨Z1595,(R Z5820 u120 120),Z1595,Z1595⟩,Z2659,Z3713⟩,⟨⟨Z873,Z5332,Z873,Z873⟩,⟨(R Z1839 u44 44),(R (R Z6996 u28 28) u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z2940 57),(R Z4097 u114 114)⟩,⟨⟨Z1129,Z5481,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R (R Z7568 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3260 u125 125),Z4419⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4963 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5687 u100 100) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2454,Z3563⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5235 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1641,(R Z5851 u120 120),Z1641,Z1641⟩,Z2680,Z3764⟩,⟨⟨(R Z942 u20 20),(R Z5376 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1954 102),(R (R (R Z7135 u28 28) u74 74) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4220 u107 107)⟩,⟨⟨(R u71 Z1171 71),Z5511,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R (R Z7649 u28 28) u92 92),Z2204,Z2204⟩,Z3323,(R (R Z4503 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4999 u100 100) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z5761,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2530 u53 53),Z3615⟩,⟨⟨(R u7 Z716 7),Z5276,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z6226 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u54 Z2790 54) 62),Z3839⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z5403 u114 114),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u7 Z1990 7),Z7332,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121),Z4263⟩,⟨⟨Z1235,(R (R Z5553 u107 107) u114 114),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7738 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3385,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4687 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5597 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R (R Z7767 u28 28) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨(R Z515 u12 12),(R Z5046 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1581,(R (R Z5799 u107 107) u120 120),Z1581,Z1581⟩,Z2626,Z3668⟩,⟨⟨(R u1 Z821 1),Z5306,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,(R u54 Z2879 54),Z4055⟩,⟨⟨Z1088,(R (R Z5448 u100 100) u114 114),Z1088,Z1088⟩,⟨Z2047,(R (R (R Z7447 u28 28) u80 80) u92 92),Z2047,Z2047⟩,Z3211,Z4363⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5642 u114 114),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2430,Z3506⟩,⟨⟨Z644,(R Z5216 u114 114),Z644,Z644⟩,⟨Z1601,(R Z5826 u114 114),Z1601,Z1601⟩,Z2663,Z3722⟩,⟨⟨(R Z887 u20 20),Z5339,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z7028,Z1871,Z1871⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4115⟩,⟨⟨(R u7 Z1139 7),(R Z5488 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3293 126),Z4443⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4973 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1487,(R (R Z5696 u100 100) u114 114),Z1487,Z1487⟩,(R (R Z2478 u46 46) u64 64),Z3570⟩,⟨⟨Z687,Z5242,Z687,Z687⟩,⟨(R Z1656 u80 80),(R Z5856 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R (R Z2713 u100 100) u114 114) u120 120),Z3789⟩,⟨⟨(R u84 Z950 84),(R Z5382 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1963 102),(R (R (R Z7178 u28 28) u75 75) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3019 57),Z4228⟩,⟨⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R Z2213 u44 44),(R (R Z7689 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3328,Z4559⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5018 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5768 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 (R u117 Z2550 117) 121),Z3620⟩,⟨⟨(R u7 Z723 7),(R Z5283 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z6362 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2831,Z3858⟩,⟨⟨Z1044,(R Z5409 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z7340,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3069 u107 107),Z4283⟩,⟨⟨(R u57 Z1248 57),(R Z5560 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R (R Z7742 u28 28) u92 92),Z2332,Z2332⟩,Z3412,(R Z4637 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4700 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1319,(R (R Z5619 u107 107) u114 114),Z1319,Z1319⟩,⟨Z2403,Z7774,Z2403,Z2403⟩,Z3470⟩,⟨⟨Z609,(R Z5055 u120 120),Z609,Z609⟩,⟨Z1585,(R (R Z5805 u107 107) u114 114),Z1585,Z1585⟩,Z2635,Z3691⟩,⟨⟨(R u65 Z845 65),Z5313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z6920,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z2885,Z4067⟩,⟨⟨Z1108,(R Z5467 u114 114),Z1108,Z1108⟩,⟨(R Z2054 u38 38),(R (R (R Z7452 u28 28) u80 80) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3245,Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5652,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2441,Z3522⟩,⟨⟨Z650,Z5222,Z650,Z650⟩,⟨Z1605,(R Z5836 u120 120),Z1605,Z1605⟩,Z2667,Z3739⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z5351,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u121 Z2953 121),Z4196⟩,⟨⟨(R u7 Z1146 7),(R Z5497 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R (R Z7595 u28 28) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3306 126),Z4467⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4979 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1497 u125 125),(R (R Z5705 u100 100) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u108 Z2497 108),Z3579⟩,⟨⟨(R Z702 u80 80),(R (R Z5252 u100 100) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5866 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2764 117),Z3823⟩,⟨⟨(R u84 Z997 84),(R Z5389 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R (R Z7252 u28 28) u75 75) u92 92),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u57 Z3029 57),(R Z4243 u120 120)⟩,⟨⟨(R Z1205 u20 20),(R Z5531 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z7695 u28 28) u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3341,(R Z4577 u120 120)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5026 u107 107) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,(R Z5777 u114 114),Z1555,Z1555⟩,(R u54 Z2566 54),Z3642⟩,⟨⟨Z761,(R Z5289 u120 120),Z761,Z761⟩,⟨Z1715,(R (R Z6454 u28 28) u92 92),Z1715,Z1715⟩,Z2843,Z3862⟩,⟨⟨Z1054,Z5417,Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R (R Z7354 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4301 u120 120)⟩,⟨⟨(R u121 Z1265 121),(R Z5572 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2342 u125 125),(R (R Z7747 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424,(R Z4649 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4667,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),(R Z5584 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),(R (R Z7753 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩,⟨⟨Z459,Z5034,Z459,Z459⟩,⟨Z1560,(R Z5787 u120 120),Z1560,Z1560⟩,(R u54 Z2579 54),Z3653⟩,⟨⟨(R Z779 u12 12),Z5296,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z6542 u28 28) u92 92),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,(R u117 Z2863 117),Z3875⟩,⟨⟨Z1070,Z5429,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R (R Z7361 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3200 126),Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,(R Z5632 u114 114),Z1341,Z1341⟩,⟨Z2409,Z7830,Z2409,Z2409⟩,Z3491⟩,⟨⟨Z629,(R Z5202 u114 114),Z629,Z629⟩,⟨Z1591,(R (R Z5815 u107 107) u120 120),Z1591,Z1591⟩,Z2655,Z3708⟩,⟨⟨Z859,(R Z5324 u120 120),Z859,Z859⟩,⟨Z1821,(R (R Z6972 u28 28) u92 92),Z1821,Z1821⟩,Z2897,(R Z4087 u107 107)⟩,⟨⟨(R Z1126 u118 118),(R Z5476 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z7528 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257,(R Z4411 u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4952,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5681 u100 100) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2451,Z3548⟩,⟨⟨Z657,(R Z5232 u120 120),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5844 u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2674,Z3760⟩,⟨⟨(R Z938 u20 20),(R Z5361 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),(R (R (R Z7130 u28 28) u74 74) u92 92),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2962 121),Z4215⟩,⟨⟨(R u71 Z1165 71),(R Z5507 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7631,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3320,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4989,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1535 126),(R (R Z5755 u107 107) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2516 57),Z3596⟩,⟨⟨(R u7 Z710 7),Z5272,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z6130 u28 28) u74 74) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u117 Z2771 117) u125 125),Z3833⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R Z5397 u114 114),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u7 Z1981 7),(R Z7295 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3034 57),Z4252⟩,⟨⟨(R u84 Z1213 84),Z5550,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7734 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3380,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4681 u114 114) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,(R Z5593 u100 100),Z1282,Z1282⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z7761 u28 28) u92 92),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3449⟩,⟨⟨Z509,(R Z5042 u114 114),Z509,Z509⟩,⟨Z1571,(R (R Z5793 u107 107) u120 120),Z1571,Z1571⟩,Z2620,Z3663⟩,⟨⟨(R Z784 u12 12),(R Z5301 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1770,(R (R Z6562 u28 28) u92 92),Z1770,Z1770⟩,Z2868,Z3883⟩,⟨⟨(R u54 Z1080 54),(R Z5437 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2030,(R (R (R Z7424 u28 28) u80 80) u92 92),Z2030,Z2030⟩,(R u126 Z3206 126),Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4929,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5638 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2417,Z3501⟩,⟨⟨Z637,Z5209,Z637,Z637⟩,⟨Z1597,Z5821,Z1597,Z1597⟩,Z2660,Z3715⟩,⟨⟨Z881,(R Z5334 u114 114),Z881,Z881⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z6999 u28 28) u92 92),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u57 Z2941 57),(R Z4099 u114 114)⟩,⟨⟨(R u7 Z1132 7),(R Z5482 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z7578 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3261 u125 125),Z4431⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4964,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1473 u61 61),(R (R Z5690 u100 100) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2463,Z3564⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5238 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5852,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z2683,Z3773⟩,⟨⟨(R u84 Z945 84),(R Z5379 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1957 102),(R (R (R Z7136 u28 28) u74 74) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 (R u121 Z2997 121) 126),Z4223⟩,⟨⟨(R u71 Z1172 71),Z5514,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R (R Z7650 u28 28) u92 92),Z2207,Z2207⟩,Z3325,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5000 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z5762 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 (R u117 Z2544 117) 121),Z3616⟩,⟨⟨(R u7 Z719 7),(R Z5278 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z6254 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u54 (R (R Z2795 u38 38) u53 53) 54),Z3840⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),(R (R Z5405 u114 114) u120 120),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u7 Z1992 7),(R (R Z7333 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3055 121),(R Z4267 u100 100)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5556 u107 107) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u61 61),(R (R Z7739 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3386,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4688 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5611 u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z7768 u28 28) u92 92),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3456⟩,⟨⟨Z519,(R Z5048 u120 120),Z519,Z519⟩,⟨Z1582,(R Z5800 u107 107),Z1582,Z1582⟩,Z2629,Z3670⟩,⟨⟨(R u1 Z823 1),(R Z5310 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z6682,Z1788,Z1788⟩,(R u54 Z2881 54),Z4056⟩,⟨⟨(R u54 Z1089 54),(R (R Z5451 u100 100) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2048,(R (R (R Z7448 u28 28) u80 80) u92 92),Z2048,Z2048⟩,(R (R Z3232 u61 61) u64 64),Z4367⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4936,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1389 u92 92),(R Z5644 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2431,Z3517⟩,⟨⟨Z646,Z5217,Z646,Z646⟩,⟨Z1602,(R Z5827 u114 114),Z1602,Z1602⟩,Z2664,Z3733⟩,⟨⟨(R u84 Z891 84),Z5344,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7034,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2949 121),Z4119⟩,⟨⟨(R u7 Z1141 7),(R Z5491 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3294 126),(R Z4445 u114 114)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4976 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1490,(R (R Z5697 u100 100) u114 114),Z1490,Z1490⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3572⟩,⟨⟨(R (R Z699 u74 74) u80 80),(R Z5244 u120 120),(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5860 u114 114) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u117 Z2757 117),Z3793⟩,⟨⟨(R u84 Z952 84),(R Z5383 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1965 102),(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u57 Z3020 57),(R Z4229 u114 114)⟩,⟨⟨Z1191,(R (R Z5526 u100 100) u114 114),Z1191,Z1191⟩,⟨(R u108 Z2280 108),(R (R Z7690 u28 28) u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3333,(R Z4565 u114 114)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5019,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1547,(R Z5771 u120 120),Z1547,Z1547⟩,(R u121 (R u117 Z2551 117) 121),Z3632⟩,⟨⟨(R u71 Z745 71),(R Z5284 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z6394,Z1706,Z1706⟩,Z2832,Z3859⟩,⟨⟨(R Z1046 u53 53),Z5410,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z7343 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R Z4289 u114 114)⟩,⟨⟨(R u57 Z1250 57),(R Z5563 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R (R Z7743 u28 28) u92 92),Z2334,Z2334⟩,Z3413,(R Z4639 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4723 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1336 u92 92),(R (R Z5622 u107 107) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2404,Z7777,Z2404,Z2404⟩,Z3471⟩,⟨⟨Z620,Z5056,Z620,Z620⟩,⟨Z1586,(R (R Z5806 u107 107) u114 114),Z1586,Z1586⟩,Z2637,Z3692⟩,⟨⟨(R u65 Z847 65),Z5314,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z6922 u28 28) u92 92),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2888,Z4071⟩,⟨⟨Z1114,(R Z5470 u120 120),Z1114,Z1114⟩,⟨(R u102 Z2058 102),(R Z7459 u80 80),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3246,(R Z4387 u107 107)⟩⟩,⟨⟨⟨Z247,Z4947,Z247,Z247⟩,⟨(R Z1393 u75 75),(R (R Z5666 u100 100) u114 114),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2443,Z3524⟩,⟨⟨Z651,Z5225,Z651,Z651⟩,⟨Z1606,(R Z5838 u114 114),Z1606,Z1606⟩,Z2668,Z3741⟩,⟨⟨Z917,(R (R Z5354 u100 100) u107 107),Z917,Z917⟩,⟨(R u102 Z1902 102),(R (R (R Z7085 u28 28) u74 74) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2955 121),Z4199⟩,⟨⟨(R u7 Z1148 7),(R Z5498 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z7596 u28 28) u92 92),Z2136,Z2136⟩,(R Z3315 u120 120),(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4983,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1498 u125 125),(R (R Z5706 u100 100) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2504 u80 80),Z3589⟩,⟨⟨(R Z703 u74 74),(R (R Z5255 u100 100) u120 120),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u1 Z1666 1),(R Z5867 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3824⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5390,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R (R Z7254 u28 28) u75 75) u92 92),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,(R u57 Z3030 57),(R Z4244 u120 120)⟩,⟨⟨(R Z1207 u20 20),Z5544,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z7696 u28 28) u92 92),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3372,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u75 75),(R Z5027 u107 107),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1556,(R Z5778 u114 114),Z1556,Z1556⟩,(R u54 Z2567 54),Z3644⟩,⟨⟨Z768,Z5290,Z768,Z768⟩,⟨Z1726,Z6486,Z1726,Z1726⟩,(R Z2846 u53 53),Z3863⟩,⟨⟨(R u117 Z1056 117),(R Z5419 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),(R (R Z7356 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4303 u120 120)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5574 u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2344 u125 125),(R (R Z7748 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425,(R Z4651 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26684 ok26684)
