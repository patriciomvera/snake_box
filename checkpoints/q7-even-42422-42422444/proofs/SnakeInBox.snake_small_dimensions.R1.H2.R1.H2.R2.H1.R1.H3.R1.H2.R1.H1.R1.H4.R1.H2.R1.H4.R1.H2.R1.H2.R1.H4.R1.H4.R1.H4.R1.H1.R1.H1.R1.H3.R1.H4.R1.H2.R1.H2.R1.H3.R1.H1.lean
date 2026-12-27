import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s36177 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7231862355198526914592) (lf 90117)) (node (lf 12013887651) (lf 1035945571368353878) (lf 12013887651) (lf 12013887651)) (node (lf 106115691405471) (lf 8043645207327418089526) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454570696) (lf 891809487940616200) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1663115) (lf 3260721) (lf 7305793449980110340134) (lf 1663115)) (node (lf 129204361715875) (lf 1035933477612863552) (lf 129204361715875) (lf 129204361715875)) (node (lf 55531042054213) (lf 981894675970031688) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 828750301761896460) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161207443) (lf 3424613) (lf 7969930296323065118788) (lf 14161207443)) (node (lf 12953460911) (lf 1008906378532012060) (lf 12953460911) (lf 12953460911)) (node (lf 15772278987) (lf 9150639028225121796196) (lf 15772278987) (lf 15772278987)) (node (lf 1071985919098699946) (lf 7305658332095684329492) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 837756402512576650) (lf 9060384796) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 8855446076609906933904) (lf 909808493555515400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204359) (lf 3211535) (lf 891813892027105312) (lf 1204359)) (node (lf 15369281699) (lf 1117021359509012586) (lf 15369281699) (lf 15369281699)) (node (lf 35738356162593) (lf 8265105215404137693238) (lf 35738356162593) (lf 35738356162593)) (node (lf 745501) (lf 891820483057057800) (lf 745501) (lf 745501))) (node (node (lf 647215) (lf 3244351) (lf 972878685991010346) (lf 647215)) (node (lf 97318390292645) (lf 131951596798036) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834058006599) (lf 8855446071655795523656) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83572884127876) (lf 3375473) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187619) (lf 963875879145439260) (lf 3557187619) (lf 3557187619)) (node (lf 15906513037) (lf 1103490770289606676) (lf 15906513037) (lf 15906513037)) (node (lf 62129856897071) (lf 7969786154746709934100) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4228128799) (lf 136348770959388) (lf 4228128799) (lf 4228128799)) (node (lf 12953526453) (lf 1080958476085788716) (lf 12953526453) (lf 12953526453)) (node (lf 5704933397) (lf 1071939182068416520) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 972878684648833046) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 3195163) (lf 7305658340891777351716) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 810742501127651372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115288670369) (lf 1035930175722389562) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008926177661403294) (lf 5682263784414951669772) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 7600842271574581133446) (lf 3227975) (lf 7674737344151785357360) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1035953268822163556) (lf 1433647) (lf 1433647)) (node (lf 8486466157489704943750) (lf 1035951066443415636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 8781587004781436207116) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118209782161559) (lf 3506553) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 119852807913500) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712335) (lf 1103490773510832196) (lf 1712335) (lf 1712335)) (node (lf 16040943791) (lf 8781532965983954173972) (lf 16040943791) (lf 16040943791))) (node (node (lf 53330676293661) (lf 1008908580172857402) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559987) (lf 864790090139303988) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384967) (lf 891800691847462920) (lf 14564384967) (lf 14564384967)) (node (lf 2105533) (lf 8781623039076013375510) (lf 2105533) (lf 2105533)))) (node (node (node (lf 581639) (lf 3227943) (lf 7969885242734605287460) (lf 581639)) (node (lf 1515687) (lf 900819991233364022) (lf 1515687) (lf 1515687)) (node (lf 6644359235) (lf 1026926274868314176) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214162190496) (lf 6124994649384040972300) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 14027071633) (lf 3277139) (lf 1071965575314260038) (lf 14027071633)) (node (lf 12819226795) (lf 819754091852234780) (lf 12819226795) (lf 12819226795)) (node (lf 13490512069) (lf 8412724221582542372950) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 6493974571253223391252) (lf 2040009) (lf 2040009))) (node (node (lf 828750302635278484) (lf 98966248153140) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638307581975) (lf 1080983764853276700) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716473473078771728) (lf 882782497342062600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177905) (lf 6493974572352735019030) (lf 16175177905) (lf 16175177905))) (node (node (lf 8265006124671624741008) (lf 123154362794068) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559221) (lf 1080962874132299828) (lf 12953559221) (lf 12953559221)) (node (lf 66526426882133) (lf 882796790993436680) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105537) (lf 828755800259641370) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 6494001599448057430048) (lf 155659)) (node (lf 29140078338083) (lf 1026940568519524359) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575607) (lf 900819986669961270) (lf 12953575607) (lf 12953575607)) (node (lf 9150593986187843141784) (lf 104465953177608) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 9887652990688889487364) (lf 3391797) (lf 7674737338654227218470) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 109961364013128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940559313576148996) (lf 1053952271081701448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 195719848542276) (lf 7674566187574735667212) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1220629) (lf 3408231) (lf 7969930297422576746566) (lf 1220629)) (node (lf 11879686289) (lf 1080963973643681820) (lf 11879686289) (lf 11879686289)) (node (lf 129206509461699) (lf 134701314785288) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 8781397857995132813332) (lf 15906726061) (lf 15906726061))) (node (node (lf 8043618172539877081226) (lf 117657073008668) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 8043618180232095678508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933443) (lf 693636807732150280) (lf 5704933443) (lf 5704933443)) (node (lf 1108019663920054450) (lf 828755799991205910) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1335435) (lf 3326223) (lf 7674701306558673305632) (lf 1335435)) (node (lf 15369347237) (lf 102264782405660) (lf 15369347237) (lf 15369347237)) (node (lf 175926222913568) (lf 8265123229802647207990) (lf 175926222913568) (lf 175926222913568)) (node (lf 1567305452923551772) (lf 1071964470836232200) (lf 1567305452923551772) (lf 1567305452923551772))) (node (node (lf 1302673) (lf 3375425) (lf 7674737340853250474026) (lf 1302673)) (node (lf 95119232770189) (lf 1026938372986011734) (lf 95119232770189) (lf 95119232770189)) (node (lf 98530627489893313900199942) (lf 1026938369496236116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208364209366475784230) (lf 882806691430170636) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 98966248267908) (lf 3482023) (lf 98966248267908) (lf 98966248267908)) (node (lf 3691405331) (lf 1035933474257109020) (lf 3691405331) (lf 3691405331)) (node (lf 129756332376204) (lf 1103489671583268896) (lf 129756332376204) (lf 129756332376204)) (node (lf 110620845065368920025317422) (lf 891813891221798932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805829787) (lf 963864887317676076) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 8412697176895033917484) (lf 16711622837) (lf 16711622837)) (node (lf 5704818709) (lf 882790193923571720) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 7674701301061115166742) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3178785) (lf 7305703376888051138596) (lf 4630814725)) (node (lf 11745419427) (lf 981879286968041516) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 8265105217603160948794) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510223393) (lf 6272559594774731063308) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473613) (lf 3408201) (lf 8781623053369664536624) (lf 3288473613)) (node (lf 7449485359) (lf 810742494416699420) (lf 7449485359) (lf 7449485359)) (node (lf 40136939708425) (lf 1035953265466703956) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023753) (lf 7453160227091591118868) (lf 15504023753) (lf 15504023753))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 128649974677532) (lf 103915996995749) (lf 103915996995749)) (node (lf 16040714443) (lf 1103500669249847366) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 8781541973183208931348) (lf 1974385) (lf 1974385))) (node (node (lf 10625756967207516209168) (lf 900825487919087680) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911276715) (lf 8412580087702768582708) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415255) (lf 1071944679626637320) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753864851644) (lf 7010483408616565243930) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1188959098322862084) (lf 3162411) (lf 828759099599880230) (lf 1188959098322862084)) (node (lf 1515697) (lf 1008906382290452534) (lf 1515697) (lf 1515697)) (node (lf 14161584323) (lf 8043744292016778559552) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7305586270103599759372) (lf 7181492323) (lf 7181492323))) (node (node (lf 1543675923) (lf 3408215) (lf 972891881070067792) (lf 1543675923)) (node (lf 16040583343) (lf 98961684070428) (lf 16040583343) (lf 16040583343)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098570) (lf 7674566191972782178324) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 972878685320454294) (lf 10201653332) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11437512780695877238806) (lf 1053965465221333020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16174948559) (lf 972854491231649800) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 7674566193072293806102) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2885984291) (lf 126452897726548) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 9150548929844295155764) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 972868784883023880) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952545) (lf 909828290133966874) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 7674593220167616217120) (lf 548883)) (node (lf 55528894275589) (lf 1026943869403299936) (lf 55528894275589) (lf 55528894275589)) (node (lf 105015911309471) (lf 981884780365381686) (lf 105015911309471) (lf 105015911309471)) (node (lf 6107586587) (lf 114361557975048) (lf 6107586587) (lf 6107586587))) (node (node (lf 774698310208405636) (lf 3359031) (lf 7969930279830390702118) (lf 774698310208405636)) (node (lf 1417261) (lf 1053952274168889416) (lf 1417261) (lf 1417261)) (node (lf 15369543875) (lf 8265105225299742343240) (lf 15369543875) (lf 15369543875)) (node (lf 15369789637) (lf 828753600296828940) (lf 15369789637) (lf 15369789637))) (node (node (lf 46731190509573) (lf 3391851) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460881) (lf 963872580610506780) (lf 12953460881) (lf 12953460881)) (node (lf 14027415749) (lf 134703462531080) (lf 14027415749) (lf 14027415749)) (node (lf 1941733) (lf 7305676346494193844244) (lf 1941733) (lf 1941733))) (node (node (lf 15944730714125) (lf 123154362794012) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 8043681230626878980140) (lf 12416639157) (lf 12416639157)) (node (lf 102157552558725185994768402) (lf 765694402843820040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 7231916392896497319958) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3277077) (lf 7969876233336327274528) (lf 1597603)) (node (lf 99517413499013) (lf 117657945423900) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 8486511180285328752694) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843415) (lf 1071965570347876360) (lf 1843415) (lf 1843415))) (node (node (lf 1433739) (lf 3522881) (lf 891813893100847152) (lf 1433739)) (node (lf 103915460010125) (lf 1117010365533585494) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 1117010363385823316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1071957875780075532) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256777031044682629126) (lf 3424627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 963880277192015900) (lf 12148170899) (lf 12148170899)) (node (lf 5436465227) (lf 1103490771497566246) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 1071957876316946452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671579287) (lf 1116987274648551468) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184537) (lf 9150566939844758159404) (lf 136902151184537) (lf 136902151184537)) (node (lf 65426915254343) (lf 972862187813158920) (lf 65426915254343) (lf 65426915254343)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 11074183301) (lf 3326241) (lf 882806693040783396) (lf 11074183301)) (node (lf 15503646887) (lf 98966247735348) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 9150566947541339553850) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821465) (lf 7231790286609372577804) (lf 17248821465) (lf 17248821465))) (node (node (lf 5435957257) (lf 3195211) (lf 972881985465417790) (lf 5435957257)) (node (lf 4228243495) (lf 94563637493788) (lf 4228243495) (lf 4228243495)) (node (lf 48933703852101) (lf 1080990361923141716) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 6125012668180596998164) (lf 2040039) (lf 2040039))) (node (node (lf 119307280507029) (lf 105562176487435) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 1008923970718318620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 675616911396012040) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 8781587009179482718228) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 106113677861009) (lf 109960223162440) (lf 106113677861009) (lf 106113677861009)) (node (lf 855787295844221098) (lf 7896107282434980642868) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577650887) (lf 855774093314916360) (lf 16577650887) (lf 16577650887)) (node (lf 2105535) (lf 7969714100451206758426) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1188989885118226438) (lf 3309867) (lf 855785095410728998) (lf 1188989885118226438)) (node (lf 90067113590792198824411146) (lf 900822190256619578) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 6272586616372495335436) (lf 7181459491) (lf 7181459491))) (node (node (lf 3422740499) (lf 3178845) (lf 7674737351848366751806) (lf 3422740499)) (node (lf 62126769446957) (lf 1035926877187244060) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 7231862348601457147924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 50031738740763) (lf 123155503964256) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 1080989262411497500) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948553) (lf 720657306387382280) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 6493992586751244533782) (lf 811059) (lf 811059))) (node (node (lf 3422904355) (lf 131950724382804) (lf 3422904355) (lf 3422904355)) (node (lf 35738356211759) (lf 8486511179185817124916) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691792317210438565960) (lf 882798990016725000) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 7305703374689027883040) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1117015862219309152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 1053942375477051446) (lf 12819292335) (lf 12819292335)) (node (lf 14698504347) (lf 891817184522125320) (lf 14698504347) (lf 14698504347))) (node (node (lf 253963) (lf 3359035) (lf 7969786166841337839658) (lf 253963)) (node (lf 26941055082509) (lf 123155503644756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026930679425286276) (lf 9150548940839411433544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 828755799320117260) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645083369476) (lf 3162479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8855301943827497320592) (lf 1035930175722176540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13624713357) (lf 1103463281961631756) (lf 13624713357) (lf 13624713357)) (node (lf 62129856929895) (lf 7231916391796985692180) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1946329101) (lf 126450682527755) (lf 1946329101) (lf 1946329101)) (node (lf 136902151184567) (lf 1008900880974118956) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 891795194289242120) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 882806692101259286) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 7969885240535582031904) (lf 1409359877)) (node (lf 1368103) (lf 126454038577180) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 963872580610719802) (lf 141300197744801) (lf 141300197744801)) (node (lf 1794255) (lf 972891874627551240) (lf 1794255) (lf 1794255))) (node (node (lf 1695879) (lf 3195205) (lf 7305793455477668479024) (lf 1695879)) (node (lf 8707655931444491223180) (lf 1035951069798908000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7896134315035445444742) (lf 1053962166686400596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 7674737324360576057356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 100615582834835) (lf 3408249) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 1053952271081603100) (lf 12550824099) (lf 12550824099)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 7305793440084505690132) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302679) (lf 1035926879402246196) (lf 1302679) (lf 1302679)) (node (lf 34638576050203) (lf 8043618184630142189620) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104419557713788998) (lf 792721498568917000) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249018041) (lf 7969885235038023893014) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1105927) (lf 3260709) (lf 7305766427282834440228) (lf 1105927)) (node (lf 12416508069) (lf 1035926880543096884) (lf 12416508069) (lf 12416508069)) (node (lf 5033730115) (lf 7896107289032050409536) (lf 5033730115) (lf 5033730115)) (node (lf 17248821409) (lf 7969660049559096819724) (lf 17248821409) (lf 17248821409))) (node (node (lf 10805715085) (lf 3178833) (lf 1071964475802632260) (lf 10805715085)) (node (lf 11879702695) (lf 1026915279751708700) (lf 11879702695) (lf 11879702695)) (node (lf 12101460473106039095364) (lf 1117024657037197396) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040037) (lf 7674539170375017906196) (lf 2040037) (lf 2040037))) (node (node (lf 101715631349909) (lf 126452897726475) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857884217955877012) (lf 1008926169741606940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 747674506507681800) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 7305604289999667413014) (lf 16175194321) (lf 16175194321))) (node (node (lf 864779649745617040) (lf 119855827861588) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 855786745484361882) (lf 1008905279020630068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076770979996205891734) (lf 972867685371379720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999085758) (lf 6494001596149522546714) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 614411) (lf 3522861) (lf 936849888703545382) (lf 614411)) (node (lf 129204361732267) (lf 900825488791502912) (lf 129204361732267) (lf 129204361732267)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 7969687071156861091852) (lf 15369789603) (lf 15369789603))) (node (node (lf 12013707411) (lf 3514795) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 900819985864507420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12175328519692063694858) (lf 8855491117547673960538) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1071986469458690250) (lf 6272640663966070390804) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 102815008776339) (lf 131951596986480) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802102669463) (lf 1080992560946429980) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948497) (lf 101165002031112) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 7674584207470803320854) (lf 2007267) (lf 2007267))) (node (node (lf 15235063971) (lf 981902375839809622) (lf 15235063971) (lf 15235063971)) (node (lf 11732417495893667069982) (lf 8855274924974350483510) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 119311441666201) (lf 972870983906312200) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 6125057710773940551712) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7305649331493499338784) (lf 155653)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 12953575611) (lf 8412580088802280210486) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627905540248) (lf 909823886718533640) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1155085) (lf 3309873) (lf 7674728331454972461094) (lf 1155085)) (node (lf 129205167055019) (lf 1053947876122378304) (lf 129205167055019) (lf 129205167055019)) (node (lf 55530236715013) (lf 1008916274136907848) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442787) (lf 7231844329804901122060) (lf 15772442787) (lf 15772442787))) (node (node (lf 12013756563) (lf 3457381) (lf 8781623064364780814404) (lf 12013756563)) (node (lf 16174686383) (lf 1026920777309929500) (lf 16174686383) (lf 16174686383)) (node (lf 14698504387) (lf 134699569741832) (lf 14698504387) (lf 14698504387)) (node (lf 16175177963) (lf 7453232284685629177876) (lf 16175177963) (lf 16175177963))) (node (node (lf 981871590588432522) (lf 5637373963) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7010591510958326464662) (lf 7896026213243641315372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 936830091722391560) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 3244303) (lf 936849888300892192) (lf 1335431)) (node (lf 99517413499043) (lf 94568200896540) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028272) (lf 8412679167994082541622) (lf 175926223028272) (lf 175926223028272)) (node (lf 794709) (lf 909834881834975240) (lf 794709) (lf 794709))) (node (node (lf 81605370723245044590002182) (lf 3277119) (lf 7305793452179133595690) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 136349643374676) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 7674638245168773726220) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 98966248267922) (lf 3408241) (lf 98966248267922) (lf 98966248267922)) (node (lf 3557187603) (lf 981890277923356700) (lf 3557187603) (lf 3557187603)) (node (lf 15906414733) (lf 1103489670912180246) (lf 15906414733) (lf 15906414733)) (node (lf 61030076833871) (lf 8781442893991406600212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2080595991) (lf 810742499986800684) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703129) (lf 8043744281021662281772) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385285) (lf 720660604922314760) (lf 5973385285) (lf 5973385285)) (node (lf 2023655) (lf 1071957876451164182) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 3244315) (lf 828755800930730020) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 819749700382408748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 1053944574500307002) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3260743) (lf 7969885249331675054128) (lf 1187857)) (node (lf 3288719403) (lf 1080989265095950436) (lf 3288719403) (lf 3288719403)) (node (lf 1646665) (lf 1053965465221333076) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615985488019) (lf 3539321) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856932) (lf 123151745450012) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040730831) (lf 1103500669115629636) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 7453376399873705295892) (lf 16040911055) (lf 16040911055))) (node (node (lf 10625612834976808796176) (lf 1080966174479351866) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105016045559979) (lf 7896071253637961613364) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577667287) (lf 909815090625380360) (lf 16577667287) (lf 16577667287)) (node (lf 2007277) (lf 6051252716781923729434) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1237127) (lf 3260711) (lf 8781541981979301953572) (lf 1237127)) (node (lf 12416589989) (lf 100065759363126) (lf 12416589989) (lf 12416589989)) (node (lf 97322144410151951708749891) (lf 1035933474257272896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683))) (node (node (lf 14027202705) (lf 3391829) (lf 936859785516154954) (lf 14027202705)) (node (lf 16040452267) (lf 837768490630152220) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013063) (lf 8486511197877514797142) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117024664420122824) (lf 828750302298767380) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 972865490711134356) (lf 102264783036474) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 65424633159703) (lf 1117012562409111580) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901350691461298454544) (lf 891789696731021320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952529) (lf 7010483406417541988374) (lf 17248952529) (lf 17248952529))) (node (node (lf 1008911880453030032) (lf 123151745449995) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953559213) (lf 8265105214304626065460) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348809) (lf 891803990382395400) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018097) (lf 7305676349792728727578) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286731) (lf 3211529) (lf 828753601639006240) (lf 286731)) (node (lf 55528894275619) (lf 1026940571136852058) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 8486403093894271664182) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454455960) (lf 107764488110088) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 9887652997285959254020) (lf 3424565) (lf 7969885243834116915238) (lf 9887652997285959254020)) (node (lf 8633913991695816810634) (lf 963880281621315656) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 97926681115941660810297348) (lf 1080973869248577608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 195719848542244) (lf 7969714092754625363980) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 29139004465171) (lf 3424615) (lf 8781623065464292442182) (lf 29139004465171)) (node (lf 16174686381) (lf 864793387331960860) (lf 16174686381) (lf 16174686381)) (node (lf 129207314800843) (lf 134701985955848) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 6494019607249497178132) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236565) (lf 119855827861532) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 864785692092792876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 720658405899026440) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 7231889371298733047830) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597579) (lf 3178773) (lf 7305793446681575456800) (lf 1597579)) (node (lf 12148056197) (lf 105563317338140) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 8412697182392592056374) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101288663) (lf 909835981346619400) (lf 15101288663) (lf 15101288663))) (node (node (lf 1433745) (lf 3408193) (lf 7969885246033140170794) (lf 1433745)) (node (lf 103915460059277) (lf 1035945572240769110) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217785703672605851654) (lf 1035945568885194836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 891813890684928012) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1053947873035026460) (lf 12282405043) (lf 12282405043)) (node (lf 129755929673868) (lf 1103490771094913056) (lf 129755929673868) (lf 129755929673868)) (node (lf 13503521126143666798638) (lf 909828289731313684) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805829783) (lf 981879286095626284) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 8486484153190006341676) (lf 136901614280857) (lf 136901614280857)) (node (lf 12544182333624451366932) (lf 891797393312530440) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 7969849206241004863510) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 7674638258362913259556) (lf 10000375941)) (node (lf 12282290339) (lf 1008900884732313644) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545776) (lf 8265123232001670463546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 6493920523659648335884) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435957261) (lf 3424585) (lf 891817192172601406) (lf 5435957261)) (node (lf 3154468903) (lf 819749693805658140) (lf 3154468903) (lf 3154468903)) (node (lf 48933703852103) (lf 1053967664244621396) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 7674521155976508391444) (lf 1892581) (lf 1892581))) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995733) (lf 131948912214044) (lf 103915996995733) (lf 103915996995733)) (node (lf 1695943) (lf 1103512763877933126) (lf 1695943) (lf 1695943)) (node (lf 62129856716849) (lf 7969903248337021779988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106113677910169) (lf 1008911878707740736) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 8486367063997741006900) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134471) (lf 765702099425329160) (lf 14430134471) (lf 14430134471)) (node (lf 17249001711) (lf 7231844337501482516506) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 7305703377987562766374) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 1035927980054724662) (lf 101166882275492) (lf 101166882275492)) (node (lf 15235326147) (lf 8265105220901695832128) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 7674521151578461880332) (lf 6913024067) (lf 6913024067))) (node (node (lf 1812111379) (lf 3490135) (lf 1071975470918910040) (lf 1812111379)) (node (lf 1450033) (lf 963869282075574300) (lf 1450033) (lf 1450033)) (node (lf 14564270277) (lf 8412724223781565628506) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545429098538) (lf 7969714097152671875092) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 972878685320454292) (lf 10201686100) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 105015777091763) (lf 1080987063388209180) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 1071933684510195720) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 7969714098252183502870) (lf 974947) (lf 974947))) (node (node (lf 2886000675) (lf 126450682986507) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 8265123228703135580212) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 1071947978161569800) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952513) (lf 936849887898239002) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 7969741125347505913888) (lf 548899)) (node (lf 10773132750418740527108) (lf 1035951068658057312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325111) (lf 1008906378532257846) (lf 12819325111) (lf 12819325111)) (node (lf 6107521051) (lf 118759604551688) (lf 6107521051) (lf 6107521051))) (node (node (lf 253969) (lf 3408183) (lf 8781623047872106397734) (lf 253969)) (node (lf 26941055131685) (lf 1117002668952191048) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369576645) (lf 8412679177889687191624) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 7305658327697637818380) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 981886979388424220) (lf 16174817457) (lf 16174817457)) (node (lf 15906513099) (lf 134703730999304) (lf 15906513099) (lf 15906513099)) (node (lf 15906676909) (lf 7674611227969055965204) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946378261) (lf 123154631229468) (lf 1946378261) (lf 1946378261)) (node (lf 101717107974297) (lf 8265042159511796252716) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698602707) (lf 792716001010696200) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 8781532972581023940640) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 119856968712220) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843407) (lf 936859778536783880) (lf 1843407) (lf 1843407))) (node (node (lf 1695883) (lf 3547567) (lf 936849889374634032) (lf 1695883)) (node (lf 130303739076749) (lf 1008926173499752538) (lf 130303739076749) (lf 130303739076749)) (node (lf 113812943986883) (lf 1008926169741606996) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040911015) (lf 7305766414088694906892) (lf 16040911015) (lf 16040911015))) (node (node (lf 10256777044238822162438) (lf 3473779) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550856883) (lf 981894675969933340) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 1103500667102363686) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 7305766418486741418004) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095707) (lf 98965106884660) (lf 12819095707) (lf 12819095707)) (node (lf 16711622809) (lf 8412724198492798189612) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 738678302235164680) (lf 48934106488855) (lf 48934106488855)) (node (lf 25233924214) (lf 8781532967083465801750) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 891813892295540772) (lf 13221666949)) (node (lf 127005875298467) (lf 963869286505037876) (lf 127005875298467) (lf 127005875298467)) (node (lf 9445602263833815416992) (lf 8412724206189379584058) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101272225) (lf 7305577262904345001996) (lf 15101272225) (lf 15101272225))) (node (node (lf 3288604689) (lf 3244363) (lf 891820490707484740) (lf 3288604689)) (node (lf 7449468967) (lf 963864884028997660) (lf 7449468967) (lf 7449468967)) (node (lf 44535120437257) (lf 1117019159478976596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 6493947549655459119124) (lf 1892553) (lf 1892553))) (node (node (lf 101715631349911) (lf 109960223064075) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759972) (lf 1026938369496236060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412361) (lf 693631310173929480) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792661942320) (lf 8781623037976501747732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 123705863905425) (lf 1008916276754251848) (lf 123705863905425) (lf 123705863905425)) (node (lf 855787295844221082) (lf 9150485879449511854132) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430036119) (lf 882795691481792520) (lf 14430036119) (lf 14430036119)) (node (lf 2023663) (lf 6493992588950267789338) (lf 2023663) (lf 2023663)))) (node (node (node (lf 106507) (lf 3391789) (lf 882806693175001126) (lf 106507)) (node (lf 90068884478223274941366282) (lf 102264782618682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779))) (node (node (lf 5570224147) (lf 3318163) (lf 7969885257028256448574) (lf 5570224147)) (node (lf 62126769446929) (lf 1053941275965161500) (lf 62126769446929) (lf 62126769446929)) (node (lf 58829174300739) (lf 9150593986731289870426) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 7305649324896429572116) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85231410240267290920763402) (lf 125354527219812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 1053968763756265500) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027399313) (lf 738671705165299720) (lf 14027399313) (lf 14027399313)) (node (lf 679987) (lf 828752501456273430) (lf 679987) (lf 679987))) (node (node (lf 11208532131) (lf 136348502523988) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211743) (lf 8855446060660679245876) (lf 35738356211743) (lf 35738356211743)) (node (lf 12691900403601495457864) (lf 891806189405683720) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195139) (lf 7674737332057157451802) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 7674638256163890004000) (lf 1204357)) (node (lf 10773348927599370608644) (lf 1117018060974129252) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819292319) (lf 1080963973643927606) (lf 12819292319) (lf 12819292319)) (node (lf 120410617757850) (lf 909831583300042760) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 385035) (lf 3391803) (lf 855785095679164458) (lf 385035)) (node (lf 1351106279510458404) (lf 125354526933076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 7305676342096147333132) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 1080966172666970140) (lf 1466419) (lf 1466419)) (node (lf 15906463885) (lf 1103490769752735756) (lf 15906463885) (lf 15906463885)) (node (lf 62129856929871) (lf 7305703368091958116372) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302559) (lf 126453166161948) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 1026915279752036396) (lf 12416639129) (lf 12416639129)) (node (lf 14698569875) (lf 909809593067159560) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 891813891356016662) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 3293463) (lf 7674755349754201849888) (lf 2483101701)) (node (lf 30239724199971) (lf 128653061865500) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557171377) (lf 981886979388637242) (lf 106115557171377) (lf 106115557171377)) (node (lf 1794207) (lf 1071971067906097160) (lf 1794207) (lf 1794207))) (node (node (lf 1433759) (lf 3342661) (lf 7674728336952530599984) (lf 1433759)) (node (lf 8707709976289488486540) (lf 1053965468308422752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486430125394151096454) (lf 1080983764853276756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 7969885229540465754124) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 1080973869248479260) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 134703463465030) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 7453367392674450538516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1564831) (lf 1116991672695062580) (lf 1564831) (lf 1564831)) (node (lf 1414164371814629418) (lf 8264979113515059462196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511405016791359471638) (lf 101165807435784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16711884985) (lf 7674755344256643710998) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 73735) (lf 3309861) (lf 7674701308757696561188) (lf 73735)) (node (lf 1368229) (lf 1053941279052611636) (lf 1368229) (lf 1368229)) (node (lf 5570601027) (lf 963875879145603136) (lf 5570601027) (lf 5570601027)) (node (lf 141302345441489) (lf 8781316788803793485836) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11879456909) (lf 3211601) (lf 909835988728627270) (lf 11879456909)) (node (lf 12819243183) (lf 1035922479140667420) (lf 12819243183) (lf 12819243183)) (node (lf 12101460473106039095304) (lf 8265123247394833252438) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876169) (lf 7969687075554907602964) (lf 1876169) (lf 1876169))) (node (node (lf 119307817394325) (lf 136348502523915) (lf 119307817394325) (lf 119307817394325)) (node (lf 9002857885867424645268) (lf 1026940568519524380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843385361) (lf 765688905285599240) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194289) (lf 7674539171474529533974) (lf 16175194289) (lf 16175194289))) (node (node (lf 1008894837821472912) (lf 119852807913483) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559227) (lf 1026919677798547508) (lf 12953559227) (lf 12953559227)) (node (lf 1777753) (lf 792724797103849480) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 828753601236353050) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1155211) (lf 3178801) (lf 972878685722574886) (lf 1155211)) (node (lf 102815948431523) (lf 105563317502016) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734143692867) (lf 8486511185782886891584) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 6051252709085342334988) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161191059) (lf 3539297) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 11879702701) (lf 100061195714588) (lf 11879702701) (lf 11879702701)) (node (lf 99740291233317385788735498) (lf 9150639022727563657306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 6494001592850987663380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 120407194820755) (lf 136349643497592) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 1117021358502264860) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353737) (lf 855765297221763080) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 7969732112650693017622) (lf 2007219) (lf 2007219))) (node (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 11732412989545260630046) (lf 7379562420672666271798) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762043033) (lf 101166881308680) (lf 136903762043033) (lf 136903762043033)) (node (lf 3318163) (lf 6272631663363885400096) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7674584212968361459744) (lf 286725)) (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570648) (lf 936845484885409800) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 80999653353768227677749252) (lf 3326257) (lf 7969876236634862157862) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 1080969473886650432) (lf 129205167022243) (lf 129205167022243)) (node (lf 55531042021381) (lf 1026930672914825288) (lf 55531042021381) (lf 55531042021381)) (node (lf 8634112179769926238370) (lf 7305631306099873546252) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161240211) (lf 3539301) (lf 7969903275824812474438) (lf 14161240211)) (node (lf 132504104607919) (lf 1035927976698888220) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772246211) (lf 134700240912392) (lf 15772246211) (lf 15772246211)) (node (lf 15906726117) (lf 7674593213570546450452) (lf 15906726117) (lf 15906726117))) (node (node (lf 981886983952621706) (lf 9328820252) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9076653869361651925158) (lf 8633895976193365557292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 972858889278226440) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597575) (lf 3260687) (lf 972878685319921696) (lf 1597575)) (node (lf 125906229436579) (lf 98966247473180) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926223028256) (lf 8486466144289054965814) (lf 175926223028256) (lf 175926223028256)) (node (lf 794653) (lf 936856480001851400) (lf 794653) (lf 794653))) (node (node (lf 1187979) (lf 3309887) (lf 7969876238833885413418) (lf 1187979)) (node (lf 97318390292621) (lf 981902376712224854) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687899719) (lf 981902372551442516) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 7969786150348663422988) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 810731505810817156) (lf 3441009) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 1008911876090232860) (lf 3959873587) (lf 3959873587)) (node (lf 129756332376260) (lf 1103490770423824406) (lf 129756332376260) (lf 129756332376260)) (node (lf 61030076833839) (lf 855785094202769428) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 4228112411) (lf 819749699241558060) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 8265105209906579554348) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973385237) (lf 747682203089190920) (lf 5973385237) (lf 5973385237)) (node (lf 2023639) (lf 7231979443291280621590) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483200005) (lf 3277083) (lf 7305676355290286866468) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 94568201224236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197695649) (lf 1080966172667183162) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510288977) (lf 6051198665889813790732) (lf 6510288977) (lf 6510288977))) (node (node (lf 1140957193) (lf 3293511) (lf 7969903263730184568880) (lf 1140957193)) (node (lf 3288719399) (lf 1117019161626607718) (lf 3288719399) (lf 3288719399)) (node (lf 44535120453701) (lf 1080987063388209236) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 6272568606372032331796) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856916) (lf 125351037141020) (lf 169328347856916) (lf 169328347856916)) (node (lf 13893198023) (lf 1103492972668338246) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023))) (node (node (lf 10625756950164884652048) (lf 1116994971229945914) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105016045559963) (lf 8043645206227906461748) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384919) (lf 936836688792256520) (lf 14564384919) (lf 14564384919)) (node (lf 2007229) (lf 6125039693076896153626) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1368199) (lf 3309863) (lf 7969930278730879074340) (lf 1368199)) (node (lf 1450149) (lf 963870386016665654) (lf 1450149) (lf 1450149)) (node (lf 13356277955) (lf 1053947873035190336) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483))) (node (node (lf 936845490254913676) (lf 3490133) (lf 972888582535184458) (lf 936845490254913676)) (node (lf 12819226791) (lf 864790088797028380) (lf 12819226791) (lf 12819226791)) (node (lf 14027399367) (lf 8634085150467459645526) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 7305631310497920057364) (lf 1925227) (lf 1925227))) (node (node (lf 7969822190145161576596) (lf 105563317919808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437512784544503578662) (lf 1026943867054456860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14027448521) (lf 909804095508938760) (lf 14027448521) (lf 14027448521)) (node (lf 17248952497) (lf 7231844335302459260950) (lf 17248952497) (lf 17248952497))) (node (node (lf 1335331) (lf 123154631229524) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 8412679166894570913844) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769431) (lf 909818389160312840) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 7305703371390492999706) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 7231871362397781671968) (lf 548875)) (node (lf 29140078338053) (lf 1117012562409111559) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 8855337975369133785142) (lf 12953575583) (lf 12953575583)) (node (lf 1794139) (lf 108863999754248) (lf 1794139) (lf 1794139))) (node (node (lf 11611021453) (lf 3473717) (lf 8781541983078813581350) (lf 11611021453)) (node (lf 8633913990596238000266) (lf 981894680130830408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 11953940565910847266820) (lf 1117002666804412488) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 46732801122323) (lf 3457383) (lf 8781623070961850581072) (lf 46732801122323)) (node (lf 106114751766673) (lf 900822184887795740) (lf 106114751766673) (lf 106114751766673)) (node (lf 129207314768067) (lf 16443179016) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974509) (lf 828755799856988180) (lf 1974509) (lf 1974509))) (node (node (lf 18143888236557) (lf 119852807454731) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 900814489111822380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151171) (lf 738672804676943880) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 7674611229068567592982) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3195157) (lf 7453367399271520305184) (lf 1335443)) (node (lf 15369412773) (lf 109961363914780) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421873) (lf 8855419040162426601526) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101288655) (lf 936857579513495560) (lf 15101288655) (lf 15101288655))) (node (node (lf 1695889) (lf 3440961) (lf 8781541985277836836906) (lf 1695889)) (node (lf 97318390243469) (lf 1053959970750283862) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 1053959967663112276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007367) (lf 936849886958714892) (lf 15504007367) (lf 15504007367))) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 1080969471201902620) (lf 12550840499) (lf 12550840499)) (node (lf 129756332327052) (lf 1103500666968145956) (lf 129756332327052) (lf 129756332327052)) (node (lf 13503521126143398363182) (lf 936849887495585812) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12819112095) (lf 1053936879865249836) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 8634058105779951190060) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 909811792090447880) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 12282355879) (lf 1116987275789402156) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545760) (lf 8412697184591615311930) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401054597152) (lf 828743704692031500) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 2214731785) (lf 3457353) (lf 909831590682116158) (lf 2214731785)) (node (lf 4228243499) (lf 837764092583575580) (lf 4228243499) (lf 4228243499)) (node (lf 44535120453641) (lf 1080989262411497556) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175128777) (lf 7969669061156398088212) (lf 16175128777) (lf 16175128777))) (node (node (lf 7896026205551422750854) (lf 10201653259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 136347495596060) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714439) (lf 1103500669920936016) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 8781559987581718446100) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 123705863954585) (lf 1035933476740448320) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 8855301945472603127860) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134423) (lf 792723697592205320) (lf 14430134423) (lf 14430134423)) (node (lf 2105591) (lf 7305631313796454940698) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740205138888510980100) (lf 3244331) (lf 7674638259462424887334) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1080963976328511542) (lf 1400875) (lf 1400875)) (node (lf 13624729795) (lf 8486466149786613104704) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 7969669056758351577100) (lf 6913024035) (lf 6913024035))) (node (node (lf 5570207763) (lf 3277145) (lf 7305793463174249873470) (lf 5570207763)) (node (lf 62126769446959) (lf 981883680853491740) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564335817) (lf 8486511200076538052698) (lf 14564335817) (lf 14564335817)) (node (lf 1630361895557480490) (lf 8781370836397368541204) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1269787) (lf 117657945825366) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 1117015860944044060) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 675621309442588680) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 6125057705276382412822) (lf 974899) (lf 974899))) (node (node (lf 3422871587) (lf 131950455947348) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244527) (lf 8412697181293080428596) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426865737) (lf 792726996127137800) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 972878684917268506) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 7305676353091263610912) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 1080987064931844192) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819325103) (lf 1026920777310175286) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 130854232637448) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 385041) (lf 3473719) (lf 828759099868315690) (lf 385041)) (node (lf 26941055131661) (lf 117657945423956) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495621) (lf 8634040106774604464200) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 7674593209172499939340) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182836931262867980292) (lf 3457387) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686353) (lf 1008908577555300380) (lf 16174686353) (lf 16174686353)) (node (lf 14027415693) (lf 134704133701640) (lf 14027415693) (lf 14027415693)) (node (lf 1941677) (lf 7969759133148945661972) (lf 1941677) (lf 1941677))) (node (node (lf 18143888187405) (lf 125353386082332) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 963864884029325356) (lf 12953526455) (lf 12953526455)) (node (lf 14430134467) (lf 101165136265224) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7674638250666331865110) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3211543) (lf 7453376406470775062560) (lf 1089541)) (node (lf 125905692565637) (lf 123155503644700) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744825) (lf 864793388674187322) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843359) (lf 972888576092618760) (lf 1843359) (lf 1843359))) (node (node (lf 1302663) (lf 3457347) (lf 972878686393663536) (lf 1302663)) (node (lf 6936768500368374268044) (lf 1026940572009267290) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023060679) (lf 1026940568519524436) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 7305793435686459179020) (lf 16577781959) (lf 16577781959))) (node (node (lf 10256777044239291965446) (lf 3252619) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 1008916274136809500) (lf 12282388643) (lf 12282388643)) (node (lf 7449747535) (lf 1103490772168654896) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 7674701299961603538964) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302683) (lf 963869285364187188) (lf 1302683) (lf 1302683)) (node (lf 9150449853405433594008) (lf 8486511174787770613804) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 47834326425623) (lf 747685501624123400) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 7453376400973216923670) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 936849888569327652) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 981883685014552628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 8486511182484352008250) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 7453151215494289850380) (lf 17248821457) (lf 17248821457))) (node (node (lf 5436088337) (lf 3293515) (lf 936856486981271620) (lf 5436088337)) (node (lf 7449600047) (lf 981879282806915100) (lf 7449600047) (lf 7449600047)) (node (lf 48933166948361) (lf 1080992560946430036) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081637) (lf 828747003763834900) (lf 16712081637) (lf 16712081637))) (node (node (lf 119307817394327) (lf 117656804573195) (lf 119307817394327) (lf 119307817394327)) (node (lf 9002857885867424759956) (lf 1035945568885194780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434569) (lf 720652908340805640) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723467824) (lf 5903651740395191353366) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 123708011454617) (lf 117656804573268) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844155546) (lf 963869282075836468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577650839) (lf 891802890870751240) (lf 16577650839) (lf 16577650839)) (node (lf 2023615) (lf 828752501724708890) (lf 2023615) (lf 2023615)))) (node (node (node (lf 221195) (lf 3440941) (lf 891813892429758502) (lf 221195)) (node (lf 90068884532267569981440010) (lf 963872585039921210) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15235375299) (lf 8855419045659984740416) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 7305604284502109274124) (lf 15772459235) (lf 15772459235))) (node (node (lf 10134659219) (lf 3440993) (lf 7969930293024530235454) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1080962874132037660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12175256455500754599946) (lf 8486529214475047567450) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 7674584206371291693076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85232590831888008332066826) (lf 126454038847590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 1080990361923141660) (lf 101717107859607) (lf 101717107859607)) (node (lf 16175079633) (lf 747678904554258440) (lf 16175079633) (lf 16175079633)) (node (lf 1666396739890462770) (lf 7231862349700968775702) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11476967587) (lf 136348770959444) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148511) (lf 8855473082258443518004) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904298930391) (lf 909820588183601160) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227907) (lf 7969885237237047148570) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 7969786161343779700768) (lf 1335429)) (node (lf 11611185315) (lf 1117019160485757030) (lf 11611185315) (lf 11611185315)) (node (lf 7084410014100092207262) (lf 1116992771199762486) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794715) (lf 936853181466918920) (lf 794715) (lf 794715))) (node (node (lf 385055) (lf 3440955) (lf 882806693443436586) (lf 385055)) (node (lf 1351106279510458380) (lf 126454038577236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 47833655337027) (lf 9150566955237920948296) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 7969759128750899150860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 900825483422728220) (lf 3691421747) (lf 3691421747)) (node (lf 15906513093) (lf 134702523645972) (lf 15906513093) (lf 15906513093)) (node (lf 62129856929839) (lf 7453277320681902964756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214846491) (lf 128652189450268) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 1035922479140995116) (lf 16711622839) (lf 16711622839)) (node (lf 981902380672499858) (lf 936831191234035720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2040055) (lf 909828289865531414) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630585349) (lf 3326231) (lf 7969930276531855818784) (lf 4630585349)) (node (lf 56628540137507) (lf 131951596797980) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557171361) (lf 1008908577555513402) (lf 106115557171361) (lf 106115557171361)) (node (lf 1761487) (lf 1071975465952673800) (lf 1761487) (lf 1761487))) (node (node (lf 1695903) (lf 3162439) (lf 7969876242132420296752) (lf 1695903)) (node (lf 8707709974640019669132) (lf 1080987066072694880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 1117012562409111636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127008828350631) (lf 8781541968785162420236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 1117002666804314140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448523) (lf 134704134553680) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 7674728321559367811092) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1318945) (lf 1008906381149601846) (lf 1318945) (lf 1318945)) (node (lf 1414164371814629402) (lf 8855274923874838855732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384979) (lf 855771894291628040) (lf 14564384979) (lf 14564384979)) (node (lf 9445854497302812229816) (lf 7969903249436533407766) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 188423) (lf 3162407) (lf 7674728330355460833316) (lf 188423)) (node (lf 12416589991) (lf 1080962876816883764) (lf 12416589991) (lf 12416589991)) (node (lf 5033746499) (lf 981890277923520576) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 5903633720499123699724) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940557) (lf 3244369) (lf 936857586492899398) (lf 14026940557)) (node (lf 16040468655) (lf 1053936877918584860) (lf 16040468655) (lf 16040468655)) (node (lf 114912455614661) (lf 8634058128869695373398) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040049) (lf 6125039689778361270292) (lf 2040049) (lf 2040049))) (node (node (lf 119309428007061) (lf 10201653276) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 1035947767908483100) (lf 1499191) (lf 1499191)) (node (lf 12396644407632502259728) (lf 792710503452475400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507191877809) (lf 6051252714582900473878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1008911880453079192) (lf 119856096297044) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12685107381) (lf 1035926877187506228) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348821) (lf 101166210138120) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105585) (lf 7305658335394219212826) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1269899) (lf 3211569) (lf 1071957877524906022) (lf 1269899)) (node (lf 129204227498147) (lf 963875883574804544) (lf 129204227498147) (lf 129204227498147)) (node (lf 55530236715075) (lf 8855446067257749012544) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 6125039685380314759180) (lf 15504007363) (lf 15504007363))) (node (node (lf 10403111059) (lf 3375461) (lf 8781541999571487998020) (lf 10403111059)) (node (lf 106114751783085) (lf 963870381587218460) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198019) (lf 9150666044325327929434) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458493610) (lf 828753600833699860) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 120409073901723) (lf 98965106622492) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 810742496564248620) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085524113) (lf 882786895388639240) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 12013854883) (lf 1008923973604081750) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405495) (lf 864791189650931766) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622395033) (lf 855780690384781320) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 6493992592248802672672) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 7969732118148251156512) (lf 548869)) (node (lf 1351717) (lf 1008926172627337306) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 8855301946572114755638) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117012018962432152) (lf 972874282441244680) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 9887580933094851559428) (lf 3375413) (lf 7453376409769309945894) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 1116998270905679936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953868501719538221060) (lf 1035937872303784008) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 8781560015069509140550) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1053942375476805660) (lf 12953460909) (lf 12953460909)) (node (lf 15772377291) (lf 134700912082952) (lf 15772377291) (lf 15772377291)) (node (lf 1941739) (lf 7969741118750436147220) (lf 1941739) (lf 1941739))) (node (node (lf 981886983751221386) (lf 117656804573212) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925142) (lf 837764094328520748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1071938082556772360) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6494019608349008805910) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204363) (lf 3293455) (lf 7305766425083811184672) (lf 1204363)) (node (lf 12148121765) (lf 100065759117340) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047604256) (lf 8855401025763917086774) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 696349) (lf 972885277557686280) (lf 696349) (lf 696349))) (node (node (lf 1187975) (lf 3350935) (lf 7453376411968333201450) (lf 1187975)) (node (lf 103915460059301) (lf 1008923974476496982) (lf 103915460059301) (lf 103915460059301)) (node (lf 56630687948871) (lf 1008923970718318676) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 855785093665898508) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 98966046916740) (lf 3457393) (lf 98966046916740) (lf 98966046916740)) (node (lf 3691405347) (lf 1026926274868150300) (lf 3691405347) (lf 3691405347)) (node (lf 114362766885004) (lf 1103500666028621846) (lf 114362766885004) (lf 114362766885004)) (node (lf 13503521126143666995246) (lf 882806691967041556) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 4228112407) (lf 94563637493767) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 8265123224305089069100) (lf 12416622745) (lf 12416622745)) (node (lf 48933972254741) (lf 101165404733448) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 7305766419586253045782) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 7969759141945038684196) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 963864888458526764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197630113) (lf 8043744288718243676218) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510288929) (lf 6124985642184786214924) (lf 6510288929) (lf 6510288929))) (node (node (lf 2214731789) (lf 3342663) (lf 7969930285327948841008) (lf 2214731789)) (node (lf 4228259887) (lf 1117024659184746608) (lf 4228259887) (lf 4228259887)) (node (lf 48933166964805) (lf 1117015860944044116) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 7305586274501646270484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347742228) (lf 126450682986524) (lf 169328347742228) (lf 169328347742228)) (node (lf 1695947) (lf 1103496271203270726) (lf 1695947) (lf 1695947)) (node (lf 8855513644349823500462) (lf 7969885233938512265236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10625756967207516225552) (lf 900825483422728203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 103916399583387) (lf 8265006135112823734324) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 972865486348091400) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941693) (lf 828750302701420570) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1630343) (lf 3326247) (lf 828755801064947750) (lf 1630343)) (node (lf 1515685) (lf 981884784526180406) (lf 1515685) (lf 1515685)) (node (lf 13624713411) (lf 1080969471202066496) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 828744804203675660) (lf 7181475939) (lf 7181475939))) (node (node (lf 1204243) (lf 3359063) (lf 1071967774337515594) (lf 1204243)) (node (lf 16040452263) (lf 900818886352863260) (lf 16040452263) (lf 16040452263)) (node (lf 14564270279) (lf 8855446079352376918102) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 7453205263087864905748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878684850667668) (lf 109961364430920) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11437512784544503578646) (lf 1035951066443415580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206735) (lf 936825693675814920) (lf 15101206735) (lf 15101206735)) (node (lf 16174948529) (lf 7305631311597431685142) (lf 16174948529) (lf 16174948529))) (node (node (lf 2617548835) (lf 125353654517844) (lf 2617548835) (lf 2617548835)) (node (lf 864795044787683500) (lf 8486466143189543338036) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 66526426882121) (lf 936839987327189000) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 891813891624452122) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286739) (lf 3260681) (lf 7305658338692754096160) (lf 286739)) (node (lf 55528894341157) (lf 1117012563415990362) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 963870381587464246) (lf 105015911309487) (lf 105015911309487)) (node (lf 6107586635) (lf 111063023042568) (lf 6107586635) (lf 6107586635))) (node (node (lf 11610988677) (lf 3522869) (lf 7969903258232626429990) (lf 11610988677)) (node (lf 8633913991695749628042) (lf 1008916277895102536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495683) (lf 8043744296414825070664) (lf 13490495683) (lf 13490495683)) (node (lf 195719848296484) (lf 7969732107153134878732) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 29139004465157) (lf 3359083) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 102260219002908) (lf 132503030833297) (lf 132503030833297)) (node (lf 8634058124478159274122) (lf 134703328296968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 7231889370199221420052) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214830107) (lf 119856096296988) (lf 2214830107) (lf 2214830107)) (node (lf 106115288719541) (lf 7896107278036934131756) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839151123) (lf 747680004065902600) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 828759098526138390) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597587) (lf 3227925) (lf 7674728328156437577760) (lf 1597587)) (node (lf 15369281669) (lf 10201235484) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421857) (lf 9150566945342316298294) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843419) (lf 972886377069330440) (lf 1843419) (lf 1843419))) (node (node (lf 1302667) (lf 3473729) (lf 882806693846089776) (lf 1302667)) (node (lf 103915728511117) (lf 1080981568514555990) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768226848774) (lf 1080981565829988436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 972878683977744396) (lf 15504007335) (lf 15504007335))) (node (node (lf 10256632915856606773254) (lf 3391859) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 109956800512028) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 972878684514615316) (lf 16175194347) (lf 16175194347))) (node (node (lf 1319071) (lf 1080958477897957420) (lf 1319071) (lf 1319071)) (node (lf 16711688377) (lf 8855419034664868462636) (lf 16711688377) (lf 16711688377)) (node (lf 48934106587207) (lf 936833390257324040) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 7674728322658879438870) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 855785095276511268) (lf 13221601413)) (node (lf 15503581351) (lf 900818891721736244) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 8855419042361449857082) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101272273) (lf 7010429357724455305228) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288473609) (lf 3162443) (lf 936853188446388286) (lf 3288473609)) (node (lf 7449468971) (lf 900814488306286620) (lf 7449468971) (lf 7449468971)) (node (lf 48933166964745) (lf 1053968763756265556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974503) (lf 8781325800401094754324) (lf 1974503) (lf 1974503))) (node (node (lf 88520954929301) (lf 100064618266635) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 981902372551442460) (lf 101716973625493) (lf 101716973625493)) (node (lf 1958095) (lf 666609712007053320) (lf 1958095) (lf 1958095)) (node (lf 202317723713584) (lf 7969930269934786052116) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 123708011454623) (lf 1116998269764829248) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816351084699) (lf 900818887158333492) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 101166075904008) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001663) (lf 7674566195271317061658) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1188989884648439812) (lf 3260715) (lf 7969786164642314584102) (lf 1188989884648439812)) (node (lf 58827831877675) (lf 1116992773347541046) (lf 58827831877675) (lf 58827831877675)) (node (lf 14161600707) (lf 8855401031261475225664) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 8781325796003048243212) (lf 7181459523) (lf 7181459523))) (node (node (lf 1812127763) (lf 3391835) (lf 7453376422963449479230) (lf 1812127763)) (node (lf 35737416605713) (lf 1008905279020367900) (lf 35737416605713) (lf 35737416605713)) (node (lf 972891882211819716) (lf 8634085152666482901082) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407546245291) (lf 828752501322055700) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 50031738724379) (lf 119856969080922) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 1053967664244621340) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 693635708220506120) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 6272631657866327261206) (lf 811091) (lf 811091))) (node (node (lf 6644097059) (lf 131948912214027) (lf 6644097059) (lf 6644097059)) (node (lf 35738356244511) (lf 9150566944242804670516) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769417) (lf 101166478606344) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 7305793443383040573466) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 7231916398394055458848) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1117015861950873696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819325087) (lf 1035927976699134006) (lf 12819325087) (lf 12819325087)) (node (lf 14698569883) (lf 882809985133166600) (lf 14698569883) (lf 14698569883))) (node (node (lf 647185) (lf 3522871) (lf 7305703380186586021930) (lf 647185)) (node (lf 24741897609229) (lf 119856968712276) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369543813) (lf 8855401035659521736776) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 7969741114352389636108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182981046450943836164) (lf 3539307) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607889) (lf 1026922976333217820) (lf 132504104607889) (lf 132504104607889)) (node (lf 15906463941) (lf 134704670638088) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 828759098391920660) (lf 1957999) (lf 1957999))) (node (node (lf 2214830101) (lf 125353654517788) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719513) (lf 981879282807242796) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430134419) (lf 882787994900283400) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7969786155846221561878) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3227927) (lf 7674737335355692335136) (lf 872488965)) (node (lf 8412526040113556504708) (lf 125354526933020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 900822185693216826) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794263) (lf 1071967769371164680) (lf 1794263) (lf 1794263))) (node (node (lf 1433735) (lf 3178821) (lf 7305766433879904206896) (lf 1433735)) (node (lf 8707709976289488486564) (lf 1026943870544150624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023044291) (lf 1035947767908483156) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 7969876222341210996748) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279781031942) (lf 3375481) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1035937872303685660) (lf 12282388627) (lf 12282388627)) (node (lf 5302214727) (lf 1103500667773452336) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 7969849205141493235732) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819095703) (lf 1008905281637974068) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 8264961099116549947444) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 765699900402040840) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924184) (lf 7674737329858134196246) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 882795696851353733) (lf 3227941) (lf 972878685588357156) (lf 882795696851353733)) (node (lf 11879637157) (lf 1026919681288339508) (lf 11879637157) (lf 11879637157)) (node (lf 4765294659) (lf 900825484228100160) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 7674512144379207122956) (lf 15101206689) (lf 15101206689))) (node (node (lf 5436219409) (lf 3342667) (lf 972885284000301124) (lf 5436219409)) (node (lf 11879702699) (lf 1008900880973791260) (lf 11879702699) (lf 11879702699)) (node (lf 48933703852041) (lf 1117021358502264916) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974501) (lf 7305604288900155785236) (lf 1974501) (lf 1974501))) (node (node (lf 119309428007063) (lf 123154362793995) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 1080981565829988380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192777) (lf 738667307118723080) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 7010456384819777716246) (lf 17248952559) (lf 17248952559))) (node (node (lf 123708011454609) (lf 117657073008724) (lf 123708011454609) (lf 123708011454609)) (node (lf 846779546229620890) (lf 981883680853753908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135804116066455) (lf 909817289648668680) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958079) (lf 7305649328194964455450) (lf 1958079) (lf 1958079)))) (node (node (node (lf 352267) (lf 3457325) (lf 909828290939273254) (lf 352267)) (node (lf 102816082665643) (lf 1026922979823222842) (lf 102816082665643) (lf 102816082665643)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7674539165976971395084) (lf 15369789635) (lf 15369789635))) (node (node (lf 10403094675) (lf 3490145) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 837769590141796380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12175328513094792527882) (lf 9150612001129799385178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 7969732111551181389844) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85232590957989897410068490) (lf 128653062103146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 1117019159478976540) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206673) (lf 792714901499052040) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 7305649325995941199894) (lf 2023669) (lf 2023669))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622509721) (lf 936842186350477320) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 7969930273233320935450) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 882806692772347936) (lf 1597573)) (node (lf 12148056227) (lf 1080992562758418538) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 8043744286519220420662) (lf 1581121) (lf 1581121)) (node (lf 745557) (lf 972881979022753800) (lf 745557) (lf 745557))) (node (node (lf 647199) (lf 3473723) (lf 891813892698193962) (lf 647199)) (node (lf 1351106279510409228) (lf 128653061865556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 56629748359235) (lf 8634085142770878251080) (lf 56629748359235) (lf 56629748359235)) (node (lf 65428391780423) (lf 828759097855049740) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 810731505810817156) (lf 3342703) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 105558753935388) (lf 3959857203) (lf 3959857203)) (node (lf 14027366541) (lf 1103489670777962516) (lf 14027366541) (lf 14027366541)) (node (lf 62129856897103) (lf 7674638249566820237332) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214846487) (lf 136348502523932) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 1053936877918912556) (lf 136901614297241) (lf 136901614297241)) (node (lf 5704933445) (lf 972859988789870600) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 936849887629803542) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3162395) (lf 828753601907441700) (lf 1409392645)) (node (lf 56628540203047) (lf 136349643374620) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557105825) (lf 1026922976333430842) (lf 106115557105825) (lf 106115557105825)) (node (lf 1761439) (lf 5534689831825006821388) (lf 1761439) (lf 1761439))) (node (node (lf 1695919) (lf 3211591) (lf 7453376415266868084784) (lf 1695919)) (node (lf 8707709976289488437388) (lf 1117015863091724384) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466157489772093574) (lf 1026943867054456916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941383) (lf 7969930265536739541004) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 118208171548823) (lf 3473785) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 117653516222492) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 134704671424600) (lf 14027448519) (lf 14027448519)) (node (lf 16040943823) (lf 7969876226739257507860) (lf 16040943823) (lf 16040943823))) (node (node (lf 35736342749213) (lf 102263641767994) (lf 35736342749213) (lf 35736342749213)) (node (lf 1414162721943142426) (lf 7379562419573154644020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 119311441748119) (lf 882793492458504200) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105581) (lf 7969930271034297679894) (lf 2105581) (lf 2105581)))) (node (node (node (lf 319495) (lf 3211559) (lf 7674737337554715590692) (lf 319495)) (node (lf 1450151) (lf 1116991673835913268) (lf 1450151) (lf 1450151)) (node (lf 5570617411) (lf 1008911876090396736) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441441) (lf 6051207673089068548108) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11879587985) (lf 3342673) (lf 972886383511928902) (lf 11879587985)) (node (lf 11745452199) (lf 1080958476085461020) (lf 11745452199) (lf 11745452199)) (node (lf 119310502125765) (lf 9150566962934502342742) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974473) (lf 6272613642368306118676) (lf 1974473) (lf 1974473))) (node (node (lf 119309428072601) (lf 94568201642028) (lf 119309428072601) (lf 119309428072601)) (node (lf 30239992635415) (lf 1053962166686400540) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716465226540187664) (lf 101164465094664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 6125039690877872898070) (lf 16175177937) (lf 16175177937))) (node (node (lf 1008911880453079184) (lf 123151745449991) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12685107373) (lf 1053941275965423668) (lf 12685107373) (lf 12685107373)) (node (lf 48934106603593) (lf 855775192826560520) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105569) (lf 7674593216869081333786) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1400971) (lf 3244337) (lf 7305766428382346068006) (lf 1400971)) (node (lf 129205167038635) (lf 1026926278358106176) (lf 129205167038635) (lf 129205167038635)) (node (lf 55531042021443) (lf 963880277192114248) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 6493974566855176880140) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013723795) (lf 3391845) (lf 7969903274725300846660) (lf 12013723795)) (node (lf 132503030849709) (lf 981884780365135900) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698537163) (lf 9150666047623862812768) (lf 14698537163) (lf 14698537163)) (node (lf 1062978719843958954) (lf 7231871355800711905300) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073868947) (lf 102258473926663) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 8486313016404165951532) (lf 135802505322647) (lf 135802505322647)) (node (lf 132506252353681) (lf 891794094777597960) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 7231871356900223533078) (lf 2023635) (lf 2023635))) (node (node (lf 15235080355) (lf 1035945571099918422) (lf 15235080355) (lf 15235080355)) (node (lf 106115691405487) (lf 7896071254737473241142) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930329) (lf 882802288551657480) (lf 136904298930329) (lf 136904298930329)) (node (lf 3449251) (lf 7010501426313609642016) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac1ba8144a4db06ac06051f988ca1262890d1f904e9209603f91208487017c12140a3904a028a935c04110bb031c42e52698bfa1982933c0e30a7e0302932c0e324c7150406047fb8ff60222930c3010181497e18180c09063246c418525d8842070a92dc07723e1496645e8808925724ac45988b10851495e0a981d8a4ab0e6c1c2523980ca139491c52478d4a24bc484482188ba028c9238820a4a701ec040852889f7117427d51c9a392028a928c2cb234123464a388d0903f01fc16b80c080db016c051881f128a2024036800523490c3e18780c0a48f251c46884f4a397190c2ae48c18146472c09848238146207c4118945126a202446092470951143e040850ea49f019416c80c0a49b134c2ae407180e2492e8f981c6a487069403a9242a4931d2c2af5247800e01b2922c3612361490e077836123e1490601b8088a47f2034436523b8a62016c22e923aa47b016c91dc4cd095548e635b84be905320a405152378146207c4a2880900d948d602d813089f71b9c27d5233901a2372918c81f014546968d28242a45f19748a1492f929224bc3ba481d903a2192912c05b244948b61dc83f6a457203443f5229819a489e02d8070a44b00ec0345223819a0b148d8522180b647028ebc42105f146c602d91d711e62194120800f000a46c28ebc05b102220ec8eb51c9a3920912451c91b1145487e41b8842a373005405191b90fe521c64798870a43b018c0dc85c5028d231e45388c6a43723cc42347fb8ff6028a90cc821014544a6051855d2252207a90bd20b085148568f981c2a427203440c521181de04ba138c3b904e1483e03b82709137252444d520d923621ba8dac871103b23cc40e42ad80f6036c15691b4a41724ec4564a5b94b6482654f8113147523be47987f891cb112c0ac844e9007200c47248a9929223ba44cc8a9113124ee49e893a904f209c05148e39292238a903c31f0689095e12b8384a40b0c7c1a1520384d2113a900c45323ff0364493482d905a251c40551fd863e0ef444c894b126e1eca8fdc543018107fe18f81fea3f3028c8dc886a90d3251443451f783d61a8412351f5926a21828f9c84d101b24d440651e780be479a8f8c05d0146472c09b41ff868607fc1de51ef81c219740f051ed88ce14b28f5c073053202228c7d18f0f6547a613382b6a3cf00e40345195a32a1eca40bc947102d21ee43d82f6a3531dd48d488fca3b301dc02f81eb23b209cc8f2c85f23c7251c43551c9a39221828f0c05f23b1471603d80dd012121760ce818d0146021c3fdc81f128a20523f8c85d10ca1fc43fd8809118a47128efc823014547168e2806ca3bb24d446051db90ca23cc46251d983d6090a8ebc069000604ba8eac08505ea474e40b91d1928e21f28e7c0810a7a03028e6d1cb0145471e8e380a2906f24d441b51cb906e472649a8822a38f20948a8812e91071fec44151c5800e12aa493c07b124d20ce4a28832a387017401d80cd238301a48cec0a3233a20228dfc91b108946b68d6885ca37b068c09751bb928a2172420c947108122f64a288bca373251c41051b7909207128dac04d012146ce07a8144907320e448d8862a36304bc03491af906646b64a28808a357251c41651a9929624b28d1c07f234545160409144a34f1fec4324911929224428d2c86501461fec41351a385c20a2a0c2c07d030946860f58240a33f0bd443dc0a310f646764a2881e924f012c04848019002249a8c2c5510a49062603e8188a3031f7439987d8912f1eb41cb8141066a0e1a402c805112d07fe8c2889883fb07f40ff8788976746045d94803900625028cdc141071146663c987b0a2f345e444c5197863e1ed48cac345231f24e4444c9491111239e3c7918e8fff24ec3ff88ad0845201e4738807126e1ed28c9c2eb084546463cc84a50b71463e1958354a31b1e843c587e707321ef28c5c1f9006522a640388a9084946262128367115222464a58890a30f1e2c19683ab06a946164a58886a3070c741a251818c462e6a8bfc7e70f160ebc3de493192621dd28bec5790ed145ee3ce87d8a2f3252c49b51779296239a8bac3d307aa0ce4144488ba2e61e2218bc93d11150c1618b8305018145ce016802f0d0945c610182e3051145be1708286a2db0b7c144516b890e005445b89450fdd45a638385070a49459e1e983d700fe07d41708288a2cb07d41538286a2c7100c1e951618ba6172c083515f81021514236850ea2bb1e3c1d083e106a5456e3f0915987c61f228abc0ad017a076a8aac06709761ea425c51539186454648d8838a29f12ec8a6c6ad0d6a1e228a5c3dd065a0d4a8a4c0b3017200ca0fcc1f703f21e228a3c0670a8a12e28a2c5470a1d450e3dd815f0c1545062a780c0a27f03ec2ce513d8a8244ee0d78640a273056c3055137829e03d409041e3814e02d40ef41dd83c602a40ee51358f161e743de51338cae44c62a08580a25f02ec0ef512d81be0c62895c55d117a44a64a288d88447046c1118032a24f19543e45125835e07640ed87ed0f91448e29f806709ba119425d512185c60a2a88fc1fb050d44763d9868b223724e447fc94911fd15f638a87c88ad715ac2be80c0a23304140c14ce7a23233142f08ce6a23317942f58caea22f1e5c3da511585e21d52889c32507d60eea888c1fb05be0952887c2f10535) (ReplayFast.packedGroup 6 0x1e6c1af83610cd607fc1de8119113a1624486522d819e0b2c0f5922ca61f05140a685c502d54c360d48180a61711942e992bca58b1c1496248ef91de090a984c65f0f914c1e01d806aa50b1a0c94246bf805e03e407d84c10d731ae435f878887f70d841fd53058d0a1e22981c0bb03b14c0615787c888df11c42378788a24301dc16683b922414bfe8d68242a5fb0d849088839048149e61b080e924a220e409750cda4f24332223c447087e1f2297dc53f097548760ab921ca5f3079c91291ad04814bde1958352a1cf152c26050db8a6a14cc87390db0d624bd627084baa5e7036c493443b88761f22978c03709a64bbe1c5806aa5db063404352eb8e0e1bfa974c191010d4b9e1578090a5cb1c0c971c72f0df949b6031926ca5c3031496fc03700d14b763f087d8a5b706ec20e52d98fba1f2296bc7bb0c15100620080c0a5ab0b6c0dd9264a5a71c343e45141837645028eac1e904e6475410b52d1824204a407c8352a59f115c25452cd81ea0532965c1c5010e205c42552c988d2126294dc54b2535118e2318774a2830ba48a052c78a96174c25f52c58cea1bfa961c82f10314b06919855ca57f47cc0e252bd8a9612e2911c80d105e20dc911806aa5770e2c03452b98a7e12e295bc343111222ac21152b58ec61d7c3e452b38cae077a159c2b305621f2221ac4350f914ac626b9226a55f1eec30352ad826220ae419882aa36f23e48db52ab8b4e045a954c7d10f914a9e098921f02e94a9608b92a390621fda950c46509814a7e0f591bb10d2090413a835d253b0edc20e522d852a00dc916529b8ba6130294cc5ad0d32130294bc1f9046d4a56406806aa527153423284baa3b3033c26b91d8a463033c161829324614a463fe88868573115c25542b585721f1c15a5273809a0364937c2b10121499e38387c8a49b1a5424c5243876e107c20e5241901a489a91ec80d00d148d60ce818b00724852918c1e9007648b6139923f00d1488e08b85df026147f62e2814a88d746bc034446988d611a43c451f7852202428edc069235e46f28ecc74b0a6a157a89ac7db2269475e32c87c8a3ab215c43651a58192010414c91a4869f0d3c02881248717202c40b808687070e0c3c0838aa393476c255407180b601c28e1c01f2459469603991d48ff701cc3fd514f80be46924a5c05f239125263cb91fc928f019c8a747f180c21fc24a2c19f2385088e08e822290c3017c430427180ee09c249ec0d1249924d616391d689f701e427d493385a2490a498c06123ed24b60cf92729253019c933491f833e48d248ec19f2445246e299923c923301cc920491585964762034c05b00d101be02d806e80d7016c035417380ea05ca120c05f048102260398088811701cc045427380ee09ca0bac07502e905de03a8176895b018425644ab80c212aa042c073010913de03c84f68953018425444b180c212c2257c061095d091e02f8246848b017c122413780ba04da098c05d026104ce02e8132826b017409a412f80ba04ba27ac07909e913e603c84f8810f01cc043427580ee09d2487c15324dd243649e8930921724f448548cb927a232a480c93d120121ce4a488728feb24d43fa4857926a215a417c935105d23e64a292308fdf25143f748cf928a2462459c945119d22c645988b0911f22cc4474879916621e247bc8f911ed23ae47c88ea88c724a4231490792522452481c9291219233649488cc91e724a448147fd92961ff2478c94b121d23b64a58906914f229c48f48df914e237a45dc8a711752386479891c90b723cc42d45919236164245cc91b11d9213e48d884e8fe7251c3f948b5928e22e242ac94710a91dd649987748ffb24b43ba462991e218a22c8c8e10b21118e45a8462802b1ff400a47f98ff200523fbc7f700291fd63fa80148fe71fcc00a47ef8fde005290ac0cd00b64852928c05f24a146f6077805d23794a1e0ce9286a47314fc91c518787ba461a8b8c07f22e145b603f916ca2df01fc8b7516580fe4592899c0e122650d5e3c7835686b31e3c1ac425580ca0952147c07f051d0a1e03f8286851301fc144428b80fe0a2a88fc07f223d0a3603f828c8977019c25d414580c605120a5c06302950536031814c812301ec048414980c605220a3c063028d1a5e3c6869686ab1e3c1aa435b8f1e0d6a1a9c78f06a51ef63c587bca23301f488c418380fa060a0c0c07d0301061e03e8186897b019c25e44bf80ce12fa25cc0670971452e3c7914aa28f11b48a3511180ca4442947c5210f914a363ef87c8a5171c443e4528980c606ac0a98144a42b485403451b38356018c0a791b2a50f01d4075818b02e501c632584d700e14a163408032a503018c9404877925221da941c04b02414a060dc8144a3cf033c8f3527f87ca49f638a82b6a3a30b1c069842105e921ae8e8886a8afb1fb41f1857ca4f71c542925211834a017c1b09210a27b195c89e5125a24a0f8c0ec522d805e049a90dc65d0b0148360d7865303b5130603384c0a3430f7c1ea4845a41a2112452c8f311491146168805f034a48b422891a090cb486c432486185a206941dc91a107f6114643089351141112622887c1089149e683b83611f39235e45388d6907f251441f52778a8614a293ac07301920a64020808491df00544778864a4e703a4097527180fa06d4932526f80ca)) (q (ReplayFast.packedGroup 6 0x27a2a3fc7bb13a71b844e9547d92ea259c252896ca8f71c4c1199367a6ce0d4a4e9c025002e1b7436c84990172029c2c0806721ba384486a84c913a3274431189d2a8f325c4a3bc62312d151d636c8498a81f02e4053940ea8e7203c46184cd28e312a4003806a87ef06841fb546f858a2312a36c2c5229d1fc63f88242a313068c0d29188a8d71e0c3c38204a8d30f7c1e9546788ae131c254546583ce518e1698242a8c3157494ad29511b9517e8a484baa8bb153425d545ba01e1334808545981be10dc0ef81d90ca6059aa2bc7a70fb1515616480c923bd4e6e201939aa8a713dc39488e111a9514603b80751bee0f346d7544f834603bc09b544d81b20242a25c595289311d43c4414f829e051aa23c2cb048d511630683b702de06146d75443834e04da953c1a301de062c9535441a6961edaa1dc631287550fea1e861f0c422d2aa1eccbb0c4e2d82a1dc795195e189c5ab5439a3da14a2a1bc8f1110d4dce1ed9372a86b023438a852894af295c51b8113153550ce3f485750cc150c64ae896902262582a17c063028e009c060542d927223fc344542b87b61f228acc7ed22b150a624094278cce1a22a12c5070a55508e38c86690dd1508686c8e1509924382a0fcddd20e6132483a541da0ce41dc373907ca837199c345888f911e2412a0cc07b00fe1c4c11982bca82f089c1ad52ffa5fe01aa8c0c7a3230150561f487d8a8270f841a94e9985323a62a08c2cb11f146e622e91b8a81f1d642c046d5810201ec36a84ed09d6149a36ac0b3014a020403d802b00321b5424c85270a561d7e3af85808dab02cc052808100f61c4436a93f68f3f17d43cf4fd59ce60a5c7ea49dd83aa114a4c7d40f131e189c4f286210c5e2772a06c08100fe4b1403d802b003250324c7c993131e2612a06c7072819263e30f862f131d4b8e38192e2a81f189431189849dc73b8c76a818d1c9950163869404a81b14ac294856f0931502e479888ca81314e4a03c72d11c2209aa02c08100f615d429454039342189c4fa53fb87ca4fea9ffc3e300f601fc9ff43bf84de0efc3759401920e227a402c367100a1eca971c08100fe4b8a9ffc30705754ff6333868aa7f7089c15e53f98b8a05329fac79706ce1ed4402c80512854d663c793588b27009c057814d0b264fd44c786310c4a281a9fac027015e053431093f4a7ef160429453f58c6218744c94593810201f42c9861aa72700dc9c9806a8f3f1e7c3de4e77832a062c73b53f38f3e17ec3f387bca7e3064474553efa35e04ba3b7c76b0ede16e29f6c20104061e229f5c0770586209a9f4c05f03ce1fba97ac46525e94f9e29c845d0d4212c29f2c6a1095d4f8e07788c0a7c303240698d548427079c10953df823a0d6a9eec1b3079a06029edc6e505114f6606f93d7835a03029eac0df27a706bc06053d1a1ae134c87453cf8a9a12fa9e6c2d705424f2e0fa828699fb187c67e53c98c3e33da9e3d11b0f654f169d280c100fa0f5a9e1c61f19f54f0699e86eaa77f1d3c9dec801127d4eee9a59116a7734c842544f539e2a1b9c7a953b781c2036472b53b5858a0b2478453b38d8609529d8c4330c6207729d7d1bf1036021a9d6c1a301de05ca9d5c2db08394ea69098084a74f41bc84980cf0a722302955c04725554e9603f82e101814e8e8af93a18e0e1bea9cfc0cf00d120b626a85a7105a01aa9cec10307964e6e31b8188a73303a40778e40905b20b408b53978fe6202a9cac0692727202c40b8918a72300e403448c180ba230290fc0e90322068c0b9921f026148fe91f920ea71f0a549c6c1eb241d4e2e02a8032a71319f43d58788a70f0c341f18715011a0aea9c2c45908ae42fa435c2c305ea21ac90753838e221a5a9c0c2c303d20a4c13951d3a3a60bda9bfc1b101fa05329bec5c126f7152c25f53698a8a4da29bccecd0b823b1a8e6c19f239a04d29bbc1b3079a0b8420e5375879a45ba9b9c3fd06660f421d5c3ab06a94dc6332868aa6df089c1a952d38fce1f22094c0f70301048e094801b02451f8e3c587e325a54db638187c8a6d71f9c1d887bca6d311b425d488f911e0d0a9b3c7850d2d27ae19683d6933327ac4cc536580e601dc9a4536387460d6a9b0c22d06ad4d7e1f0822d06b54d763f487c8a6b71fa42bd8660a6b30f843e4535786560d5a9aac5070c354d4e3d68141070d4d4633a86f8861f1e3494542ff85fe0c3a9a7c3df0f9127ae31389eaa69b1cdc060534ba41610929a4c2f1053918562c58614a68f09fc37d534584fe0f429a1c31f077d4d060fa8288a67f01e403b86eca67b24ec489533b860e112a99cc5410afe0302376c6670dd9231602f88c523ba469c8ef800b04854cde03c853911f14cd603d80d901814cce3e38524a663119426f84b8a3db47b428752b381c24aca997c0d1018a033c751532d83524c4a931c1af01c2498a995c03f00ba031c994892d10662052994c19501090fde163842107ed4c9e33d86f8a64b00f4264932389564c8692c806aa63f4c7486184d521714c7626484cf21794c6e98d8dc3018a3a1a98dc0cd018e359298cc07d0c6618bc06093178042060a98ac1b101fa0602989c61722314c463ad8318a46310840d09214921b0e6c0a64589834e0d8409741ffa4620b2c0f5805b00ee00e48f380e91012202c3f791bb10d246ac92891e104ea) (ReplayFast.packedGroup 6 0x182a159c36b0986259c05c80a700ce01940318059056605a44bd894d0bde437c7d0907b21d24094264819f0b02033486b87490eb2144487590e505a61a84a0442b385663aa62618d3992ce18024f6d0dd0b87132486a42b386d6130c0328063004a008400b80230b5a27b426482b31a7a41e47cf902321aa170c2de80cd033e126469d86870d2241543c4803b244a079c404880b1066215448f8135043203bc1ae8361067e3fac19e83cb219d0ace26484c30172029c2c082b31a7134ee0128017249934e626180b9014e160426485ad004a005ca0380b9014e1604032806300b241cc7cc901f281e1d9c066819f21b242bc034853b05a61a8440691df28de003425842b3814e005c01b803b1a7634e475490510ec60acc0484d3b804a005c24c851f0d2a3a324f6c5ad00ce018c86e8f9b204203344f68fe701de247c8a8880f00d200dc01e8eab0a3e434a4f6c5590172029c2c080671a764ad22acc0b50042005c09483dd024d0dae261896700ce019403180250042005c011855912660dac69d8e0d20ea3e6c26b949721be27b47948601227212642d685c30b7a408434386910d2a067c3c49053007648940f38809101620cc42a891f026a0864077835d06c20cfc7f3833d0796432a4f6c36b00ce24cc0318f9b00ca41d42ac8557016a042407489ed1012202c4088833102e220c2c490cb25863aac9c8947728b205829c8c06700ca41d4053801721624de616291f705ed4b0e0338e0d0072042405a80630046021c48c819503220a448108fe726ea516484f8295216127b603393911c1925861338ef288d70654961436b93da0dac26189670ab224cc23594770c0225827e6d3791f9a06447425379832a062c73a496189a6135c261806700ca018c012801721f63ee48458f4702c603a424c869529824182235c46b0ee70564a42446b93da135c499806708d60574324903888d704241b589ed09ae24cc2ab84c312ce019c3048d4912f625e4a49896d0fba1e543db87c9127224dc1a6888922ee25841a287730b710dae2d689ed09a6135c49985530ab2155c261806700c6009400b94b928ee0dac24c846a86d70dac2d684d309ae019c031846ba1f652647d6815f007203a4235902a86d7135c2d6806700ca018c34a94c302be0dac7c0900f1e0200e4074846b88d6247a1b5c15f0d2a1a443c6868700ce018c01080231e664de47b38f770072170c2de81e7244a1e24404880b102220fc42a888304320cfca628fa706d60cf41db83cb250e3d62a62c06700c624d41348f929e671e3434385ad00ce53147998291298e019c404880b106621540988003001e03a410b8ef29e67019c7998809298f48949c88ef29e67019c02c8023106604c409a800901d203bc1b088f91dae3ccc16593751e2153160af80b500ce069c0d1819f204e3f342e185bd273a1e22a61c06700ca018c7dc908b1e8e058c83080e92983489440488330b1243cc21981e2a97f141c37c54b993da134c26b89330aa6156426194b928ed52f61b082d1239952e62d68067004a005c0ae815921f640e424c806300ce3ee40cf80652116008c343869520c200ec91281e71012202c4198855123e04d410b800901de0d8414889451fea43cc1659375215527b64b389ed1c6317bc2f489f293db24cc03394b90aa6156426189671c5e27b40ae815f1afe370471894bb8b5a1802718c06700c636640cf80e900ca378c46082d305a238c43eb8e18a973019c03c80751c5636aca5bc619262d27b60338933016a029c32481db1b8124ce2ab893313d952d621981e0a967079ca3649ed8c4627b2a58c15d0c1552ae2618600a54f057c0f0482180f22082499c4c5099a154c2ac89672956382c2628063099a365c2658e270986182c300914302ba16b46df9499033e03a4098883511a224cc30692a71b5218647118e2988ba13d2499c0631b2e067c0328de1016a008449981831b5124ce03a893327c6385c16987d71c5152be0d193e2a62f02d498b54ad804a005ca0354ab804a005c26194078dae1262886c0651bd2016471e910d05a6501aa54c2690ed1529e4d889bb041e286aa52c6650d11528e1b091c6a943527c6b88d4f031a35baa4fd49f1aaa06446d1549f832a062c6a952c3810e4b0c08b549b80e601e46af85191c1d274616982c51c2a1d6c6fd4967875e259c3dd89d10986019c012801729363834a3a9496a937130c0128017099a1314a4d549da92e38324e8c6e113a14c8e00980052645122601e806b091222d440551918b0a4642a4dd4751c15524e3869492a933019ca4c84cd09a63ce2a4cc0671afe13146be5497899a134c8695495804a005c3498498a91f1c4c3e44967a91e0ebc4b386dd292725c42ab897892cf1b84a478966a9234894404823f11f1523e1d99134a56f0c7495b532588ae4c924e9c06700ca132c26b8de2875f274c1d983aea8ff223c9b8510d80ce38f43508e2e92eb019c0318fbf22120d8435090f50fae44321d7d47f075e274c05c80b5014e019c032806303c21b8413482670da21b742c0948f1c723efc848910920ca40f48638967058a25344ba84a31289523e4b889670bd225a2a46c97112ce178c4b6548b916a121a1d7c3af13a5522601080170241521e1238839026d4ebe9d781748ebf02e4053875ea90b02d405381daa9074ad42c054818c46))) (q (q (ReplayFast.packedGroup 6 0x27fc25286cb069d27fe0328d7500c635b402c8955297a200e3eb8d7a869f28744f489ff0b6a16dc2d588030f610d1e23c86630d221a2450842b38986190c1b582b312ce0d3c1a38d791b0a1dcc0af8d710c02360c32184c30b5a34760318d6d033e02e4053858100ca35d40338d7f00b21d9ca078d771b0e4ed4069853b0d4223d4258800d0022230247ac8c323ba45448ef800902611dce261860a868f0d3c32189670566130c03383471c1a52c4717434f8c8641421a3c9671c620acc1a3877311ea130c4b3860b00420d3c6ec48f58ee6259c15984c30c16384a3b9c36b0566130c05c80a700ca23d47088ddd0b02503c3b98e1491eb05741a382b304ce3762465c7830efa17621a3c4c30172029c15983470b02259c3b388cb2962081c032826a919702e405384c305660d1c2c0940f12ce38c40328e3d1bd21dce35086cf29010d1e1b58967068e38c471c434786d623d470842b38986259c15988cb29620d1a34dc07510b90d1e46582b306d6130c3b984c9099e1a6c31187b7127225044a188ff111223dc458864d0c3a18941338d1d12fa503c3b38ec31da234b41a392b5069a26ca768c0cd00ca018c02c803b1da242148498f850a220b240cf8069211e4cdc4044ed19d8a3ec47e085110a761a847de946508ba13d4767c8d110bd3b160f382c50076033448e806906be202440583452376215410c94a504853b0e032806320de42f48648f97209a144429d82d3218a01e44a2497d819a01940318fbf212241940cf803b03ce01a490a8809237625f42118d3385a2491268ec0cd0172029c03285812122419401d81e700d220248dd897d144309a4863497d80ca42440318fbf058a24744b0c97504851a6e3b984cf05660dac26180b9014e019434d85812122099c832803b03ce09a486380cf058a01a497c880912ea46ec121469b8ee6133c26488cb05660dac2618967004a005c3678a1d0d36501c34fd101281e440a34dc53b0e2e259c4ad84cf0992130c03284a50d421a6c34f8d33212242143af87630ece14443e4906f211e0d3416489bb12f6019483780cf00c63e1402c81592026067c8e693a7063a03cc94883448ee7259c71882b3119625841b584c312ce02e4053806722121604a0787672216430c4be8a1d04ce1b5c8308a210ee640e2510c03b00ce0194845895b019e0b4c0318fb9016e02d40cf891d128a25ec922806906ba1c8c1d683a721e62024510929f294e107413f90aa92fb019c032908b22121d9c86180631f7235243db89391282222447b864d123a18941af92b5068a0d344be496186d6130c4b380b9014e019c71891090d9e160247ac4c312ce52c2465c2b306d6130c4b380b9014e019c68e8f450b02503c7a48e3112c2019c7a287671e36033c76186d70d9e286c50e8ec511ea232c26c848113e53b164ad806500ce3c0416980631d8e19344a2861d0a721c8c5078f430a0e2882761c03b00ca019c78082d300c63b1c7a280590f6e250447b864d033e1894912880910164cdc40b8f43010e1454729496180ce258268ec2b306d6347269fc2671de9347e0328f05058a033c0f380631d96347c774819f244a49144048f3523761f5c12186a11ea1347e05a80a7254d347626784c3099226b443e8f4f1e7a019478280631d96259c0128017004618048a184991a7616b477486871dea03340cf803b244a079c404880b106621541348135123e085c78f836101de0a441498f351db24dd478949ad804a005c3c684991a3d21f605c80a70b021d9c3b18749281e1d7c03289ad1dfe3d0478c853b1a3a34fc79d85152856394403981e310fa0a641338ef09a7f019477f86a105a614ec05c80a70b021d243af80b700461174a2986e50dce3c3c9a782889a3b019477f8f410d420b4c29d8749016e008c68e8f3b08ba514c37286e7051e3c3a68ec0651dfe1d9c78c80cf1e820b4c3a480b70046145495a8e5100e63b0c1438f0f052a478440e8918935b1d9c3a485110a3e4ad469f89ad1d8a3d2c72a8f4d00e614ec7618d1d1d93057ca424ec59a7e02dc01180790a6e3b0c1438d1d290a057c7908e591ea648b478a4ec3816a029c02c802105220f8c0c081df10fa3b847258f231da600dc169885c90fb018c02c80cf058a21ec17b887d102e2464721819f1c7d26b605a80a700ca018c02c80211df63b0c7818e47019e4ed429b8037135a0a441f187fb0302077c0d1819f1f8926b60328f091e0602dc01182870dfa3be414a86e7135934fe05a80a700ca018c02c83df07b6077c68e8edd1df63b0c7818e47019a067c9da80790a6e00dc3fd885d052a3b441e38ef89a3b018c02c8d1d1d9e3c8c7768f4d1cb6033c162819f00f214dc01b91c09a3b018c02c853b1a7e4c6c7738ec91e3a39540cf8073006e347269fc6a105a614ec05b806300b2008c03c845d28a61b9437382891d8a39247858edf006e03140cf8d1d80d22034a2a42b386d6130c05c80b7014e019c032802305663cb47948d1d1dfa160426487491e4e1444a078f2b256a3cc429b845d05a61a84a2986e50dce3c3414783df05110ace1598d3f02b63e6269fc36b098602e405b80b5014e019c032802320a234fc83d90df21d213242c0875f281e435c3a4876321d614443e4853b05a61a84872845d2566514c1ed86e50dce0a3c850505192ce38c27ccc4c312ce) (ReplayFast.packedGroup 6 0x384c2658e1089471dcc216806700c6195432b84a31c1a3654709816913fe1e7c4bd85ed12d126a66d589a587be0602251c77301e210b432b80b7016a019c032806300b2008400b89fb04ce26c44d48e2f1b3e37a46e38dd91c4e067c02482691c0e0b1406989a5224e0d342518d690a2a343c71a811f052245641ef80790a6e0e6c8cf841d0842387a251c2c503ce0a642514d0f814e005c04844a38ff602242518819142347d412149a580ca37a416280671c5e02dc02c80230a261c5438385211c6a0a246b48537134926a60788773085a27ec4d882670caa02dc0338023135209a47008d0f0f921c5438385210512358c508895f074e268a687c06704d238040328de3058a37540f3834d1a1e019c1348e01014e008400b811f0122358c14c89a29a1f0d343e3806500ce378c0318d99016e02d4010801722b20f7c094811f1b560e6c97e841d1c3126a632b80b7016a01940318021002e131c6f08d971b7e374c0f385b3033e09a46ff82c501a6343c893834d135245641ef8129023e36a41cd92fd083a385a4d4c0a7002e26a414c80911ac126a631889a89a1f01946f082c51ba602dc02c80230a261c5438385211c460a246b08537142201043fd49b180ce345c68884c71a1d269650887fa9347268c1d9839b1362269468ec7971437463c8c149fb81e2130c4b7851d0ee6449c1a689fa94230a5414c8dca93f7008400b812692df009400b878d093110b63b9864f085921f61a6811e8ab30a543fd442d81e21dcc43e89fb098602dc053806500c6194c328896f098a52240ae8ddd1b2a34347058dbb292a1f242ac8da701de284416982cb05a20b1470a8def1c1237ec151842d262128462628e0b0986526c0328ddd1a76373c0f380d500c636540cf8533118212948a7496f81e221f44b78e1093f721f40338e0d12de03c243ec77301e227ec26984790c9e019c010801710fa27b24fdc77301e2130c033806500c6016401280170c9e194c32889fb019a28440ae8a1b093252543c687c90ab2347486e8f9f1fd641e403a80ef1a76415401d81e7244a202441987ef093a247a68ec025002e130c24c8687019a019c0328021099a41d469d90530076079c912880b10aa086419f81269437525c86a4a11a91203c24fdc06712de274e81184cd204126b681584cd205d25be0ae948890fb057409048038c9e43523b9c2b30d47278431389908d3b0564a44468d927217d6444918288c3019c032908b13a64222079d06109ae417a078c461056625c415980f100ce03cc7a28f2908c2019c6bf84d71e8e1eec068949900c63b1c0328f010986009400b86011a7612643488f330aaa1b5c50a446181e2019c6bf80f31e8a135c7a380d1293234840318ec700ca3c0415984c3014e009400b86530ca23b940cf8d3b292a126477987c90d0e00ec0f392251016203c42a884f0432085c0e281c7067e0a4420f83e70122394c0c682971dae0f1c78841ed92d218ac30f896e81e7019c0788d7f00c607b432786571e8e058c26a8f3901e625b422fc5df12d103ce03380630c9e195c0b18ee50c564c5c28f8ed701e6394a0f6c2b301e2154426180b9014e259c50b85810dae1b3c5088a1303da17b44f041ed92ce285c3c987b1127e233426c848113c103c607884cf09920acc26181ed08be26b405c80a700ca1604a07887d1e623bf435086cf1425117e26784cd1e5a3d3c4b88d3f075a09a468f8f1e83db130c07884c9135a133c26682b3014e01940318025002e07b422f8ecb1e0a3cf47a786530ca23ba4066819f1a76525424c8ef50f921a1c01d81e7244a202c4078855109e086410b81c5038e0cfc148841f01220f9c72b818d052e3b641e38f1288bf018c32786571e7e058ca3e8025002e1b2c24c41ed8b5a018c31581ed1d963cf47a78d3b0ca63bd498b8ee91db203340779225069f46bc48f41ed80c6193c32b8f3f1dd6058c28f93171cb23b6c079c18d12b903c66bc80f101e6259c2fa8d850996131c3468d8303da35f2079c2b301e203cc34e8a1712ae16b40328d7500c635b46bc84c300b20d3c6c18533099636148a18d71033e0354a5e845f08c11a7603189fb0bee058a1a7c5ad00ca35d40338063281e34746c38d710d42057c50987a90d8e1e0c2ec40f39af203cc26584c71b0635f4346897103db130c02c862b13f6144469d8d711b0235cc28f931700f214dc6a7926b1add03ce31887731b0903c6261834f01e2259ca4686091b0903c60328d7500c635b46bc89fb1ae2067c4ff8d850c9e360ca4c8533098a03543dd80f1094a16d42db80f30d1a07b403980791a9e14646c0468d80ca35d416282691aed03ce6c28d790f7601946ba81e703de03cc6b988fd126e1a5434687b1143507b60cf914e81e707bc0f687fc81e301946ba80631ada01644aa8a0308be1184168836123be47c48ee801101e203cc25886a30d3a35ea230c8031b0d117e35082d323be4774258801108c2117c8f8836306be35ee3d88d2d8ffa24da4ffc5b312d927ee32986571b0a132c6c1434f80c635b46bc82b3069e35c40af8d85099616cc6c1865713f50d3e0328d7500c635b42618067004a005c0de81630bb63aa432785ff1b06526426284990d2227fc6c386a1069e28763d186c693ff018c0de81630c9e360ca4c84c3004a005c24c80d5098a14cc2ff85db1ada)) (q (ReplayFast.packedGroup 6 0x19443e449a980ce018c6cc80f11c1a07bc1fd8dc1033e03a40988837109a20ec4418835098626fc71680d506d607140ca8d6301aa019c0318d99033e03a4098883b110645440328de3014e016400b8091052227846f989a9054a155c2aa8e0112ae0b1405149e181aa019c0318d99033e03a40988837109a20d48f180651bc602d40108077059607ac460920f0aa60edc0e28181031636aa4dfc0671b8202e405385810e9226fc01f80471ac6147c71049bf902e019c0318d9901d201946f18059088a358c28f8e210a2a26a47158df308b21ee24d4c0a7002e0244148806500ce378c1528e01058a034c17b4445832a1112475c0a7002e0aa404847b980ee07ac3f9445f807e1116063808687f7019c0458e2f022b057c053920c8117019c261845f0bd2169c710808b00ce018c2ed8109016a00840b189a912da25c46d5862b0305022ea4a80671a22111403380631b3203a40328de3016a008421e88eb026220ec452808b1b5606044ad83b71c320b441fd408b80ce018c6cc80e9026220d48d58817002e01946f180a700ea022c6b185190a3e02447158e2d05560abc2988e011ae6035c9f1408b81d200fc90f8191011604541db8291067e0f9a22fc067016a008422f87b9030636aa3dcc06708be1ee46b18d11014e005c04889a913021c544ec816f137e0f7c222c7c9088a19640f149a980ce018c2ed81091b82058c0c5895c8f73019c0318d9901d24c5c6d581a3255a3b1a22fc9d50c56259c159c9e10bde27ca0f7c0f100ce383408484c3016a029c01080171b0e117c71681ef1c5e179c2ef84d11c421ee433082b30f8e26a470c8dd51b564c5c0c0861907be02442944dd580ce018c6cc80e900ca378c2c488352356478c16880a7002e3b1c6b1927301220aac6ea82911be6079c1384ec7807e064408b49a9887a019c05b80b512b636ac4d4841d0c5e02d405381d9073e283c4cf816f138926a603380631b3203a40538017076e0f7c0488d63007e06449d68117105e210a4adc0b5004223a2475c06700c6366405a8021034e068c70c8dab11d30f140c042b380ce344415947b980c61ee432c816312f507be0f780670b5a383426192ae83df176c0338d871c1a17fc0af81ef0fbe361a0f7c0f100ce38346c386431b82117c71680d51096344426180a7002e1f24a4a8e2103de06546b18715012107be078804700ce117c71680d500c636640cf8d870c8603a40328de300b20714426882f106e045c496858508f60d7c1b185b911d223ac497894103de1edc4ad87f49097019c0318d99033e03a40328de3016e02d402c89a9038a21344258837108224b42c4835d1c3210ac20e83b7078a4a1c6d549a980ce06546b180b5014e019c0108017031626a40484ec5832a4b2a22fc0f100ce018c6c386570212193c717816308bd3b0e01f80c708d53ade1d986009b0f019c7068d870766019c7188e2f0b5a52aa718c5e30bce374e4b38a169b0f130c2d68067291a180c7174d8380ce36fc6e284c51b8136062628de69aff359c2628d609afb37fc2628e049af34f746d34d778cb64a3a6b9c2c51ae535d60318d97098a36726b9c2cb1bd935c61b0891c9adf4afc0344d6d927e1eda6a6c35d1295351e32e901e888701946f380d51b6910ee221843a9a8709bc8894d3f9a42383426a90d29a43133c2638e0a93f7033c16288f91182202400180688ee713347a7465580ce1954251c4a3099e156626690e88947437c216c4d721b905666a484d51a81047e6a384d31a8103c60788773085a128c0ac84cd099e156408f826921d1047e26184c9099e23243ef80b7014e018c01080170d3a14743e4865704d205a43b389fb06320f8408f49fb8042005c1f2811e90fb1a84a32469d84d2435a2acc4a302b2133c26680f10ee610b43ef85590d3a43a443e8660934707ac8a7469d8ee610b425181590ab21dcc32b842d01e2018c0108017291205a41a681268ab3130c26484cf11921f7c2ac869c919325bc6a14559899e132405b806500c6016401187c90a3a3ec4842931d0cae144c06782c5206243fc0cf87150e0e148429b82891d6e1564852469d899e132426684c31a9a4404159d4950f9105660788773085a128c3ef806705661a7426a84d721f243746a382670cc2417c0ac887d0f9209a486087150a46257c14c8eb88d3b019c34e90de89b30b2c8f042b3894610b403389a30ee6195c81c80cd21be0acc26c90fb007a01a403180671f72195c81c819f019a019484580b7016a029c02c8809101e213c0e281c704d2430c162842121e61f5c98c910b1fea4cdc0c691050a2a3aea26cc42d00c6019c4d18fb90ee6128c32b903900ca422c86f855108f2099c26c9061119223fc44482691d8a430a4d1c77301e210b432b8063134605a4a4449a3894613543b980f1085a195c3ef82b300ce27ec81589a304d24c7a4d1c06700c63eb40cf80cd1a820194840891d06ba0d8487689a3083e10ac0e387c9109a148440692df1d69268e033806521020b146a080b7016a0164011841d0fae43f44d187c90a261c54383852121ee0a2475a85392146156601b85589347019c0108017069a0f7c1e1811f1a1e268c85182951d69347e067806700ca4104749803b13630a649ca44a3885a1dcc07884a30caa1f7c34ec69d0cc121f60ac8021002e21f232ac0671c1a) (q (ReplayFast.packedGroup 6 0x1a1c0f38087042e47dc74241c981e2022c01c84c300ce019403180cd03de07fc2798463013e067c7c08fb71f26134c2a991e71f5a202c407881310aa213c46f81c900c6019c0328f81004a005c69d84991eee1a1c0f3856105e2085a231c08b01e2033401c84c300ce0194031880721ba42247db90c101d2479c4048d6f1066190c48f85ad1c62118c8844807811603c406680390aa635ba279c1ff01160334078803900ce018c279855304d226947cd45538c860daa279c1ef00ce09a486e44639d6e180a0ffc1ef011603c406680b5014e019c03280630042005c0ca818b03fe42247db8eb91fe6067c048818105220edc23182ad054a417c854922503ce0b2c91f4463804202d40c083b700c6019c7db8065211243044df91e7248a2024878886927ba4e3485441ff81e2065404580cd00ce029c032806300b2005c269898703fe3e6c7c08e691f5a024428c829104d23ed47c989bf00f214c48f38809102223e444181bf837e0bd20ffc021016a03c404584d3130e06040ca880700ce029c032801703fe41d47499081012209a428c852320d6421c03c853108c623ac1e6904120fe0b1c4a2446384d247a20ffc19f01e203a4010808b09a6261c0c58195019a00e403380590aa63aac1348ea1137e479c48e92451012202c1b1835f1d6620cc9ee891f1d3601dc0ff87b911f21634279866f08c5154e40381ef011603c408480630aa60ab4134835b02c250c22a9d4b70aa51d5e30c81828aa726fc053801701221c5405a8021033e060426b80cd00ce130c292896f0f9227044db85530a6a14c42aa9107220a19443ab8a14938301dc03c90a7079a491487749bf80ce008416282d1059642dc9ee9096936f067c066803900b247024c3c18b019a019c032806300b23f347ee8fe71eb23fbc0cf85191fe209a403c85311fca25268f382c52339201e0f7808b01e2019c053806500c6005c4038949031626dc26989871f9a3f747f780910a320aac1588ff11fc63f5c03c85311eb20b2c4a249b780ce3ae44748ff2934b067c6b74949811603c44a481ef0c86033401c806700c6261c034880f109e07140cf819d1eb1261e3e3931711d2261a403c1ef0f82252433080f1032a201a4c3c6190a51201e2ed895d0bee17fc4c08987133e16142dcc795100e16e24a4c1ef011603c40668039016e02d403380651a3627844a48083032a26944df895d06d642247f983ad073601a48ed880906c220fc878929d275925260f78d1b13c2022c07880cd007202dc05a806700ca018c02c80691012203c419883f109e34944a490891f6e3fcc496818b275a48d4908835d076e107c20e90f09293022c07880cd007201a4404883f00ce018c26b836b12e20eb41d3839b0766272c4db89bd142e0c744a48f5927ea0674075818b07d605ca4a4c0cd007201a44048833014e019c032801701d2067c6b7818b01223f741ef858912922702692c1ef1a36278404580f1019a019c4d28fcd1d72067c1b581c493c3022c066806700ca23a44d2819f13c23ae4749836b12e209a4750891d06ba0eb41e282c5248a3aca1e2c0b7016a0f1420e4d1b83de03c4084806700c643740b0836b12e12786078819511d226940cf808b019a00e405a806700ca00844df836b211206041e383c5215243c41659244937f067c0668d6e934b03c403380631f6e39a41fdc36b07f523a605a80a70042005c4d2809087f706544c841ef816a019c031802103de067c0ce81a11eb23e9c47481ef033e018c0788109137e193c1fd816312b926fe03180671a4a2656261884b8172029ca4141ef811603c40668039098602e405381ef0b02212c4df89e1132a4ad2688c44513f7484c8f349958986019c031878d12de34946a08d1b01d2065423584811329278605c80a709861604033806300b2147c28a92b50f1634946a08d4509aa01e46a486010ece1d642d68d351a9614e44fd49bf8172029c261858100ce019469892b49097130c05c80a703de160404580f100ce01944258767137e41d483582671a3d26fe3b38749019a00e405b80b500ce018c02c80691012202c4088833107e205c44184451cd23a844968935058a0be41ae8eb3083e10741e283b7250e39d2425c0b9014e130c0f78581011603c40668039002e147c28a806910122044441926f0ece212a4d4c2d3059642b2425c749019a00e4033806500b21d6442589a9210e4234164933693530334053801726f1212e03390bf00f2019c032806320d63e4c85c904901d24e149f441ef811603c4066803903de48f442641ef8c86022c07880cd016a019c0328063004207140ca81ef1d263f34734818107f60f141e38eb324f23a6a1fdc06701e2022c0f7819507f6147475a84d50c9e3aea1fdc0671a36449a0f7c0670a3e145429081ef07f6350489343fb80ce13541fd864f1a910fee290912683df029c00b80910316033401c80b500ce0194031805900420aac15883df03023fc47eb8fe31fde3f747ac8459244a03a43dc880a8117019c07880b7014e018c6888e0d1b3203a40f7808b1c5e0fec6e0819f026220dc42689a9137e38b442580c701a6358c7008d770a4210ec15785750631212e321806700c636640cf8d11038a212c0ca8d771ac526fe321806700c636640cf80e9026220dc4268d11014e005c06a81c5109606546b180910e2a) (ReplayFast.packedGroup 6 0x377426180b9014e019c32e8581281e1d244e894210a761a84396411f8116056407984c31a42384c08f865d0172029c2c080651bba018c6ca80f101d216247048d0d016a4ad421781de823f03cc04581591a42384c07880631b2a03a408484c302c236ec0cf81310b5a047c4b3860882b303c403180f31b2a03a40328ddd1a1a022c26180b9014e147c6af803f0a22383c29b845d039216041b588350b12056470481a31b4e256c95a436b80e601946ee80b700b2008c46888170fe61ee427b81e71bde1b946e7828905220a8404480c91bf5056607980f100c63654261808b0392154407481310b5a16cc0ac8e12847b00fc03980e9033e11140638819102a20dc3fa88f9047604ba0e4c0f101e6147c6af803f00c6365407486571b76047c0cf84450b5a206441b8130823f018c0798d95011603c4084816113fe193c70940f381e6033c062808b099a132408f90b3215e147c74f411f81e60334062808b0992133c26180b9014e047c3b385810392147c6a390d683933a0432e8eae823f03cc062808b099a029c00b8d3d1d5a047c3b0876525ce1f2208fc65500ce022c26689ed01e6031475680cd13a634f405b80a70a46111c18c82af2612078a08ac85b042d03ce078803900d22024419880b01161334078806500c603cc08f81150caa3e7c83c80e90b12433c0e4865301e2022c26684c312de205c01c80b50042145c28c8ead010e06440f18feb08720daa0e4c0f1011613340318f9f01d2019483c88090072130c871807908ba4fa469d9054822b03cc08f880b102e202446780f10072022c26784c3017202dc053806500c6008c28f81151efa3e84733865d0b02503c28887490ece3e8c0448f9d1f1e14ec35082c90e521b9c14886e505123e2208ac4c312de202441980f10072022c05c80a700ca018c07481150cba160428892b5039204c40998099013e068c11e8fe912b6433211ec809116622f4405806500b2117427a84b10fe6183411e93171fb5072604584cd098616b40acc3af0c010456078810900c6045208fc8091066202c07880390116133c084806500c601640b0894d039205648128fa120f61444496819f01d2439429b845d023d0726078810900c605844a688091066202c04584cd0072019402c90231f3e41e4496819f01d204c424e84a1023f047c3f9415981e2042403181610c9e51e208fc23b11f103ce04584cd0992133c86b8803011613240329073099a435440888831012233c8dd84c3017202dc053806700461604a0787490ece5084857853b0d420b2417b91e10e520a449ed909c811703c426180b9016a029c0338065011607240799075023e0564a4b90dd0cba1604a0787490ece438485882c9019e479c408888305f2107c0ef436ba85606020acc1c9023e194c07980670986022c07880390392018c7cd811f02b243742ed806520ea259c1b58a170946109c1f48361070626f2213c067216206f486584371396109c403d20b0f6d128e07984c300ca0bac69d826a82b3019c05c80b5014e197428f8581281e3aac3a4876721c2031403490b10592204444182f9083e4aca08fc08b01e2018c03380f303920424251811582ce195ca4240f3811603c40338269023e045407990c309ae4304033851f1d42031401c815908c3202c0344159818a019c0318f9300ca41ac01c8021102e021c0448267032241247f28297137e425c97c93dd06c242da079c1150986047c0e480f1011600e403380a7004a005c0ac851f08c2479c405885504ce03cc0f384990d0e1d7e8fb821682b31d7c067803900ce201c23091e71012202c419881704ce056475c84d71d75201e07480cf0072019c05a80691012202c419881704ce347c2c481591d6610cc959415980ce008c0438089032247ac148829502b23f5c9ba90448ebf033c01c806700c63ee426b8fb700d2202c40b851f1cd2022414c82671eed045608a81c884270a640f382c5234a118c20f881910ae47d41098241067e0d741da4463853202120acc06700c63ddc82c80e90b11047e0e4808b0986019c0ac84632286022c03381c902b2118c08f865f0ebe07be3e4843d03dd1d7e045806701e207240ac846302be1d7c0e4808b00ce056423187bb02be25ec2ed81bd12ca25a438689790f6e24e44a188ff1162201c4af88eb85e210a2403c7130e1225cca14897682b3195c0ac475f874250c20acc06702b2130c05c80a708f71d7c2c0847b0ec610f43e444f382be1974a424159898648bc0ac447b8cae078a231c46309ae135487c4463a1f6134c88441ef816a029c0af81d88393019c0e4902103de09a480c41ff834e34ca0f7c0f100ce018c0e48f6701d201948079021011602d401091e7058a202443488330b12409c0f781ff1d0a3f349ee8181202a0edc9c741ff81e2022c0e480672042018c7b380e900ca403c8f388091066162481388111106202c42a91bb058a033c01c84c3014e005c04882910e2a0bdc17a841f00ca019c8078d2b03fe099c80141ff8e920a4405b80b503ce4be410b824306ba1a1c34c841d0dc60f7c3ed87c883df019c0318f6701d2019480791e71012202c42a91ab102e033c01c811703de40dc0ff902b08f6021c742826720064fa403c8515206907fe033851f010e3a120f7c06500ce403c06784c3014e009400b855109a626b469d84992006))))) (q (q (q (ReplayFast.packedGroup 6 0x12840e281c30aa610847128e1d08ae08f4251c53b0fae38ea250c84d109220dc47c8447894204c21e0c0651b023782159c11f01e6057c04580f10986132415984470782147c2518269202d128e032851f201a34a405c80a700b2033c8f382c51012193c2c0940f0a2a4ad4819902d11d24cdc0d18fca8783111c0788039023e03cc0af8065078239f413380c51ff209a44d89008878303cc13484470566047c079815f011603c425183c1018a033c73f43c1898614440af80b9014e0f0428b87490c9b193c2c043c1807203a402c8e7f0782099c7fe4517807203a48f382c51012204444182f70a2e3a1c133807908ba4fa473d451781d2479c40488330b12202c40b803900b200841e08087052a06441338fff1ff64f747e144a3888e022c26480f10072047c079815f01d2016474180c50782099c800447b92ce52ea223c2b301e2047c07984c30c9e033401c80e90f7611ea159c08b01e2047c079815f0566111c3dd80cd098600e4074847b80d2202441994bb123d0f0603983c0888f1324266803901d2019c0328059135a40442238e8900e6031413390050783079c1e09225093a4e5a223c44704ce4012223c065202200e402c81e70a3209a481d901b00f211749cb91e68783079c03980c5244a202441991bb27d204c424f809d04850ace32184c3099213340af82b304d20f02220c9d5094a27a2213c9b5094a26e21e0c039014e01940128017203642ec83680cd033e126469d8687209648940f38d6f1016065442a875f1d450ace1d685f702be099c067803900d220248dd883301d2130c03283c112de0aca1e0c4cd0992420c817905d058a0f02159c0e9019e00e403488091066202c40b91bb0c861334261806700ca009400b949509321a44159945b033e35bc222865103163a543e488e91fbd0ace06784cd058a162432887c9084e0acc1ae891d25f24012213c4cd2052416c1e0c91f03ce129412142b3816e02d40128021083a18bc3ea83c1039316743c4411f8116047c26684cf039203c40798a2100ca424406791e7058a20248dd826720ca4be40f3896083930724078810900c60acc0b1842703da25b2213c0f1023e022c08480630566058c4a684c9099e019402c84a1084e421434e9031263a03340cf8948884f022c25084a5039203c408f810900c60acc0b1894d0986133c26488c901e6019402c851f0a3a449c2138e8b20260314134901d23ce0b1440491bb11f204b412244278212018c0b1836b084e258c1ee9430884f02d401083b703010dae084806302c625741b1c195031639e21a3c10900c6058c9ac94308567195c0e4c08b0392374c08f84cf01e2133407480f302120194031896712f6058c0de864d11f622c4159834721220eb44e78269218e479c40488330b1210921a3c4c3099e1324464884a856702d4053843d03bd072605c80a7098607242c0874901e2047c04584cd0992133c032876705664c74842869f23ce0b1429d86a11012233c39642b3898602e405381c9295a16020e4c11f0116133426484cf01e6130c8808d3b05661edc4a0894311ee22c40e442b392e201948488025002e12641cd86cb137a25d450941c98c9a18944be411f823e078c045811f098e132c0e48e2501e216cc26182b3068e009400b9474868f345408480b500c625ec50181630c5619644cf89f3292a283c3e49445022627141ee89ba8567022c08f85b30bda18c44ea41c981e2047c04581c90cae078e4b382b30bd217b450b41c98b660424031816312da25a42f4863112e1047e07880e90116047c6e3819f039214cc25085371c7204c471a88350a22205c7138047088a14546b441c981e20424031811f02c625346e380f309860724078810900c6058c71c855312e21f7c33041c9833e01946f480b9014e01641348e07058a034c051884f03921604a0787492219072605b80b5014e190c0e2818b263236c208fc0f3011603c40e48e39098a14cc7138363068e0dac0f181a7023e387a0f1c0e900b2471c03980791ad2146471a411f8986022c0e48e39098a389c0f181a31b62256c08f43478116072471c81e30a6601946f480b7016a029c1b08e1f0fae4c646d88075075e068c1a38e06875f09a407943479c7a035c3a5910c83c703cc04581c901e203a471c8533068e078a1b1c0651bd20b141b1436b81ae0d8e1348e06868f01946f48059088210cc7038e1f058a035c1b081a7238e25341cb894e8393345c07984c30172029c32b847a82b31dfc3c3838c823f525468b91d681e70564079808b023e38442628e0b0caa176c0328ddd00ce018c3298933039226f41c187d70faa38541c486a10f0a1b1c50941c992ce285c0318d9500ca3774033836106c638243d889390fae1f5447f8e150d42284c1a386c682b303cc08f8e11011614cc07880631b2a03a408480b7016a029c02c81611b7625340cf80d50aa625c40ac8837125a04c424e81c90146213c0e2818b2632369a0e4c94d00c6365407480651bba0164162823b1bf61fd402282651b9d05660318d95033e01946ee8059004221348ef81c505a20b2c0c58e091af237ba08fc06301e6022c078810902b23484709811f1076454447081c902c236ec4a6864f00c636540cf808b00ca377426180b9014e019c02c8581281e27443b394211bf614ec06980a28393022c6908e1300ca) (ReplayFast.packedGroup 6 0x57c032809b088637946ac855300f2043c1348dda821f01940af8db5021e0b1c1648ddf0fae37aa087c19f098625bc074806500b212848e381c7038a0d7420f84210316377c6d283c50a464aa204dc0f1011603cc08f82b305520ebc11e84c302be03a402c809b1b860fdc03c845d1a7609a42528db31b7201140f382c511dd026e26182a9023e0f04078808b01e60acc1d7823d0aa25254294864312de026c087807900ea36b432888e90f91043e06a819f01d2016425081970389026e04580f101d2047c2ed80f305660aa41d7823d0a660f042fb85ff08d616dc24e80d5033e190c02c809b058a0b4c23d883d10a224b40e2823b002a044408783a7136511ee04580d50c8614cc07888df0ac211ec0cb899e88f74efc3d8446b81aa067c321805912aa280c23581308783022c07880f3023e0acc15483af047a14cc0af85db01d201641e085ad0bf60fdc0cf80d50aa604c44ab8a1708d720dca5e88c1109a0b140e3845f8ffe1eda1fbc4c30a6603a402c8dc300f2117469d82691b6636e402281e701ae0b1400a88c1118e069c9f38dbd0fae37221e0cea9023d08f60af806500b20f041fb8de7047a37121fbc3c102be09a401f80e900ca0fdc6da819f018e3b14311846a87ef00fc04180e90986016411e8db91b864f84162853708ba0fdc0d181a71b4636f432789670c0216b422f88bf27ce503c6e4445f80b200843dc93dd1b6d0fde02c823d007e020c03980e90042471c1fb8361102e1ee46de80871b6e4f74a4f423d807e01cc074819f018e08f422243c182be03a405c80b500ca01641e0851f1aca35546ac80790a6e11740cf82691aba034c162851707ee16b446884f5088f193c30686408783057c6e283c104d238121e0c4c3033e38cc29b807900ca379c4b780e900b2034c16285170942471c2d6835d06c2387469c86430fbe07140e394950316107c3e483c51b5d0ebe1d783c0847b206440b883707ee04c4050849d04790f0615485190986047c28882b30116009400b83c100e6359c2a989570bee12644aa84a50d9625621e0c2a90a32047c28882b301e6057c04580f1016a00841e08dc51b72355429980d7088e068c3ab8da2888f00fc0328db5058a01643fd82990d390f061548519023e144415980f302be03c4074808b016a019402c8021033e0f046b38d591aba03542a982c5094207143ab949e8783067c15980f101d2022c0328059007e0654063845f1d8a205c2a983f71bce0b1470242a98566047c079815f01e203a4045806500b20ebc1e08447055211ec0cf864f0a2a128c6f08dff1ac20b14069819508be205c1fb44a3898614540cf80e900b2115c02389670946028404b853b07ee205c222940f1ad5128e28a819f00ca128c6ac8d5d058a034c32a44a3833e019402c80c7047a19546ed82c9281e37aa23dc4c30c9e503c28a8dc90a7652dc25142a98116047c15983c1088e0ebc079815f01e203a40328059055211ec29b845d0b1237846df8dff1c2e0b140cf80d329451626074806500b2011c32d8db51b7a162441a87f303ce1a761338db28cb7011c074806500b2196c6fe8ddb0b1220d43f981e704ce373232dc19f008e03a4261806500b2034c32d8ddf0f7610841638517094216b40e386430c01196e069819f01d2016416291df238e1fd41b081e704ce374223dc4c300ca01646e18de51c06386c0cf80d3058a10841b084a1038e471c321853b281e38da154c08b023e0acc1e08447075e03cc0af80f101d202dc0328059004611ec6e18de51c46380c0cf8457008e034c16283f71082205c3f987b903ce37d46eb82a926ea0a1c6d683b703164eb2154c29105524ca46b245218786459223dc0f3016e02d423d842b0a421a74053801707be0242290c7c70a55145e0cf80d3118111ee04580f3023e0acc1e08447075e057c23d80f0894701946da8db91b464f8416287bb0346195223dc0e90c9e130c05c80a70b02128c0cf851708f6034c68592b48a2f019495a8d09058a342a251cd07256911ee261853708f62302223c4a3088e01e426180b9014e14542908d130f9235dc3b185808947111c03c8073098602e40538d031aca4ad428985810cb61f22223c07500e601dc05a8021088e354c6ad83c70301111e03a807911d214546d643f7906a111c90c43c181160acc1e083af1afa0b1408f80f302be360c069819f01e203a402c851707ee154c0e384a1075a25421fbc3c1058a057c6c180d3033e03a405a8021094616241b0883b106e229442683f703860edc0c581811b5d128e712804708ae057c6c183c11c3a0eb40cf80e900b2254425081c30ebe128c6fb87b92431145e15983af011635f408f80f302be360c21085170a7614cc71d87d71c39145e15983af011635f408f80f302be360c210841f0a2e35fc1e082c501a6067c07880b5014e016401080170d3e13142a98e170eca07140c580911b520a440c093dd076e37c40f5920f10e24faa3b2c19f01d2016442684a1106e01dc03a892d1be236a43b0c35d26ed1a7e0af8d8308420f0416280d30f76067c07484c300b2389470e8457008e1a7c25092190f7237dc3af81c50c8619523afc02103164f746d7469f883e02dc05a94510d3b0e6c20e465581d252ec460451781160acc1e083af1afa0b1408f80f302be360c069819f01e203a402c8073032a)) (q (ReplayFast.packedGroup 6 0x15d48f6495d87f605a24adc78b25a5256625286a492af0c1c15f495589261a5a4a8c5e90bba3252346c68d222d08d624b82350d2d253e0d480c0929b178c656494983f60b7c147494181ee049a49dc5e90bd6177464c49358bd2177454549338bca2a52498c1a903bd24b618482be923b0344a30491983724c3a47dc1a5224101c60688070893f011c24f48f781a251ca477c1bb273923a60da93188d7f153435f436b8f2a0daa05ac7090169233e0758ec6919301048f5487d8a764f9242ec0cb010d214616d93d8909b00fc994484b81964bc2138c2cd04e113ee29b84fa907b0b3c49841ef8a6207ba40ec1b50ead026e06d809a888b00fc222414f8356053a401c2e727651fee0d792b28fe30e849af47b9818a24623cfc3db22c5128e3f084a289430cb425047658e0a4d42290c2e10a411d7e1f294188d3f1f943cf43b187624fca34ec1b526251a4e37991708cbf1f6c8bd465b85be447a32ac6cf0dbe12ea2fdc6a1078117de03a8077268516ee2a782e3018116de2a585c12661162649d87b28ac30ccc1c2455388061f62251c40928ad12861ee83d0893f169c08c449d9046000400693b888f71e9496e446ba67a1ed2231c755277a1eda221c0392461110619683dd07a5109e22b84ac87f7052c966816a87ef0a4c8e843c58a920b8c37a874687834c8c3f843af83d6511a1cec051024d0dae2f085850b750d8e1b193f11fa10d1e54b8621145d0ace1eb82a122cd05ce01b81728553079c1688240847706d4094421388ca4ae20f9c7eb0ed107be22c84f483db1ac4a2e41e383f645b20b9c0c5275201a208fc1b3079a0b841b980fd029a4e6c20e410f87ca51ea079c7070d02141437c40f180724e7a05cc1f304a902d613f82b6814f079c120821910aa217a04dc2a50117013c04840598f261994a1687b2804b34b43d940238d42518a00bc06500c6130c078808b01e6026c00b8023099e00e426484cd1f0a3ec47df851f04d239b47cb80c5004a503c7e086a104ce3dec8f5881d28c90096031801700ca026c04580f101e6008c2678f85099a3efc2648fb104d23e5c28f8e6d018a147469380390212195c3ef912702c63dac133819524623dec1a3836b1f56084c1ce83c48047018c6cf84cb098e36746cb851f1aa2078c03181090cae058c6c5819512b9005e031809b01e6022c05a80a7002e008c02c8025021e362a012c4c30992009405c80a72906133403180b5014e3da4087c15f03b50166011801700c6026c079808b01e2130c032810f00721324266802500b2212c7c18e6b04d211144fd8f9480b3130c26480250172029ca4184c30992009406684cd00c6019402c811f1f06148c28c82690f923eec7ca80790a6e0b148f3880911f206843e88fa8821f026c0318023002e03c40878d9d0aa6065c4c8410f80c634144ca4023802e026c079808b01e2130c05c80a700ca018c02c8ec9004611e426480471aea363c6c5823b0b0209a4a0787491b26368406982c50a761a8408788e90a2a36246cd819d2811043e03180651b1e09a46c982c51b1608ec3e380591aa214ac42e94b71b11008e07980171d92018c04d808b01e202dc03280590046043c6c78d8b0476365c0f68d9d0a3e14446a88d9b007e065429b845d088a205441f88b309ea13dc30686e5262e3624075819d10ba05cc16583b7051e36420f6c09b00c603c42a981ed1aa223a46c4818b132107b61fd80f0821f3b240318039099a043c1338f791ed2033491288091016205c0f791bb00c601947c181e7058a090c24f81ed1cd623a47ad807501d64fa20f6c19508c5043e01c8063098602e405380650b0213cc3a4810f0a3e07b47af8e5d04d2099c0628f611eba0a6416291d323d507b6261851f04d2099ca0781ed019a00e4032806300d2202440591bb102e1114730887d1cdd07b601c806500c6397c7b68d111ee1043e05c80a70b021d2403184f3016e01947b28f7f019a09a4a078f911f660b148f386a1101220448dd888323c2519449a8f8b1eea14847d2402580c625bc69140178c9e026c04584c3023e525404d81ed098603cc045811f12de03c408786510f92005c1f29430802f026c0f684c30116047c0318d9d01e603c41348d9300ca363c1338d8d03ce011406b8025002e343c6a88299093247ac343823d9032215c10b423b816e018c011807700e601d46c88d511b120aac1e38286821f130c0318025002e057c2fb8d8b093234ec3438d8d021e09a46c9410f80c601946c781e7008a0b1411e91bb021e08ea11ec06300ca363c0f38045014e005c40a8853088a085c8fb8d50847701648dd82430d32129422089550fde0e9c086842683db130c045809b023e018c07980f1016e01940128017004600e42668f8303da3da406684991a761a1c7bc81e7244a202440588b3102e215422282171cd60a4413485191f2a3eec149853708ba13dc9ed8f8c83df09a47ca41ed8f76018c0328f8312de099c32f8f7903ce09a47ca80cf058a07bc38686930dc6148c34c8e6b048620748f5411f80c635d426484cd1f5d026e04d811f01e6130c96b809b023e03cc0f687bb12f507b604d811f09861ebc303809b03d9044642f8240821f127c121409b81e2022c08f80f305660ebc154823d0136020c2a884c3292a14a204dc08b01e203cc08f82b305520ebc11e85330aa2) (q (ReplayFast.packedGroup 6 0xde43c44c599c2e17842f68c589d8b50dc3754eb78526108a4b0c7a912c13ad603e807f07ad3a6684a8e9920853a1e0408e869d6706ec1e94e9d9d3a4264752829720993a76759829305323a72759ce8f052a411a754c2d705ba1bea74dc2d7050d06c60d8814690bb010c42e4e95865a0d52749c1b101fa0512743c46700653a1607481309aa335446144e838ad21da273fc2e1051d39f61c48385036e051a6f9c54b097536ee281852493a7274c6dd4d0b9be6342c65e4d6781d2067c4604d659ace359273dc3891cf304043c44e75a16a415c14990a09cdf1eb44b047318dfe1cc41434e6d972617ac5c64e6b865e0cc40194e61866a39821b7c36f0f1139a60dc8168827704ec0b04e61866e00ca72eca890bd62a3a70ece1d150d38f63d68597066e1e2271dc7ad233538de0a08382926b1e1c1c245e3926a178a24ec061093938d63eb81b9070538ce07c80fb0f1138c605680bd03c138ae19b83849c470c7c18e8bf691f707ac47d44018b0214b21ffc3ff0801387653d85e114f92ab654f85e11559383e7078aa29bef37dc2944a678c3e299a70dc5ed1529386652285e1148d2e3e70c85ed0bc22e3a70ccb950bce2e3270bcc570bce316a647ce170bda17846474e17994a179c6404e0f9526177c5584e05a50217620b9c29902e5380e12583889c03033c97c4dff88ca12f26fec6670dd137ee6f2835285df1fcc177921897df187c5f749598e3225626fbc54723d9236e46888da9beb15bc9344df38b0e162c6584d49882a35241e845678aee159c0604df18bca32a2447c88f0d1537be33f80329adb35b43454a138fd6284a6f5c5e50bd62e526f3c4130f4e078a6f2c21f045600ca6f1c70d0a5936f66de910e9adb23cc6b64ddb9bb61eda6f0c0d70e960b2443d4d058f2e341227ac53909e90a6e136829a9bbf1ec46edd11b27f936762f08aa683c70ccc0f18560920b241447f88b11246108c6ce874e9baf2e9c30f8b989bab096c1c44dd39b6619026e8c665125d373e10383529b9318743118b969b8700c4016859c9b7f199c3754dbda7fa21e44824d818c4636026d7c6231b5d36e64e5940b27f936de18e8db5841e506a495c92b0ea936966d284229b67153c32f4daf8c3a32d26d6c5470c8125f62a489c50a1d15962b2897c9b57105432f82e3094136a623784c08bc7178c5444d959b2a2a3a4b2c79512c934266848cc29b4b20044574da38a9e19026d0c7a30fb1367638b83e90cbd16562ca89b29b3713c48c24d9789e211e42924d958bbe2a9a2f1c5e31529364e178874e924323b44904d4b8806352a6c8c93f12061a9a6c7d1bf0fed363617887fe9b17124434b4d898bd617b45474d87a7821eca696c7930cd234b48cc4d838f2e1e4c60b4d818c3a32026bfc7190cd21a9a6bec31d0f2e0d922f4cabf152617a45514d7b8d4251b2674c4ff0a49324603d8081014a02cc9fb49658cd21c64650493b992224ec4b28d7a998f0ce41e84ca3992224ec6b38aa29923331c6488ca2998f329c66385e7190532462f085ed1921328e65185df19d135ee65885e3191935e633c82210d2d35de33487190dd535d61e983d500fe0ce26b9c07d00fe0f526b7c54f2275359e2f285ef1515359654785e7154d358e056864086730ce419d80329ac31e5c3ca8bfe9a970f541e9807f0f02352a6acc403089935562ab9114935b26b42954d5385e2108a6a8c58b1841352e3f0840322ea0f546a4c2e30fb1351e3ca8797184135163df87d89a8302fc3204d3d87a21a4c3c4470b8f1a1c2c96c49d58f56275269dc54d097134e6199841307a534d6199841307a12da65b486230c4a2d225b4ccc30c4e2da2698c2f1041e4ada447c76d111d34263128d0886070c0c135467f8f5619fc3c441e383c60f42129c7830efe094a695c3d707a634a617082889a4f348c3454b2596461874592425384a61b1a692c78507a1348e88d87b09a430e6c4dd4d1f997218845a44d1b8c422f5a3ffc7ff0f65345e62e8621163d345665e86211699344e65a862116890f6619983d89a233444310861d1685344665986251681343e9e394269a1b189c5934d0b8b0a337a681c6271a05342630e8b5e9a0f187c3118cee9a0b0c746bd49bb84a226ea681c6230c3e2d62670c7a107320e12650c4a50bce3282580c6231601328665087b4995b23b449b4ca1927e240c3524c998cca1e4c88e4b6d863a1e6c3fe4ab78c4a331a510c6251985285e1f49192942b24e444483430ee244724bdc97b0ed1284e189844a941f18945ec4a038f560e224ffc62316d927ee3118b6893e7188c56b49ed8c462c924f4c62315dd278618a925e93ab094492a49d18f261eca4e7c20f13970c741a149c588e651224e0c5e10bd633824dfc549018126f61ed833307fa0f4a4ddc7ab0ac126e617582b6936f08a415b49b58bc22d424d9c7a50f1126c60e08ab692af0f8c4ab49ad8a1e14f429649a5838228ea4cfc395070526561f1895a932307044c3c3eb27750496017801f024925f62b980c092f70bac2144979a42e1ec223ac4750a1d25de17f8768804b19a43c9802492e71524171897292eb1e9c1c24973851e00c4287446b8f2611aca1149718bd617b4650496f870e25b60d880fd030525a6070858092cf512c28749658bca17bc63f4807900e10a24b1c033067625862cb878892bf) (ReplayFast.packedGroup 6 0x17462e585d103f9399633286aa9cbf397c14b82931cc9397e72f82951ee13e567ca8a4c9483291451181131481216606892951f4520c64188858a13303149c950978096049a796c053024d3c5e06884d7252a158a008c8c111ea00442544d8182060602567cb8d0c4e2b3a6bed359024527f66c08c9a93cb0fa46be490d82d624340b149d793ae17842f589fc93af275c2f289e49daf445c8bc9112932701ec03f93fa86c70d8c76b4985930a189c312940513c926164c28623280a264a777cf2d1dde3c5c78680d710d5265e5058621132d262631089889d6b0f6c75a50958e2a4d3a7e6c58b16d93a0629b91b89b9b1c4464884931de5356e7e68e809aaf356c6e68d57052635726e6c295052e3732849c7eb26b115c62b88498a11f06340e249eb80fe01f44f54dcb87c64cea50fc07f00fa46824f5c3db07a9270e03f807d07ba27aa4d7c9af143e09bc4e14d5b9ab6372c14c8deca11b020403d856f0a5142269b492fb0a51421e018802f06792c568438b150c462c3a843c6250c4e30f2842c02f0b323f067e0861aa107317c3128b1ea103348ca1349ff93fe2d3283fc6250c462d12836d06b0c42187c587506b9626189c61d4b25964a18943108c70a0bf0f7c82f827b198d417e019817f1ae9417603f80812589416e1f28227056d0c8e191810b0689416636991468f73484c3dc5055a35e04ca828c61922751dc63cb918f13950d0e3b88342a09749647bb5049a3521a22823c20f28fd411612f844aa083202c40b8444a07709541355035834e3a12819c0d11e4530663cb8c18a06304ac0b3502f83a61982529ca531462044c54a4f6b808e3daa816c7ab07193c0e384867b0df5361e33487191b0d36ce1d284031b66197c1ed87e11e0540ae1e7869d1a793c0e7818d10942f0adc50b84a093730fac889842304da26e2814c1bb0c81409e1758f3ca0470bc44824dbd84de36f2810c5c1228d407e3f083e308124cea80ec4131375406e11d861aa03328d43138a98a02b0bc480a501785e21ecc49f8943100222c480ac74f0846404e38b9414a01f083c447500d8e72128a804c4d321793c062a78f00a00f153c2a393269d6706d47594d9980b601740308d9885eb0bd49124f8f9f1e1024a2b844903a21cd27ffd4290bda348a7a4c70904fe0f541e887850206207437f4e739ffe3d24739475b8eb60f12802c5351f01400e1c892f6a00315d42924f0b80fe0b8c7854fff832a39ca7fec2d1048924d63bf89348bf714ec2fd4ffb818a01aa7fcc54f0e8d3f1e171828e9dcb3ef420294569d033a047294ed79cb23b6c0c68eea9d033b940c68ed69ce73a040c58e729e5307ac29d8f289e9306447e347559e921d5211ec041053208f44644ff1908205d27f7c03701093fa607781309fcb4fb41434fe38c1a060a7efc6951f3d3f769f6916e85eb48ac17a4f5783423d5a7ebc4dd04253f4622e853709553f2e080814c9f870c941de4fc1836a06027dec1b9029521ae0f4829310d53eee018802f067a11a27dac1e704853ece15682a5040906c607e81b09f63151423684c09f5f23142558fad801a3eae009914e9f5329f40e08a309ed31c147b44fa780ba017c1b44a15828205a2447ca150ed6223a50aca150f653e962c787f29f4714c42af4f9f80aa08da7cece6b0066046c1aa4f9987ba0d627caca4b0bd629127c9ce1914993b1e3c78ec692b71c1c4ad4f918b0214042954f8f8396101c2244f8587c23e127c6c5970bb1083610692049f170e3c4734f85871e4bda79ec66711e6241c79e868a9f0701547434c7998f2188c6304f8181ae49227bfc05b246d3dee15187c8910b035c17b855f11be22127bcc07f05be03027bbc53708ba12a27bac4dd26153db6075819d02e9080e145828704061be2416c0fd103910e601c882c885f10e421787c89ed7115c26385a7090d3da633a86fa9ecf1cbc37d4f65a0f60d848684f61819e01aa7afc795232d3c3e33d8f0e847f08fc3534f5b9eb61a8a7aec11323053d6e311862513013d6637287469ea703340e191f300d53d4644d93429e9b0eb40b44f4b840e4dc27a4d3bd0f653d0e18f87fc9e8337743508e0c9e7f1f74a2b4365864a0fac1b24f3d9b7e081c13682b69e770f7c9a24f0f8e124d1a4afc70d12bd35661f2832b07260d5247bc53311ed34463f08d589a07340c68842358e2a08d24b9c6f512e502d61ef80b4919303244644e958e0e5092426c0c710991f961ee8e94829f03d40a7439f8f421f941cf8f0e9e73017ca484f3580ba471a799c19d23113cc629890da9e570b2c94f48f580ba23d2794c6a12392008a793c19f1d093c8e269803d00d53c7e431880f00d200141214f1d91ee13348a8891f0022000c9dc430d80ea52ba17ec30d05fa030278dc3e526dd3c663d187450fb13c463ef8f109e270f943e44f118f3a3c3e2ff87bc9e1703848fd4f098fb20b8c6a483d50206060a782c1d71dfd30669a587b2960f2c1c3138c188e6b1cd49a64f0388963c0616e93d49dff103420580c09df7075c2274d5987b6356277cd0071dee3a3c9958f7a9deb1bec32d86c69de701ec040852a9de34da497d85249ddb0e1c12c838c9dcf04e41c44ee187d6108a76fc77f0f02041a76ece870c353b4e3c2877d070d3b4633c82211d97092c10246c18d821e22764c33703113b1e19593889c2f)))) (q (q (ReplayFast.packedGroup 6 0x1a6426c8e490dea45ea90fc74724371bc4908c7d30f11459668c86b922ca51727d5c021004e473406191e90182150c72b44ab8042009c8e684ab1a9b030c8f480c10a82395a255ce5b01fa39040d286c51c8e017c03a82b3242245848ef91dd095616b42e98e530d423eac25844aba2c200bc8738e531c9a1b1472386a100be03f47208075056606948ef880d23ba35347de8f290956353a6a6c6c51c8e1a8407e8e4100ea0acc0d28d4ca2c303fc07e853b0a72394c72a91611f6148463d186991cb603f472081a507d21b14723810101fe0acc0168d190f1219ec8bd8e49134603fc07e802f0042009c8e685350a76395c729856522c24ae28bdc28f28d20a22362c727020203fc0168d1904aa45ec72986bd8d7a1b143c4517b9a32040407f802d04aa1aec72d917b1a9e150472b90bb84be42ea8bdcd4f004e00848e680c10186346408080ff005a095435d8e5b0a76018407e8e4100ea0acc8bd91a5238145ee0138021239a03040ce8e43276e39be9ea90ba85670b048bd8e5b005a484415986b304a90ace908825d1c960b1c1594803805e00b440186c30de20cdc737517ba2f64842737ce6f2359485e1e68e408d831c1c9934315862a1d1a35dc6bb0d8148563eb8e4ea423391c168920d9c9e0b4c85751b98a9e396a33fc81311be24f2129c33504a619fa8d0c5350a7614e472b8e531caa020449448a19c86067c1ae80c3014a392c8e680e51c9a0dc472791a108420fe4450880d04b246e2905c53505aa477a70bc3370202385a8fdc6b126f947de16e91faa3e7033403551ef82aa47ba47ac8f5095147ae8d383aea3d303446a744ab80d6001c25551e7898a4b3a8e6cd4f239a06ec72751cda39a06e471f51cda172391c1b082d123d2473472180cd1ae24be48f351e99076469c85c8e4706c2066c69982a9019e479e72282651c9547863ae8580a35f46bc91351d7a7da0a3a8e9cd331c9d47460678d4ea39b06ac0d48e3f237a3902159c2b31c9d47262138e50a38f13b490d517b859245ea8dcd2251c89097612e8e4ca35b153426051a9836e05328d2c03b2271468616382d51c96396c0718543249d466e2d9812f1cb2067c0af8e42a31f0e6c72651898a62116427b517b84be392a48ace4b0e5309a47264513877205da25bce5b0e9614d406b8699058202fc2d684b5096e38fc02e81a7001e391c16f86bd1c924fac47087290dce395428993a2801f069c02e8361122a477c8f891f5001e091a48ac0090016521a41ac2e521aa391a25bc4b72149144e13685d90b5a174c71f86990c3239043d48e4b03464e6430680770582346448a8e570a26145c0988e43106a21040bb83b91c9e10bc3fd47a985820b6416d8e471c9e07ac1b087a8922b035c18647a9848e20e4a2745d99cb614ec29c8e531caa176433d93a08bb318dc8af40b79c7e068c72086990b5a07ac8c48e4f05b6392c1748e5b0f5202fc05b80b11a32176425b917b2192395437389151c8a07e40198103128d462616081a706c2091c4319151026945ee34c826d016e02c468c86e50e7a19ec78189151ed21e247228e6b252d3ed634c8e59058201546a78e4501a2135c9838809237645ec72482df1f6a391a8bdce450d3245ec1278e46a30b0df40a68e7981fe39e28bdc1e90596090a8bacd190a6214cc72a8e530ba23ec28b8c5f90ba6058a8b6c2c305260bd4921920ea2cb130c0619163a44e353a8acc28f0e12456a89cce4d04b23912851d3e7214644868658e54a23f003c121511b899a133c72b864f1cb144360d082c711f1441e1e2875b0eb20392881c077059a477a87fd10321fe054c726510382ae3932880c5330a6214d47298e551cb61ac47d850ff828204e409e890ca1ef139495c50f1848246b491350ef88d24e2a876c1b9028d43961498e48a1c7034403550e1899a353a6d4c29305ed1c9e1ba8e4c8a4336a472942b386e23932150c3c9015a148417082a105660c64372873f0e921c9c72d49a380ee268a86dce4921b34ddc72050a980aa34640cd81a1033e06747278e3f1c82150432785c500c601f407e864126fe1f5430b837b03f242a286ad0cd1a9d434e350853b23ba47d425590cf8026008a866c0d705a613342fd491585262452865c5111ca1432630c915e9a570b1402f914f104e52cc43d81e503d6238472282911c921ca4290937522de1b941e48d2aa18b000400592fea183491471f50bf823e393285dce4b0592035c26685fb1c8e42ec85ec2591c9942ee72584cd0a66035c722803b00d6204c46f8f80a173098472650b7836e42dc0a58e938b8a3a4a85bce4d1e53055c749cd4f099e396208fc19b023e390c944815301fa052c72081a52762393a08fc19b033a06847208e4f1d264dfc0ab85ad0ba6353c72c8e53099e047c8ee880d28e1047e08f8e491d2621b47948e4705ca096412e83ad1c8a392c20e81e905260edc9074f29a6fe174c08f8e491ca63a4c6a781571cb2133c2d68f29215f1f5c72d4f299e5221f40039320a15311a401950a78046394a852c5d30971428e35084570a7612c2741c4e103d939763ee80c10e6a3a0a713c7a70fba104c1ee87d90e5e078a6c4cd891c4e13348804d89898a132471c45e98bd239746c485ef153142765178a350bd628fa771c35311ce01440904cad93a232b47324e739ce63b8a7b8c61f1465) (ReplayFast.packedGroup 6 0x396c097835d005e006c0108027005a473468c874b1cae43dc2cb8963083a45647ee42f9a3a234ac17c800b142221fa41cc2db05c2392c72491d11345144e6a78839012e027c29782470d32028c71f82b301ce00bc91384c3097216b428981309073027c0518e3f01ce202441981310b5a20e48808e56907300bc29780e7013e028c71f8809106604c42d684e509711bce0518e3f0042009c8e692d501c6393c92783611c8d091e017854b09761bcc017854b0976130c0518e3f0042009c8f48d4f048e027c0cf81a71c86393c4288e4b09c23944791881311be157c401c74b215d1af68f4855e848f00bc2a584c10146353c8f484bb098616b471f80e7026746bc098412f8a96353c1238e4b23a200bc09784bb0d3212e415981330a27454478f83158d6e391a123c2471cae00bc09784bb0972008401391cd0a26038c8fb881f0bb1091e017812f09761a6425c82b323d2170472c8d4f0d7a04cc26b8e4b1076454418a91a7101e391c0358005048d1af6017812f0972170472c813322a2135c4078762825f130c0979151101e353c35e8e47062a392c3b1d1d1244d0c5601391cd1a32144c16c924f1252468418a8e568d7b353c0979151101e20ec8d384c305661af43b18e4b012e144a3b1c4c305661ae635c806a8d7b3d8435cc005048104be0518e3f025e027c0d18e410206041435e8e4702661ae4379c4e51cad04ce0518e3f01ce16b409946b98a26392c159802f1a32130434c86b9048a396c433874b114e1cb235ec0930d7904be0518e3f01ce04ba289c0a31c7e017415980e7005e1bcc16c82db05ae391c7278e49034e01dc28991df23d2395c27284b9097616b434c944310720eba379c0a31c7e0acc073802f0042009c8e68d190182030c06f8d4f1c86067c0978f3522a201d4000880f1c8201ac08181050a791af60518e3f01ce00bc68c819f0346390c720932d0206353c35e84c1097616b42619055244d1b1612e8e46862b14c472d8e550d86200c18a4513906e47d409b9299075d0dce12a84c106ba16b4a274153908647d40f583610481028e01785131cb61bcc05188811ca5028e05185131cb60b7472580fd1c820ba472782e31c920ee48e8837301ce39346a786c51e52054c9138e431012203c210883f109e071c30e81768d8b028c2898e5b05ce391c36282e31c9202ac16e8e4b05d2393c9288e4d06ba03f472083b923a247340a582671c8a21ac20f84210c62078472146c58146144c72d82e71c8e017c07e8e4105d2393c1718e49077207ac16e8e4b23a20dcc05f80750566039c017885f23ea478c42091df04ea05dc29b86e50d891bce05185131cb60b9c72382e31c9207ac16e8e4b23a20ba472780bf01fa390408080ff0566346434c86b91ca61bcc43282428a27028c2898e4b05ae0b647248e470ec6217c47d869909b123ee3b1885f0146144c72582d91c8e0b5c72481eb214e028c2898e4b05b2391c02f837301fa390403a82b30ec6458490c91e91cae02fc01784e509751d8e07e8e410146144c72582db1c9e0b5c72483b905b2391c0f58373017e0acc073802f23c6210413a81770dca1b9c362c60d0a1e3952289c5131c8e03f472080a305ca393c16f8e49077202ac8e686c5083e108472192571c991b168e8886b227114f626189468a2700bc28985350a76395c72985d321ed144e8e88d4f06e6017c07e8e4100ea0acc8ef80a3017e00bc8e685131ca61a84869894b099e0d747268e591e5247f2289c5d3098212e434c84c300d90dce05180bf015603f4720810101fe0acc0178021004e4734049819d034a390c727914110a20b9472d8d4f1c96391c1b98e530bf6433426184cf2236395c2c08e590b8a05548f787631dc90dce68c85128147040407f802f1a320dcc0518e530a27174c8a684c08147144c72d8027004247341b980c10186028c72786c51c8e03f472082b30d4214ec47d8e43033a14f247dc0c3276e184e87085fb1a9d14f603a894b1f5e0d7485b451381464852255c54b1ca50dce1b98d4f019e24521b9c52f0146393c15984ab1c9a0dcc08f44ab8a5e1b14723805f01fa390403a82b3104e477c8d391dd0a9e396c25585450a7a394c72b86a1219e246c6a744ab81fa390403a82b30a5e1b14723805f0a9e396c8ef91dd1caa152c2a08e531cae1a8491d8d4e814712ac2a780a3237e12ac7d580fd1c820fa43628e47020203fc0168d190a261a6435c8e530de6184c72446f3834a0acc073802f03d60ee44d184d902ee14dc42f860d1caa478c28786e504e9184e8bd86f32421144e0138021239a030405191bf09563eac07e8e41034a0fa43628e47020203fc073802f005a45943098e55235a45ec8a28e490c1a144a309c02f09563eac07e8e41034a1b1472380ff0202009c01091cd0182459405191bf07d2039c01688fb22f639241dc861302ed23ee02f8d190dca1f4c3c486f311f546b602f86e50dea23ee47d8e48a2cb34644408e530a66395c8b285371ca945962bc921e9103174c8d640a389563eac07e8e41034a1b14723805f00ea040407f82b31a32028c44085330a62394c72a85d30d723ec2440c02f01fe0404255880f01fa39040d2807505661b14723805f1f56028c0138021239a14bc060888110c60fa40168d191cae4edc9328e431c96108417c874922ca394c29b8e55243e)) (q (ReplayFast.packedGroup 6 0x4992011c0070052006401580811caa14dc72986b109ca517a010ce431a9e392c010852f239a03040118e470fae228472784211a9e025c05090bd1c8a1acc17a911121c9008e6b8921480430b9c1748e471ae2393a003cd19005e01b472980231c82040c08280070a5e14ec29b8e5b1caa186490d850e800f008c72080a31c7e0acc0738021004e47340f08137000e396c0a9854f0182017472b93b724e2390c28b8e4a80bb01b472990e1000e396c6a780a31c7e0acc02e81e1026e0a840a982f91045001e09b8021004639040978e4b24e2395c0368e53000e391c15082b30c2504be0368e53000e391c3508137054207840518e3f05660084013812f033e390c9318d4f219a395a09bc1e1000e391c0368e53014638fc159813705b2396c350800f1c9e0b6c1708e4b1c9220d426c8e5710ce231c8514137817e07840038e4700da394c0518e3f01ce024c8f491d11cae392c37982dd05ae04dc72d8e4910761a848f542d983c2001c72380a31c7e0acc07382e905c6393c72481a706c2496a0f0c0071c8e01b472980a31c7e47342d685b31cb207848f491d10542395c72580bf0c9e1bcc16e82d70c82396c72486a1075e3b3c22341e180da394c0518e3f0b6639642d680071c8e008c72080e70042009c0f0819f034e04b47218e4f0ca61f5c6a784b11cb63954350845d05b2498c72b90cd1236392c46193d5086e4544718919b1c990b6632980ab081624c20f0c0071c8e01b472981e11c9e0b6416d82e105d2392c7248e5b00ee07ac6bd42d989f6054c16c8e5a89f7028c71f84fb06ba0784727806d1ca6017415991df101a144c0038e47004639040518e3f00ba0acc01689a3229e39240f383cd26ea4ddc72293cd0522107c8cf8e4a8a2712948b144fb83c2393c27d90ae83c301b472980a31c7e001c723805d05660d840f084fb1cb6054c8ef880d23ea144c25286b91a9d144e15980071296391a27dc0071c8e01b472982b30d42252c16cc06d1ca6001c72386a10e2e008c720802f00ee01e44cc8e491caa151c30c850f0dee28720f0c0071c8e008c720806d1ca600bc05f81e100ee01e47248e5505c618642878e5b0dee1a8450e899883c3001c72380a31c7e017415991df23ea078472d82e324a239220f0c06d1ca60acc3508244800f001c16f8e4905ce396c03b82b305b2392c8e880a31c7e01741728e4f034e20a446b844711f221248ef8837017e039c8e681e11c86108427d891f1a9d13ee0d385ad0c82190c0e34447804639040368e530c1a186427d8e5483c3001c16f8e4900ee0acc16c8e4b23a2028c71f805d05ca393c0d3882911ae0b9c72d80bf004639040368e5303c216b42d98e590ca612c489d8e550c1a13ea0f0c00705b2392c8e880a31c7e0b9472781a705be392403b82b301ce2302003c0231c82041408180a31c7e0acc073802d1a320a8400381e11cb61aec0a9825506ba47c417cc1a72429078617c8d4f00da42ec72940079a9e01b472980a31c7e16cc72c85ad05f20a8415980e7005a111c003819f034e390c72787d70a2602b432980231c820414081802d239a34643ea87890d5e0954251918f03c1144e0368e530fae396c01080271cdd12c62a39050888f01b472984cd004639048e680790002395403585470c32204c32088df2395001e02e8f35105248841ae88c7000e095434c891a85f30a840118e4100da394c0518e3f00ba0acc0108027239a395c93185411c86067c6a782f90b5a16cc72c864f0c82183430c88211ca90be60368e53014638fc15980e71182127403c84c9224105de85c8e4682a7008c720802f005a01dc03c8e491caa152437a828f02fe143a097c8c51f5a12c2011c12f1c9e008c857412f82a6392c85c8e47014638fc1b0812e82a7008c72d90b91c8e028c71f81a300ea01b472982b301ce008401391cd05ba3eac0a980c101c6395c2998f3506c248520a9c023237104be0a991d12172391c097806d1ca6028c71f8021004e4734297853301824edc6a78d711c85054e8e880231cb642e472380a31c7e068c0368e530566039c01780bf05d20b8c7278e4906c20ee40a9812f02ee14dc3068e550e82143a011d0b91c8e028c71f81a300da394c15986a10a76008c2238e4b23a20be41b088391c9d111e01180bf00da394c85c8e470d42028c71f81a301ce473416b82db1c92393c3d483b906c216b42d9883d05f2396442f91e91082395c223817680470a840368e530a7642e472380a31c7e068c03a805d0566209c8d380231a9e0c5600291c085f301b4729853b014638fc0d182b300ea42e472386a112950a860108027239a3532123c5410c9e1902097c0a31c7e01d40d180e705663cd2036c247062a353c1238699025e0d740518e3f005e34641b0806d1c9e3934049819f0346390c720854b0866040c08293771c9213648dd88090a7a489a036c02f004e008400d80a31c7e04bc1b08e4f0566091c34c85131a9e20e41ae91cd1c9a0be47258431083a0ce44948e5723d201744d18e4926ee390408380750b2e453c036882703ce130c4708e45054212e217cc0a31c7e353c28982470d320acc073802f23a20be42a68f1f22a204c42d684b90986431403642f98566474428982470d32268c72480a31c7e04bc1b08e4f10720d7472d88431a560be403a841f21b1210e12386b50d5a) (q (ReplayFast.packedGroup 6 0x4e9406084b91c9e0b8c25b4171802e12aa050c0091cae008c00b8e53122a42e472382c51a9e474402d807713464fac8ef869911c220348198e5108ca003c9b4945d1caa396c373874b0e55003e6a7891509860aca004c009002e394c6a7891523a2028434c91231ca200f4007923d11a5003e18a80171ca614fc0508699097611540078e551cb6473403382f906e64e9472486e7004613da050c00f1caa396c00b8e530a7e4734033831505f20dcc9d28e490dce42e472381eb00462454162800709b2217c8f188d104ea0edc27c860d02e2028217cc00f1caa01e417c89152172391c16291d1001e395403c8d4f00b6008c00b8e530d32448c728803d23810be601189152172391c1628d4f23a2016c17c43739c9e069c0d08e3f1c864b1c8c09132862b005c2728e52801f005c7298377002e394c34c84e5062a393c00b8e53228e008c48a91d12172391c16285ad001e0b5a18ac0171ca614fc0338d4f122a42e472391cd274a392427293690d32144426c8e51237600f44048f6109aa408472c4023802e394c18a8e5700460dcc72d85391caa0dde2729368862b245485c8e47058a47446a783150312393c00b8e5300ce14d42988e5b1caa02048a04373a39a005c72980670046396c29c8e550a5e245485c8e47058a47446a783150312393c9d285d909ca451a011c9152172391c16291d11a9e0c540c48e4f002e394c033802322810c5600b8e53000e473418a85d3028d0c5600b8e53000e473487f85d30299005e18a801680c7051c87f814c802f42e472380631cae097448a82c51a9e474400391cd0782133c72c837706ba005c9fc8e3e802f005c1bb83731c9e353c48a90b91c8e0b140318e5704ba47441e084cf1cb247340cf8e431c9a446c0af94b486ef42e472380631cae09746a78915058a091443388a7002e47440048e5b0782132472884cf1cb2130c97c8e452152390c89987490e590dd60aa814684bb1a8412e43158a6e39540318e571a9e0c5426490ca862b018c72b89152172391c1628d4f23a217ec12e401780c6395c00b825d8012396a00bc25d0d32353c48a90b91c8e018c72b82c523a247342fd853b0986133c00b89a31cb23924327854122624e948c0425d922a42e472382c51a9e474402d825d1cb61a8429d899905f30c548a7425d80c6002472b40638936245485c8e47058a353c8e891cd219a097426685331cb60f0434c83771c9201fc17180c100c638fc17c837500f2254c72a86df07890dd602d837486ef42e47238d4f122a433472d92152172391c0f580770a66353c2668915058a474402d837706eb23e41ba43778a66353c26689152172391c16291d106e643c21bac809244d0dce0d38e3f122a42e472382c523a20d7485f437191c21cb21b7c4cd21c50db6269885908b2438c38c8809116613da1a7c1e70076438c10b82f590b6204216bc5d31c7d004616491de801b14cc0cf84cb0b660b5c006801085af132c0cf85b311e90ae629984c5057109767298e470a9e435472d413784ba0bd472c84d70a96019402d91cd1a32392c09b84c10ba6174471f876310122034419834f06e6390403e82d701810d3e8f482e505be0b9c7278e491cb6069c03b920a826f1194728803d08da395417a8e5909ae152c8f4806b10b21d2c72d82e7026d0bd6273937c85b30e6c22442d785ae392c72680a384b239144088883101221a400382d91c9e0bd471f8375121e028c0d08e4285eb202443482d91c9e09647228811110620cc0568d19034e028c1ae837706da04d42d685b30a41028e06180ab0146095488891751c924edc1fb8e4285b302ac12c8e45018647341b88255222207948b68e4885af44e401d80c300d50ace8e8924083c3394401e84d71006216472a881311be202441984d7058a47440038fb10b5a174c71f81891c9e200c0f08131103a4e620f0c09f0d79062671f81a7218104de40988df101222cc29892f51ca200f442c84591f0213dc3a48f591cb5041633a86968013150c3948e4b23a239340828e4303c2353c1308e4704ce002472c8189026e489a004cd4f1c8a00ec16280ab020a390c8e887590a86001c8e68d1909da1eec15981ed1ca60b5c004869900d61d1c37188090dca19d443482d9270238fc7248945220e01e472a41ed8d624bd40f687470dc611c4382869680131eec16291d1000e473468c82d70d3212943a386e30cea0b6471f8945244a00241a742d982ae051c0a285bf0b920dba16bc1e7058a474412191bb10124892159c0070042487471f41e18e52392c72681051c8647441338d4f1c8a078472c9225026f203c4278137242907863ac854309da19320a9d3dd1c8104de0d084210c8e071a036c1a100d904161508e5901c247443ac8543026e0784724880910d2054c72382e702090a8607087590a86471a0f0cd4f0a86489c0c4c4d5099e394472986b125e9054e00391cd23761364928869906ba4a2471f83611c9e0ba421987470dca3caa09bcd4f01c21d642a191cd00fe0b8c785926d00ce005c71f8e5309e639642d9922724b23ddc72a83c5025f1a6428891c8820b473403286b31ef2096c3a38e491c8a1b949c040b988ca3a0a051c05b222202e47248e4500ee0b3401d91c081430624720406d8842071a010cd4f0042485404b809f00ca01766998e468043008c8e6802105ba) (ReplayFast.packedGroup 6 0xf1649c893f12222004375874f04da0bc41e883df17450f063a28795078218c431a89f713f2159a1e0c7df0e861d1438b87950c6218d44fb89f901820f042ed866103a62a921e0c7950ed61edc49c89110dd21bac278826f286a2e8a1d7c79306290dde64083738c4e2cca1b6c7930e720c5665b862716b90be6a1d8cf085d3020403282e7137d0b5e040854727a50ace3df87c708950aa62b7852c84b3096455f8aa30bba2ac2131c1b51b5909761998ec884b309646ce8a9884b317ac4994245a742143a121c25f089107f66c484d31c5d078633d86750dc506263f3904519c105de071913082e31e3c78941578e321d320a9c7130d2d051638b8f68826f1b2449d412f8d9633aa08fc84502e9037e3338d04816f1c2413f86fe8147141c97540a193fe189c55b40998f7e1494033d1c50a55018e3c2877d0709008e17493d6804303dc0c1401181a6004200bc2dd0eba0c62005c3e11f1500260278e86800f05dc7268007058a09a47254007801600240618d4f000e005c9db853500ce396c72381892429005e00380a1001203940108e551c86018c729800b1c7e353c00b8e470046202441991bb09ca451c9b485ad0d32447c48f4021801638fc29c80208047390c00b8e47001638fc6a780a10012039400380631ca6030c034802309ca000c728912304261a642d68f1f22a2247a00bd1391a9e028472580990012030c05591cd244a202440888691106028c72483f7002e393a051c099000e018c72986b722210286003809f001638fc00480c30156353c8e680e32342395c72d80671c8e1f5c8e94099800e0d7404c8e47013e002c71f8009018646c46a7409986ba018c729809f001638fc00480c31a9e42f472280671cae48944048833026a16b491c406780c6394c6a785351cb61b0c09b4063801638fc00485330a76395c9db80218042396a02ec32d1f31001e0038176802f07a48b64007802e002c71f8009018602ac6a78007239a019c72281e70132202443491bb04820d74726805d1c9645b472480630866390c4a2807502a5018e6a791cd00ce39140f38009018602ac00b8099101246ec120835d10d20174725916d1c92090c0058e3f00c64ddc79c81a31c8102660338e451a9e00ec00480c300d1019e1338e4c80c7002c71f80090186353c03b80750132392472087612361017600b800b1c7e00240618d4f01be390c0cf91b11c9a0d74218805d00ee01d486d405d801638fc00480df1c86067c0718e57018602b46a7805b11f247044048003007a489c95888c11ca2133472c85ad2662394a00bc0090186353c0058e3f1c9e069c02e8d4f234a002c71f8e4f034e353c02d80090186005c8e040239a9e00f400480c300d2353a00bc0751c8201e472a80071039004e32984b08017018c0338e470142002c16884131c9d002e0338e47004646ec031835d24a2392400480130142005c3d680a301be390c0618d4f00b64be41208e450016098c47c8561033a485a051c0090026038c72b80170a6605c2050c0671c8e008c8dd806306ba494472480090026030c6a793cd1c8a4be4154920c80cf1c9c031c0130d8a005c0b88023117a002400980df01c6395c00b85ad0186353c00384cd0a6621f47bb84af1cb6395434c875b1c920b2c24e811f1231008e40480090026038c72b80170186353c95880668027005c0b88e4b0046391c16280170b5a018c40488bd23760284051825d0486004c25640a3802e16b40318809117a028472580231c8e0b1400491bb000e395c07285330952004c120835d25123932050ce93002d019e2e28e5880c7353c00b80090186171472c84cf244d008e00391cd00461c9c0a24023802e00240558d190282008c72985cf0bae07f435b8254804700240618d4f0046202491291388047005c72585ad0012030c6a78007117a39344878f2902ae09640728f771cb2391472a9225025e028a00bc007239a018a007c5e50bd6316a004c0171ca6152c00b8e53122a42e4723800f004638fc0d38e4f239a068c720807d00ce450472d80091cae1d2c9d28e49058a474405b8811110636a472682671c89008e05080091cae008c00b8e5300ce245485c8e47058a353c00391cd029a0d7405b88092376494412082451c92001434c807f1f624a840608e551ca20b8c1b68e5a816f02840048e57002e394c6a7891523a240cc9138e510986119425c40a18012395c00b8e5300ce353c48a90b91c8e47448e680a11c9e4e9472481e10d3213648dd8809016e171c9588e58816f353c85c8e470012395c8e680171ca6019c0508e4f274a39240f0869909b246ec40490331ca212d40078e3f0346390403e85cb0b8203047da80b683c3028472780091cae005c7298d4f122a42e472391d10b82396426b922725ea07820b8c5d31ca5028600780171ca6069c16b400f8012395c01180171ca6019c48a90b91c8e0b146a791d1000e47340508e49001e394401e84d320663dfc862880900f2002c34c91bb1caa4da47d882410a8a0d749d28e4f06c2393471f8145251245c2007c0a11c9201fc0048e570046005c7298067122a42e472382c51a9e474402d91cd08ca003c8ef80791caa15149d280c11c9e0b8c0b88699096e4314261914682e3005c72980791caa151497a400f8142392403f80091cae005c7298067122a473400781710976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28430f862f16c51a0e13e86831d95352e20c8f189a671af43634d2b9c663cb2691c62517e122661f5889919350ac615582b1270614649754d1996ca18846754cf18e724c9a677c1b5030933b63f78853042d338630e8a3299bb18c466dc6371a052a8e03d82b4947f2a8c3138a3e996f187c5b148cb9be6232a54bc73d264d0f1630f83c494ab2a5c0898a548baf3bac76d8f371dee3c542eb8f2099672bb430f8ae894bf2a8c51f811314bd32b63c98cac99370fac7e149e98c4e27a2507ca0f15d127b6841862713d931c62838528977b311458d8113177931a62708696988f03a47614c2984be252415a4abb83823062166c2d1059a419a48ac9151575307e888825505ce3da25efc7810ef61e1c8eb4ba781fe46a25d1c73927412cce05e80bf01660ce4730841c92c706744b148418cf621022a2c3ad0a89003606a800c8a07140c8424af387be3d2255bc9c31b652ace3c98e64954b14dc714454381c6150a545c53323cd111e3ee8446802f038c00b437583560dd2541c70d200128461ca901e940f00dc7fd49ff83163db24fcc7031ecd01960328f7893ef105478449bf81d2488a4dbc3371cf51cc63818730934b14d46f049a38f2a3282297c52f1e61208e4118e0e92e70f6c6a54213a28e084c29442638c32098a4b7c0512315258e063908e92a7068c7f4494b852a3fba499c619228924a617186f5268107f60fe8d89099e132c2638e2483fb07f449484d509a238b2494d0f909ae38820fec1fd21f5247ea4e90dc92371c442b784930a491ea63f387a8922b2694541490f85da1c843a748fb872a1bda399c73309450ece1d98f1091eb0934128874691c31e9c69c8333082625ba46bd3bf0f652206262888091a309444cf48c58f1a523a45fc3eb1f86062c9dd48a7809e5132450caf30c4e2f7a44ec41928ad220633286a490ff02346fb41fd83fa442243ec71307c60c1c4db48658f0e0ccc19a81811db9216e24c804f0a51150e2a191e090b30ccc081930c90a30e4c7ce811d11cd212631c80c0908718e431d80c090831ce499387010e12196a41ec7a71cf920ee07f833c9073141c80d859b024220d6029804b1d2920a63f693589047208c2f38e1a90472a242f08a8a8bc7178c6ca8a989043014c24c46c38d86397c731480387360e4409147bd850a08123ddc26b05cb0b9412a47a987c20e941a987810f791d8e3128ad08ec3100c37b475d83a21caa082c70502091d6e192892e8e8b14cc2af4343841e23fc44483430d151d0e051878326a91cb681f904f06c23dca395c31108a51ca62998f1c8e4f067c0e246f78fc2113422586f39e021f62219c54708651b1679b8f211d9a36147758d711e0d1b0e0418e5f1ede0a647c346bd88de12e235dc01d005a048235cc2e525b51abe05593028d47014c964464d94722a740898a588c27013c96445fb8e5e128a2ecc3a32825025e45f880b0952025c03545d781a610841dc886a8ba303ac21c45c9a6423dda2e3c0791d0106b60d681df015610722dfc0a5015e077a2bec26f1aed15160e881688a7b0e6c12684051c6d148637594010775145e1d48f1a8a270cac7638dee89f703dc0d4818289f31e943ee87d889e71c1ca5f44c18eee15f225bcd230d1d12d60188287051a0b8c07944b18a0e4b92021c043018e06349d744af83764602256c70904fe0f7c15e44ab8e1a4d72223c72f0fb110c61f28e6b06b10f061f09362875f0cac1c9838f823a0d5a1b6c32b07264d4a097c12f0f260be4676879718521e5466d825120320e6c71b412f85f204bc5d3879319da1e5c61486cb19d61e5466d8251201e2fac12b8ab2825f0be43c98ced025e1e5c61486cb19d61b4c64d841318960fa43b6836d077609b47818cef071e22ac47f942919650e3e17c812f0f2e30a42518c710826312c3b683e906da0ef4212818f16b10db617c812f0f2e30a42518c71086e2fac2098c4b07d2227444d83171156481c212819716b10be63ca8631169e189c652425786560e4c71d412f8e2e0db41d787450e861ccc17c83c119de10c464d838f04ae1efc3e087e118e204bc49f87b70bda32ca1c7ca070f2e30a4351876d0ed6106c20480c118e20e3c17582f1174e1b2c675808d086e2faca0d8207056a09b43758907088d0e3e3cb8c29081231c41f48da50e9d095e1b683af0e660be41e08cef0f2e30a438b876b071e095c3a7892312221bac13684a1189609bc5d384718e2a05c212bc791086e2e9c12b82f118e110de1f2822720050e3e1d7874506da1ccc17c83c1140e1a8c3a1879519b618fc0608cef0e2e1db45f5838f18e211c43a6874f0aa20bac1788ba7011a1b2c6758437093b1c5415a82bf07be25cc29444718eda2004223438f97d61e5466d863f0f2e30a43b68471088d095e1f0832b1f0a0e3c12b844a88e3281c35180c10ed6241c375826d26e6312c1379387174d111e49f888d068a1edc2d28cb2886f081ca0d443388ce143a097c8010e9e0bac1788ba71e7a04ba218c6d3075d0f063ca83c10c6233721e0c63107810f163138b2287830f043ef87430e8a1e543cb8c1f13ee27e463484090c6a03041e281d70892113407180db07ef1f1ca1c43c58f2a1e5c1ca8c1e87831f7c3a187450e2e1e543cb876b07821f5c3188635183e27dc4fc8c47066603041e287b70bb62a940e985670cc1) (ReplayFast.packedGroup 6 0x18d42b58dd2a0ab178454d45138f5609441cd8ee70f1e0ebc2895051946e188455a504f8c4e187c5ad4ee7866e3b9a822c1b107193fa62048fe893770ff41ca89ba83c71e9c20981e311c135662e7878896cb26dc73e43af84560eba1c9d07f16ca189c65f422387ca0cac6ac839304460d4a817c1d70e55409e07b81209c6338c487443ff87fe331a80fc3ad13b9400619683a11e353fee59d862719153ab60ea8eac95f32be43138c089ecf063c60c4b3d874236ca4eec7ed13b91cf659e8b2e8e771cec39e80c09e533ca49934d4f88060f6c3d384a320564dca182c7dd072e18e431d83051ecd12be2578d4e9e2718cc7894e0584de36fa19dc33b1c093fbe1d68dca9fd31e9c1cb86f69f933fe43ec4fc38f46392a7dac75d1c91374e81780c083c73b0c0f14d4193160e0a32fcd411ba6197a6a0c1bb1a8210726e9c7d71ff202ec6e94faf85f60c240604fad815644ba7d5c7c10fb13e7605680bd03b13e2631e80c09ee7399c7b982971f113e6618f8db49f1f263c77f4d6f9ade1f6271fc4191c7d3e2e17888d69edb421c35e4d338f061e1c6994efb8fc218d47b68efb0e6921264248a2c9f0f1aec1ac4f6d8c660c1269ec3111ed92cf659e85e116611a7634e8183067634f24c0c7dd26d916ee4c085ba929f26044a74e49930239222cdc9810b3516664c085989c9726047254473930211ca4b7c98112dd1bce4c086f296672604599486593022192421c98110851bde4c086f68ec326043b049e193022782218c98108610b5e4c082d68a2726042894f839302473a004c98100113e064c090ee9ef326047c140239302008a72ec9811cb93dbe4c0905e9edb26049304f6793023e3a55bc981156d331e4c08cc685fb260417e4eff93023bfa782c9811e093d964c08f9c8e6b260439a4f0193023c02743c9811d0d0ffe4c083fe9cd7260473545679302159a730c9811cc115964c085649bcb26046f2433993020ce26bac9811ae9207e4c0881e9ec726049ea4f6193024e927adc98127893d664c093349eaf26049314f55930245027a4c98124c90c164c083048447260411140c1930203022b5c9810ad500ce4c080329e7309943b44f37840e3b6a79ac3dd1e671e3c2554f318e2a4a32791c1c111d5293e19683dd1d6521260898a4e8b2b1a042ca44b1865a0e9c78d42ff93021c343ee872f25c612c47918f2b0c7609e417f917d10913cae386872f0a0e12c427982030efa0b842234f29a28e1b1a791c981017e02b405e88488a4309bc2904f1f8e2a456a78ecc8d0c4e2cf247dc7a711f5320e78e8b35966a320c3128b2e966b188c3138b349e3b18bc1b94629864a326c1f593f51e661094077818f02ea20fc3144f158f1e0cac35e4f13930250142ba870d0fba18d417f87690e5e21fc39a4f0f8f021e141978f0b888e45bc4fc4f09851e3f1c17087d89ca31f747284ef58aea1c343308df701b25134045801f2289320633d8ef4932b1c544ca48fb9302102447d437386e632043108b2e9e074ccc8014eeb863e343c2d491949dd32004813874e86e7187c1b9497793021f74319933912ed0ace4c087c71c920c441594ee58cf61ce43804d2584fe349405b4edd9d52036c18c4edb874e452a1e6cedb079a4d5276dc7070a0e1f5c37e4ecf9246364a690c4131a413b364c092849d93046c6fd4ec78e723c3a6fdc9811bf53b0e4c0821f1bca1a042cd4eb78e0e50aa0a2c26d028935f63e38d7c9d5b0eb42244e798e2214b204ec0c525f2489404e93ee84e3010414b81e9010a46d413849d981ea051a4c5ce79028d2566334895893033d6c31789810c3e189c4c54981930218844ec4e9f87460f84749c7ed03aa1132745c233057d20a638888289d131c1c4144d9f8e0e4d621b0cd9f06c2387a741c7191b253a0629984a89cf7099c02e4e6f8f4a181a732c3eb1d6e444a72fc7930e32235a72dc6311a05024e049806a9b431f7c6d04a1787ca285a72cc1210fc9395e06680cf12f139567b28fa09ca715443aa4e518e1e05c26c8c6651b21393e33d8739143939363c483cf1fc9392e1ed84031ae61d82724ceff0ded1d761d6875c9c8f1be437f82e31fc92f7e1708bde9bd71c6c2aa874c974b37ac5d285e1173139167228191031a3ba2722c00703163a224a7c07d129d390e7218ead01ae3a7a721c0c9019642ca67fccff12e23312720c3df07a138b606580d51d1531762c58c5c90a338b4320448b8b4e011c2454473810211cc4284e3f8fbe3c622cdc7890b33166c2cc80329c6343ac3a590b488e711cc76342a98e2a0aa2716c7df0fb138a61d184489c4b00fc9744e218a6a1d2c2b14e1b835e19821cec39d1e5a1a5a707c7b31272244446b82930dd521ae3c9871913a2361c64c88d7127e21ac40080d70e99361e3c98d869a9b19d46a64def83a60392139c57f0ed105760ae812283d707ac16582729bc337840d1819f034e3f226f0cde1033a06947b14de19eae3d526d9c3e5282d36b632d91a3070936a62f08aa08b7701fc2dd43cb83660f2c6c04da5815202f42c04d9d88060f6c1e84b938bda17ac5c94d958bce17b45ca437d86fa0b9252eca3d02262972537c627146129965318a6f0bc229926c4c48f1b7535ee03b82c323bd35c6071858085671fb41598f0508a5022e294808b0a49353e80386409a9b08a40a94b4d969a)) (q (ReplayFast.packedGroup 6 0x1d848a582070da62dc425b8c828ec31d845d7499796d61b4c78a8c828883110419587ab072209441c28389036e144c3c78997028e2d9407a866326ae081c5b58aaf2876349c5614b798cce343c2cf87fc965b2d2c7ff8b788ec3189c58d44418a2611041f0898f1e0a2daa220c5131bd62dac3b083dd138618cc19687a30fbe352475980c10aee2abc87287b1128622c43d7844107d22cb421286d3037a30b630386608ec32abc5d7861f0c5e1d825d7cc67183633545d090d518891d8667c8c75185a313c86a8bae896f12dc9fe87609bd7144c4cbc63116d526262898b6a8ec3120466a467d89b2340c1f0898f0782140c7b245138da61e3c64187a30cfa0cac128839119ba1d843198deb075e3b9c9648f150a2600ac03d862f0b3a1e244d686630f8e400c10389970d1623cc49f87b10f2a262417c45138722094419583850f1e144c3eb8d329e2b179c2f6862f194b2cfc3108ca49bd71e8c33e8cdd0da61d843198f1506560e44128838508361064641878f0f5e20f4013801b0c0e4b242b381fc8ec3337433e832b0f460e4412883850826468c369878f0ec20ebc77392c91a06140c31c8d6d00f6020405285810a4d35b61d782510a263794a3580328ec30cac3d1838508360e24641878f107a262c7f880f50cc64d5c1038d6d072519f63d1867d07c20e844c78f050fc21d84683c75d1c9218e4681476199ba19f43d1898f07c21ebc78286d30c12320c7f88d0707420f843f087611906140c31c8e4909720c4422980e103fa12646a3c22b00a60d6a683c3a10f460f843b086f723463c1468390a08cfb1e8c3c78deb13860f741968eb31a8e0e9c764914b0062007c33e91670f12166c88c4d478da633746f58d470c660cb43d183dd0fbe35244e18eb30f1e1af464187af0ace181c83f81fc9a8f0cb41ee89c30f461e3c3d78d47074e3b243f2914b0c0200c400f867d22ce166c9bf84fb02d1351e80b87950f2e429c6a35017a02e320c3d8893f100227b480c86250c46155c88a8ad0a02f1ebc49d4deb99ba1e8c3698c832056405c6f58c118c5e2bee57d86270c3e2bfa57dcc110c422bea6f5c62f0fbe190c3cb87b11272226c56c906d064a0b2c5958c158f6224e43339081182a24ba165c3250f2e1ec44a188b1126e224449f88011272226c76b898707d6326c80a8fa706ca01dc211818f033a2b7416582f31bd646da80bc7df1906179c2f68c0f0f2e316480b8d94a14f189457e5015928622c449f8801202941fe196878f25921a8c115805ca0571a6426c4ff18bde4062684c5db0cc20962683cdc91a12341c13790a69a1334241378c3b0c3a30f27dac5031a0528ee3138a3a98cb319462d44418f460f743c784a1088240ac3ec4f5b882e10547ad4c658c4e2c8262ed2270a624b02595cb2b0c4e319260ac59f18ba316a56ccad918293d961d38e6b1ec913665808d0313da2c543cb860d07d60c943d98c19127224dc44d88912226326c26c836494d3289c3128a6898a7435464d8987031e288a23dc47b0c7a3bfa58bcb170c4a314a7b2cf65005a37ea7a6c7e10f4a3ed2782c7df07422dba55ec62515792dbe3d186331e092cb6596862718cd2c0e0b48ff123512b663138b0316de2b645a98b27162e178486a4b1b96122de456f8b2d1a862c6a764c3a707ba3b243f24e9f874e075474f895d036e3d321e0c22b023a0f026d4d07f15e930862f08b52955f36a45574c13a1e2308460950f18bd617946074cc19982188c3138b6697c717ac2f08be2998b0f8c183901e96d72dac66250ef9996189c5b750e58f2a1e5c6134ff182d603d40b44bf9863a2fe226cc4d906ce068c0c780ef1fe2217a6bac7970f2630ca610c5e1184105f60be861a9927048c52b8f2e82f30f7c017801b198e35d413b8179018108c6118811d00b9305660a8c3e938327046494c15982a332c5cd8d4318c13bee3eb8efaa1671e4c85950db8c4e289a580cb0121b53e1e1978f8687ff0f6c1ff50b38f2a1e5c6124cc1a1663302871c62716091a760da869ca1c31e34388928ca1b7304c3128afa991f18846474b018c4e2c020bdc59902f6186a782c6f71c923c1439550d98bce17b465450d584de3b5a869c5ed1535375e07a90ec84bb06c412e838c9b9337246eb50cf9c66048217ec2fd03ae0f8c2274a0f8c6615aa4f4c9e9141d43363d3838d049a3f2239bc4190e6e3cfa5f9c62517e5432e1fe8448a18b3ec429250c1845a400a85fcc450c3e313a745c22f044200ca1bcc7131d15050e1bc8143131542f6048852c886b10ac21a4cff8bde33fa71ec1cd02c131ae3c686751c79101e1cb840718bf04f41c14b439872179461e400f801e31ac2f08c5e936b26d45a14ab99472070455c50bb945a189c54448cb8cee232a2bcc5790ad2030282ad1731c652aa682a8aa89a1b34346304aab953a178455550b998c6189c59450b79956189c5aa50b38c4a2d1a857c5eb195542a63118caa98f731ec3118c629be3080c37e4cbf94ae083c5204c939be232fa208c4190181103e20784110181184e29286130a51321664985e11909429e30f86231895428e57286271781423e0dd80c0998b33143128b4a96d7188c3138b6aa10b189c51e418781ee061a841c54f094541fe3138be098fb319c3118c7c96e32dc43138ccca0bf075c6e9c395062211222b5c5fd0fbe) (q (ReplayFast.packedGroup 6 0x310c732937093134154090486b94ba2a822becb8b18ce318c2be8c3490cf155c0ab4725986a09bc5c546118f5e1b8a307d117126e1e5c18e8b7881bf337406f45b5973a350c62042f7939e0bce024933f0cce1e5c18e9183041634147d3845b01da1fe43fb88710b22183c3088dfd0dda326c167920e83e318fc7c440df81be06a651d8a9e81bf07c406f82f30352110485987b1127e200439282f70dae16d217bc7250352110485987b1127e240c49c891105e6037c38986d705ee302c6068e5f1aee0bac136905a8e4b06a422090b30f6224dc8bb893911fe0bcc06f8af914c650a46119191186506a617987af01be07c41da87b7127e20040d486cb0dae1c942dac5b510ce29b43db893f12062564535486798162e047418c0c8e4b1b2c36b82290f6e24fc48190b30e4a0bde17b862716111c966638c0a85ef30246078c1712ca306a0d4c7af01be0bcc17b81a90dc50bde3d78607076a1b3c85982f71812303c60b84a509ff4dec86f42f381be07c488b893f05e61c94433844109fe21ac31186270c3e26245ab8cf916a9262688b893722ee24fc481835f16ba18bc5b3435f8b0a1e5c1af44ff90ce13fc220872505e6037c4358989222e0f941168713127e240c13482b704da28943138b571b0e2d52512c627147a256451c4989845a452c4c4486b8c4e28b2433c72505e607c488b893f1002240c3cb87af01be181c1da88670d96048c7978a5d0c9a3a0c5e68a4090cf1ebc06f8607076a0bcc3cb82f68e4b1b5c27fc2f30f2e037c6418fff0c4e28da17bc12319263cbc7ff884885e707c488b893f10020bdc22082f30dae07c439282f70882445c49c889b0f2e037c6298c8309fe2b6479a839289ff1ebc303908108f2219c3f485751e6a2e9c54194331c3641b427f86af1eb1219e386878f162a340c1ee92b503fa36ec25e47259ca20bde0f89117127e200448187970f5e037c30383b505ee2a8409181a91e5e1b8c3268bcd0e4719a47418719171a32845ca42f78f5e037c30381f1076a445c49b8891127e240c49c89110f2e1d2436786d71536377c3339081267e01240918f2f0c9a294411f831d0416403c6828cbf1f4e116c076830b0ff242d444182f71cae384a2dacc27184a3a0c5c140df81be436c53180df81be29bc54a454d8e323ba206fc1f1222e24fc40080df08821b7c17986db222e24fc40087970c4e28f451c8a371d06361c72f8ddf144609b4175820724fd0bce54e8aa11d06361c72f8a4504da0bac39240df85e6161436986db0c4e153452c80df158115363348d0514490bce36981f1222e24fc4818939122222243cb86df153a2a845288669047e1c64a118e5f063a272c8c18d050d4e1a9417981e7008a163c2da854d07e64fd21b5c3dd161507c66b087b1127223fc0f8836b17fa2feca148c030d962fec5ff8d610f6224fc4818c0512b21b5c603436b9ac21ec449c81f111fe0dac3658c8314f650a453f436b94fa35843d881f1126e45dc49f890314f62a0453c858506bf19a401284a50d560d7c1b5449b98c6319c4ac8c5683e31b4c24d8bff17fa16142618d610f6224fc4008903180a19a425380250dbe301c6c387191cbe055c16181f10d4e035c120886711be188c2ae449b8da6130c6b087b1127e2004481893912221b7c24d86430e4631b463786690e32508c72f81570d4a14c47bb80d722551c8e36f8d610db642e43d8872312711c96113927e89371b7c63d86690db61ebc3028d610f6224fc4008903127223fc63e871902ae1a942a8849b0e4a13ba391c66914f62a1453f85850e451c9623c942718f11c8e3ad886a894f19a439184a70d4908fe3348725047d331e6638c0c979b08a46634bcba22209aa5e1cbc3179625645e64cff832e23aa584cb0915fa25645824cf99002240c38c89591b262b4a663c6690e32397c3538c7585d608e413549b1946e26c453f48818e3222040ab4c4f865a3b220bcc02702f1232e33988ca988b18bc78942738fd209ca614c0cb1c492f7e06b8e20929703144a54729819a1ca25d3c5751bc52e4e1ef8d2490cb0f245ef439986f62e9a0c4c3990311171e19b88648a9b01842e341ed8a9a07b2596c32b1dc52b0e0db918493ef02ec4fb49bf807226fa555c0d3221929d63e08d7c943f2aac56249f1943e3dba4dacd73198d25663cc895883531b4c22081230f5e0ed43038f2f0d96295c52d8c8302461ebc1da8f2f0f6e24e447f9429145e065c0cc8193204a3abc7f686af1f3a06a47ac49978fbe40522f7ce6d172617bc5cc492d936a17ac2f28b3e8eff014c968467d844e265c968451394e6178453a44d98efe34ca220c78f0d3211041f2843709b212c438a928d0cf913663678441044e136421b85128fa31c54046892c8a270f9438a878f251a01744e18b6b1a062c0423887970a26048401787d11edd144e38a808f00a60afc29682eb1ca5136622084d907420c1c2894997809630a413544d988821a6438a843707ca1e3c94684d893131c5411383e51b663c6c19792d1011e0afc15e82fb051d144e113927f1292089c13544418d961b3c22044b7840e0d5a220c4b706561eac22083a704a23b9c2898d211b5a2daca1d86d319062dc459686270c4227c465d85031ad912de25b83e1131e3c144c447618f5e33fa25bc441074e144c6f590e5132e1ec449c88ff1136) (ReplayFast.packedGroup 6 0x1ecc4a188b1127e200449c889b01be1b242538baf0d9a18843148b871d062942366cb0f21aa2b42364c7970f6624fc4008b9b16e23a0c3ef8cc90f464052253c797094d19c625880f100ae1e5c07687b3128622c449c891111361fa438685751e6a2b648408479150613c46fe87170ed20bac51b84228963015c1f287f701e3015c3cb80ed0f6624e444d80df01e212c43388b1521aa326c4c386c9031e27ca364cb8715a226445cc467181be03b402b80f10cdf08b476d44b18e221e5c3d98943116224e444d83e5046626e42588b1485e71e5c3d9893722ee24fc4818b11161a0d7c58c40f18f2e1ecc49c889b126e0bcc33780f1162a0c9486a8c9b130e2de40c78ad08cdf1e5c1c984a79e6e377a179c3e50e2a12c43cb87b3128622c449c889b07262c546ef8207137104363c08fc710ca1f62078cb1721aa2eca02bc05701e20bcc36b810d094e17b42f38bd4894f2f442f08bce821b1b2408642f381e2015c3cb80ed0f66250c45889391136222406f918305e6129c36d85a5047e43843078193032e326c31588eb07be2e3a315cc370bce30e2307c7af167e179c39e44a78bb61c443f49433280a15d40de81cd0c1d0bce3d782ef8db624ea11fccaf0bce322a078c05701e21b5c365810d8f2e1ecc49b9177127e240c08686db0c4e2bac573835f15e104365ea8be117ba256436d8bce81e3015c315864301da037c17980f10b4208fc36586270f2e1ecc49c888923061dc408686cd0e3908fe36587970f6624e44449183128622c449f8801047e1c8c5a38cff173908fe3cb87b3127222248c18771008a24dc448831d1f4e24fc4818b4b195e27bc6688ba10646065c09684a7047e009410489790b1a0bba2d0c5fd0d92124c48d856f14b903c63cb87b3127222248c18771052203c4365810d821a01143cb87b3126e224418e8fa70d0e168468280250cde19c44cc8cec8e3b1e5c3d9893722ee24fc4818b5716760d7c5ba40f18db61b2c34380f107be4382078c7970f6624e44449183127e240c44d80f1117e2ef46208c3712b230e2078c0f1161d1b363cb87b3126e224418e8fa7128622c449f8801127221cc9b288eb1b260bc488a80d50e3a1c6c51c87fe8c5727a417980570f2e1ecc49c8889230624dc49f880112062dac36586db19822cd4334815716da25642ab85a1194d164625284f50af7189465344f5967e2d1c2528b2e85e71b5c02b40f18ee21e5c3d989391112460c022831d126e224444d90d507d6326c76b836701de07a410b8831022d015e07680df01e2015c1798be50bc22f6a179c7971a1e168c27a8be317aa17945ec40578bb61e5c3d98939111216444e082f300ae3d7461040578f2e1ecc49c8889230604243b88207128622c444d8b450ade18ac5b8857b0c42065c0c98715196a306464d8d8907d230fc4f8808f092a015a315c56f13ce1fa49ad870d1c3606f4307c1d30e6a25ea179d0d9190903c607680f105e615f627a86270c3e18bc57644f595d218843178bd685e7190c17984f48af72d1467f8b9a89eb0bdc26dc62f209d0bde5a286210c5e32d2179c7970f6624e444491830ee2011449b8891063a3e9c4a188b11222226c3339081267e0bdc6db820b0c1e34141918621032e0bcc2c6862928821fd41f8886d11a6483c6df84f50dd903c64f480ed07261dc43cb87b3127222248c18045126e224418e8fa7128622c449f88cd1222226c3339081267e0bdc6db820b0c1e341431283230c42065c179858d173218a4a208979025a1fbc3fa8715162a0fc41758809116e21b446983df1e7a03c4243920f134a136c55286ec85ef1e5c6ef908100921ecc49c8911267e199c49b88911136222418e9183041634143078fa705ee16342c792a4825b0fcc096836689370fac64d818b1831043e4f0876881db03b42bd849b01be1e5c3d98939122211041d3822d229618ac08786270af9043e1d3875f14b23c6c087811d145d18ae3cb87b3126e45dc49f89030db628c224dc57b01da1b6c36587970f6624dc8bb893f120624e44448a310c563d7424d8c5a8c572f0c5df457b8dae03b21b5c66711fe24bc9fe831b1b9d03b6686866701da27b43cb80df0f66447449c862b0af61b3463282070f2e16143ad892f0c4e0c6c1b583a706a51b363cb8667223a319c5c58e0f0e3228ea2bdc7b312722444687847915063cd427886ed0af6320c7ff87248af72a0c2fe857b0d9929767d884ee8c5727b445d80ec8beb457c27740ed93da1e5c3d9893911fe22242fa80ed14ba18ac5e04a5d98b21e5c18e862f182917d65e48b271eba3182076c4c30f2e1ecc49c8d0f0bea03b42d48bc081db1e5c68787b3127223fc9fe804912224cfc333893711220c741058fa7125e31945bc80ed0b1a45aa2fac5f5214529661d38db28d9b13bc3668fb094632c745908b1f06be2ca2517c4911cd518aea148bbe81bf037c3d78a2f0bc2189c30f909d146218ac5194a2f945e0d1c312862f1531294622085b49477110463148bb87ca1fde3c78f308b231e5c3d989391112460c3b88045126e224418e8fa71222199c99f8d0f041628ec313892f0646188422d87f7002a164445d85e7090d28ee02287b312722444333933f1a1e082c49780ed08b64a8c95544a185e23b8214dd14b0942081c14d4a3987e646da51bc3eb0c5e41b2512cb9f199e)))) (q (q (ReplayFast.packedGroup 6 0x2c1e081e10bb21e14198832f0742452c1838e9b0b3e11cc7c2898f1cd6143464186e307463a7c11281fd228e1ac438043a3801614341d1459f820a3a1c962450d83c20c1c1e083a1229617641978e9b06621e14005859f0da24dec23984c9190511ce74392ea83c3002c1f0878f03c20eae3f5936c87473a2430042258a8603ca0f0c227043e08b41e083a100160f84132822503c21b8c1d181d10396263c7b2873b01e50e8e1f0844908a619c41d187bf08e645bc37f4225844a1e748bf43a583fa2cd2112c00b07c20f0413283a5131e3d94340802f044e1f9c1d0844b0da2277410f815b0756461c3c3937b22de143411292ea8a1b002c34084770a1a340a2acd0df0ab2384a38ed075099a41e21d1c3a3219619c238dc2e3050d1b3637d86fd01023b321d2c3e1074a1f9c22946c986261b3c2d0466f80a6433a314cdd920ca1334830400b80161c34849800a876340fc748829720cd06a66f4908b099a4242005c3b1001606a21d8c3a107c20ec44c783c11eca19bc31486c88763107c19f800b045a18a41d846c9867e002c20f83b08d7b00bc00f81208c574b441ad400b801618ac1f08629074208b43f892d100a61c449b346b58d6a1af233ec0ab0176076a338c3a307c227747148601160518ae1d183e10c560d6c08e800b0c52263c7b2866f8e2212449b342f580de0bd410c462b845a002c314c7af08821b8a2fac53f1ae108967bc8467044a12622f1c039006e001a2cfc5f50b3d170e06681c68b431eec225459f8fce0f843ae91308aaf1fb48174521a3fe1cac04844c9923e167c2e18e10885b10b470884cb1c1910b6267842c89631e1423b400b8962002c2ed8823074a44d2005c55700163c741d0855700160f84264898f1e09132630383e10dc608b43f892d1003e014c25e836b8992435a005c00b0c4e187c3178a32801716841d2879d156e002c1f08a6312d629cc37b832507d20e94368836b153a291433487190a4116868428aa08aaf0e842f1860307c218a42d086030bc618a489a8f1d157e155c0bb90e88b431f84225845322ae16843eb8e308c5344d456344b1896217d4307c62f0bff34543138cb68beb0e7c2ff8e9e896312c405045b58fc215042d0cd7112d2114a2cfd497098a382a258c3a30f3a1f9c1f0898f1a0d0ec645084b10761136e16e874689631b8424243b1965606a425884850bb60ec48c68e9f09b6325464485dd193d136e26d89510bbe339226dc94d198512c624284b109b5132670984c921bd136e1f083a326d61e041aa811d0f521f9c3ae851704ca096c10f8091216a239483d8e131d5e48b469490a0896317fc5b444a78902161482444a180a620840178120890b2dec3138cd688ff1dfc1ad436b87c20c1c59e90010cf9002e1d283e11f0a002c19587a1165a03d46ea435f92e21d84645429b8ade0a6a1acc6d31f610ca665986271a350c9e47f8911284e365c6fe42f3a09e344a177c3330a063982119d00f1595005600a8c1104650af617387d8853713bc38a86d3218909ee0d091b68467005458040df840e223a00ac0df0f2e0054179829b057a08cc17787b3128622c419386d70cde09ec62184a119a90bde56e8113173d0a6e00a90ef05e6005415e823305de037c14d82f704f7187c313827a85371e5c3d98943116224e443988ff064e3cd4194862719aa0bc41d3842307d20a6a194c441074e2dcc7a5914a864f2b743138b9e85ef1e5c3d98943116224e444d88ff08822892179c23307ca1e3c38a928d05790bbe00a8b2a857b00545b44233802a08cc15e88a1063a1e5c8ca81130c4218bc65c42bd9692187c13dc62f16bd08ce450831d0f2e46541198113144108ce4fd8b488463189c56b417d80fe01ec15e401599ba0052076c2330e2a0d6407687851b1503b6119875f06b210c43c2823480af43a43b390b4802b037c3d780ed00ae00540be82310b4209ec2f686270e7909ee307862f191d08c600a8797046203b400a80df00ae05f417b80ed0f2e005406f805702fa22ec3d989391136199c88e820704f601741778c830c56350c6ca42ef8fbe37d40de862f18320fac836427b8f2e03b4687847901be015c00a817d1176176c3d9893f100209ec165823f190636542689114859750cc8ff8ba684f71e5c687847902fa176c2b787df1bea47fc31785f50a4d08c62f086270b46343c5a9417d8f5e0bbc3cb87b31272226c4e086671a1e4474103817d174a350c2d18edb168505f63cb89c10cce447410389d70f5e24ec3d98943116224e4488889b07ca1c544dc892d0c4e2d0c681823100ba285c08d826d04ee09ec3768599006613c40be85651b1103c61d39360802b015c3cb80ed0f6624e444d80df01e212c400a83270b420ca4313866f1636189c32187970f661f7c16590d5202a1e8c17942cb8c4e1e5c3d9893722ee24fc4818acf15a62b341af82cb0f462b6a194c0df096203c400a85a1064e190c02b879701da1ecc4a188b1127e200449c889b0cde2ebc36687230c421f7c2da86290f4640545c343278dae005625880f10c86015c3cb80ed0f66250c458893f100224e4488889b126e19c4253862709b6420499f8b791ffe11fc242836b064a0ca41938b1b12fe2b3400a88eb1b26445446f871b01aa15721b5c3dd01be42042cf83a706d5129e0768057096219c407886430f2e) (ReplayFast.packedGroup 6 0x3c00587a7031e0b8439ec7df0f6e0f141b39015287d17ae313861f16c10d9e3d486270c422e5a170cd03031f063c317800f0f6e24fc4008b6916d63304235815709e215441c987b7127223fc6ed9427040e11e4781418f801e0ebc31783931982016423c8542801f1dfc007416594ba1492007c00b002a003c170818f0bb618c485987b3128622c449b88910f1e1d7c31787610e7a41b457d83c5064a0fac1b384250f9a04ac0de835102c90b863d187390cf636842f586310c6a1b1c20e86d3228e0b84772418f8016063c00747cd87d60d9463a8422831f18bc179906d15f60f141f59117130e24e44a1889b1162326c211818f0f520bc47328c9916e9003e007800b002a1ce433d84f31a0517ae33d87390f46196c37d86b91a89003e00580150b3e336c85987cd001e304c6738ba50fce17aa3e6c7b5127224dc4488d03113618343e6416d993605b488947cd802a1b9458a89ed16021f345b545eb968617842f58c488fe33f743ec47cd930e326c0c787cc8eff002c3bf80148fd71c1c3d187390d82416464047618fd6002c1c880150ec21dfc7958d028fd7002c1c880150ec21c0c3ee872f0aea52a23b0c3a70f761d8239ec7af0c62387470c873d14ca144c3cb87e787d636323e6c797130e0c9476b83eb19360d949fa8d8d033a03bc0ba884503d51eee31783468f532b4430f8ad48ec3002c1c88015074e1dfc68180150e0e18dc2838cf121662c544f68b0116d60fac3b0477f8f1e0f742cf875f8e0e4a322cfc3dd0f1e2604196875f07ba167c1f483d30fca03dc8a5822b065a0f744e1878f1a06499c3e68ec28ebf0cb41ee859f07d20f4c73d83a7204e20d4681459f865a0f744e1878f0efe452c3f2822b0b3e1d7c627811b1a06499c76187cb01e51dfe1d3875f0b3d1d866c68a4b14862aec511475f94d21e5c3ae8d8d157a28f23aeca4b0c4a288a2cfc00b13d905b6136816d0e850f5e33a82050b3d0f4630d85fe83670f440d983d68e7b2abc563473ba6d24a4c37c47318e12416a23fd44107890e8623f8d6886ab4da41d0803106a9164e2c985bf02c113a627486608e57386c0ec866086333aa418c47258c3e189c5a747239cd2257225ac4b500651c7600a85fe8d030f1457d8ed720d9155e96484990efa12d22a1ce95238a45a2293c6d101410bd601d82f48a0b1f1c7c8852c89634bcc18c80e30a59086e3c384b0842b0854002821a89fb08b408244ef8d0212d625a850486ab1a041aa41fd89de0784a0681fd1eca087c34084b2878b0f1468b44ef84564f7a0fec35b06a604743c387810f0a07f2259c70708ef4bac38d86f883fb1e3c0f081fc88a715bc383852c889b00540504099817602a404c444ba1ea387c26690f287831b7430543a1897651749b480bf1be10d5638187310df1026618c903a8017002c1d083e1131e155c319844a8017114c1e083e1131e3d9400587e10eba0e8423b82270122123c259878106aa112c05f809888971f8477f844b06021132259ce490a8213f4293447787c2002c1d0915d0f0e1e043c2847688a70f841d0854308a61f8413287d50895026605e84fd013111363f08eff018206bc22644538742150c38e821f045608b44c7800b07c21e3c22980331cd60d5486786d322e5114e66d83a107c2263c37b840d08161f842a1800b0dc21814247856509de11b425982650a4e3d64229471d8fc2367a364c78f24cd1ade3c285051cd5026624780988d63275c4fa8a190bba2812338c6810a090d1e1a386271ee1141628292ea855b187c61740998132159415685268c572ddc3138cd28bb30e4c6ef8b688ab333f466c44779c9212cc24784fd08ed150e00583a128263e14197855904d61b4c2a1455980161b842ac45b589ca149a2d0c8391a0515661d083e128260c04188800b131e1e0436985a10ab2007c6a386050dee10348738f4909dd15661d085588b43504c3c083e10c7a39222acc3e10c55002e1f085591e661564414855900160e841f0898f0d3e3c14371455999b6002a2a1c2e5044a095223fc47f1d7d09c66d88e1f1c7235a46fc8dd91b8e38b40c682708a434da4a2e87648a1b338451a45099c0e431c26690c288ff135c2668eba885b10b42ac43aba28e4f3c3b243a38e3a3772156c2ad2401089633e844883fb1c1c72341e1810214147b2400b80160f843c783ab044a07841d0800b07c207f42848f851f0e11fc1d181050dc51426005822d03fa0f844ad86e2849f1264233870701e600bc34086ff05c6093a239cd3f06d507f611281e10742002c1f081fd2826452c1ad826b0f024b4435b86b3009611cc3838c8088e71c244ab41fd83c2002c36583a10456087c113847303fa320a239c67b0932119c38392eb005e2a5c127ce59050d07f61278227043e08ac0f086d10c0e002c0fe91470cf60e841f0870725d6149c04c8a97050e14843f2424f80163a241f083a10b6908961d081e100160f84189830704ca3e1c23f941322960d6c08287851d364b4400f824f044a1b8c3d48e890c050896180831106261b443038c8303fa3a24112424fa28e34ec38042259b4a150c7c186c083c30e841f081e11f0a176419782250fd61b22112c3c103c23e144c785d91cd60cbc1d0914b00160f84112826b074619c40e881cb049e307c371424f849e0304284884087471f9c36885a0844b)) (q (ReplayFast.packedGroup 6 0x5267608d6b1d7a133417a40a78016003c00a905d09fa124424b8e6b045a19d43c780a706ae1aec3378c1f0fa64e8474d826a814f3374007800b002a19d405384f30f5e1b6c41193a104da1a02053c00f0016005433a870509fa1e3c053834d0cde1f2c3e440a7801600543a0800f045a1ebc36d88230c0e09a427e8675014e00b425982870a32141c74e8366814f003c116800b002a417427e8491092e39ac3a086d70f5e1b6c41187b71272226c303826104d219d4382873b0d0e0cfc101814907ae079413686f50392167431781dd217606dc8e280910a1218a40d480a901860b1420e86c5008a0864053885508c20d820dbc1dd0a5206dc6d281808393002c00a800f045a13f424b905d092239ac13083d70dea09b43d786db10463f0434041b786c6289c5149113145505fe23481c8801f003c367817f036e1d84713800e836f06dc00781e302fe1eb4386832b0f1e1cdc31e863f0c6e259c36f86130af2006416541b7801e078c3d781b70bb6110436f893a836f003c0f187af036e0d44303835508831fa43178ef486ab05fc0f18351036e0cac3b0878f19060c0c11c8355127e240c49c88ff16d20e4c66094290b222aca1e0c6350e6906de00781e302fe0cac3c783af036e1b7c2ba870d0f4e4a3431992c926662714317850e836f0d440bf81e3001e1d843d78601075e0cac3d3875f06aa24e447f898516d2340c1c993fd0a0618e41038033049609ac1c48385036e27821aac7b123321e548548ce286a31b7c00743038f4e20f48b98b64859700ac04080a51de615c404542039d9a12d20f1c00f0e0605fc3d387370e5e1f7497184470836078c2bc8f3883c7003c3b0817f1c4e4d5c0f187a7088e106c39792e30e6e1c0c3d786bb0d7a0a1c97285470182278413986df0caa17a41e084a106d6320a0f1d3570f4e111c971872f0e6e389c381832b0f1e0ebc08d86cd08ee196c7ee8203006238ec0f1859c82ff1dfc3b0800f001600540bf82cb0e5e1c0c3ee8f3904561ebc07986df0aea126464183550bd20f041b542cb82fe003c00580150ec2452c7878357002a1cbc16584f90c7e1ae4181841c859700543d78f2b0dbe181c25082cb1a0505fe0bf800f0016005497187030fba1cbc3b0878f0c7a18c431f859f13c21da407987fb26da11046f283510275110639784f9001618fc31e92e313c21ae4135417f82fe003c00580150e061f74397878f1e7211041ee91270b3d110639787030fba3ce479585750ad211044fc877d2052111a220d3cb017619020bfc00f001600543b0817e83c74b8c285863b13c209aa0bfd14b0e061cbc0bf801d005a00c419786cd06ae196c13592f30dbe1d9c4108de282ff452c381872f02fe0d5c08e811b0d9a196c181828682ff1e043c28f0a801f05fc007832b0ec21e3c0f187ab04a2280c220867b0f1211bc5b285cf0e721b1a237c44104a21e3c19587af1c7619ec12887ab0e722874369846f097218cc49d423f847e17842f68c9686db15bc37141fd8a0600ca0f1c1fd001e1d840f183dd1bcd078e0f1800f0f4e07f40bf832b0f5e1e3c289801d0036007c342878906da396c2ce451383c6003c3d381fd02fe0cac3b087af00161e3c1b6898906ae081c68186310f5e144c5568aa91c3a3e4c6de8aae83c7003c0bf85db0ec20ebc3af81e30ec2003c0bf85db0f4e1d7c19581fd00161e3c2cd856b005200ac34287890b3a18c42df8a148ad7003c19587610b3617643d78d030c6615ac37145d98f4e106412683848b37003c1d787a703fa05fc19587610f5e1e3c31786371382339c35885030bb2087c342859a8bb30ebc2818f650f8e18bc00587a7065636b49ab811b0066092ca35838504d608147e084190962198c27884790d1223f44788b69284633020fec00f0ec207f48a587a70826096c2b045958a0e3f020fec1fd0b2a1ebc0bf836d1cb516563d7817f03fa16541038aa91932287a2cac1fd02fe003c19587610f5e002c9ab836d1cb61e9c3d782591c3a3e4c5578a1f0c6a1e4c4ec838707d236321b6c62f0c6e09620fec17f0bb6003c19587610f5e002c3c783af0bb21ea410f836d06a2046c38081410b2a05a46fd81fd0b7d1c063b0800f02fe0ebc3d785d90f52087c1b6811b06a20cac3c7870103fa275a380c7a700663b344e2825b070a45bc3eb870086db1e9c2ed832b0f1e239c3e3873d08ee01fc36687cd0fae0db23d4c3af06561e3c9ab900302361f1c3d4836d04ae196c3eb86cc8f531e9c3d487cda81a275a3d4cecd08ee1e24018913e88ef3b3401989c508ed17661d787a70bb60cac3c7862f0c6e1ac42ec8ec30ebf046c39ec13902cd17661d7832b00161e3c9ab900302361f1c766859b049609ac76e831908d7038c638418fa25a09aa0bfc18f001e0cac3b0878f0f4e05fc1288a0308821ce41c281b70cf61b1c6ac898a82ff1d84007818f08d60f744708d3902fe2cb2235c00f001611ac3d3873d1a0511ae31b846b096f1e543c990b688d7063c00787610f6224e449f88ff100212dc31785d916d233041c982072102400c23c87c716d6055e0ab8d9b08d512de25b862f072512de195862f096d1a9e33286a6896f33049b88839096d063e0078761075e063c3f2811b03c7452c1ee89c306561e3c0f142e188f215448b4418f801e0cac3b0818f04a2110471d87ea831f) (q (ReplayFast.packedGroup 6 0x8b60b5816703560532115d0571d5e08f485a422789d6180210fccd1195e1294645421b83264d0a0bfc71102fd017602e828c81771e9c05d841b1f9108662b3818f1eb21982018c0311499085639c8f68840b41740e44203a4a247940f541ff8cf63ca20fec1c90df9078e14180c083931d0439f80c082a34fb4784413f8fc2102c78c411d8f2e0c9440240f181e22cfc2c58b4082371d8c5cc40f18b0e16145a7409983822262033c58b1ba100c652585e5148d003e6d78d188017002c368800e8017003c1d4800b0d3e336a005c00f0752002c3f2914b043e0cb428b83dd13861e3c6d586dd0dc21f6c3ce8a4f26f6320c01891671f9203dc7c080670fae2daca10806999821c645b440678c5e0082018c00f00161f6c1ee86c8801701a4078800f0752002c21b87a1065636b436e86d90f1e1b8489a80670c060ebc08d81510712092c12d90030f8e32440fe803080cf003c37083a90f421b7419584370db21e3c47393570f8e08ac12d8c9125920c0c03381e280d3003c1d486d900160e7c19580f10f1e0c0c317825b027e4d5a005c0f1001e0ea436c800b0dba1b8489a87db0f3a0724301865f0a061b5431d81ff08e20264410811d1eca1f1c03480ab226242f20ffc00f0db21e3c10f822b0b321a1473587888133003c1d491350392002c07886dd0cbe1b8404c86028393003c31783a91e220d1a078c0f1086e13bc00787a106561c1c1d486d90f1e1b8489a81c90c060ebc2ab8ef303c64d5c08d81511c06080a0f1c25b1dce37920e4c00f075203c419585d9281a18d42b38f110db21b84641937b0f4210dc3c781c926ae1a8c26441c9801e0ea436c821f0456093c26440f1801e1f6c238800f0fb61e3c933800f0f3a1b7438383a90f1e072478881e30f0e1e141a583491c8e141c07841e3801e0ea40e48f110dc21b7436c878f03c608ac1c741e38aae078c2a180ec83c7024428241e189323bca0e4c00f075244d437087bb0c05063e2b38528821f129454940a78e1a1f7439792e30af2043a018d2c9006200cc033c9c500ce184a018c0310496029c102417f82fe1a5a0c3c4970d2d003e007815b8c1e028200ec01d012105266588cd3094a323209fc7a10db20cac3c786bb0d7a44fc98240998016164c6d9835706b61e0419783310f8202d404c826b029a058431c8fad1ec503c66d9800b06ae0d6c3c08785065e1f1c3e080b501da0c6413540ed8152358a05ac25505ca0af2045c82523461f62034c41d1f910176143916f017602fc3a0885080831bbc3f8400f80161e3c0078437044e0f9400a87091326010439c86cf00d20d4c6d987d1251a03cc735808f00a633c428086d308010106007800b086e0054384899307ca089c3d78041011601a41a98db3016a04747b281e10d6e017415286e3091e16d410d405d80d2017205ac00f07ca089c0348db322961e3c0058437002a1c2494685a0811739440074069874e1e3c007800b086e005438483e5251a089c4c98269016a0afc04780691f6a10c2034c5a100290176005800f086e00541138bcb0e610106007800b086e0054384899307ca1e3c27e867501da124424b8f651cd63c6c13483790a32433c3b287cb1189003e00786cb001e08b436d805d008243043e087c706560e448a5935700161e9c2ec8dad01161b5c34b8d791de612c47e487830cee09ac778837d014e18bc80d8069075e046c01940698f5e01a430388230eba3a7428a83a4814f26b402591c50122149405684748117003c36b800f045a01041c8935700ba452c19587a71b5a022c08d849100a61b6c86087c70f1e029c34887a70f1216743178c911d9600ca053c22d07224d5c08d8257049600cc3188dcc811708b41c893570f4e1e3c348866e80d3232c318860a80bb003c116804107224d5c86087c70656452c005878f20ba13f433a86d709221e9c0298789219e38cc101824b1c7609ac102859d0632026c2354041801e08b4005878f002a417427e87050cea124424b8e6b00820f748a5805d04c21ef401980f71c660f4c3e787c88083003c005801520ba13f424884971cd608b433a878f067e029c1d380f1023601a431b89b3030e16f43188015092e417410181e50cea1b6c382873b0dca1a1c0a491110492097c7b492c50a22146402091b3027e039417440418b5a05a416b80c3031e0104746815b1bb2355c2f740418116214c42b885510d22064405938103920a5c020808883933a8c6ae8ea1036f00ec1b7418fa086022c42988551066202c0c7823d25c237b20c7ce7112a6398a0a4c6d707ae0a042e6814882b74cbc01b92e11012202c419881701121b0c14a89531fa5022e10c82150076355a034c00b002a003c27e849720ba029c2488e6b01e2046c10183a7045a19d436b878f00d2022c9d09111050205248d987228117005433a808b0a0e1f4c0bf408b8e7e1d0436b86db0e0a41749629111011602a40a681488117022c06086350b0105260c7816880d3002c00a800f09fa125c82e80a7092239ac078811b040607941d3822d0cea1b6c382873b0dae1a1c3d7878f067e18040ad81510c5e061c0bf87d327421be488885110a3209ac18c87d5018601a43968afa80d337846cc8149036e01cc020821910ae215440580691c12482c70841b79d4e3a4473381ff1abd05260a480410432215440580691c29) (ReplayFast.packedGroup 6 0x159467440f381e64e841428032814f09cc75640678016042c00a8067014e047c08e812d0f2e1ecc8078771040e046c0b68301127e200449c88ff0e0e18bc28381b319e211e4a528625176905b60858015023a047c0538771040e046c3cb87b3127222248078067057904b63cb87b3201e1dc449c893f040e23fc400811b15be0c043838507036633c423c94a515b5047608e811f014e1e5c08587b31a3a24e444d812d02da126c836412d8f2e1ecc49c889b1a3a044c31789ed0936189461e411d814e042c00a812d1a06047c085900f002a1b94053812d02da190c83687970f6624dc448893911360fac1b29113023a30643ff81eb01a621bc427872682db042c1e2412d8f2e1ecc49c889b0c5e27b40b68b14823f029c3cb810b00ce1ecc00a811f025a0ca449f8801127223fc383862f0a0e33c45f981b308f2529469141b38a0e1c1c8b48e951de6154406e874d0e2e18ec37e863903c504b608f80a70f2e042c03387b3128622c449f8801002a2b941948af50e0e18bc28380b719e22b241d2911505c2016208fc10b014e005408f87970f6624e444d812d0c422ee45e283eb1ece326a096c7970f6624e444d862f0c4a2eec0b68bc6823f029c3cb810b002a2b9457187b31272226c0b6832882371c1c1ef827f095a023c046867100f60ce44da81b31eb6072428086fc814f2bec3178b0080cf042c00a823300ce09fc57992e5082e105428080a680cf042c00a811b04660a443728c4519ba0d54859806705fa1ecc49c888905fe0bdc18e91830c4a1ecc49b88911272226c30e8b13169e444c64d8365025a07ac075811e85ef042c00a811b06aa42cc17e87b3126e189457b8afd15fe2c142c582f685ff042c00a811b188a2c9217ed0b30216388c59287b3232a24e449b889b05fa0bfc24d8c4b18920e7c62a42ff96b22d9c1cf8b5085fb2fdc6188d5105ef19947a140678216005408d8233188a33741aa90b305ee1ecc49c862500cd0bde5f58bb715de2f1c5dd879702de1ecc8bc8c9a852f3d7459142338822042c00a8d0302371cbc17f84f30f061df41e684468217002c08d810b05ee08cc38a866716021e5c88e820708061f841ed83071fde255c227867d052d0bde08583db0fda100c3178d73082213044fb86350c660bf215bc3db080635cc3f684ab0eee3bec3ec410b823608cc38a83e302160bdc1b7831d07761894a0d8207064a30f418382b704da1e5c68e87b303263d4449c43bb863a1e5c1f187152836081c1928b0f0fc20c1c3d982b7127224fc1368f1f11363cf41dd877720250dbe0858b0085ef27a4085c2330e2a046c260857d05ee0f746228325063a506c10582110f2e1fb41f186671a3a1ecc687810b127224fc49b8911125e240c4008891267e116c7d3916b0ff2469c1b78ee911021c5ca3289e50fb10f763138cc514c50bde2be82330236199c17b87970f660c9449c8b0f0eb618c431780f0864b1e5c50d85a91a1d0bde6628a268467046c20884370466403c1ee423384660c746da8ad70c462b4208dc11b064a0bdc5b48b070f2e0f9450d42f788020bdc3cb8b0085ef10043d98d03127223fc3f083e305ee499c23c87790d1e13cc05182070c761f442dd44018c5e33141a3436f998a21aa192c57d13d10bde3f083e30e2a141c9338e9527fe1de404686ff04f2210a033cae315c22bb45788aeb064a019a08dc411086e403c08d82f707b6100c6b9900f0f5e10045d2836f1f29100638387b7127223fc6e48507086233c423c94a51981046e21b8411201e046c17bc2f70801046e807811b19b62e9208dc707201e0d9c31b850719e242cc58a8cc1232e01642d4811a886f10444f4443187b6100c6b987e10c7645a474a8eb70c7203743bd87771a92030204dc7ed07b6499c3bb877b0e0e100c3cf8d9d1a921f640da88e90dea159c0eb818f0a4a026c22744118afa403c31783668803403c68e8b8487cb331490440b78a0e02dc5c9878307990f76312862717310c06180832887af00bc0c143d3863e2fe21b7c63d06dd0ebe405806e874f1f7c1d342dd88320934a2b82dd04d50ea63ef8a0f01560e9e31a81c928ae18cc20841ff8f4e1ce412886d303fd0de631a872f25c60de21d2caf117ea2dfc7918bf086f31cdc1bc439f8cca3f321b4c31d23060da4084903087231d2c442430388121e9c1c784a3072a1d0412683031a810e3e1ca825111a238ac87643118f261e5c8718d828603403c1b3427386220c044c780c083e709cc0f9856d1f1d0436100810c82f7006c0bd437d8cf62e8a1bcc70f12ed0dbe1d68f4c86c31f845b741438272050a1adc00b252d0ac633a82b082f702bc0bd43579a9e26f21aac703095d010e0ce804286a7228c1fc435183a21122020ccf11dca1f0c020419b8336190217ec2fd01810d3e39c8da0869b421c4e2434b866641141e943498f2a1e4c500433f899a0d3a198ce3307390cbe7f690a108a24342196c16b02c2050430043199c5643b41c14303872a1df43c284090bb23f2216cc1d505b10bd620487a70ded0b9627584e8859709b46c342bd97423d7456f42978fc2100c2279157035e3d620a8c40302a10a361d681d50bfa18c431a895c8397072c0e88204850f100c1ed87e12406344212bc50709e6028c13e80330b32186c081921084ab1ee4970424fa0ae41ec874834f1c25))))) (q (q (q (ReplayFast.packedGroup 6 0x110478e87950f6624e449f88e3120602cc6448d7f190d02ce31385850bc22ce45738b370b56415c1a08d2c813308a40a98cdd0db218cc11340258f1a1c4c98082fb0132009405980bd02fe1b6c36b81770a5105fe389878d031e0abc9454025804a026410287650612097c134822902a60bec18382eb0922002c36c86db0dae1b2c3898291097605fc7d78027073a33749298dcd049e500c03d8027002a0d241c187b3285e250c48688b1070a06f421489cc849f01ec03e865d070a39cc4cd417f8d961b6c1148153092212ec184825f04d21b6436b86350b0233741488687049d00960dd8271013208143b28269060e08a436c86d70d96002c389878d1f5e01f4013807b02fa0e7466e83df0a5237349d587a70c5e1fec0bf8e73063626844ce80f1004a266a138c25f04d20c1c1148153092208d4389878d16660a8c13887a7071109c605e82fb060e09c2151c0bd0132097c13482fb060e1b64389878d04e208d4114815309220c1c59980bd01660c2417d86db00161c4c3c6837f136e0e748a48fb3031e077c196863d21d909c69a7841c840b0c2417d86d70d9609c41028ff884e3026417d86d70d961c4c3c680bd0e8e3dec962424f844e24ec0e4c42d049d0266184825f04d208a40a98307092208d436c86db0d961c4c3c680810a2214649b490950f923374151845104ae1bec0e4841b1eaa1f4c67786f30c6a06e4113893b02d209c472a866f0132299c1d0441b883639844ba44518452054c04084330a8e18ec7d74385870a385412a8eb0870b3d0412a8eab0d423a421a8c1a111f109fe52b806714bd092e2a0908e84871e4c6c889d080ff01fc1218dc50996371a121c4cd099e40f203fd0371b82135c81c406394224174005845100c6096463583bb072a4174005806304b21eb419a824b08120e12031c06300fd02be69e826a80ff417401483950946090c0e5835080c741741ca827e805310243f683951b9618c40148e9305b21f1c142807f01021bfc12f806280530e54005845104b200a40138081015e051c76984b288a30f6c1998eb511f5113e1378ec5240d111e1a18ece88832cc43138c7e886f34d42098faa88631dcc7a343a1886e110421883a1099e3ae2220cff3099e3fda218c441099e3edc2188f4488833efc2188f4e886f135c26683a11fea3ee47a38431919e20ac8de44178c6618d471f80c08803178c03541f783ee20ea1fec78903f2040c7bc438780c201e429b91de846f03d4234896e83eb07d4005823687031c444aa43018e9a0c0437442579a9a124412b436b9eda12e21abc5cd0baa07e219bc32511b607ba192c53112790af6262874480ef01dca0841e1807a01ac81980cd202104967d48aa681332a34516809902de29c204cca61151e29e453880991459046ea5083fd099a356a087cda71fd613347f340cf80360cdc964405784b2043c09287af1aca182408f8c8300ae010436787b7127223fc70981dd204a24544d8942727fa11e4103836b27a217d413540578f4e046c64186091c2641ec02f86e30e921cdc9bd90df06d6133402b90e905d60b14067875904d643ac7cf8f570a761a8414890251332105c43d41258a4e180c89a8ca306ae13fa087c24d04a2043c3d78d650c121b8c7098c8326f6437c26690e90eb2078479f410f864a096436e86091946094415e8ca30c12043c09284bd21bd0d5e5498ac5094a2ac2087cca30c1207748128a871562043c55c432584a21b8c301913484b70cdc4454259872a096412d42bd94be3cba12dc7a708120c6212cc123006a1b6c01a86d9072a181c4118f2f006a0e5412d825f04661e345208e7506ae196a01ac035072a0af201ac0350dc20e543d382f50946102438b8319071e08e412c860514ea3cbc3268a5f14ae1e4c6c887b0806b0e543d384090632097c1ca87a71c96284420483190cb609341c79083097e0bd43e2811b19060af420f8449227606bc7ab8f591c8613247ef8325070e21642e3803500a61004520835d1aae3a647b991db1fa90c960d8874307020c9220bc19f033a3e840d88fec8823212454444019e4a3c3476a83b91ddd0ff67228fcf1c8a39dc76c43e58e2608a434b878503c618d42ec83dd8c6603021e6c4a517a5095e3c68675046a095a1e0c669248d055e400815683ff0134a26404184a207fc72787bf0f86152c02043bb89de00cc745849702090e9638b839f8cea13ca1b7c3df1a710d9639c8c8081cb0234072423387c60bd2118c23304622e621aad355262a06d46c0838686a3128c204863b1ba60722192c98b22e6051a0c4c33307fa0f6c0c44243a1061024251913b04861902181d0830c81087619a821c8487090c71a43018aa213c493d404184a21e9c0ff8e4f0e721b4c384914709b201020fec7151d2a141c0fe916885ff3a548b4808d226107f604682ab1b4a07f217bc2f710cd0bf602691c48427451c109852a85ef24844ac411f8f4e047a10ec21d0d050af617a87c505531fb431884a30812420c31a905f07820c0c06042858812420c31a8d3d1d5909fe29e8409210618fc69e8351018108ce311876283d701fc03d82ba83c715dc04683091bdd078620d85788367023c24a82a88033006401581e082db159c0608faf011a37ba09ec13d1c7904b620d8c5e823f104c2b0411d80fe2a8a08dc02d066a092c73e410b8182) (ReplayFast.packedGroup 6 0x5d418b8879108e46fc10688a510360fe404a82c7010e0a72011c7c106ba1a643d5802313da0f8c1ed8231162a4034045840916d209bc128899f072a419c98a909b1ffa3f841668863034a0d4a011cd03009208c41ef85030f821f1c0b889e919ba1f1436586d10726028444782070d9e1b4c5b5893b0f6e24e449f894311fe244440088b100ee2da4333942708f218e418084b90e2e094ca2b83e92326008a03bcd030a0e33c2024c00b0da227a4050900f0d960e4a016c3e113d100967ce86af129e49b408340078bc217b42204005800a19d400386910cc61b6436d86d70d96009438b8b4d19ba18ac03b802d0f3202743524025800a19d436586d9000e18ac36b8b4d004a189c66b871919b1009600286770d961b6c3be8df3004a19d433c8f090452001c36c862b0d22198c36b82910d0e33745a6807721fa418c856804903d2085c42991bb013a1a94354879b1352090204ec909121624444928627090a0c0466c407f8bbe464203bc62702910096389878d269d001e66e86db000a1a4433a86d90e26001c3008607198a3bcc00a839b07c9001e00386cb0db6001433b84bd0d2219e433a877d0f0a1b6411486d70e261e34012807705d609a42398ffb08821e5446b4077802a02ec005802328ae43347e480ab05c609342ec8e4124aa200c98a8823224a1edc2eb893f10d619340ab8a5a804b1e3478f40078d961b6c0028677097a1a4433c86750efa1e0c114878d0d0e1c5c3ec83e90376001c011801502a221f2011c11d0376104c20c8e7f056a49f4046824b0182151c999400785220bac18382fb04d2097c23984410f2a1ecc4a188b1084631644e48f490391001611486d70d961c4c3c6823502a61244012811d0f920f8c03f800505620aac0468007002a3984768803301761e9c0608789049a10640808158800f08a40a980050a3e023428c878d0e2600943e482ab0db601fc3658cdd1bfe1b6434380070046194c113402380463374307893a80472d343158cdd023a0a4478e802d094a430c882906121be442485582c301ae14c40f482611c5e06a402d803b23aa085c3738853221621a48dd80770046483c92883f50895001e3c687130452054c01287c90db21b2c31580050a3e146415586db19ba37fc24882350016001c796894101ea0284330815d169a337478e89d3021e01d401684a52162427c86e90531f360b0c29789451c19001e3c687130452054c01287c90db21b2c002851f011a146415586db00fe0f7c66e811d046a001c05086610c0e02741358161037203041268fcb07a1027613085ff0c3651ac2cc402d8c4e32c2003cdff00164c54003893b044e058c0bf40078c5e33ba002c07f0452054c36586db0f1a1c4c01287c919ba37fc1f1811d09221b64005802d000a02741da80bd02ba057c0648257002a001c32789330a51032604e800b000a1b643c68713045200943e483e3076a01fc01680bd056a047432783f704f218d40b6400799ba0a443158b4d2942356c12a8149000e044c1e68be8817b002c3c6871304521f241f183b503c60ad466e811d017a073406082790c5e44f41fb40bd83c608a415a878d0e26054c3e4800b0cc2144431783e319ba1e3405e87d30eca1c7205ec065037234ac0b1409d8d9608a401282b5000a2f2a032cf610b762142002c02d0452009415a86db0f1a1c4c3e48cdd07be047436c80050c0e078c1cd826b074e2522002c02d0452009415a807f0f1a054c66e86d90db61b5c00580051046078c0328f2d0f4e38ca032c39b04d604f4032400586ba08a415a826d02a61b2c36d8dff023a124411a86d900160a443c68687000a09841cd8803024a05dc059821d0066039c0a1809d1d4a3a3c6b48e97058a380204ec0bd019208f47cb809d1c0d05de003824f1ded04960928e8f03ce3a5a092c0bd03ce032612a8dd8817b09546f4400584563abc82b90b5000a079c46480c920f6206416f880d1c2601ac21680998c6a159a016c07f0452054c36d878d0e2600943e48cdd0db21b5c148893b044e02640168eaf04aa384a016c35d0db208a40a98cdd044e1b6c49d83e3056a09b43658dff023a002c148868704c20e6c40181dd017a16046d280ab024a00b40f2821d04e104961f1839b03ba08a440186d902a6337411386db12760f7c1478257030a0d8c28640bd8db624ec11482b504da0474365800b05221a1c10280bd0165026611480250db21e3438987c9023a026405ec2571a0502661f1844c80ff1e34389822902a600943e483df07c6337408e86d90db61b5c365800b05221a1c05f80ad017a01fc15a826d01320a3c01681e503020e740bb8015169a04940ef893b044e0d8a092c0bd017e04740924177817a02fc0bb8125044d05de1ae80bd015a002c0bb81df127608ac1cd8271828e02cc77c8007049f08f47904177817a02fc092c5670c5a37da059c86b14be19346c38a5a8133140493b876480ff02f4056822902a61b2c36d878d0e261f2466e8dff07c61b6436b800b05221a1c158851f013202cc13081770736200c8928d090e5605fc102886b0c9a104403f891512ca0492102cef71e9e3d1c6c2833f1e0d05fe5498a5f086236120bbc3e3002a028400a862d0bfd02ce04c822902a6147c3c68713004a1f2436d82b10452054c3658cdd1bfe11e436c86d7001609ac11c842d1ff6)) (q (ReplayFast.packedGroup 6 0x14e483a907708da18642b38573088a03b49b491551dfa172c3568e3312dd017e405881720d2232481f405981c641a41648ddd00b60374748803700e6038480580c31a5e017c83a853b00b241ec26791f31012202c40888bd155623e440b888320e206740cf8fdb1efa01dc81f9275053206fa03bc0fd01c2029403b816b123206c43d6837b06ae3e0203bc0fd014a01dc2d685d50b9a12a422a896e80ef03f407080a9014a0fec1cc837f1f0207e430b8dc280b3017c83a853b01c641a41648ddd01ba3a4401b80730186016491080e1201606840ce819f20e23f6c7be937f08264c5202cc0e1201601640cf80698b8a3df202cc05f20ea14ec07190690592377406e8e91006e01cc02c405f89ba038c83482c91bba0374748803700e60384805930b1efa017c29c851120ed017e0cf80598186488202bcfcb0f11012602486490c8a201a024c4630c8e24aa016c2490169008e0168b6b00462c04681804900ae0e4c3c687111b9a1f243f087db13da02843cb801504ae0e7c11887171f15015e00589e90046019c050878b00921f6c3e487150462083c9338b691b722c02024c04900460e4c03380a10f8e002c4f48d030dc21b4400c80570c6e032202bccc10cca008c580879b063a015c4468895113e22bc3ba858d0b1e01644e7823080b3008c580831d1a0618341f183df13da2c541f589cb1936460c2fb8fa7084a08441058d8f13fd015e3328b35005a2dac68188f312061a2c3448959041e11e45b481fd046101263e0800b13d200b45b580231602340c00282310d961b6c36c8cc1166a02843cd8d1d0f6624fc400809513da0f6c2818637097a0324300893b094a437c134842b087a430c87990391c5e065c221402d80b2008c03386dd0141008e01180490fc6028402b82310e160e4c807802c80b31b5c1c9405780ae0e4c681802300921f8c05089850e1a394439b89e90616223c10387d10c76397202bc0230e16012602f80a100ae33043c987b3127e200449c807716d6008c00589e9009208c41a183931b9a025417a89ec8093017c00589e90142015c66087930f6624fc5b580231a061c540248393017a223c02c854d05d6081c23c8b6924fa0afc08e87d10a0e02dc13c827d05fe023c281810b02f600ca024c05f0142015c660879316d6340c3c68f1f13da01a472f804911ad015e369800b13d201dc011805f01421b2c1c9900f04621c5404e888f040e05f480e8b150fa209443d58d030c6e032402b860112763d7c773812d0212077c486409d8d96002c4f4805f01420e4c8078a11046101de1ca805f01422dac0118d0313da027417582f100d208c41c987150736099c0f5927d057e1f44136808f00ee330437180591b0e11e45b48507043a02dc13c8599021605ec2ca407780be028436985e90f6e24e447f891100ee2da4a1386ed08f213c4898927a80ef1c5403b409d93da017c0508b6b0046340c005839b04d2099c13089e9013a0e4c05e900f198208c43d586d30e2a0afc08e8b350bd2182c04784631c0e34dc17792c92011027602f80a116d60d7436d8b350bd2182c231845f20de4134703855b05a24be2034cdcd00be02845b580231a060bac178823104ae1b2c114927d16d20b2c660405f8db20e4c5b58023001627a4368805f13da06244ca895b162a08c47cc8b6880bf1e2c01187db0f92499c38a8069088e08c2011c023005b002c4f44023813a08c40118cc10f8200b402f80050dba0e4c02c80a080bf027411887c100be00141c9405f805a008c660809d04623374064879907be2c5418f835d0cca1b7c59a84a5090611f436e80a10f6632644d18cad1272082c169805f0482226c497885f0bee3e92016c023198202741188cdd01921e641ef8b15063e1f0400283930cca51fc108820b005a130c37080a10f66465402c89390b52226c49785f70b1a163c8b5805f00c232b2016c09d04621f04051802d16d600141c983df162a0c7c0118cc128fe082c108866505da3374064879906ba340c59a84a5094e033c4f189df01ae11e417f8b6900d22564484890b1222249418040d78cca1e64a52904911fa16342c788ed0fe6044435540cf966a008c660809d0462337406487c116d600141c986650f320f7c58a831f0f8a340c17b8b690f4e033a064c0d70c46189c5a840a3813a08c466e802d004633043e080050726028c5b580bd01421b8459a80c90f322414a52848101af15ec59f40c98f82008c660809d046200141c980a316d602f405086e10f4219941ef8b15063e1f1468180c9019f0bfc23c80cf2092160c2ca40c98046330404e82310f8200141c980a316d602f405087a10cca0f7c58a831f0f8a340c5b480690e9e248c488892f0dd2160c278825b1f8102f668187931cbe1d5402c82e116d1028e04e82310f8200141c983df162a0c7c681850319ba00b40118cc10dba1b7c18580a1166a12f4300893b0f26465402c90c312f212040cb84f4813b00b40118cc1013a028436c86dd07262dac107902326e10276016802319821e4c3d9900f127e0e4c40080950dae2daa04acd031d06364c024c3a516d100b64f6839513da128c38b84090f4e0f6c58a83e3046200b40118cc10f82340c306804916d2141c1aa8783126a028c0fd84b280931e9c18f835d0dca09bc334808b2136113c37583bf032603ac4898917034a) (q (ReplayFast.packedGroup 6 0x3df40cf805920f214cc006880d002200ec80585b720ea032406d906900b241e4299805b15562024036409d80b600ec8058003000201dc02c9079018602a41cc80ff21da05348388335013a3bf40b580390b6e01ac83a88090a66032406d800920d241dc03c8aaa813b000400180a901fe05341958f2c807700ec83980a5015a02ac7b1906901523d6405b8e908077029405680ab1ec641a40548f591d22377400087810f0e01dc02c9079018634bc01d8fdb109642640c8829105323bf481f80f900a225bc1ad84550d0e122201dc0a9015602b47ac8e91014a3d8c8348ddd00ee00ec84c40878c1a028a01dc0010f0a1e043c380ab1a5e0a4414a80868007000402c90790b5a000c8398ddd2066202440988bd106622cc46f8a8b20ea17042e9907b1efa00ec4a990711fb640d40818efd013a402c27d860d0c32028e0f79076813b192c192881d20ed000e02c9079000614d4299809d20f9021e726906680db3774006c0772451000e00180011bba00340368f7d06f603fc48c807180a6002c093406d801a402c03b803b22a2203c914403b8b5a00044a988ef1fb500362d6800100ee02b405480ab1eb23a445038809117a20cc0068f7d12a60f2c7ed400d8b5a00043c2807700b241e4056837b01fe174c940907503a607447408f77035a1f5c22a9077079218dc12240038b5a00043c287810f0e01dc02c9079015a02ac0528d2f20e200ec748800320163d8c6ee9069058e00340d281a71fb63df42e99075140e202445e8f7720ee0ff405a400d9bba00dc039807701863dfa001d0711bba068401d8e9100e616b4000807700b241e4061805b006e003483d864b000647cc404880f106623e442782cd07e2258c09a8fdb1efa0f3c98a403b80b241e406d80d91bba41a4805842103420034038907a801b170407190748007192c92591f28003016483c80871d22028c83980010a620382000c0871d22033c83d8ddd01b2402c02c90790c9601dc0618001258247ca000c0010b5a028c83980871d2203648058ddd00b241e40528d2f000600e401d8efd207e003483a87291efa17542e68236801b00042d680871d2203648058ddd00ee030c2e98f7d033e04ca000c0a320e6033c83d8ddd010e3a4406c900b00b241e432580db20d2016c03b80c301520294697810720ea14cc036907d05921d2c5ef800d1e2e23647be8001007200ec55588f907f63bf481f9071033a03d41bf8fdb08d225bc30b802080db021c7488ddd01b2402c03b922900b241e40438e91019e41ec06c900b0c96036c83480c3101e213c3eb806d20e1041e0519073015a037623284e10971028e067907b1bba021c74880d92016016483c864b01b641a403b81e1101e204c42788df17be41f4051809f0b86017e210805e810f037483980a5015a02ac043900b1ec641a46ee80cf20f601dc02c9079140e4264404881305220a6414a88b311be40fc83391d9268241f437286f5231241da06ec0a5015a02ac043900b1ec641a405bcddd00ee42641488299052a40fc8338055016d02262989076810f377401b80cf20f601dc02c90790c9647cc4058813102e237c03b805920f2030c0548445010e157477e85310111025604a8efc819f037474880cf20ea377402c90790a6601dc0618a07006e202c409881711be021c312855c816b41a481f80b524262322064ce911bba016483c853300ee030c06488dd0aba0164324907881bb01dc06c8ddd201648a402c9079019e41d429980770186202440988df01ba157a071c5ad0b8a1ca47be40dd819e036406b90732016036c834805920f241d4299806100ee1d2c83e84eb01ba017a070c51920ed03761f48421155611244e340d781b2402c06d90691bba016483c90750a66018403b80c3015a02ac01e932500d61a644048813101a22cc46f80d70e921d2c83e87d70e8e41c437281a12206462483386f520ed035e02c9079117a2a2c2d680d92016036c834853300c201dc0618fa30ac641dc32182631fb601d40ce8aab0023004483887d720f9033e0568d2f0b82139c35a937a819301dc05ec80d140d02de34a81f4816b37740db903e814701dc02c90790186157203bc05920f201dc83d84d71bb9022604a907680ef016483c80770b6e41cc2698ddc80ef0e8c02cc0dd1d223774970805920fa038480580dd1d22038c83480c31016205c03b90411dfa377401b80a3283e014c4648089207e0a4414a869503ea419a051c0a120f6130c8fd40a189aa133c839809d817241d203bc80b102e016483e8ddd01ba3a440719069011e01da04ac18d1fb603dc3ab408fa13223241488295207e24a48334077a0ee01dc83a84e5190501de404805920fa377402d80dd1d2201cc070900b01c641a429b8aab00bf1f5c83840599bba037474880370186016403b941f00d601dc83a853b01c641a41648ddd00b60374748807301c2402c061880900be23e40ce8fda80ef01dc83d80e320d20b246ee805b01ba3a4401b80e120161704271914720ee14e434d8fdb00be4b8203bc0c301ba3a44070900b00b241cc6ee803709aa47cc405881700be4bb47ed405f9016205c40480e320d20b246ee805b01ba3a4401b807301c2402c061805f155623e4838819f1efa03f4044829527ba419a02fc0e301ba3a44070900b00be202c40b80ad015202ac0528d2f0a76) (ReplayFast.packedGroup 6 0xa447aa82db20fa41a429a839080ef01c428a8e9080e341ec0018efd00e2402c0ca809d00ee3f6c28890730b4e20b46238f7c80ef01c480580031dfa065404e807720f501c683d80031dfa3774062807d1fb606442e88071013901f66ee907b00fa41d42678a07101e22e440588b5101222f40018efd0c3202a4288913d20e616b42d3845728ce109c2f9848b0a76090a03ec1af00020b5c2a38ddd20f60204001846d00fa3f6c30c90c92232060c0c2882d0036040c141816707fe009203ec0c500063bf40c885d1011e01f483940a980063bf40cc809d9bba000c77e9079019600fc95d408f80063bf401f80c2806f377481f817320d100362759021011e377404e8037001a402a01bc0031dfa065401b400d8b5a41d404e80cb00063bf401f806b1026237c0548f7d02aa41d42998001001902a647b91510a6602040018efd00021ca481a900b20e20b5c7aa82db20fa4924834409d8aa20e8a03ecddd0986408483d84d7011d010e288851500fa41cc7488819103620dc4278043013a3f6a021c0031dfa03ac4b1861d008502760018efd036a186412385ad0b8a3c9c7be407d80063bf428a84451d2101de0018efd1bba03342e880718a2241ca036c0d324b90146028846509c24af2029c0031dfa06e40d781b51efa402c7ed818b0e4d014600490730c8641e46ee804b007a41da025d03324660c9201ec4e72041008603c853122510026839907920f613440018efd0b4e190c6ee903300da204c46f832506b241da001c0010006014c839807120ea00847be80f5007a41e46ee800901ae3a44298807b0096249c84b9077226e04842e9846d04461c8a01ec07120ea14fc01e80a900423df403890a520e900f62b78022804301c483a805320e6008c010802f01ee3f6c0288ddd007a01dc83c80b7101220cc4a9856f010d01de6ee802101ee3f6c038907500a641cc69780d7206614d4404907d10661afc2d6895280a303ec07c802f00e241d40299073000641ec69784c309a20272010c05320e6000c83d802109aa3772010c12b00423f6c0288ddd2016014c83980030046190c0398169101e213c4b192831d21014601180010cb2195c83c8ddd00123a444938471212d00860958003036a207411d802120ee1834028816900a641cc01186430cae41e419b8ddc80a3048c0908051229501ce01e91f280e3008c03890790ade014c001907b20e6131c641407180a641cc29980d71bb9014e001907b0046190c000805320ea018403890790a3e3a4403980b520ee14dc0678ddd140e031401d8809101e16b42d98077109e3df42a086570372402c39189631fb601f409480c1081e0b041a89070819f014c83a800320f6133c6ee40b580e2023e288907880e3014c83a800320f6132c04788dd101a01c483b85191d22281c6ee408f80a641d4001907b099614cc0118643011e3772054c00b2385023e068855c80e3000c83d84cb0046190c8ee880d1eee16b42d98f7d1bba053c503900b016a3a42004c00320f6135c503881311be203c427880b102e031401186430aba14d4298907d20ee2074040808f1fb641a44b180092015014e038846500a6008c32180d91d22147c83c80cf0986377406880a881b3119427080f51efa03dc7ed81a301f603e4073800320f634bc043813122a2203c6ee8a0709ae027683c853f128d000e69780d9013a000c06d907300a6119403891f901f21c4410990890ce6258206dc02301b6000c06c8ddd01ae14c48109076813b008c04e80db8c9e41e204ec5510046000449380d9013a49ec328902108e217f4091409d81b2137c04e807081b3008c6ee864320ea036483c83a30a660296068855d014a237206cc64f0045000e01185fd0005035e01186430cfe40ca067cdf30d9647e2044c51901121572064d07d059241a2061ca07018a0e2a05bc06f1bb902d606a80a98a32317483b403781aa00dc97740a5a4823772051c45d070e3f4427b82c10e421b947fc907c813b03ec07c84651a5e152c4a34095a83a2a42043c5ad257901b6819881311be203c45c85f1064a16b403640778b66375c7be406da28e41da02fd48b1015016622c84868077133c8258a068023002c12c814a801b06ac01b891d0c86076a004c5351e0241f2001c00b02450006000807700b241e406180030076402c036800920e637740f0803d1012202c407883f102e213c0438fdb002221747a981c51d22190c06d80ed20d21834210817520e203bc0064011801241cc03b8059007637740f0881311be203c42780010006402c03690790186004474880db20d20254076864317be071c02f907c812b0044748803b2016021c7ed818b1dfa012c00080f9001241cc06b807700b237740f08809116641e4052860d03de41dc2368e6b212d021e004907300ee016401d8ddd03c22024459800120f202a40818183103a021a008c00920e601dc02c803b1bba078440488b32016000483c80a9031a00447ed90770206060c30681ee801300246ee406d8342067c838800d87323df2004c03b2016000c02c9079015a02747be800920f6003406e90748023065404a400d8b661ca2004c03b201602747be819f00b6000402c9079018616dc83a85330192036c834800d101a35ec8338201002201e403a90771fb6040c00440118076402c2db90750192036c834805b013a)))) (q (q (ReplayFast.packedGroup 6 0x77c2d785b10b5a002483b845d0a6e018403c80d1014a01ac2f285dd1012202c45e881723563f44013814d26fe006c0738fdb0fde0464614866d06423a443fe892f289a221c449899506d23072013d075002241ec00f8013201600946ee84cf00063bf401c80d100d620244058817116616b401f9073000206ac0ed81df1a5e04e40138e91009e148c8ad944c804f004c805801f035641d4004907700063bf46148fdb1fc62a92012d075002241ec009900b001241dc29b86430cae41e426580a51bb900462d680132016007c0d5800300020dd40aa8027020203fc0088024803f3df483a800920ee000c77e8ddd007200f401b801f1eed00de01e80371bba3df4004907720ea14dc009900b09860e8c267907b0cba005e0018efd01d2004c805800920ee01e40008d2f2266147c28e80171d220314460830d034e3f6c838842f126100f601b8ddd1efa002483b90750a6e004c80585ad0b6641ec01e84c307461294899913d0e9218341508017154a41f41b888d4807b004c8058653035e000c77e8039001241dc83a845d0a6e010c83c80d100d6202440988bd1166237c7e88aa509ee00f42af4043a0ea004c805800920ee44f4306851f154a3a4405e88d2806f000c77e8ddd00723df4004907720ea14dc009900b20e6507c01b85ad0b6641ec329803f20f244f43068aa511a62034037403f8026402c0d7800920ee14dc81980d11012204c99288b311be46240f78fa3007b1c643068da320f900de02392cf003f230c46391511026024c742401d8b4e135454440178ece1d640644013801241dc0018efd0026005c29b85310a7241d483c907d003a377401c91f3101220cc00f907309ba4c2c2328f7d010e3c9a00fc013001241dc00b853920fa007483d80031dfa377401c91f3101622d42d38058803b007483d4017802641ec00f907d002e00760508ddc802f007c83e801d20e20684009907b001241dc03c80031dfa00046ee8039019a47cc021880b101e0b3440b884f0b76005c02981b51d22192c7ed90790316174428f9072802f06840018efd032a00f4426806d03860a44834841f002d007e00e90710342002483b807900063bf416a80371d2200fc063801f1bba010e02d8042803f000c77e80371d220654063801f20e6007483882d50342004c83d800920ee01e42618ddd00b6133c8ef9075137e012e9858f7c806f007c839801320f6012c6ee84d7006d012e00e907105aa0684004907700f2000c77e8ddd00b600e40668043a33a47ca01bc51f20f1007e00e907105aa0684009907b001241dc03c8ddd00b61354066919d00e50076009907b001241dc0018efd003a41cc02385a708b2377426a805f00e500766ee81bb000200742a08f6120ce004c83d800920ee01e40018efd019a007c26780a120ea41f47eb8f75059e16b46b38f7c803f03340018efd007206ec000801d0a823d8483391f31016205c28f8e91032a02144a583b104ca41a200ec01320f6002483b80031dfa41e401e80d50c963a446ee80390096135c8f990731026237c0444013803a007c1d1801f003a507c2a080130c9e00042c0800920ee007483a845d0a6e000c77e851f1d2206542228815116613dc0048d2f0ece1d6495a8037283a015434a82a703e900f60018efd032a027200fcc830027007483a800920ee000c77e84c309d600f400f85ad0b8a3ddc0098f7c807b13ac839800920ee190c32790790096377200fc4ed20e6130c0049077003a41d422e853720f203546ee9033264a2024409880d0d3222f445988df03de13dc15e860d0e921c6483e854f0336028a00ec4e7000200342e0805126fa1b442e08600801b152c32784e30b021b3c9be4009803a3a44006900b00063bf40ca809d0086002200ec01d20ea00f4004401d801a402c28a907900063bf400f8fdb00ea06740c5804d0a8e020400082c1018206ec83882d5059a0b1c83e90690dea0a9400e8288809b14cc03080d50c9246da00fc547000202040da80c10c322074677801b012210540bc4013a2a63c9a006c0131d2214540049079009a003483a84e7228d003600690731bba40cc40988df101222f440680d100b601340048001057201a47be8155003e06ac0a58fdb00ea01c40d2907108320b5a038c533001a41cc040800123be0b04060854920fa1c8415e40698a660024026800d20e63774819880d01a2016c000865304c60b5c7ed82c100ea068c8ef404d801a41cc026880920663772026c5ad001a41cc00488bd1516170483a40138026020c0048ddd018a17046ee85ad001a41cc00480031dfa41d4a0f8401101222f441992cf013e3a140344013801a004c2619147283d004e001800d1dfa004c7ed81911bba41cc02380c28027004c004400d8012000c77e85191d220034288809d032a064480580131fb5007e07e83748013000c77e80771fb603ac0388e9120f6000469785150a32146c83c9073003e377481980d1101610e445a818b1ed6402c83a82d7035e44940b385d30012456c7d6401f80063bf40388e910a3241cc28a907900ee3f6c07580010122000c77e907b0b4e011c268801f009a377481f9033101622d48d58f6b091a127c83a820f148a2e340b386d3253501de0388e9120f60204000807720f2151c30c81b501821464160907309a220740c2801b005e040c04889331e76) (ReplayFast.packedGroup 6 0x1dec086830300863ab40298e9305d601ec3e38df70aa2193c3a989af214101ae3d786e300e601ac01140738f5e1b8c6418017001601cc1ca806721a601d45f6861f17b501d60338d750f6224e403a8a77056e008a03ac88900161ebc13f920680e71ebc3718313002e01cc8418409094617ec39b8a13089206bc3ac8f5907ed01ce00b806720a101c6033800e80df002c1a6850e80d70c4c80f8ead0f8e1f5c0f9405f8016048c21d843d1d3a29042eb405b84ca1122029c2850551012e011862f0789010612889d5036240b2018c7b719ba010c018804b069e104c020404b8f66337425b40318f661edc66e87930f2a00c48578ce2806300c43db8cdd13821edc66e87af026d00c600587b719ba010c3d987930f2a00c45f387390096104c02f404b8f661e5466e87b70086002c3c9804117cd00c63db8cdd00861ebc807804b00a61ce419984131d8e36844ea803080a71edc66e80430082012e3db8cdd0f661e4c3ca876d0ed6012c1a2888d11e61a242d18caa809716946554049a106128c20483971fd2050444b82331c6e1f1c76985450e3623d417486fe80771e34198402b81f204ea014c05b23bd008602d87f88013002464186df287900363138ad48013002400686db13fa006e3ef8004801b0024006806d1906008c00d802101be0f7c03381b30c6a0dbc02987d111d1008600582f900361ecc49c88890fbe223c10387150ade019c929906b240e00840258a0e80432954519401b996a189c5ad400d80d6006a004c06b0052003464e86db00d62ec463b82f1141a00240368cf7041e00ac617831d139e34c4823888d11120fa41f983f10c5621dc483880111560a7c47580c700761c5c39c875119f6199c3748649004100ee6d08cf303822d8a015cbb1041e00ac01d826d221e21d448093710c56348451f402b97621c5c223400d80520024036800d201e320c01587170db60124639402b80de104ca2b86db0fbe403c639802b19d501be80780150dca1b6c6398c2b00b61e5c178900f14120edc3b887ff1a3a1ecc46b875504120b541f98939128614d443988b111d60354413887104ea4d240ca8b5a80930bc403888d6801b2e4400686db17510036014800900ce2e4402487b3127e240c3d383330826008c3ef86310c6a515c38b806f0ac20e3492a800d04ba051c3e283d90d26385a037c23904a21a9c5d540498f261b4c5d5400980d601b464180090db62ec467b8c51041e0c7c037400980da320c36d8075201e31cc178800919ea1e8c024812f00e633aa004cc4d141231cc0368009196901d65d48b8900ea019c4d580230752292203acbad172e008c17c8eea80e7265c3d94071809204ba004c05b063e1e4c8ca86230ffe235c3aa85a507de0fb438f800912f100a6036806b00520dda00dc01b16c500a636d8029141601c447d8b5b0f8a01d4154807280eb282c5ad828500e718946754071956a0a346d78cea805300a40338c2f063a2ec4107806fa8fe1b4c315402989461c5c1ca87a71c9601bc5d88c51041e0c7c902947f111a18ac483900d005101be8078ad50c4e2e5a036c00b065101ae3708c8280d3016c1788d55222a23ac487845f01aa155413d403d8afe1c3c046803c80c31df43e986fb0aee1be431a8f83050209e414187a70f4a3ef4a0680670c5e061476f83bb05e5017e6d0802280b7005c02d898d0c3e260a02dc6210c4e276a02cc4050449014e20a8277136a0f5c1ea40519f5e0392027c7870675013623d874103e1012e1cd82dc8087008c00b8043008e17843ca85e7068e0dcc68f8d0f08f2002c194900f006e0d9a021c0170086011e3928ca48087005c2f383730db60bca01fc345114100f64af852880771e9c21b40398d3a33ba01bc5fd053500be78a802280570bc40244011a21e05146c940038e721e8c00180108053381467d40278052008a012c79d1cdd007e30f8b5c803b104432684a514a5006e3138cbc802f18bc011401383ae073c09f83dc80231e3439c813f0f4619cc38282151902401c32d8fe5279631a42e584d8801b104c1a5400981aa44a2001c7e10aa5000600080110006138483940038002130c0018efd1bba00e41d780031dfa003483d85a71bba002483b8459000200e4261948a801b000427380108003000400b90731bba00440018efd0ba617040b3801d20f5000600880132016000c000801b097200ac017801f20f206bc32b9133001a44f40ef81db060a08b200fc01720e637742698c828037152c008401780221194043801b1bba005c83c80d10012004405c907d08ca000c77e80390026402c000801f20f6135c035881311be401483481af0ba6152c6f98167103e1b0404a401f8b6e004200dc01b002e41e40088ddd1bfe110426b907b0da2180200dc0170022337402840178022012c008800920ee02e483e85391bba004c8058657002d00460089075001241dc0018efd003641e46ee83a3007203442e4401b8026402c32b80110026402c00f81ab001241dc83a845d00063bf400081db1bba055401c907b0076133c74880970a3e22d47b590728023004c805801f0356002400085ad002241ec01281df03b6006c83c8541227a44d43588eff004e04e408f89351f81009e009900b035600247e5937f0c35006e83a801120f6007c009900b004a377426780031dfa00e400081ab03b6)) (q (ReplayFast.packedGroup 6 0x9c1de816f169237f45a24027804e0ee47ec84211f89009e30f8861040618546fe8ca8804b2444444807301660c9c01f401f8c661c54317887f0181007600780070e2a006400b86108037001c38a8019002e003c3d7836c8033423400c40178c661f7c6a587150c6a18bc20b8567011a47b40c74013801e001c3ef862f00060f7c318841306660dbc4fb87d900823fe2007d405000e1cdc31983790c6a18bc01e80c0800f019c317801b05e5000e01180030c5e01b2001c013001e000c3838023003a005c3d187a50efa007c2ed800709260e040158452803f1e9c011862f002e0074000800f0dae004c3d1879115f60c742c4868d0f6a22b44928113126e1b6c4488fa70bd6007c1b3837300d20f1200ec0230c5e1e742ff40038f3a1e943d187a70046005c31780151a160074012862b00061e440138c8327921204824831d0559009e011862f002e130c30f8008804b0054317800b17dd00560008014803b008c36b862f0f3a1564011862f0f3a005c0058bef004618bc3ce80170f4e0ab4011862f0f3a1e9400b801d0c3e337a00ec0230f3a1e8c315862f002e007438c93c2803b0c743ce87a30c56008c31787a51a161e4400e800919f612941e0401d8c3e005e3ce815b0046003c36b80010f221df43d187b3126e438400580130f4e012c00a862f0f4a0f9c00886db0756005c57d832906e6007418a8621168d007610381050e0a061c3d98943116224dc448893f100224e4444831d1f4e460c0228367021241746a988eb1b2644540d083f1037a1c5c38f85510ab64e843b280f300520f1c28c80e7105e046c08b4017a2ee32bc6d48cd1183608fc65d821f0ede3f32008c7b3127224fc439880100221dc457d401196fa00446d440138046006c007c0230c5e1e742ff80230c5e1e9c00740038cca19a4680400180021f840028cdd00460004013801d0cee263c00180170fc20c3c31a80130816159c8a286912665004e31a898f002e00943f080131a7a3ab41a3402780060094000878d0fc2102436b86cb004e00cc7e4401d80021c4436d80250f1a002c4c7803b004600bc34b81870c6a007431981d5075a34f4135816115863ab200ec7e100021c44001801d00461b2c31a830f131e010c012808b002e33bc3c687af0c0e18cc21982191a7a02ac205802d0122017c135402f8fc200043888003003a1b6c0128023001600ec4c780170f1a1ebc117802f0c0e18cc31a806f043202ac04886950a5500be0ea83ad0f1a002c31a816103ee015a013c0030002005c3f086d701760c0a00ec003000200943c680170fc20f6c201897300721f62001c00100c6000436b905d004a1e3400b87af0fc2000c1ed84031c96026c4fb87d900721e7c00e82870db6099c1d6914303da013a00ec00120ba026c2018025002e1f846b782868007000433a80250e22009c3f0905d0f1a000c3ec86f91ed210342a3865b086a02ba001c00b0002000c013867507020c4427785210dae1c440c3801d1b523fec1e9802f06be18c411f402f80021b5c0058da90cea0094388803b002e33bc3d8893911120d1485f886b075a072c2f58cbb006a2d2a00ec00b002e0ca40008027000619d41c083110f6624e44448711030e005c57d918300921c5c0008003002e002c46b82eb00460dcc3188047005e03c43eb85b91d5a0072024c7b3127222248c189cb11361c5c00b8f5d0092235c1498621043630ea024c0010cea002c01287110076000c2778521002e33bc5cb8a41171a2e1c1d681cb006b05bc73991c5021d009e0008221004d00ae17e8164804f009c000802b09de41742cb8e8a805713bc000800320ba19d4012878d0f5e002c3c4833d03ee1b6c29080270c6201347c6860b075a0744015402780020094388905d002e1f8402e8f690e821f5c0138d6f03fe0122019c0b100a5009600080230f4e1e943be80170fc2002c187871107b6263c01281cf03aa10fc21e8185029600d42488497114e048c76f803300920884124826a8093075c0e782d7031d00d6388869703fe195c73c402580021c443be87d5004a1a5c013c26700b5009600080230f4e1f84187898f0faa124401283db0f4a005c00580271d163ab40918fbd19de3b7a013c0230c6618d41394025804618d4000849300461ebc3d187a70fc20c3c3ea83db0e221b5c3d2878d002e002c0c280270a82147c1398ead0892208c01281230296098402f80610d8a09b405940278fc219840128633014d004e2a787d88003004c0138017006a01c403b803500ea01ac00080170fc21e9c20480bb1f920c0c05880590bf2012202cc07500ee420c25184db0fc21e9c2048fc9006a0e5402c40778dbe000201ac0010dbe01d43f0800b00261e9c8418409094618c47e484db01620b6401a40758da60002035c3db080627ac0354073999a33246bb8cca80d723ec009c017001f019c17940019906005c20f806b0f4604fc039800f06ba1024251900d0d66267c1c78395137628442e2896d0c6200041458ff1065d003e00b8067001e263c3d7806b00e61f84318801300ea30b2039c07300ce005c007806b075a3f0c03987a3002e002c66286330c62263c1b082b30f8a0dac1b2806f0f4601d4292800b1f76216a03ac13f013101ce03587a3002e1f84018840909461ccc1cb900d127e1c5c3598fc3100249542038e371422) (q (ReplayFast.packedGroup 4 0x2d3c03f8b5c801b18bc1798005000e00c449c800b0c5e0ca41a18366800f019c31782f30dae18bca1f80150fbe0c3c000800500160f9c00780070019003e1be83c3069d003600287df0c5e0004001800b05f21ecc49c8889001e004480a800c8023300414b8bc4801f18bc00287df0002000c0259015172d001e000800500161f7c18783e7002a19d43c68707281a000c1888007020a061c24883390f12160c30f87b31272222436b8067002a002c00080050fbe18bc001804b06522bec008901523060c740228ad1173a269c49783230cda19ac08a8020800f002c18886d7002a0004002862f040e187c008804a800b0014a0680070c6a0e9c0078577015a0142007c62f0fbe001c00080050c6250341d38577011a000c018894311621c2429686350156063c233800f07d21f6437a86f1015a3d8c0e982bb093a1f1402a898b1cc23bb2007c7af001e06f40e9847f084a3872007c577078a108c17580e4800b18c43ef8005000e18d43ef80030e2a006400d801d0366007c44e841905ce003c92a8037091e3982007c7df000e1c5400c80170006000431a800f003e2274173801308320c6405581d9017e136c38b862f00ca130c004800b19de00c449c89111152226c1ae82910f5e099c172927d24f61f14278897d0c3e0c6c025802520da) (ReplayFast.packedGroup 2 0x230006008c317800080070ecc3dd40018bfe008c00086d70019000600187df000e0004002800b001a0c3c1f384130fb21c5c018893f100218bc004804b001e18845cb8d931975003e5688d931695002600680070c621b2c018893722ee18bc313861f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36177 : (runProg 6 (evenMask 217) (s36177,get4 s36177 0) p36177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h68 h78 h84 h102 h106 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36177 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,Z7403,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1582,Z5435,Z1582,Z1582⟩,⟨(R Z2289 u106 106),(R Z6832 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3548,Z7605,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R Z4833 u12 12),Z1062,Z1062⟩,⟨Z1726,(R Z5664 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z6936 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,Z7808,(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R Z4959 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z1900 102),Z5858,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2771 u125 125),Z7100,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4082 u78 78) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1387,Z5210,Z1387,Z1387⟩,⟨Z2081,(R Z6742 u68 68),Z2081,Z2081⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7446 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z4714,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1614,Z5474,Z1614,Z1614⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6856 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3609,(R Z7648 u28 28),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z4865 u12 12) u106 106),Z1103,Z1103⟩,⟨Z1770,Z5690,Z1770,Z1770⟩,⟨Z2632,Z6985,Z2632,Z2632⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3826,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1244 57),(R Z4982 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u102 Z1966 102),Z6142,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2832,Z7124,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z713 7),(R Z4116 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1431 84),(R Z5274 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2143 46),(R Z6763 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3048 121),(R Z7253 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,Z7494,(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4768 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1649,(R Z5546 u106 106),Z1649,Z1649⟩,⟨(R u111 Z2449 111),Z6885,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u71 Z333 71),Z3645,Z7713,(R u71 Z333 71)⟩,⟨Z1129,(R Z4889 u12 12),Z1129,Z1129⟩,⟨Z1817,(R Z5769 u106 106),Z1817,Z1817⟩,⟨Z2657,Z7030,Z2657,Z2657⟩⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,⟨Z1296,(R (R Z5013 u78 78) u106 106),Z1296,Z1296⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6602,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u127 Z2866 127),Z7151,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z774,Z4394,Z774,Z774⟩,⟨Z1474,(R Z5342 u106 106),Z1474,Z1474⟩,⟨(R u111 Z2220 111),(R Z6786 u68 68),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3203 126),Z7289,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,Z7548,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4801 u12 12),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u1 Z1675 1),(R Z5611 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2506 u110 110),Z6904,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z369 71),Z3703,(R Z7753 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z4937 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u116 Z1847 116),Z5796,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7071,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R Z593 u68 68),(R Z3986 u12 12),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1358,(R Z5033 u78 78),Z1358,Z1358⟩,⟨(R Z2054 u38 38),(R Z6723 u68 68),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2917 116),Z7191,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z809,(R Z4562 u106 106),Z809,Z809⟩,⟨(R u126 Z1539 126),(R Z5379 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2245,(R Z6810 u68 68),Z2245,Z2245⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7333 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7412,(R u1 Z12 1)⟩,⟨Z869,Z4625,Z869,Z869⟩,⟨(R u127 Z1586 127),(R Z5444 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2293,(R (R Z6839 u28 28) u68 68),Z2293,Z2293⟩⟩,⟨⟨(R Z270 u38 38),Z3564,Z7613,(R Z270 u38 38)⟩,⟨Z1072,(R (R Z4839 u12 12) u106 106),Z1072,Z1072⟩,⟨(R Z1735 u38 38),(R Z5668 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3786,Z7823,Z440⟩,⟨(R u84 Z1220 84),(R Z4963 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1909,(R Z5978 u68 68),Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z7106,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z651,(R Z4088 u78 78),Z651,Z651⟩,⟨Z1391,Z5227,Z1391,Z1391⟩,⟨(R u57 Z2091 57),(R Z6748 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7228 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,Z7456,(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R (R Z4737 u12 12) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z6862 u68 68),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩⟩,⟨⟨(R u71 Z320 71),Z3614,Z7668,(R u71 Z320 71)⟩,⟨Z1108,(R Z4870 u12 12),Z1108,Z1108⟩,⟨Z1787,(R Z5755 u106 106),Z1787,Z1787⟩,⟨(R Z2636 u52 52),(R Z6993 u28 28),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3830,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1251 57),(R Z4986 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6318,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2848,(R Z7130 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z733 71),Z4218,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1435 84),Z5286,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2154 46),(R Z6771 u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3058 121),Z7260,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3469,Z7515,(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z4776 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1653,Z5552,Z1653,Z1653⟩,⟨(R u46 Z2469 46),Z6889,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z337 7),Z3653,Z7729,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4921 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1822,(R Z5774 u106 106),Z1822,Z1822⟩,⟨(R u116 Z2695 116),Z7047,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z543,Z3875,Z543,Z543⟩,⟨Z1319,(R (R Z5017 u78 78) u106 106),Z1319,Z1319⟩,⟨(R u71 Z2019 71),Z6638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7157,Z2878,Z2878⟩⟩,⟨⟨(R Z784 u12 12),Z4424,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1484,Z5346,Z1484,Z1484⟩,⟨Z2225,(R Z6792 u68 68),Z2225,Z2225⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7298,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3517,(R Z7578 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4806 u12 12),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u65 Z1694 65),Z5617,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6910,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3718,(R Z7759 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z4942 u78 78) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u116 Z1856 116),Z5800,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7077,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z597 u68 68),(R (R Z4010 u12 12) u106 106),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R Z1365 u28 28),(R Z5038 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u102 Z2059 102),(R Z6727 u68 68),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2928,Z7197,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z817 1),(R Z4570 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2253,(R Z6814 u68 68),Z2253,Z2253⟩,⟨(R u126 Z3304 126),(R Z7356 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7418,(R u1 Z16 1)⟩,⟨Z884,Z4650,Z884,Z884⟩,⟨Z1591,(R Z5465 u106 106),Z1591,Z1591⟩,⟨(R u46 Z2302 46),(R (R Z6843 u28 28) u68 68),(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R Z294 u78 78),Z3572,Z7623,(R Z294 u78 78)⟩,⟨Z1076,(R Z4845 u12 12),Z1076,Z1076⟩,⟨(R u102 Z1744 102),Z5673,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2589 116),(R Z6961 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z458,Z3803,Z458,Z458⟩,⟨(R u84 Z1225 84),(R Z4970 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z1951 102),(R Z6002 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7111,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z657,(R Z4094 u78 78),Z657,Z657⟩,⟨(R u84 Z1422 84),Z5250,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2105,(R Z6752 u68 68),Z2105,Z2105⟩,⟨Z3018,Z7240,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z7464,(R u65 Z33 65)⟩,⟨Z907,(R (R Z4742 u12 12) u78 78),Z907,Z907⟩,⟨Z1637,Z5489,Z1637,Z1637⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6868 u68 68),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3619,(R Z7690 u28 28),(R u71 Z325 71)⟩,⟨Z1119,(R Z4874 u12 12),Z1119,Z1119⟩,⟨Z1791,(R Z5759 u106 106),Z1791,Z1791⟩,⟨(R u116 Z2645 116),(R Z7000 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z515 u12 12),Z3837,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1271 121),(R Z4993 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1981 7),Z6422,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z7136 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z742 71),Z4246,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1439,Z5290,Z1439,Z1439⟩,⟨Z2197,(R Z6775 u68 68),Z2197,Z2197⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7268,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,(R Z7523 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R Z4789 u12 12) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1657,Z5564,Z1657,Z1657⟩,⟨(R u111 Z2486 111),Z6893,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨(R u7 Z341 7),Z3663,(R Z7737 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z4927 u78 78) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1829,(R Z5780 u106 106),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7055,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z576,Z3923,Z576,Z576⟩,⟨Z1331,(R Z5022 u78 78),Z1331,Z1331⟩,⟨Z2030,(R Z6714 u68 68),Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),Z7166,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z801,(R Z4474 u106 106),Z801,Z801⟩,⟨(R Z1495 u125 125),Z5354,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 Z2232 111),(R Z6797 u68 68),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7303,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3524,(R Z7588 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1044,(R Z4814 u12 12),Z1044,Z1044⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),Z6920,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z401 1),Z3742,Z7777,(R u1 Z401 1)⟩,⟨Z1197,(R Z4947 u78 78),Z1197,Z1197⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨Z2757,Z7087,Z2757,Z2757⟩⟩,⟨⟨Z615,(R Z4022 u12 12),Z615,Z615⟩,⟨Z1372,(R Z5044 u78 78),Z1372,Z1372⟩,⟨(R u102 Z2068 102),(R Z6733 u68 68),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2946 57),Z7204,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4580 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1558,Z5398,Z1558,Z1558⟩,⟨(R Z2264 u12 12),(R Z6821 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3318,Z7377,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7437,(R u65 Z20 65)⟩,⟨(R Z888 u20 20),Z4668,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1597 127),(R Z5469 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2336 111),(R Z6849 u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u7 Z308 7),Z3589,Z7639,(R u7 Z308 7)⟩,⟨Z1088,(R (R Z4861 u12 12) u106 106),Z1088,Z1088⟩,⟨(R Z1762 u106 106),Z5678,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6972 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z464 u12 12),Z3818,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1232,(R Z4974 u78 78),Z1232,Z1232⟩,⟨(R u102 Z1957 102),Z6030,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2826,Z7120,Z2826,Z2826⟩⟩,⟨⟨(R u46 Z670 46),(R Z4103 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1427,(R Z5270 u106 106),Z1427,Z1427⟩,⟨(R u121 Z2126 121),(R Z6757 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7249 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,Z7470,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4746 u12 12) u78 78),Z917,Z917⟩,⟨Z1642,(R Z5542 u106 106),Z1642,Z1642⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6874 u68 68),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3633,Z7705,(R u71 Z329 71)⟩,⟨Z1125,(R Z4884 u12 12),Z1125,Z1125⟩,⟨Z1813,(R Z5764 u106 106),Z1813,Z1813⟩,⟨Z2651,Z7017,Z2651,Z2651⟩⟩,⟨⟨Z522,Z3859,Z522,Z522⟩,⟨(R u121 Z1279 121),(R Z4998 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2862 127),Z7145,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4294,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1461,Z5332,Z1461,Z1461⟩,⟨(R Z2210 u47 47),(R Z6782 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u116 Z3115 116),Z7274,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7532,Z88⟩,⟨(R u84 Z998 84),(R Z4794 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1666 1),Z5589,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2490 111),Z6897,(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R u71 Z362 71),Z3689,(R Z7747 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4931 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1839 u52 52),(R Z5786 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7063,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z584,Z3955,Z584,Z584⟩,⟨Z1339,(R Z5029 u78 78),Z1339,Z1339⟩,⟨Z2048,(R Z6718 u68 68),Z2048,Z2048⟩,⟨(R u116 Z2910 116),Z7181,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z805 u78 78),(R Z4558 u106 106),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1499 u125 125),(R Z5375 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2239,(R Z6802 u68 68),Z2239,Z2239⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7321,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3534,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z4826 u12 12),Z1053,Z1053⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6928,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3763,Z7798,(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z4954 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1895 u38 38),Z5832,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2766 u125 125),Z7095,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z637,(R Z4038 u12 12),Z637,Z637⟩,⟨Z1377,(R Z5051 u78 78),Z1377,Z1377⟩,⟨(R u102 Z2072 102),(R (R Z6738 u28 28) u68 68),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2951 121),Z7210,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4592,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1578 u63 63),Z5428,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2277,(R Z6825 u68 68),Z2277,Z2277⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,Z7404,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1583 127),Z5437,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2290 u106 106),(R Z6833 u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z247,Z3550,Z7607,Z247⟩,⟨Z1064,(R Z4834 u12 12),Z1064,Z1064⟩,⟨Z1728,(R Z5665 u106 106),Z1728,Z1728⟩,⟨(R u121 Z2551 121),Z6938,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7814,(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R Z4960 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z1902 102),(R Z5954 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2800 126),Z7101,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4083 u78 78) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2083,(R Z6743 u68 68),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7222,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7448 u28 28),(R u65 Z26 65)⟩,⟨Z895,(R (R Z4734 u12 12) u78 78),Z895,Z895⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5475,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6857 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3610,Z7660,(R u7 Z317 7)⟩,⟨Z1104,(R (R Z4866 u12 12) u106 106),Z1104,Z1104⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨Z2633,Z6987,Z2633,Z2633⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z3827,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u57 Z1245 57),(R Z4983 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u102 Z1969 102),Z6202,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2837,Z7127,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z716 7),Z4190,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1432,Z5277,Z1432,Z1432⟩,⟨(R u46 Z2147 46),(R Z6764 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7256 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,(R Z7502 u28 28),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4769 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1650,(R Z5547 u106 106),Z1650,Z1650⟩,⟨Z2454,Z6886,Z2454,Z2454⟩⟩,⟨⟨Z334,Z3647,Z7714,Z334⟩,⟨(R u7 Z1132 7),(R Z4891 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1818,(R Z5770 u106 106),Z1818,Z1818⟩,⟨Z2658,Z7040,Z2658,Z2658⟩⟩,⟨⟨Z531,Z3864,Z531,Z531⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5014 u78 78) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2013 71),Z6614,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2868 127),Z7152,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z779 u12 12),Z4412,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1475,Z5343,Z1475,Z1475⟩,⟨(R u111 Z2221 111),(R Z6787 u68 68),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 Z3204 126),Z7293,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3503,Z7551,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4803 u12 12) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1680,(R Z5612 u106 106),Z1680,Z1680⟩,⟨Z2507,Z6905,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z370 71),Z3708,(R Z7754 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4938 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1849,Z5797,Z1849,Z1849⟩,⟨(R u116 Z2713 116),(R Z7072 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z594 u68 68),(R Z3994 u12 12),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1361,(R Z5034 u78 78),Z1361,Z1361⟩,⟨Z2055,(R Z6724 u68 68),Z2055,Z2055⟩,⟨(R u116 Z2921 116),Z7193,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z810 u78 78),(R Z4563 u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u126 Z1541 126),Z5383,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2247,(R Z6811 u68 68),Z2247,Z2247⟩,⟨(R u126 Z3301 126),Z7336,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨Z873,Z4628,Z873,Z873⟩,⟨(R u127 Z1588 127),Z5449,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2294 u106 106),(R (R Z6840 u28 28) u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨(R Z272 u38 38),Z3566,Z7614,(R Z272 u38 38)⟩,⟨Z1073,(R Z4840 u12 12),Z1073,Z1073⟩,⟨Z1736,(R Z5669 u106 106),Z1736,Z1736⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6942,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z446,Z3787,Z7829,Z446⟩,⟨(R u84 Z1221 84),(R Z4966 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1911,(R Z5986 u68 68),Z1911,Z1911⟩,⟨(R u126 Z2809 126),Z7107,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z653,(R Z4090 u78 78),Z653,Z653⟩,⟨Z1392,(R Z5237 u106 106),Z1392,Z1392⟩,⟨(R u57 Z2095 57),(R Z6749 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7230,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z7461,(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R Z4738 u12 12) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,Z5482,Z1633,Z1633⟩,⟨(R u111 Z2428 111),(R Z6863 u68 68),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u71 Z321 71),Z3615,Z7669,(R u71 Z321 71)⟩,⟨Z1110,(R Z4871 u12 12),Z1110,Z1110⟩,⟨Z1788,(R Z5756 u106 106),Z1788,Z1788⟩,⟨(R Z2637 u52 52),(R Z6994 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z4987 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6322,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2849 u63 63),(R Z7131 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z736 71),Z4224,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1436,Z5287,Z1436,Z1436⟩,⟨(R Z2160 u58 58),(R Z6772 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),Z7261,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,Z7517,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z4777 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1654,Z5559,Z1654,Z1654⟩,⟨Z2472,Z6890,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z338 7),Z3654,(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4922 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1823,(R Z5775 u106 106),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7048,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z544,Z3881,Z544,Z544⟩,⟨Z1320,(R (R Z5018 u78 78) u106 106),Z1320,Z1320⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6650,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2888,Z7159,Z2888,Z2888⟩⟩,⟨⟨Z790,Z4442,Z790,Z790⟩,⟨Z1485,Z5347,Z1485,Z1485⟩,⟨(R u111 Z2226 111),(R Z6794 u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u127 Z3242 127),Z7299,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,Z7581,(R Z163 u12 12)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4808 u12 12),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u65 Z1695 65),Z5618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6912,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,(R Z7765 u28 28),(R u1 Z392 1)⟩,⟨Z1182,(R Z4943 u78 78),Z1182,Z1182⟩,⟨(R u116 Z1858 116),Z5817,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7078,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z598 u68 68),(R (R Z4012 u12 12) u106 106),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨Z1368,(R Z5039 u78 78),Z1368,Z1368⟩,⟨Z2061,(R Z6730 u68 68),Z2061,Z2061⟩,⟨(R u57 Z2939 57),Z7198,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4571 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1554,Z5390,Z1554,Z1554⟩,⟨Z2254,(R Z6817 u68 68),Z2254,Z2254⟩,⟨(R u126 Z3305 126),(R Z7357 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7419,(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z4654,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1592 127),(R Z5466 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u46 Z2304 46),(R (R Z6844 u28 28) u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u7 Z304 7),Z3574,Z7629,(R u7 Z304 7)⟩,⟨Z1077,(R Z4847 u12 12),Z1077,Z1077⟩,⟨(R u102 Z1750 102),Z5674,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2598 116),Z6964,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,⟨(R u84 Z1226 84),(R Z4971 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z1953 102),(R Z6006 u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2816 126),Z7113,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4096 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1423,Z5251,Z1423,Z1423⟩,⟨(R u121 Z2121 121),(R Z6753 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,Z7467,(R u65 Z34 65)⟩,⟨Z908,(R (R Z4743 u12 12) u78 78),Z908,Z908⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6869 u68 68),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3620,(R Z7692 u28 28),(R u71 Z326 71)⟩,⟨Z1121,(R Z4876 u12 12),Z1121,Z1121⟩,⟨Z1792,(R Z5761 u106 106),Z1792,Z1792⟩,⟨(R u116 Z2646 116),Z7002,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z517 u12 12),Z3839,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1274 121),(R Z4994 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),Z6434,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2856 127),Z7138,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4274 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1440 84),Z5292,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2198,(R Z6779 u68 68),Z2198,Z2198⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7271,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7524 u28 28),(R u65 Z70 65)⟩,⟨Z958,(R Z4790 u12 12),Z958,Z958⟩,⟨Z1658,Z5566,Z1658,Z1658⟩,⟨(R u111 Z2487 111),Z6894,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u7 Z342 7),Z3665,(R Z7741 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4928 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1831,(R Z5781 u106 106),Z1831,Z1831⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7057,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z578,Z3927,Z578,Z578⟩,⟨Z1336,(R Z5023 u78 78),Z1336,Z1336⟩,⟨Z2035,(R Z6715 u68 68),Z2035,Z2035⟩,⟨(R (R Z2903 u52 52) u64 64),Z7169,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z802,Z4486,Z802,Z802⟩,⟨(R Z1496 u125 125),Z5361,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2233 111),(R Z6798 u68 68),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7309,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3528,(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z4816 u12 12) u106 106),Z1046,Z1046⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3756,Z7778,(R u1 Z402 1)⟩,⟨Z1202,(R Z4948 u78 78),Z1202,Z1202⟩,⟨Z1883,Z5821,Z1883,Z1883⟩,⟨Z2758,Z7088,Z2758,Z2758⟩⟩,⟨⟨Z620,(R Z4026 u12 12),Z620,Z620⟩,⟨Z1373,(R Z5047 u78 78),Z1373,Z1373⟩,⟨(R u102 Z2069 102),(R Z6734 u68 68),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2947 57),(R Z7205 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4582 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1559,Z5400,Z1559,Z1559⟩,⟨(R Z2266 u12 12),(R Z6822 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3319,Z7378,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7439,(R u65 Z21 65)⟩,⟨(R Z890 u20 20),Z4686,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u127 Z1598 127),(R Z5470 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6850 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3591,(R Z7643 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4862 u12 12) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨Z2625,Z6975,Z2625,Z2625⟩⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,⟨Z1235,(R Z4976 u78 78),Z1235,Z1235⟩,⟨(R u102 Z1960 102),Z6074,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2828,Z7121,Z2828,Z2828⟩⟩,⟨⟨Z705,(R Z4104 u78 78),Z705,Z705⟩,⟨(R u84 Z1428 84),(R Z5271 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2128 121),(R Z6758 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7250 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3428,Z7474,(R u1 Z38 1)⟩,⟨Z928,(R (R Z4747 u12 12) u78 78),Z928,Z928⟩,⟨Z1643,(R Z5543 u106 106),Z1643,Z1643⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6877 u68 68),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3641,Z7707,(R u71 Z330 71)⟩,⟨Z1126,(R Z4885 u12 12),Z1126,Z1126⟩,⟨Z1814,(R Z5765 u106 106),Z1814,Z1814⟩,⟨Z2652,Z7018,Z2652,Z2652⟩⟩,⟨⟨Z523,Z3860,Z523,Z523⟩,⟨(R u121 Z1280 121),(R Z4999 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),(R Z6542 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z7146,Z2863,Z2863⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4306,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5333,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2213,(R (R Z6783 u28 28) u68 68),Z2213,Z2213⟩,⟨(R u116 Z3117 116),Z7278,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3495,Z7534,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4795 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u1 Z1668 1),(R Z5608 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2497,Z6900,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z363 71),Z3690,(R Z7748 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z4932 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1843 u52 52),Z5789,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7064,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z585,Z3967,Z585,Z585⟩,⟨Z1340,(R Z5030 u78 78),Z1340,Z1340⟩,⟨Z2049,(R Z6719 u68 68),Z2049,Z2049⟩,⟨(R u116 Z2911 116),Z7183,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4559 u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u126 Z1530 126),(R Z5376 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2242,(R Z6807 u68 68),Z2242,Z2242⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7322 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3545,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z4828 u12 12) u106 106),Z1054,Z1054⟩,⟨Z1714,Z5633,Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z6932,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3764,Z7799,(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R (R Z4956 u78 78) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1897,Z5833,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z7096,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z638,(R Z4042 u12 12),Z638,Z638⟩,⟨Z1379,(R Z5052 u78 78),Z1379,Z1379⟩,⟨Z2073,(R Z6739 u68 68),Z2073,Z2073⟩,⟨(R u121 Z2953 121),Z7211,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4594,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1579 u63 63),Z5431,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2278,(R (R Z6829 u28 28) u68 68),Z2278,Z2278⟩,⟨Z3326,Z7399,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,Z7406,(R u1 Z6 1)⟩,⟨Z859,Z4616,Z859,Z859⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨(R Z2291 u106 106),(R Z6834 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨Z268,Z3551,Z7608,Z268⟩,⟨Z1067,(R Z4835 u12 12),Z1067,Z1067⟩,⟨Z1732,(R Z5666 u106 106),Z1732,Z1732⟩,⟨Z2556,Z6939,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z431 65),Z3783,Z7819,(R u65 Z431 65)⟩,⟨Z1217,(R Z4961 u78 78),Z1217,Z1217⟩,⟨(R u102 Z1903 102),(R Z5962 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2803 126),Z7102,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4084 u78 78) u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1389,Z5218,Z1389,Z1389⟩,⟨(R u57 Z2086 57),(R Z6744 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,(R Z7449 u28 28),(R u65 Z27 65)⟩,⟨Z899,(R (R Z4735 u12 12) u78 78),Z899,Z899⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6858 u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3611,Z7663,(R u71 Z318 71)⟩,⟨Z1105,(R Z4868 u12 12),Z1105,Z1105⟩,⟨Z1773,(R Z5753 u106 106),Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z6988,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z490 u106 106),Z3828,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R Z4984 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6206,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2838,(R Z7128 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z719 7),Z4194,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1433,Z5278,Z1433,Z1433⟩,⟨(R u46 Z2149 46),(R Z6766 u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7257,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,Z7505,(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R (R Z4774 u12 12) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1651,(R Z5548 u106 106),Z1651,Z1651⟩,⟨(R u46 Z2465 46),Z6887,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 Z335 7),Z3649,Z7719,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z4896 u12 12),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1819,(R Z5771 u106 106),Z1819,Z1819⟩,⟨Z2659,Z7041,Z2659,Z2659⟩⟩,⟨⟨Z540,Z3866,Z540,Z540⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5015 u78 78) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z6630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2869 127),Z7153,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z780 u12 12),Z4414,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1476,Z5344,Z1476,Z1476⟩,⟨(R u111 Z2222 111),(R Z6788 u68 68),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3206 126),Z7294,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,Z7557,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4804 u12 12),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u65 Z1689 65),(R Z5613 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z386 u68 68),Z3713,(R Z7755 u28 28),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),(R Z4939 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u116 Z1850 116),Z5798,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2719,Z7075,Z2719,Z2719⟩⟩,⟨⟨Z595,(R Z3998 u12 12),Z595,Z595⟩,⟨(R Z1363 u28 28),(R Z5036 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u102 Z2057 102),(R Z6725 u68 68),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u116 Z2922 116),Z7194,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z811,(R Z4564 u106 106),Z811,Z811⟩,⟨(R u126 Z1544 126),Z5384,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2248,(R Z6812 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3302 126),Z7346,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,Z7415,(R u1 Z14 1)⟩,⟨Z881,Z4641,Z881,Z881⟩,⟨(R u127 Z1589 127),Z5451,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2295,(R (R Z6841 u28 28) u68 68),Z2295,Z2295⟩⟩,⟨⟨(R u102 Z289 102),Z3568,Z7617,(R u102 Z289 102)⟩,⟨Z1074,(R Z4841 u12 12),Z1074,Z1074⟩,⟨(R Z1738 u38 38),(R Z5670 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z450,Z3789,Z7845,Z450⟩,⟨Z1222,(R Z4967 u78 78),Z1222,Z1222⟩,⟨Z1914,(R (R Z5990 u28 28) u68 68),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7108 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z654,(R Z4091 u78 78),Z654,Z654⟩,⟨Z1393,(R Z5248 u106 106),Z1393,Z1393⟩,⟨(R u57 Z2097 57),(R Z6750 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7233,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7462,(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R Z4739 u12 12) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1634,Z5485,Z1634,Z1634⟩,⟨(R u111 Z2429 111),(R Z6864 u68 68),(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u71 Z322 71),Z3616,Z7672,(R u71 Z322 71)⟩,⟨Z1114,(R Z4872 u12 12),Z1114,Z1114⟩,⟨Z1789,(R Z5757 u106 106),Z1789,Z1789⟩,⟨(R u116 Z2642 116),(R Z6996 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,⟨(R u121 Z1268 121),(R Z4988 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6386,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2850 u63 63),(R Z7132 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z739 71),Z4238,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1437 84),Z5288,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2189,(R Z6773 u68 68),Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z7265,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,Z7518,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4782 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1655,Z5560,Z1655,Z1655⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6891 u28 28),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3656,(R Z7735 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z4923 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1825,(R Z5776 u106 106),Z1825,Z1825⟩,⟨(R u116 Z2698 116),Z7049,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z545,(R Z3895 u12 12),Z545,Z545⟩,⟨Z1326,(R (R Z5019 u78 78) u106 106),Z1326,Z1326⟩,⟨(R u71 Z2022 71),Z6674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7162,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z791,Z4452,Z791,Z791⟩,⟨Z1487,Z5349,Z1487,Z1487⟩,⟨(R u111 Z2228 111),(R Z6795 u68 68),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u127 (R u111 Z3243 111) 127),Z7300,(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3521,Z7583,(R Z164 u20 20)⟩,⟨Z1023,(R Z4810 u12 12),Z1023,Z1023⟩,⟨(R u65 Z1698 65),Z5620,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6913,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z396 1),Z3729,Z7769,(R u1 Z396 1)⟩,⟨Z1191,(R Z4944 u78 78),Z1191,Z1191⟩,⟨(R u116 Z1861 116),Z5818,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7081,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z599,(R Z4014 u12 12),Z599,Z599⟩,⟨Z1369,(R Z5040 u78 78),Z1369,Z1369⟩,⟨Z2064,(R Z6731 u68 68),Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z7202,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4578 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1555,Z5391,Z1555,Z1555⟩,⟨Z2256,(R Z6818 u68 68),Z2256,Z2256⟩,⟨(R u126 Z3306 126),(R Z7358 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7427,(R u1 Z18 1)⟩,⟨(R Z886 u20 20),Z4662,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u127 Z1594 127),(R Z5467 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6847 u28 28) u68 68),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z3577,(R Z7633 u28 28),(R u7 Z305 7)⟩,⟨Z1079,(R (R Z4859 u12 12) u106 106),Z1079,Z1079⟩,⟨(R u102 Z1751 102),Z5676,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2602 116),Z6966,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z461 u12 12),Z3806,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1227 84),(R Z4972 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z1954 102),(R Z6010 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7114,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z663,(R Z4098 u78 78),Z663,Z663⟩,⟨(R u84 Z1425 84),(R Z5268 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2123 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7243,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3424,Z7468,Z35⟩,⟨Z909,(R (R Z4744 u12 12) u78 78),Z909,Z909⟩,⟨Z1639,(R Z5511 u106 106),Z1639,Z1639⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6870 u68 68),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3627,(R Z7693 u28 28),(R u71 Z327 71)⟩,⟨Z1123,(R Z4877 u12 12),Z1123,Z1123⟩,⟨Z1799,(R Z5762 u106 106),Z1799,Z1799⟩,⟨(R u116 Z2647 116),Z7009,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z518 u12 12),Z3854,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),(R Z4995 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1987 7),Z6506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2859 127),Z7140,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4278,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1443,Z5293,Z1443,Z1443⟩,⟨Z2204,(R Z6780 u68 68),Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7272,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R Z7526 u28 28),(R u65 Z71 65)⟩,⟨Z969,(R Z4791 u12 12),Z969,Z969⟩,⟨Z1659,Z5567,Z1659,Z1659⟩,⟨(R u111 Z2488 111),Z6895,(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u7 Z343 7),Z3668,(R Z7743 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z4929 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1833,(R Z5783 u106 106),Z1833,Z1833⟩,⟨(R u116 Z2703 116),(R Z7058 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z579,Z3939,Z579,Z579⟩,⟨Z1337,(R Z5024 u78 78),Z1337,Z1337⟩,⟨Z2036,(R Z6716 u68 68),Z2036,Z2036⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7173,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z803,(R Z4554 u106 106),Z803,Z803⟩,⟨(R Z1497 u125 125),(R Z5373 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 Z2234 111),(R Z6799 u68 68),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7310 u28 28),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3530,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4817 u12 12),Z1049,Z1049⟩,⟨(R u65 Z1704 65),Z5629,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6925,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3760,Z7787,(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z4949 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1893 u38 38),Z5823,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,Z7090,Z2761,Z2761⟩⟩,⟨⟨Z621,(R Z4030 u12 12),Z621,Z621⟩,⟨Z1375,(R Z5048 u78 78),Z1375,Z1375⟩,⟨(R u102 Z2070 102),(R Z6735 u68 68),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7207,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4584 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1565,Z5409,Z1565,Z1565⟩,⟨Z2274,(R Z6823 u68 68),Z2274,Z2274⟩,⟨Z3321,Z7379,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7440,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4702,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1600,(R Z5471 u106 106),Z1600,Z1600⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6851 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3593,(R Z7644 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4863 u12 12) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1767,Z5685,Z1767,Z1767⟩,⟨Z2629,Z6978,Z2629,Z2629⟩⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨(R u57 Z1239 57),(R Z4979 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z1962 102),(R Z6130 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2829,Z7122,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z707 7),(R Z4108 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),(R Z5272 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2131 u106 106),(R Z6759 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7251 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,Z7479,(R u1 Z39 1)⟩,⟨Z932,(R (R Z4748 u12 12) u78 78),Z932,Z932⟩,⟨Z1644,(R Z5544 u106 106),Z1644,Z1644⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z6880 u68 68),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3642,Z7708,(R u71 Z331 71)⟩,⟨Z1127,(R Z4886 u12 12),Z1127,Z1127⟩,⟨Z1815,(R Z5766 u106 106),Z1815,Z1815⟩,⟨Z2655,Z7021,Z2655,Z2655⟩⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,⟨Z1282,(R Z5000 u78 78),Z1282,Z1282⟩,⟨(R u71 Z2007 71),(R Z6550 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z7147,Z2864,Z2864⟩⟩,⟨⟨Z758,Z4342,Z758,Z758⟩,⟨(R (R Z1470 u30 30) u61 61),Z5337,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2216 111),(R Z6784 u68 68),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3120,Z7279,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,Z7541,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4796 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1672 1),(R Z5609 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z6902,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z364 71),Z3691,(R Z7749 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z4933 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1845,Z5792,Z1845,Z1845⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7069,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z588,(R (R Z3974 u12 12) u78 78),Z588,Z588⟩,⟨Z1341,(R Z5031 u78 78),Z1341,Z1341⟩,⟨(R Z2052 u38 38),(R Z6720 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2914,Z7188,Z2914,Z2914⟩⟩,⟨⟨(R Z807 u78 78),(R Z4560 u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u126 Z1533 126),(R Z5377 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2243,(R (R Z6808 u28 28) u68 68),Z2243,Z2243⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7325,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3546,(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z4829 u12 12),Z1056,Z1056⟩,⟨Z1715,Z5635,Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z6933,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,Z7802,(R u65 Z424 65)⟩,⟨Z1210,(R Z4957 u78 78),Z1210,Z1210⟩,⟨(R u102 Z1898 102),Z5835,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2769 u125 125),(R Z7097 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z641,(R Z4058 u78 78),Z641,Z641⟩,⟨Z1384,(R Z5198 u106 106),Z1384,Z1384⟩,⟨Z2074,(R Z6740 u68 68),Z2074,Z2074⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4596,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1580,(R Z5433 u106 106),Z1580,Z1580⟩,⟨Z2286,(R Z6830 u68 68),Z2286,Z2286⟩,⟨Z3327,Z7400,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,Z7407,(R u1 Z7 1)⟩,⟨Z864,Z4624,Z864,Z864⟩,⟨Z1585,Z5440,Z1585,Z1585⟩,⟨(R Z2292 u106 106),(R Z6835 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),Z3563,Z7612,(R Z269 u38 38)⟩,⟨Z1070,(R Z4836 u12 12),Z1070,Z1070⟩,⟨(R Z1734 u38 38),(R Z5667 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩⟩,⟨⟨Z436,Z3784,Z7822,Z436⟩,⟨(R u84 Z1219 84),(R Z4962 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z1905 102),(R Z5970 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7103,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4086 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1390,(R Z5225 u106 106),Z1390,Z1390⟩,⟨(R u57 Z2089 57),(R Z6747 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7227,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,Z7454,(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R (R Z4736 u12 12) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5478,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6859 u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3613,Z7667,(R u71 Z319 71)⟩,⟨Z1107,(R Z4869 u12 12),Z1107,Z1107⟩,⟨Z1782,(R Z5754 u106 106),Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R Z6992 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3829,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1250 57),(R Z4985 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6218,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z2847 u63 63),(R Z7129 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4213 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1434 84),Z5285,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2151,(R (R Z6769 u28 28) u68 68),Z2151,Z2151⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7258,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,Z7508,(R u1 Z44 1)⟩,⟨Z943,(R Z4775 u12 12),Z943,Z943⟩,⟨Z1652,Z5551,Z1652,Z1652⟩,⟨(R u46 Z2467 46),Z6888,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 Z336 7),Z3651,Z7723,(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z4901 u12 12),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1820,(R Z5772 u106 106),Z1820,Z1820⟩,⟨Z2665,Z7046,Z2665,Z2665⟩⟩,⟨⟨Z541,Z3868,Z541,Z541⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5016 u78 78) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6634,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2874,Z7154,Z2874,Z2874⟩⟩,⟨⟨(R Z783 u12 12),Z4423,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1481,Z5345,Z1481,Z1481⟩,⟨Z2224,(R Z6789 u68 68),Z2224,Z2224⟩,⟨(R u126 Z3208 126),(R Z7297 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3506,(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4805 u12 12),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u65 Z1692 65),(R Z5614 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z6907 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z387,Z3716,(R Z7758 u28 28),Z387⟩,⟨(R u71 Z1174 71),(R Z4940 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u116 Z1852 116),Z5799,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,Z7076,Z2735,Z2735⟩⟩,⟨⟨(R Z596 u68 68),(R Z4002 u12 12),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R Z1364 u28 28),(R Z5037 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u102 Z2058 102),(R Z6726 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2923 116),Z7195,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4568 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1547 u78 78),Z5385,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2250,(R Z6813 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3303 126),(R Z7355 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,Z7416,(R u1 Z15 1)⟩,⟨Z882,Z4642,Z882,Z882⟩,⟨Z1590,(R Z5464 u106 106),Z1590,Z1590⟩,⟨(R u46 Z2300 46),(R (R Z6842 u28 28) u68 68),(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u102 Z292 102),Z3570,Z7619,(R u102 Z292 102)⟩,⟨Z1075,(R Z4842 u12 12),Z1075,Z1075⟩,⟨(R u102 Z1739 102),Z5672,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6955,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z457,Z3801,Z457,Z457⟩,⟨Z1224,(R (R Z4969 u78 78) u106 106),Z1224,Z1224⟩,⟨Z1923,(R Z5998 u68 68),Z1923,Z1923⟩,⟨(R u126 Z2813 126),Z7110,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4092 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1421,Z5249,Z1421,Z1421⟩,⟨(R u57 Z2099 57),(R Z6751 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7238 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7463,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4741 u12 12) u78 78) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1635,Z5486,Z1635,Z1635⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6865 u68 68),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3617,(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨Z1116,(R Z4873 u12 12),Z1116,Z1116⟩,⟨Z1790,(R Z5758 u106 106),Z1790,Z1790⟩,⟨(R u116 Z2643 116),(R Z6997 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z514 u12 12),Z3835,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z4992 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨(R u127 Z2853 127),(R Z7133 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4244,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u84 Z1438 84),Z5289,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2191,(R Z6774 u68 68),Z2191,Z2191⟩,⟨Z3071,Z7267,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,(R Z7522 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z4787 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1656,Z5563,Z1656,Z1656⟩,⟨(R u111 Z2485 111),Z6892,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u7 Z340 7),Z3661,(R Z7736 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z4925 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1827,(R Z5779 u106 106),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7052,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z573,Z3915,Z573,Z573⟩,⟨Z1328,(R Z5021 u78 78),Z1328,Z1328⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6713 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7163,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z794,Z4462,Z794,Z794⟩,⟨Z1490,(R Z5353 u106 106),Z1490,Z1490⟩,⟨Z2230,(R (R Z6796 u28 28) u68 68),Z2230,Z2230⟩,⟨(R u127 Z3244 127),Z7302,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3522,Z7584,(R (R Z165 u12 12) u20 20)⟩,⟨Z1032,(R Z4811 u12 12),Z1032,Z1032⟩,⟨(R u65 Z1700 65),Z5622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z6916,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3735,Z7776,(R u1 Z398 1)⟩,⟨Z1196,(R Z4945 u78 78),Z1196,Z1196⟩,⟨(R Z1866 u68 68),Z5819,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2749,(R Z7085 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z609,(R Z4018 u12 12),Z609,Z609⟩,⟨Z1370,(R Z5043 u78 78),Z1370,Z1370⟩,⟨(R u102 Z2067 102),(R Z6732 u68 68),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2945 57),Z7203,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4579 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1556,Z5395,Z1556,Z1556⟩,⟨Z2259,(R (R Z6819 u28 28) u68 68),Z2259,Z2259⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7436,(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4666,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1595 127),(R Z5468 u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2334 111),(R Z6848 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u7 Z306 7),Z3579,Z7636,(R u7 Z306 7)⟩,⟨Z1082,(R (R Z4860 u12 12) u106 106),Z1082,Z1082⟩,⟨(R u102 Z1757 102),Z5677,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2611,Z6967,Z2611,Z2611⟩⟩,⟨⟨(R Z462 u12 12),Z3809,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1228,(R Z4973 u78 78),Z1228,Z1228⟩,⟨(R u102 Z1956 102),(R Z6014 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2825,(R Z7118 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u46 Z665 46),(R Z4100 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1426,(R Z5269 u106 106),Z1426,Z1426⟩,⟨(R u121 Z2125 121),(R Z6756 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7244,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3425,Z7469,(R u1 Z36 1)⟩,⟨Z915,(R (R Z4745 u12 12) u78 78),Z915,Z915⟩,⟨Z1640,(R Z5522 u106 106),Z1640,Z1640⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z6873 u68 68),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3632,Z7698,(R u71 Z328 71)⟩,⟨Z1124,(R Z4883 u12 12),Z1124,Z1124⟩,⟨Z1805,(R Z5763 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2649 116),Z7012,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z4997 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1990 7),Z6518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2860 127),Z7141,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨Z2209,(R Z6781 u68 68),Z2209,Z2209⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7273,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3491,(R Z7527 u28 28),(R Z87 u68 68)⟩,⟨(R u84 Z997 84),(R Z4793 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1663 1),(R Z5588 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2489 111),Z6896,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u7 Z344 7),Z3670,(R Z7744 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4930 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1836,(R Z5784 u106 106),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7061,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z582,Z3947,Z582,Z582⟩,⟨Z1338,(R Z5026 u78 78),Z1338,Z1338⟩,⟨Z2047,(R Z6717 u68 68),Z2047,Z2047⟩,⟨(R u116 Z2909 116),Z7179,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z804,(R Z4556 u106 106),Z804,Z804⟩,⟨(R Z1498 u125 125),(R Z5374 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2235,(R Z6800 u68 68),Z2235,Z2235⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7313,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3531,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z4820 u12 12),Z1051,Z1051⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6927,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3762,Z7797,(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z4952 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1894 u38 38),Z5826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z7091,Z2764,Z2764⟩⟩,⟨⟨Z625,(R Z4034 u12 12),Z625,Z625⟩,⟨Z1376,(R Z5049 u78 78),Z1376,Z1376⟩,⟨(R u102 Z2071 102),(R Z6737 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2949 121),Z7208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4590,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨Z2275,(R Z6824 u68 68),Z2275,Z2275⟩,⟨Z3323,Z7388,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7445 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4712,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1606,Z5473,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6852 u68 68),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3594,(R Z7645 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4864 u12 12) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1768,Z5689,Z1768,Z1768⟩,⟨Z2630,(R Z6982 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R Z487 u78 78),Z3825,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4981 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z1963 102),Z6138,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2831,Z7123,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z710 7),(R Z4114 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1430,(R Z5273 u106 106),Z1430,Z1430⟩,⟨(R u46 Z2141 46),(R Z6760 u68 68),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3047 121),(R Z7252 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4749 u12 12) u78 78),Z935,Z935⟩,⟨Z1646,(R Z5545 u106 106),Z1646,Z1646⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6884,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3644,Z7712,(R u71 Z332 71)⟩,⟨Z1128,(R Z4887 u12 12),Z1128,Z1128⟩,⟨Z1816,(R Z5768 u106 106),Z1816,Z1816⟩,⟨Z2656,Z7027,Z2656,Z2656⟩⟩,⟨⟨Z526,Z3862,Z526,Z526⟩,⟨Z1288,(R (R Z5012 u78 78) u106 106),Z1288,Z1288⟩,⟨(R u71 Z2010 71),(R Z6554 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2865 127),Z7148,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z761,(R Z4382 u106 106),Z761,Z761⟩,⟨(R (R Z1472 u30 30) u61 61),Z5340,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2219,(R Z6785 u68 68),Z2219,Z2219⟩,⟨(R u126 Z3201 126),Z7283,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,Z7547,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4797 u12 12),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u1 Z1674 1),(R Z5610 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2499,Z6903,Z2499,Z2499⟩⟩,⟨⟨(R u71 Z368 71),Z3696,(R Z7750 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z4934 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1846,Z5794,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7070,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z591,(R Z3982 u12 12),Z591,Z591⟩,⟨Z1355,(R Z5032 u78 78),Z1355,Z1355⟩,⟨(R Z2053 u38 38),(R (R Z6721 u28 28) u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2916 116),Z7189,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z808 u78 78),(R Z4561 u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u126 Z1535 126),(R Z5378 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2244,(R Z6809 u68 68),Z2244,Z2244⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7327,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3547,Z7598,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z4832 u12 12),Z1058,Z1058⟩,⟨Z1720,(R Z5663 u106 106),Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z6935,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,Z7804,(R u65 Z427 65)⟩,⟨Z1212,(R Z4958 u78 78),Z1212,Z1212⟩,⟨(R u102 Z1899 102),Z5850,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2770 u125 125),Z7099,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z644,(R Z4065 u78 78),Z644,Z644⟩,⟨Z1386,Z5203,Z1386,Z1386⟩,⟨Z2076,(R Z6741 u68 68),Z2076,Z2076⟩,⟨(R u121 Z2956 121),Z7219,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1581,Z5434,Z1581,Z1581⟩,⟨Z2287,(R Z6831 u68 68),Z2287,Z2287⟩,⟨Z3333,Z7402,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36177 ok36177)
