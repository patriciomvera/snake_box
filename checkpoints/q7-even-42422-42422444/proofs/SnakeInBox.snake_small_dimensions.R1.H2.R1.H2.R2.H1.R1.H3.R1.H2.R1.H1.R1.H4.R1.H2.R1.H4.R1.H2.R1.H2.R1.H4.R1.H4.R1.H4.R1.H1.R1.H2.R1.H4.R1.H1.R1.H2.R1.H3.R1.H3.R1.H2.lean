import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227925) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 1035944471588290644) (lf 14966595743) (lf 14966595743)) (node (lf 17181311136) (lf 8265096208204882935862) (lf 17181311136) (lf 17181311136)) (node (lf 123710025162959) (lf 8191327221019652587528) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 352267) (lf 3342667) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 6715425576528734748700) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874094915720) (lf 1035940071327088716) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407277777063) (lf 8191075026037589147668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7527082324569524437036) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 1117024657037197412) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 7969759136447480545306) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942551) (lf 98965106933812) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 7527109350565335220276) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 1103503968992739416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 7969849215037097885734) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1138823) (lf 3211553) (lf 1138823) (lf 1138823)) (node (lf 123705863954589) (lf 1080981567373705302) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021381) (lf 8486511180285328752694) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944727638820388896) (lf 8559955859918876213260) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288637449) (lf 8264961085922410414108) (lf 3288637449) (lf 3288637449)) (node (lf 44535388872717) (lf 8855401042256591503444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8560009908611962896406) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1103489670241091596) (lf 5839151123) (lf 5839151123)) (node (lf 132507057660081) (lf 8560262112390119358490) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590957989897410068490) (lf 918834388870463542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991285) (lf 9150503893848021368884) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 7674521149379438624776) (lf 14564384981) (lf 14564384981)) (node (lf 958525) (lf 8781541985277836836906) (lf 958525) (lf 958525)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 1080987064931844192) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8486457139288823463994) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913024035) (lf 6051252709085342334988) (lf 6913024035) (lf 6913024035))) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 918820092602056732) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 16040878283) (lf 8560145016600784257046) (lf 16040878283) (lf 16040878283))) (node (node (lf 10182836931262867980292) (lf 963856091493089308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 9150503889449974857772) (lf 3959840803) (lf 3959840803)) (node (lf 121510330785989) (lf 1103500666699710496) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 8781559994178788212768) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 1035927976698888203) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466155389082) (lf 1035926877187555380) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 8191075019440519381000) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014103650366) (lf 8560262132181328658494) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1117019160754192486) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382921) (lf 1116994970223149114) (lf 14027382921) (lf 14027382921)) (node (lf 107598678076773038304034852) (lf 7674737324360576057356) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 9150548916650155622428) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1035951066443415642) (lf 14966972619) (lf 14966972619)) (node (lf 1974509) (lf 7010483408616565243930) (lf 1974509) (lf 1974509))) (node (node (lf 47832447049751) (lf 1035922479140667403) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557072917) (lf 8855446056262632734764) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 999895882152001584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 7969849213937586257956) (lf 2040053) (lf 2040053))) (node (node (lf 990878240020267148) (lf 112159514902604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 837769592289312822) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241755165) (lf 8191102041038283653128) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 8560289158177139441734) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 1117009263874179083) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 9150539923744552026166) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 5903624713299868942348) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1400971) (lf 3178833) (lf 1400971) (lf 1400971)) (node (lf 1035927981531652230) (lf 7896017197248293535772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 8855446073854818779212) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 8560145015501272629268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 3375485) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 8264952087519248678956) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 1103472077786349576) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 7969786158045244817434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563844233) (lf 98962757812235) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322663) (lf 8264979113515059462196) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028512710705334) (lf 8191246172719034187814) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 1117010364661170262) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 1080963973644058678) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 7453160222693544607756) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6346382602072256233604) (lf 3342681) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7046733833) (lf 9150404801462079504412) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939109294114897932) (lf 1035944469373599828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 7010501420816051503126) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 126452897726475) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 7822257251347178405932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 1103509461450686476) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014928) (lf 6494001599448057430048) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 711654513434574986) (lf 963870385144250422) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638710399003) (lf 954862083760619572) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777879) (lf 8781325793804024987656) (lf 1777879) (lf 1777879)) (node (lf 1711431637323710524) (lf 8560145030894435418160) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 1117015862219309152) (lf 15235063971) (lf 15235063971)) (node (lf 14430101703) (lf 8265105217603160948794) (lf 14430101703) (lf 14430101703)) (node (lf 15504007331) (lf 6125057699778824273932) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 3391845) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 7896161312436369653788) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 1117010363385856086) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248842) (lf 8191246163922941165590) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 117110136283283) (lf 1035913685262712860) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 8486457131592242069548) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 1103473179177041956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023651) (lf 8781623044573571514400) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516679) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 8486511179185817124916) (lf 4094124077) (lf 4094124077)) (node (lf 12765561280206010400794) (lf 6493992579054663139336) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952545) (lf 7969903274725300846660) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 6641602571436743295004) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638077637) (lf 954875277229064268) (lf 15638077637) (lf 15638077637)) (node (lf 57731273252903) (lf 8560226075896518934540) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 1116978477548650524) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 131948912345178) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 8781370839695903424538) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044239291965446) (lf 1116987273641295883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566751396) (lf 9150620983040286703660) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748119) (lf 1103496271069052996) (lf 119311441748119) (lf 119311441748119)) (node (lf 991351) (lf 8560172045895129923620) (lf 991351) (lf 991351))) (node (node (lf 2214846487) (lf 1117004865827602439) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 8855274924974350483510) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 7969786148149640167432) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 8560262138778398425162) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 53328528793629) (lf 1008923973335646294) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932933) (lf 3342673) (lf 42333143932933) (lf 42333143932933)) (node (lf 2617548809) (lf 8486313007608072929308) (lf 2617548809) (lf 2617548809)) (node (lf 13758980291) (lf 1117004865827799116) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 5903651740395191353366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 9150395803058917769260) (lf 12819243183) (lf 12819243183)) (node (lf 16174948497) (lf 1103490769484300296) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695761) (lf 8191246166121964421146) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118757994446996) (lf 1035926879670681652) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 9150422829054728552500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 6124985639985762959368) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 8560262118987189125158) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 136347495645191) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 9150666024534118629430) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005126304) (lf 6125012663782550487052) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046286980775231620) (lf 3473755) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 860169) (lf 8264979100320919928860) (lf 860169) (lf 860169)) (node (lf 121510062301325) (lf 8486511196778003169364) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161893) (lf 7969741119849947774998) (lf 7584161893) (lf 7584161893))) (node (node (lf 7748434236364146507923) (lf 774704907143184412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8486340038001930223660) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 1044917584774627350) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 8560081971703559094304) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 1008906378532012039) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051498) (lf 963869282344288308) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272277) (lf 7305604282303086018568) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 8781541988576371720240) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 136347495727111) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 9150548933142830039098) (lf 127008023109831) (lf 127008023109831)) (node (lf 55531981545509) (lf 8560027917512914272268) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 8191291199919214952470) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12147925125) (lf 1116978478555529244) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 963864884968865836) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1103492970386636836) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7231871364596804927524) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 963872583899070522) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094009373) (lf 1080962874132430900) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 8560027915313891016712) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 8781623064364780814404) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 8855392030659290234956) (lf 15637979273) (lf 15637979273)) (node (lf 108203214782563847118798886) (lf 6051225691885624573972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731785) (lf 3391859) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 9150593952646429409308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 1035951066443448416) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 7010501423015074758682) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282224791) (lf 837768495797583924) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 7822239241346715402292) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1103509465343000646) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 8781623046772594769956) (lf 974951) (lf 974951))) (node (node (lf 4228112411) (lf 963886877550231636) (lf 4228112411) (lf 4228112411)) (node (lf 12819243169) (lf 918834385582129206) (lf 12819243169) (lf 12819243169)) (node (lf 1826911) (lf 7453376393276635529224) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8560289168072744091736) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 1297089471455674384) (lf 117657073123414) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235375299) (lf 1035927976699183158) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 319497) (lf 7527091322972686172188) (lf 319497) (lf 319497)) (node (lf 51132727140427) (lf 963886874530332756) (lf 51132727140427) (lf 51132727140427)) (node (lf 8781695141208057757862) (lf 8191048005539336503318) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 7896026213243641315372) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 999873891919446024) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 8191291202118238208026) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 1116991672963498036) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297302) (lf 6051207670890045292552) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284712) (lf 7305793452179133595690) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 1843361) (lf 123154631262304) (lf 1843361) (lf 1843361)) (node (lf 12027664488512300269574) (lf 9150503897146556252218) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 7231817308207136849932) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 9150422815860589019164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1080980466318475348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 8560054944608236683286) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004465157) (lf 819740903416971292) (lf 29139004465157) (lf 29139004465157)) (node (lf 1080961229026328720) (lf 918828888023990316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 936833392740794394) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7969876233336327274528) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 100062269456391) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8855401024664405458996) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 6051252706886319079432) (lf 16711950553) (lf 16711950553)) (node (lf 7449862207) (lf 8560262124484747264048) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 13221601413) (lf 13221601413)) (node (lf 3557138469) (lf 1080990361923141643) (lf 3557138469) (lf 3557138469)) (node (lf 15637995717) (lf 8486511182484352008250) (lf 15637995717) (lf 15637995717)) (node (lf 107598678076773038304280644) (lf 7305676342096147333132) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 8265105201110486532124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 8855473100950141190230) (lf 14027448519) (lf 14027448519)) (node (lf 7584194605) (lf 8560289131788860375062) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136283269) (lf 819749699509993516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 1080958476085837868) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1103489671985922086) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 8560036937906308562980) (lf 991349) (lf 991349))) (node (node (lf 121506572181645) (lf 1116994971229945914) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 9150666023434607001652) (lf 4228341807) (lf 4228341807)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 8560226107782356140102) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 88859811120685952352403462) (lf 774704904525938716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143113) (lf 8486466156383682871372) (lf 15638143113) (lf 15638143113)) (node (lf 128108608643271) (lf 6051252713483388846100) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 9150620974244193681436) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 9150621011627589025888) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 8191102050933888303130) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805764245) (lf 954862086109429812) (lf 10805764245) (lf 10805764245)) (node (lf 4228309015) (lf 819754094939258932) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 999913474338046032) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 7674638259462424887334) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 1008922873824018516) (lf 6375858207) (lf 6375858207)) (node (lf 12752126112) (lf 8855355989767643299894) (lf 12752126112) (lf 12752126112)) (node (lf 6510338127) (lf 8560181037701221892104) (lf 6510338127) (lf 6510338127)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 954863183272247350) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 8560289124092278980616) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 614411) (lf 3391821) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 6862999529118679597084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874766020744) (lf 1117004865827717196) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 135805324288167) (lf 8191102047635353419796) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 7822230229749414133804) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 9150666050922397696102) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 8781415875692177211418) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860617) (lf 98965375369268) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 7822257255745224917044) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1103509466550960216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 8191210143922015158310) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 1319071) (lf 1080981567642140758) (lf 1319071) (lf 1319071)) (node (lf 11953940561512599404548) (lf 8855446061760190873654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025212113) (lf 8781316788803793485836) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046832165) (lf 819740900799725596) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947140) (lf 9150548947436481200212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243941) (lf 8781370837496880168982) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 7583703087) (lf 8855256905078282829868) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 936825696159399948) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 8781623041275036631066) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 102815008792731) (lf 954863185621057590) (lf 102815008792731) (lf 102815008792731)) (node (lf 171531867439156) (lf 7896161325630509187124) (lf 171531867439156) (lf 171531867439156)) (node (lf 136904298930391) (lf 7969669054559328321544) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 7969930282029413957674) (lf 893021) (lf 893021)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1080987065200279648) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 8855392020763685584954) (lf 13893165251) (lf 13893165251)) (node (lf 13060754226330580041762) (lf 6125039685380314759180) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 647199) (lf 3539297) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8486421093999130017820) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 117654455795798) (lf 5436465227) (lf 5436465227)) (node (lf 16040878251) (lf 7453367393773962166294) (lf 16040878251) (lf 16040878251))) (node (node (lf 10537312403) (lf 1008892087498440732) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 7896161321232462676012) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 999887086058979360) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 8560226086891635212320) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 1035927979182309430) (lf 51129505521677) (lf 51129505521677)) (node (lf 102816283967642) (lf 1080962874132348980) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765570287955625001034) (lf 8560009900915381501960) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018097) (lf 8781623061066245931070) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 1117024658043895920) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143175) (lf 9150620990736868098106) (lf 15638143175) (lf 15638143175)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 1008892084881145884) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1080987063388209242) (lf 16040714443) (lf 16040714443)) (node (lf 1941709) (lf 7231844337501482516506) (lf 1941709) (lf 1941709))) (node (node (lf 10256632915856606773254) (lf 1035922481624170540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33538661720085) (lf 9150593961442522431532) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 1071953476190060592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007253) (lf 8191210142822503530532) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489035404) (lf 112159514984524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325111) (lf 8264979114614571089974) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 8781695123058330501190) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 1117009265149542484) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 8265105215404137693238) (lf 6644359235) (lf 6644359235)) (node (lf 123160269275294) (lf 6051198665889813790732) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1663115) (lf 3211601) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 810733700873879580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 9150593979034708475980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 8191237155624174780436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 810742497637990444) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 1103475376321282056) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 8560081968405024210970) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563942537) (lf 98965375451188) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322647) (lf 837768493448773684) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8781541983078813581350) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1335435) (lf 1335435)) (node (lf 1319069) (lf 123154631229530) (lf 1319069) (lf 1319069)) (node (lf 14295867589) (lf 1116992771199893558) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 7674521151578461880332) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7526974222789667537028) (lf 3359067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401417) (lf 7527109337371195686940) (lf 401417) (lf 401417)) (node (lf 114912724082885) (lf 1080980466318393428) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161895) (lf 7231862349700968775702) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161207443) (lf 136348502523915) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 7896044227642150830124) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 936830094205911060) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 8191102054232423186464) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 837756402579759242) (lf 100061598367751) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 33539064422427) (lf 8486457135990288580660) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 6051225685288554807304) (lf 16711885015) (lf 16711885015)) (node (lf 2105589) (lf 7674737344151785357360) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 126450683117579) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 963872581550260282) (lf 15503843527) (lf 15503843527)) (node (lf 1859779) (lf 7231862344203410636812) (lf 1859779) (lf 1859779))) (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 954848888949997596) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 1008923970986836054) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248810) (lf 8560181045397803286550) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10537312389) (lf 1035913683047514123) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 9150539918246993887276) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1103486373316771876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023635) (lf 6272640672762163413028) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663780156267462668) (lf 1116992772206690358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124061) (lf 8855446060660679245876) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 7010501413119470108680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105585) (lf 8191291225207982391364) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1122439) (lf 3309887) (lf 1122439) (lf 1122439)) (node (lf 98967120789636) (lf 6715389547731715719196) (lf 98967120789636) (lf 98967120789636)) (node (lf 14027366537) (lf 8265096220299510841420) (lf 14027366537) (lf 14027366537)) (node (lf 61029808365639) (lf 8560262104693537964044) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 1008892085149630492) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 136347495727194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 6125057707475405668378) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 1116987274916986924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751380) (lf 9150666019036560490540) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 1103509465208782916) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 8191291207615796346916) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 1117004866834595916) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 9150422830154240180278) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8191147077034557440008) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 8781623067663315697738) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 1008923970718318603) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 9150548930943806783542) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 401447) (lf 8855247889082935050268) (lf 401447) (lf 401447)) (node (lf 927853687049044106) (lf 8855473095452583051340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805189808295) (lf 6051225692985136201750) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 6863008545114027376684) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 1103492968507588616) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 8560181047596826542106) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118757323341960) (lf 1116991671687872519) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 7822338320538517733428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 8191020976244990836744) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 8560289140584953397286) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 136348502523994) (lf 15100813469) (lf 15100813469)) (node (lf 954875284410613892) (lf 7896125300132025040954) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445746397715736690848) (lf 6272586616372495335436) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 139275) (lf 3490139) (lf 139275) (lf 139275)) (node (lf 10920940892388130586632) (lf 837755299309240348) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 121509793800333) (lf 8855446078252865290324) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121032805) (lf 8191102048734865047574) (lf 8121032805) (lf 8121032805))) (node (node (lf 1220629) (lf 810733703893778460) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 8855274919476792344620) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1103509462121775126) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818463007429755056) (lf 8781442900588476366880) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 18143888236565) (lf 1008906381149601846) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455804051482) (lf 8265105214304626065460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 7969930285327948841008) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 136348502524004) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 1035930175722438714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430971973) (lf 7969741114352389636108) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1302667) (lf 3359079) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 8855392004271011168284) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1035945568885309526) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 8560226081394077073430) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 1116978477548142603) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 8486466138791496826924) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 1103496268921569316) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 7674593222366639472676) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1008908580441292858) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658617006051033448476) (lf 1116991671688265780) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241869901) (lf 6272640657369000624136) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 7674755370644922777670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 7895981168451274506268) (lf 3691372583) (lf 3691372583)) (node (lf 15638143185) (lf 9150539935839179931724) (lf 15638143185) (lf 15638143185)) (node (lf 108203214755541699262988326) (lf 6125012668180596998164) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1080949679992897564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 1080987063388242016) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 7231862351899992031258) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429708439) (lf 837768496066019380) (lf 14429708439) (lf 14429708439)) (node (lf 4228309043) (lf 7896026217641687826484) (lf 4228309043) (lf 4228309043)) (node (lf 122609976631495) (lf 1103496271471706186) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 8560289139485441769508) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 963886877818667092) (lf 6375596059) (lf 6375596059)) (node (lf 17248542897) (lf 8265060179407863906358) (lf 17248542897) (lf 17248542897)) (node (lf 53332690034775) (lf 7674737322161552801800) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 1297089471455658000) (lf 1035945571099918422) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8338874188302428700867) (lf 1080963973643976758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 7674512144379207122956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017453136398098442) (lf 3490133) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 860199) (lf 7822239228152575868956) (lf 860199) (lf 860199)) (node (lf 59928820162635) (lf 8265105231896812109908) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076843046387410583718) (lf 8559982887014198624278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 819749696221659180) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103509461182251016) (lf 6107603027) (lf 6107603027)) (node (lf 13577312604388730732592) (lf 8560226083593100328986) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 837769595309211702) (lf 50031738724379) (lf 50031738724379)) (node (lf 450613) (lf 918833286741590068) (lf 450613) (lf 450613)) (node (lf 123709622509781) (lf 6124994647185017716744) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315284696) (lf 7674737340853250474026) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 15100813457) (lf 1035951068658057312) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 7896161328929044070458) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778806339) (lf 7969687071156861091852) (lf 6778806339) (lf 6778806339))) (node (node (lf 253963) (lf 3408225) (lf 253963) (lf 253963)) (node (lf 10994466657705893576714) (lf 7822338307344378200092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 1117009263874310228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712081641) (lf 8560081966206000955414) (lf 16712081641) (lf 16712081641))) (node (node (lf 46731190509573) (lf 918820094950866972) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 999883787524096026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 8191237162221244547104) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 100062269456395) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843417) (lf 6125039683181291503624) (lf 1843417) (lf 1843417)) (node (lf 210014640652382) (lf 8781623053369664536624) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 6778363941) (lf 1080990363735162982) (lf 6778363941) (lf 6778363941)) (node (lf 13356277897) (lf 8855446063959214129210) (lf 13356277897) (lf 13356277897)) (node (lf 107598678076773038304280612) (lf 7305703363693911605260) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433735) (lf 3244399) (lf 1433735) (lf 1433735)) (node (lf 90673421184014633310388236) (lf 963856088875843612) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966989007) (lf 9150621006130030886998) (lf 14966989007) (lf 14966989007)) (node (lf 7315693645) (lf 8781695096670051434518) (lf 7315693645) (lf 7315693645))) (node (node (lf 7822230220957683957892) (lf 837764098019508268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187605) (lf 1116987273641672748) (lf 3557187605) (lf 3557187605)) (node (lf 47834326425623) (lf 1044926380867649574) (lf 47834326425623) (lf 47834326425623)) (node (lf 958565) (lf 7010528450110397169700) (lf 958565) (lf 958565))) (node (node (lf 720662262378037388) (lf 1116994970222805003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341791) (lf 7527109351664846848054) (lf 4228341791) (lf 4228341791)) (node (lf 6510321693) (lf 7453232278088559411208) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 8781587036667273412678) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 100617059360931) (lf 8486276978811053899804) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874766020804) (lf 9150548943038434689100) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108608643239) (lf 6125039689778361270292) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 9150666010240467468316) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078755344) (lf 9150666047623862812768) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 8560036932408750424090) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659209) (lf 954862086377865268) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 8486322028001467220020) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 1103503968455868496) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 1008922874092453972) (lf 10805829787) (lf 10805829787)) (node (lf 17181425840) (lf 9150503894947532996662) (lf 17181425840) (lf 17181425840)) (node (lf 6510338079) (lf 8781541966586139164680) (lf 6510338079) (lf 6510338079)) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 1080980468130512980) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 8486457137089800208438) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 5534689831825006821388) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1155211) (lf 3457357) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 7527082315773431414812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766004360) (lf 1008918473428697164) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 128108608413863) (lf 8560036929110215540756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 7896017206044386557996) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 1103458883646619656) (lf 15101206733) (lf 15101206733)) (node (lf 1080995317645164718) (lf 7305703371390492999706) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805747849) (lf 1008905281637974068) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 7896044232040197341236) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1103509466953613406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 8560145025396877279270) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 1117010364392734806) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 9150593966940080570422) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179345) (lf 5682272791614206427148) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479093893) (lf 3490135) (lf 112710479093893) (lf 112710479093893)) (node (lf 303113) (lf 8486322014807327686684) (lf 303113) (lf 303113)) (node (lf 100344827939109294114947084) (lf 1008922871206723668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500755045) (lf 6125057705276382412822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 100064886702087) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 9150404810258172526636) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 1103500665357533196) (lf 14295916739) (lf 14295916739)) (node (lf 132506789224625) (lf 6125057710773940551712) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102814874558611) (lf 954863185889493046) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 954862083089530932) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 8191029983444245594120) (lf 15101272279) (lf 15101272279)) (node (lf 892989) (lf 8560262121186212380714) (lf 892989) (lf 892989)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 14430036163) (lf 9150539925943575281722) (lf 14430036163) (lf 14430036163)) (node (lf 1892579) (lf 7010483400919983849484) (lf 1892579) (lf 1892579))) (node (node (lf 647215) (lf 3228003) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 8855355975473992138780) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1035945568885227606) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 7674728322658879438870) (lf 16040681643) (lf 16040681643))) (node (node (lf 12147925139) (lf 1008892087766876188) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1103503965234642976) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 8781587015776552484896) (lf 2007251) (lf 2007251))) (node (node (lf 85837127537679366701088780) (lf 1080963975187660854) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 855786745484361882) (lf 1116991671688183860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765570287955625000986) (lf 6125057697579801018376) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 7674737355146901635140) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 188423) (lf 3195197) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 1117024657037197323) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253833) (lf 9150666026733141884986) (lf 14564253833) (lf 14564253833)) (node (lf 61029942616135) (lf 8781541968785162420236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 3408241) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 85768618590236) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1117015860944044122) (lf 14966972615) (lf 14966972615)) (node (lf 1941677) (lf 7969714100451206758426) (lf 1941677) (lf 1941677))) (node (node (lf 10256777031044682629126) (lf 1116987273641295879) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93091568025196665124454420) (lf 1080958476085919788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1103490773510832196) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 8560145024297365651492) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 1035940071326973963) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 837769592960401462) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 8781397851398063046664) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 8560226109981379395658) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326231) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 117656804606038) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 963870382527004726) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 6124985642184786214924) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 3288653861) (lf 8264952078723155656732) (lf 3288653861) (lf 3288653861)) (node (lf 12175256455500754599946) (lf 1035940071327170636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 7674755343157132083220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 8486313016404165951532) (lf 11879702699) (lf 11879702699)) (node (lf 16175079633) (lf 1103486371437723656) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 8781532969282489057306) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87970997764232) (lf 1035926879402246196) (lf 87970997764232) (lf 87970997764232)) (node (lf 135801968320663) (lf 8486340042399976734772) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 7305541231908302716936) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147497) (lf 8560226090190170095654) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1597579) (lf 1597579)) (node (lf 15100813469) (lf 9328951386) (lf 15100813469) (lf 15100813469)) (node (lf 13758931077) (lf 8855473083357955145782) (lf 13758931077) (lf 13758931077)) (node (lf 8302034753247350751392) (lf 8559964867118130970636) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 860209) (lf 7822257242551085383708) (lf 860209) (lf 860209)) (node (lf 114912724082829) (lf 1117009263874228308) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032807) (lf 8560027923010472411158) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013756563) (lf 774704900767711239) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 8264979109117012951084) (lf 132503030849709) (lf 132503030849709)) (node (lf 963886882651390098) (lf 1103473178237517846) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8892402629997261095088) (lf 8560036935707285307424) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 837755303000948874) (lf 100064618561590) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576115739) (lf 8855392017465150701620) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 6125012661583527231496) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 7969885249331675054128) (lf 2105581) (lf 2105581)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 126453166162020) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 8486466146488078221370) (lf 15503909063) (lf 15503909063)) (node (lf 1859747) (lf 7969732107153134878732) (lf 1859747) (lf 1859747))) (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 8265096193911231774748) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 8486511197877514797142) (lf 6375989323) (lf 6375989323)) (node (lf 130857723052202) (lf 7674755344256643710998) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12147990677) (lf 1035913685531148316) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 963864884297777196) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1103489671851704356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736230924) (lf 1116992771199516683) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074925) (lf 9150593965840568942644) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 8781587035567761784900) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 810742502000967812) (lf 6862963500321660567580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143173) (lf 954875277900152908) (lf 15638143173) (lf 15638143173)) (node (lf 61029808136231) (lf 8781623033578455236620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 8486511165991677591580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1117019159478976602) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6272631660065350516762) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 819754097288069172) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 6863008549512073887796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 999907976779907142) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 8191327236412815376420) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 1117004865827602443) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 7822338321638029361206) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 8560081958509419560968) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560289160376162697290) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638056464) (lf 1008923973604081750) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624729795) (lf 1008906378532306998) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288653833) (lf 9150395794262824747036) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 9150621000632472748108) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 7527091331768779194412) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 1103496267042521096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 8781541976481743814682) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118757994446984) (lf 1116991672695062580) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 7896125296833490157620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346977364) (lf 8559955857719852957704) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775456473) (lf 8781650069469870669862) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319057) (lf 136347495645195) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 6493947545257412608012) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 253969) (lf 3539291) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 8486340029205837201436) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 9150593983432754987092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121098345) (lf 8560036930209727168534) (lf 8121098345) (lf 8121098345))) (node (node (lf 46731190509587) (lf 810733704162213916) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833297) (lf 9150422824656682041388) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076821) (lf 1103472078994309146) (lf 51133264076821) (lf 51133264076821)) (node (lf 974947) (lf 8560145022098342395936) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1008906378532012043) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455803985946) (lf 963869283015376948) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1777877) (lf 8191047997842755108872) (lf 1777877) (lf 1777877)) (node (lf 1941725) (lf 8560226095687728234544) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 136347495727115) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382981) (lf 1116994970223067194) (lf 14027382981) (lf 14027382981)) (node (lf 59930430971941) (lf 8191102043237306908684) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1433739) (lf 3408231) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1080981565830103126) (lf 7449862223) (lf 7449862223)) (node (lf 7584194661) (lf 8191327228716233981974) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295670933) (lf 1116978478823964700) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 8855401020266358947884) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103512761596231716) (lf 52232775721031) (lf 52232775721031)) (node (lf 1108019663920054450) (lf 7969741127546529169444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 121506572230805) (lf 1035930175722176523) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 8855473082258443518004) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 6494001586253917896712) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 8560199086184591867974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6912598055) (lf 774704903854850076) (lf 6912598055) (lf 6912598055)) (node (lf 14564335753) (lf 8265105227498765598796) (lf 14564335753) (lf 14564335753)) (node (lf 108203214782563847118569510) (lf 7010456383720266088468) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5435957257) (lf 3473779) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 1116978477548732444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 1117015860944076896) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503521126143398363182) (lf 8560027925209495666714) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429905047) (lf 918833289358835764) (lf 14429905047) (lf 14429905047)) (node (lf 3691405335) (lf 819754094268170292) (lf 3691405335) (lf 3691405335)) (node (lf 122609976631447) (lf 999910175803162698) (lf 122609976631447) (lf 122609976631447)) (node (lf 974903) (lf 8560054953404329705510) (lf 974903) (lf 974903))) (node (node (lf 4228112407) (lf 116554273030151) (lf 4228112407) (lf 4228112407)) (node (lf 17248542881) (lf 918834386253217846) (lf 17248542881) (lf 17248542881)) (node (lf 6510338139) (lf 7969885227341442498568) (lf 6510338139) (lf 6510338139)) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 1035945568885194763) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 1116992771199811638) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 7969660049559096819724) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046750217) (lf 7896026204447548293148) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921869) (lf 963886875201421396) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 8781343815899115896854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1103512759717183496) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 8781587012478017601562) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 837769595577647158) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623157) (lf 8486421107193269551156) (lf 8120623157) (lf 8120623157)) (node (lf 14564384981) (lf 6493929528659879837704) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521933528) (lf 7969885246033140170794) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 1035951066443415563) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 8265096210403906191418) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778806307) (lf 8191048000041778364428) (lf 6778806307) (lf 6778806307))) (node (node (lf 385035) (lf 3440993) (lf 385035) (lf 385035)) (node (lf 10994520702001000833034) (lf 7896125283639350624284) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 8855473099850629562452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355549880550) (lf 7969849206241004863510) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 46732801187861) (lf 918820095219302428) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 918828888695078956) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1103509462390210586) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 8560181050895361425440) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 100064887078966) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 1008905279020679220) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950553) (lf 6493974564656153624584) (lf 16711950553) (lf 16711950553)) (node (lf 210014640652350) (lf 8560289146082511536176) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 6778429477) (lf 1117019160485757030) (lf 6778429477) (lf 6778429477)) (node (lf 14564335815) (lf 9150593969139103825978) (lf 14564335815) (lf 14564335815)) (node (lf 107598678058756990325784612) (lf 8560081960708442816524) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 90673421238057828838834188) (lf 8486466129995403804700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 9150666042126304673878) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 6051252716781923729434) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 918828891312324652) (lf 1237015) (lf 1237015)) (node (lf 4094074917) (lf 1008900881242652716) (lf 4094074917) (lf 4094074917)) (node (lf 52232641372183) (lf 1103509463195516966) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 8191147092427720228900) (lf 958549) (lf 958549))) (node (node (lf 990879889489084564) (lf 1116994971498381370) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228309039) (lf 7822257256844736544822) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 3342663) (lf 106507) (lf 106507)) (node (lf 127005338427555) (lf 8855211860285916020764) (lf 127005338427555) (lf 127005338427555)) (node (lf 972891882010476680) (lf 1008918473160212556) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726957799) (lf 7010483405318030360596) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 6715425585324827770924) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 1080990361923141732) (lf 14027448525) (lf 14027448525)) (node (lf 132507192058063) (lf 7305676349792728727578) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14563860629) (lf 963869285364187188) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 8855256909476329340980) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1103509466014089296) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 8191147093527231856678) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 116557293060180) (lf 10805829783) (lf 10805829783)) (node (lf 17181425824) (lf 7896161326730020814902) (lf 17181425824) (lf 17181425824)) (node (lf 6376087639) (lf 8191291192222633558024) (lf 6376087639) (lf 6376087639)) (lf 3424531))))) (node (node (node (node (node (lf 286727) (lf 3227927) (lf 286727) (lf 286727)) (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8855392018564662329398) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 5682263784414951669772) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1269899) (lf 3490125) (lf 1269899) (lf 1269899)) (node (lf 1035927981061849222) (lf 7822230220953321111580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8560081965106489327636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 810742496966901804) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 1103466580228128776) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 7674638252865355120666) (lf 1974385) (lf 1974385))) (node (node (lf 14563942549) (lf 1008905281906409524) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 837768492777685044) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1071978764957499486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8560172046994641551398) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3326241) (lf 1597575) (lf 1597575)) (node (lf 15100813471) (lf 1117010363385823243) (lf 15100813471) (lf 15100813471)) (node (lf 14295802051) (lf 1035927976699265078) (lf 14295802051) (lf 14295802051)) (node (lf 141302345490649) (lf 7231799293808627335180) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552966797) (lf 3277145) (lf 112711552966797) (lf 112711552966797)) (node (lf 860197) (lf 8855256896282189807644) (lf 860197) (lf 860197)) (node (lf 100344827939107644646129676) (lf 116554944168020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274597) (lf 6272631657866327261206) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403111059) (lf 117656804573195) (lf 10403111059) (lf 10403111059)) (node (lf 7583703057) (lf 7527109346167288709164) (lf 7583703057) (lf 7583703057)) (node (lf 14295916691) (lf 999876090942701580) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 8191093047033168429088) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6862900449933387776138) (lf 963870384875814966) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638710399027) (lf 8265096207105371308084) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885015) (lf 8559964864919107715080) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 8781623050071129653290) (lf 761917) (lf 761917)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1117015860944044043) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 963872580879171642) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 3375461) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 9150503880653881835548) (lf 12550774955) (lf 12550774955)) (node (lf 6376005711) (lf 1080981565830021206) (lf 6376005711) (lf 6376005711)) (node (lf 15235375275) (lf 7674737329858134196246) (lf 15235375275) (lf 15235375275))) (node (node (lf 14295408787) (lf 85771235917852) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 954857685714108460) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 1103509462792863776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 8560262115688654241824) (lf 2007219) (lf 2007219))) (node (node (lf 85837127663781805736280084) (lf 1080963975456096310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 1008905279289163828) (lf 4094124085) (lf 4094124085)) (node (lf 12765570287955624935450) (lf 6272631650169745866760) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105593) (lf 8781541999571487998020) (lf 2105593) (lf 2105593)))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 98967590576290) (lf 1117024658312331376) (lf 98967590576290) (lf 98967590576290)) (node (lf 15637995657) (lf 7896161338824648720460) (lf 15637995657) (lf 15637995657)) (node (lf 61029942616103) (lf 8191291194421656813580) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 1035913683048022044) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 126450683117658) (lf 16040714439) (lf 16040714439)) (node (lf 16175177933) (lf 8560009910810986151962) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044238822162438) (lf 1116987274648551468) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 1116987273641754668) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1103492972534120516) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8191237164420267802660) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 1035940073810214988) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8486340043499488362550) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 8560054936911655288840) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 8781587038866296668234) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 117657073041494) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 6272559594774731063308) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 42334217707533) (lf 3260753) (lf 42334217707533) (lf 42334217707533)) (node (lf 319525) (lf 810733701544968220) (lf 319525) (lf 319525)) (node (lf 13893214411) (lf 1080976068271964236) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941351) (lf 8191291198819703324692) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 8855247897879028072492) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 1103489669972656136) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 7674737332057157451802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972865490509791368) (lf 1035926877187244043) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855784546461073558) (lf 8855274923874838855732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 8559919828922833928200) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147481) (lf 8191327237512327004198) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1335443) (lf 3260711) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 126450683035659) (lf 10805813393) (lf 10805813393)) (node (lf 14295801989) (lf 9150620988537844842550) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005191840) (lf 6051225687487578062860) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046286980976582794) (lf 3440987) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7046832137) (lf 7896044218846057807900) (lf 7046832137) (lf 7046832137)) (node (lf 114912724033677) (lf 1008922871475208276) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 6494001593950499291158) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 774704900767711243) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 837764095402262572) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1103486372377247766) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 7305703374689027883040) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 837756402512576650) (lf 100064886997046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576050203) (lf 9150539922645040398388) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7010456377123196321800) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 8560181059691454447664) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 131950724382820) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 8855401027962940342330) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139264581) (lf 8191093036038052151308) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 954848889621086236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 8855446079352376918102) (lf 7449731147) (lf 7449731147)) (node (lf 129757540335786) (lf 8560199059796312801302) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14295474325) (lf 1116978477548142599) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 8265105209906579554348) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1103490771363348516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859795) (lf 7010510435711887654948) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1116992772475125814) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074909) (lf 1035926877187637300) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 8191093033839028895752) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 8191327254005001420868) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 98967590576260) (lf 7527046286976412385308) (lf 98967590576260) (lf 98967590576260)) (node (lf 14564237449) (lf 8486457149184428113996) (lf 14564237449) (lf 14564237449)) (node (lf 108203214782563847118798918) (lf 7674521155976508391444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 8855446047466539712540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 1117024657037197402) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 6493992588950267789338) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 819754097556504628) (lf 14429642899) (lf 14429642899)) (node (lf 134152566636692) (lf 7527091336166825705524) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804250415303) (lf 1044943973053694022) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 8560262117887677497380) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 1117004867103031372) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 7896125297933001785398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008927826794610844) (lf 8560145008904202862600) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260685) (lf 8781623070961850581072) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 117656804687958) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 100062269751350) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046832167) (lf 6863008536317934354460) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 7674539171474529533974) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 7822239236948668891180) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1103500665089097736) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 7674755346455666966554) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118757994430600) (lf 1116991671687872523) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 918833286070501428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549304248486510676) (lf 5903633718300100444168) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812360920) (lf 7305703380186586021930) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 136348770959450) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883331) (lf 8855355991966666555450) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 7010456379322219577356) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 8855274910680699322396) (lf 32438613270563) (lf 32438613270563)) (node (lf 8117504253868195217548) (lf 1035944469373681748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145191) (lf 8781397859094644441110) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122323) (lf 819740903148535836) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 7822338316140471222316) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 1103489671180615706) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7674728328156437577760) (lf 974931) (lf 974931))) (node (node (lf 33537319477275) (lf 1008906381418037302) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584825526706189451290) (lf 8486466143189543338036) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711885013) (lf 8559982879317617229832) (lf 16711885013) (lf 16711885013)) (node (lf 140753864851676) (lf 8781587024572645507120) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 136348770959460) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1008908577824047162) (lf 14564253893) (lf 14564253893)) (node (lf 59930162274341) (lf 8560036924712169029644) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695883) (lf 3424615) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 963856088204754972) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1117010363385938006) (lf 14027448523) (lf 14027448523)) (node (lf 7584194637) (lf 8560262110191096102934) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136348821) (lf 810742500255236140) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 9150548925446248644652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 1103486373450989606) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 8191102056431446442020) (lf 2007157) (lf 2007157))) (node (node (lf 88521223348365) (lf 1116994970222804999) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 9150620987438333214772) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 7010510420318724866056) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 6912663591) (lf 8264916049926136627228) (lf 6912663591) (lf 6912663591)) (node (lf 15638077577) (lf 963882477154910284) (lf 15638077577) (lf 15638077577)) (node (lf 131407277777123) (lf 7969687075554907602964) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 8855473069064303984668) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 8855473106447699329120) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194343) (lf 7969741122048971030554) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 954862082686615559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309031) (lf 8264961099116549947444) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 1103509465611436106) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 7010555472807673069606) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 116557561413716) (lf 6375596055) (lf 6375596055)) (node (lf 17248428193) (lf 8486421108292781178934) (lf 17248428193) (lf 17248428193)) (node (lf 6510338135) (lf 8191246156226359771144) (lf 6510338135) (lf 6510338135)) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 10805829789) (lf 1035945571368353878) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 1008906378800791606) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 8191020978444014092300) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 401445) (lf 819740900128636956) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 8486466160781729382484) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 7010483406417541988374) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 819749696892747820) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1103463281961631756) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 8191327230915257237530) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85231410240267290920763402) (lf 918834388602028086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 991287) (lf 8855355988668131672116) (lf 991287) (lf 991287)) (node (lf 136903762043093) (lf 7010438362724686807048) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410180968664) (lf 8560181056392919564330) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 1035951068926492768) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 954865382295502906) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6913024067) (lf 8781343810401557757964) (lf 6913024067) (lf 6913024067))) (node (node (lf 647179) (lf 3490145) (lf 647179) (lf 647179)) (node (lf 10994520702000933650442) (lf 8265060165114212745244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898083468) (lf 9150621005030519259220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960227) (lf 8191210135125922136086) (lf 16040960227) (lf 16040960227))) (node (node (lf 46732801122309) (lf 963856091224653852) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 8855355984270085161004) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 1103489671583268896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 8781541979780278698016) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 33537319477269) (lf 1035927978913873974) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466155454618) (lf 98962758123572) (lf 104466155454618) (lf 104466155454618)) (node (lf 2040025) (lf 7305631303900850290696) (lf 2040025) (lf 2040025)) (node (lf 210014640521278) (lf 8560226103384309628990) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1117019159478976523) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077639) (lf 1080966172667314234) (lf 15638077639) (lf 15638077639)) (node (lf 107598678076771388835266596) (lf 8560145011103226118156) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307602444) (lf 8855401011470265925660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 123152013983834) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 6125039693076896153626) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 94567328940076) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074901) (lf 8486511174787770613804) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 1103489672657010736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 8560081973902582349860) (lf 958517) (lf 958517))) (node (node (lf 990879889489084556) (lf 954875280517398604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228309023) (lf 7896044233139708969014) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 7969741112153366380552) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8781623065464292442182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 3195211) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 9150359765465805717532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476048404616) (lf 112156897656908) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 131407277777095) (lf 7674566191972782178324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 6862999537914772619308) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1117019159478976612) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058031) (lf 7674611231267590848538) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805764233) (lf 963869285632622644) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730988573316399126) (lf 9150404814656219037748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 1071971068376105040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 8560081975002093977638) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112095) (lf 116557561495636) (lf 12819112095) (lf 12819112095)) (node (lf 140750240481440) (lf 954863182601158710) (lf 140750240481440) (lf 140750240481440)) (node (lf 6376087631) (lf 8560226073697495678984) (lf 6376087631) (lf 6376087631)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p38707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214057454f8ec6153a2a5c7630a95151e3b185468a9b1d8c2a6436b8eca0daa1b7c76506dd1e663b087988f3b1d843ce4ffd810e3ff20d4c0870351069e04381a6835b021c0d650418eca41028aec31f21bd456e3258034908323ac42051598b4e1dfc3cb5157a1f208528aac6eb0969114e038845290d722dc43551538f5e0fea5a6c5f7169922064368880a2a3141c25a514f822a058a8a6c0310865452e0438207228145261218268a28f11342c24835906a0afa43cc4e50d3d1fde0338878818f1fdc06351458b7618d28a1c10f09b203928a0c10f2277136c07248078a1a18d23fac063018e018c3fa88f7100e44ec0b1513f8e1e13da89ec10303c544ee1b88282a2730204869513790ea1f8289ac06301061f6c85b47f3818e21fc3f95133a1f20862898c409091944be08790aaa25b21dc43fc90710fd42ae044830d01c921e61bb8278866b0cd407247f1818e42ac0b24075818e1fc43fa890511ee1f8443c8075000a10e2895c06f061e0392894d0d5043144860f8807f2241449e30884f4a24b184427c512389b6183a890c11906fa434a88fc50901c9447601c8098a16f130c03190b6a237018c21d511980c6001403a47fb8ff6031a88bc06302c9407630b901ca22b1f9444651138aba1344888c7db087d443e3f880c691e32434478873ea21b018c03a510b80c600fc03a51098c2e13e2434c8dd10d11c963928338a13b031c84e8218a20f0c4487250a5802a031c85287d0906f22dc41b5105848a0bc243ec86d10f9429e3f980c6833f0ebc06390a7033d407606384f9203a1fc2881c3130e51440603180e9012a01d487fc7e50fd90ae61d782b8a1fb173c28e85f30b89422e037908aa1f7020415c485d921a217287cd0ad1045431e042810105d2431a87bc20f07f943d61878282a1e71ea447d890d121543c622685888fbf1f7c44d508b861e422a877c91b115b243445648fd91fe23f23fcc7f9018d43b61ea83fca1d722944608920912b243444a50e9878e0cf41d950e78ee617dc3df50e5840a0fba848d0910801438e19f83d70765424607f9090922f246448b9074a1c32d6c2fe8b56a1bf137407250dd89d2182a860c0fd2181436e15d8835818e429441a50d98c4a161286bc2410cda09e2416c8f71059435641187e591ee1f92869c065018e42ac0b5485b9232216a868c0e107dd1fae48387eaa0231cfc3d4901111dd433e86587bea19b1d6483a90cb8f52404448b50c99ffe231a84bc65b0e7e425c46350c780ae02a2862c9071069430e1198400a183021402680a88fb721f406387db0ff542fe3fa80c6a17b101485dc0c708761fd485cc8f710f142de204843aa16b10242ae8440a167046442243298652031a858c08b09ae0392857d0ab018d211642280c6a15b23dc40350ab900e23dc3fa48458fee410c0b147d7818e1c3c194c7f906521f5c4225091810a075c8484803920a200a849c0c721261f82409c8dd102542a60f7816290532414414480f920e203a43ac90510e9429e40790a5920e1fca851c0f72143085484fc0c7213b424c40f41ab810e06aa417c3ef06221002404c80911ba20ba84dc803120a1f8284cc215028220843ffc9070ffd425e48c88ee90631f5c418509586360e52137c0f90429099e133801d04dd06be0438127035d424e48287f0a1230154054508f819a033c1f7508d80de0c6c845c24305054226037831b04860a12843c91f11d31c5c3eec7dd11d142161ea90838ed21ef4800d0010f25420600f803304c941fe0838338a0fb021c0d7507b8f0e05d41a783928f371d8c21585e90a8d167e3b1859f0f3541e6126824f0ea908be2f6822e8fbf1f7c481507782ea0e520e3c19b038d41d63b487be909324344245073829a41c63b2834506d5419e3d4861f20ce242a837c78120bd41a6834861ca06b40d401a506d8c3a1d7428c88bd112e14ea835c7750f7d41a644a9067921a22ea832c7630a4616842f5814f0a91418e3b1834702aa0daa830c77f0b4e417e3e3905d8ec21e6a479c8f30e7d225e47f8896a0b722cc4608860a0b3224c455c9191155227e48c889e909723fc4255057866e0cbc072422f845e027c0ef50558e864052829c317059d41463dd8715209f245c48c88e2a09b186c825c8fd11fe22f2824c247048a0f0a823c5790ae604c22c3c4150b0d0da63b283688f3f1f143cf4867920a219a822c87b208723744045041868e0da281fc2010c1540f606b80dd006940ee36a90398eb6198481bc7a9119623fc4875035848e09243aa50338efe1812818c7290e660c4c817c4e901c940b6092852ca0571f1c3cf50298efa1e72813c0310822104c0ad83670ea940962fa861ea04716e43cf50218ec21e7a80fc875203b2414444501b828a098401a460986261c122c3c08b09be124a2c0c5870e961602302c60901c2181280cc4db0c1515d637590168acb15d42b28190a02f1d1480ac5ed0f6d404e3d488ab20232464484500f84960b3a806c8fb11932434464500b85b240263d4884111d62442803c7530e96080c10283928bff17fc2e584cf0f7540162e785c4a00713fc28780e4a00323e47ffc919122d3ff609781a89ff71d3c3a5869b0d2a0c741414ff99ff232cc2c78cce9ff316442c98ca09fef149429380349feb173c2f98ff38a3a170a251c6d70bb2128a3c9c7590f25) (ReplayFast.packedGroup 6 0x27945258961094e0f441e6841f1296263c0ab8a02943b1f3411983fc838b04cc0e291f91405230e40d88f48b9316a42c141c5838a230c29185c9145e287445685f50b2222ec30d48c3838a04cc03f808300fa40940a7894b02aa263c1e781cb102e207445588c3240618542e38a2ea407186c1ce85f10bee270450e91fb8f0e05d48d1c5a10b0540960e2813300fe01f4901881d1186409451741c582661d6403f807d23f6280c8d1858b0b22186450e852320ca05543cd894b131e27940e283cf103a1ea48f5c6db1495468e8fd8a030ed2468c3c988fb103247ac9005203838a48060a7894aa347468c51751eb826601fc03e81cb079e47aa8d1c07f010617d42e388b3115a248445d91a30c3947fe51791fd8bea171a2e4c07f0106145c2e48a2ea3f704cc8fcc593145e47de03f8083239a146c45791f5912e14ea8d1c20f0ed21eec3df870d07aa468c52c51f38f961eda19ac4f10dae1292196c32d066947c63a087b6a39b17448e651ef829e15228f6c13d039547ae0aa898ea3cf01fc04185cd0bc6479a8f4c3330801479e51791cd1405479616386caa3c7231419e885b076d43ce8798792a3c30b1c1de51df87a20f3c4b0898f23bb0b1c8edc3470779476619e83b6a3ab020c03e91d4a3af055c1b751d589e212928e9c8bb23a343dc30e51cf8f9a1eda8e6c51b0b91439618b83bb21c9472e04280ff01c9472600d8264a38f17b411780e5010a077a39fc67111b21cfa8e2c0590155470e0d58e989ffb1fac43b423189ca07ec2b98ffd0462181a8e0c201021a44ea483c0650aba241c822816aa37f1d9413551bd8c8a1b228ddc2fd23731fe443583e0a36f179c0f151b5807e10ec89bd137221946ce02680aaa363080c09381a6a35f1bac25e51ad8e1a199437a51ab86f2058a319c5bb0c5b18cc3d7862ca35307d41be81628adb05dc2b68196a2b7099c134834906d50266077804509420262346c64d22b51a1e343868d0ea9067e0408303033d20d60408303075e20d28d3c475032146961a28368a3471f2c1fe51a189ca114a8cfc06d041203928cec0390942443404bd0ff012d466e44884f8a3330fdc3db51978dc61b3a8cac3130e3a0ce28c9c4790321464610a88230fca4432390c7270e421eda8c7c0e9007244328c6c305217d462e2f487b6a31300ac134518787ce03923f7c36b04d502563f78094a30b0c441069140a30701341888107218e0ba419c80ad07e646063739014a2ff0834817517d87e61eda8bdc70522f3191436751778b3a148c3cd51758c3213d28b9c405087145c637c80e4a2df047c0bb515d841201b48ae4141808e0d840a0516d802610ea8b5c4e9229d40be18f902e900302540a088010fd945a6322869aa2cf1b843675165867a0ec28b1c4a1012d1f562f485488963410c3ea41d98206076425880aaa2c3216c46250f98c2a155c10b90f902c945662ae816aa29f0c7c38251438f5a100288ec02f0036447289ac3a507dd44c618f83eea24315443318452a23b04a41b58264a23719a488bc4050875443e26c8452a213143439951018a0e1cca86bc6d5118142d637187b6a04f079c3f7c7ef104a0852811c6e505e1104e20984110ea9406e3e19020923323d445f861a872f221c47a438f871e1d341cb47f580de1fd248ac05d204d244e26591349223054480d42b981020ae2487c4c722112436041913092170c1c890490980d2435a483c4cd2169241603e910091ff07a48a748f780e2450a479c1e9222d23be262911a91d701f488e48e18ec2408a32ec75b0cb9197e3ad865e813301f404c42bb81020aea0d0c07f034110f6034843c887701a421d409580fa0252245c083091510e60348438888301a4220443f80d210fa13cc06704f105ae032816a82cb01940b2416780ca059a0b4c06502d1058e0328162812f01f404b409b80fa026a251c4f109450d963af83648a7f1d7429f453d8eba14f229dc75d0a750afe04082be891b020c24645398eba14e215ec081057919863ad86608cb31d6c32c465b8eb6196a46fc76122b1237647f88f2823b23fc08e48d791fe235a451c8ff1145214e47f8852919723fc46548c1921a23ba441c90d110520f6486883c9033243440c464391ee190a3e9c8f70fa5200647b880090df241488747cf920a1f3a431c86f10c521464378850908721bc421481d90de207245fc8c1117d22ce46088b2914b2304452489b9182226a443c8c1110d206e460881a91b323ac46c488591d62212466c8eb11991f6648c87d891a72464469486d90da2382454c86d115122464368890916f22dc46f48a791ba229a42cc8dd10b1209646e882487a7241c1e947d1920e1f42439c90710e51ea648a87a891eb244c3d448ef92161ea2462c9090f51219648887a88ffb243c3d4473f91ea1cfa3ecc8ef0e7d190e462864287a721941e9411d8ffa047200ac7d900291f563ea80148fa71f4c00a47d18fa200523e7c7cf0029457e1d781f106060f82854c11900ca42a287ac06f21e9167e3bf859ea0a70224829479f8ec21e7a814c761205140ae3b0902a8927022c24940b1810a02c2056c08501590db63b2836c850701bc141428b80de0a2a143c06f050d0a160378284851301bc14442cf81120b3a807c089201d1e5e3b087968a931d8c2a4417780da05da055c085015502a604280a8815f)) (q (ReplayFast.packedGroup 6 0x47bc62143738ece1e04494874d06d2095c3e3906907960f4439292130efa0984143877f06e6312411c91fd0a36311a909c7a517c62f9411c86a70c720ff4200865b07aa0ccc4638be91ffe47be37787bc86e71464130828704ae04cc90991fd0472315c353837323dd1c963e38b2d0b7a08e43cf83fd08020c441f780cd041a1c9431652138a32095c3d387a504c20a1c8fe823918ae09dc35386390cb6231c4678fff11a6226c3df86730aaa14ea8fec7c704ae0ff4200831106660fbc070820d0412453c8fe8c5718b61aac13b86ef23de0dd475b50698f8e1d341b4825702aa297c49481330f021dfc3be87a70f4a1d9c83483fd08020f5418883ef01c2083410491fd24260f2491a9239159a2a8453b8519067e0ccc5758aef0d5647ba91cc3c907aa48ac54d8a710bee0ccc8468ad3229e48de13b86ef1f2948d612b8a9d14e60ccc56d8adf0d5609dc31c86ef0cb648ce338923191a6231a915c7a718a5484e5578aad18a62ac28fec5bd23be1e7a629c51918a541a60aa874d14be24a4099877f0f4e083c11c818720561a848fe8aaf155a2ac428c858d0bee41a429d51fd8e9a0da412b815514be1e043bf87a523fa2b2454d8acd07ae439c567891b0c7247fe464865aa3fb1d341b4825714be1e043bf876723fa2a7419f8adb23de146c56b51fd8a32095c8fe8aa114062a8c1d391eea3fb146412b83d7067e280c57591ef8f4a1e8484bc639212d280e3d391fc92531e043bf877d0f4e1d3450183cb079247bc52f815506d22a9453d8add15a20f5c3e38929041e08e457691fd8b1a17dc873894d8c3a252645f8920925325244a683fd08020c4419982eb07de03848a78928a3df0f1c1e581330f4e2edc5488b7b0f8e08ac0a783d707fa10045d583110a320fbc1068a3d1792314e2c690e70a76225c48e4a3d8b7a179c3174a038efa28f45c683cf14062ad251ec77d18a605546204a038f8e280c3be877f189a04cc3d387670456053c1fe8c4107aa146429d88931ffe28f43df4a038efa280a517d1ef188216dc51751ef8f02314c5c683cf156a47ae11587c707fa100418883ef041216fc0c84c538e9a0dac501877f189a14643c08be70f4e04cc29d8893112a3ffc45d8a3d20d60f543e383fd0f4e083c11c861d18b128f63bf8c4d0bfa314a501ca0318c61e042c587c7204228f462c823923cf0ff4200831107de083410491df8c6611dc0ca4a03940631042c78c4d0f0e0e7c5f34a5f829a0daa501c58b140529662f591ee94971d344f24a3d8e9a28f463185930b2231046269065156a0f3c4f28b8c947b162c3bf8c4d0b1a3104501ca2f02aa053c5014a2f8e96152451785eb14072e341e78ab493cb05541b549d58bc61eda4c7c5e3239d25862f18546929704840d3492985c2244432586ca838b071452f898f12c224a43e28a4b147924a64c791df13aa206c03e8929129601fc0e4820f1166280c5258a3d23ce201c31a8a590a0a1b5c4f24a0393aa280a8efc98f1166221c40d89d51252252c03f808300fa07241079235149628f48f3863509da141425289e4949701fc4ea88b3010647fa501c07f010622cc50191ff1479280e0e285bd14bd263e4ea898f14061d74525896111e9292e0e28a5f246a477c8f587c3149547ae0e2902114bd477e0e28a5f0d76292e52586d514b128be3a6836a931f263c51785e923d62792517d2311495263e4ea8961131e23d24eac92912961754517498f8eb6292a4b0c92912960f441e783cb12c2263c4ea91df068e0b1c1b583e70786409609081a89253409451e85e7038a297c3e29235125201ec9155025949628bc2e7808300fe47f44588885246e4094501807d246617b44f286db242548de36986e10dc629648ea89e4a467071452f92258ec248ca812c08300fe28bc2e791fd116222144559235038a297c3b085eb246e055c4c7875f149648c44629225204a1eda918c6d52462296291bc08300fa153c20e842b1496279436d84a6a46b07142df8a5ea4671f1c3db5231838a297c3b087c3245f1b843db522d82061452915c233245318d43178401230a0ff2913c5470e964172912c1c50f8e297a911c8650fba1c6a910c89b11e9487e3bf905ca43b17d490dc5cf0c39486611c87cd0c69485e1a383c2a42b225446486590e7214e2909c41f094d48461a3836ca41f0d1c1b5520d8f0e1622905c3452411481e3c38392a403148c2a549c1821618ac1009030900f1f2440341c5838a0e841cf898f20e227028fbc5230a9107160e28a2e902f23ec35987928a1716b42a341c5838a17542e89200838b04cc03f807d038a28f451792070f4a205c0e5894b0bce1b4c3e682330f6e1d8c5018a4b23ee1b6c36a858b13ca29642858634a4131e1c0ba8392902f205c903807f145e020c45591cd14061d8c0e28a3d23ce1b4c8e75207945e071451e8133240e4824905894b079e263c3b287cd0f6e17942f191e713ca280c457851b112e14f420f8a4aa417481c51781c5147a04cc03f80830bce1f3411987b70ec6280c52591cd0a3647dc457858b112e18d429e8505083e2792904ca2f02661d6403f808300fa4822903ca2f02661d6403f808300fa1b944b092072413231447a88ab103647340e59201a402280a903c3d1079a252c0a6898ea40b1f34901c7650f6d47e616383c2a04b020c03e86e30dca) (q (ReplayFast.packedGroup 6 0x49f406b80d500420214043822b238e4a340ed81df026605342e69295134a25bc4db89a1135e146c1e385930a76226c47a86db13794a563ac808b01120cfc3b7839d12f6261c4c1851b0b2614ec44987d90c6e1b3a949c22b07f94a4604280870f6a077c0bc81e0a51f26942c989b6a51b021404385e7045a077a944c22b0052034c9448177010a021c0ed81df029a1ebc90f89cf073626623efc7df0a754a2e04280870456076a944c085010e05f40c081daa50f237448e528581aa032419c52838fba2192940c5930a3647d68fa87fca4ff488429c499d93ba0e7c4ce50f38eb243ca93ec99d01a600a40bb9061073e277273ace75037a38da93dc1b3036a384a93cc31504960a1293bd09b02c549d6187926e84a309441298754a4e722b445d861ca4e3020417c87f8a4df090c142526d8c1a033428a512da25a1232935c6290c1949a60878514a4cf19b421f4fcf82321fc279dc26302a20dba79ccf390c26186479d4f399f9e185c79c526582020b8c05652638ee21ef2930c10b24bf07fc072525d8216496e10080e4a4b30c341709257848a0b3a6f6d2571bda0a647bf5257855a0a4c1558de2a4ab1b549095253922e23e2923c06d248d494691e80e5010e0f0a927c49d092e3852926c7dd120144de89b8438a49743bc2e252498da21b8c249524780e21602922c10d01fe386a921c6910515490645f88f4a47f03d426187f0a47b022418b80e4a477161c91cc6e30d9548de08a81191c0d48d6096907c8fe301943f8522980be00d28f5c6470f0a1d52050c3310dd6028417851078406049c0bb50af83d242bc0b44b2b820202b2557c3e3069a0ef251ec5ed014e078a517ca2f0d6a1ac45e94a2f97b21acc5e843738e9a1e041b9836b145e0f2c1e38a3d245247ac5464a3d8f020dcc3a6836b145e1dfc3be874b07920f1c1e587c7147a2abc5344a3d8f8e0f2c1e387a723d62a445448a810bee0f5c873891f12421f7445f8a3d08020fec1078223046a280c30e83ef150e162c18b854b0a921ed42f49106947b1e94190833316562a4a517ca3d0f020dcc914874d06d628bc5c452298f8e16f411c819107fa1004104906986220fba623d06908012abe11583fd08020c441f780cd040a08240ee81db031a17b402680ac945f28bc51ec3cf06e61e048f5839b152d28be3e3877d06e628bc3a6836b0f021dfc3b3874b170a17dc55787b5147a2a0c1e88aff24520fec1998c47171e238c37787a0a4532a0c1e88aff0bee1e9c1ea90e7123e24843ee88bf188e10041078223046a187450183ef0b162e0c18b854b0f36441e178842f0155311e3d2832106662e3c595c6ef0d561c5a51ec5f704560ff41ea90e71236248444a88ad117e28f2557c74d06e60dac3bf8b850bee1f1c3be8a2f0f021e943b387410f6e2abc57f83d1150608ac1fe8401220e077251ec7a70bd617b45c18b81147a2e1a557c6e90dd62e3c5c08b8b0d462caa51ec5190b1a14e47fa84970c3524a63d391ef0bee224c3d0cfff0f750dce1b987958b7e40aa1b9c3730f8e08ac1fe878108020c441f7820d147a0c841ea814f0f4224a4099877f0ece1a8435d87a50f2a1bbc6234795989e310c9158c5a86e71f1c3d0892902661dfc3d28373079e2abc3ca8ab124562ab42db902b0d421dfc55785f70ece1d2c3cd86bb15562cac55b47958f8e1e043ca43738f8e1e841b981330f021dfc5c28a8307a22bfc9148b8324562e243cac23907fa100418883ef041a08243ca91df8b7a1e7a3cac2390f2a477a915c7a70bee314c39290f787aa43da914c3730f421dfc5c2897312e21f1c49487a50ece1d042db902b20da1a845c485f724521edc37486eb171e2cac5c052298efe2e145c485f70d421d9c2f48b8116561aec5c74b2b8dde479a3d0c37312521e043bf87a10ece0f2c1e387c71656053c2db893515122a0449983d7067e41b454690e712362a2c28e88f10c722a3a8f3c4f120a1421e37287b6a0db08e42f19228a0d3461431a4b2b86e61f1c1e383cb02661e043bf87a716562a245408a8707ae314c54685bd0472479c3cf4b2b92520dcc3e383c9078e04cc3c0877f0f4e1d9c11583fd08020f54188832107de03841068a3d20d20ccc8368b2b16e2314c5b94b2b8f4e1dfc1e383c907aa2cac834cb09160a314c5814b2b86420c441ea87810efe1df43d287670666453c1448b2b20d22ee2595c76720da48ac595506d8f4a2f2c834c6ef0d56311e84387bc96572e9c5d685f7246d1c963d3858d20d90dce3a6836902aa24a4099877f0f4e1d9c3e3906907a20f2c1b98725188e2cac8e9cc530b1a17dc8f783d5112a474a8fec20f0c39311e3b3877f125205543a683690f8e41a41e883cb06e61c9412b81330f021df43d38261050e47f420083fb030e0f5481586a118a61dfc3d287671896484c4638fff0f7e17d462351fd82661e941908333246a48ac62586a723fa484a91ac7c702661e941ea83fd02f2061c81586a123fa484c5f28c4b0b1a09dc758c3791d61484e31c865aa3fb1e9c3d288cf1192226c47291ef189e1bbc38b51ef8a32163429d472584ae1e9461d8b290bee30fc35386390cb6231c7ff90e70f760f5437783fb0666310a1b9d06907960f443e3874d06d2095c0aa89290f021e943b3872506e630fc61e86a70c7208e432d83fd0802231c1ea83331ffe) (ReplayFast.packedGroup 6 0x389435a89ee941f1a8409a8eed1342283c712ca67073e271a507c6b50d4226844f7c6b114ad278e3be89a18f8e1e624cec7c70b6e417209ac135128312ec4ce492586f23d3a25dc7c70b7e12ea258c89f0ac10b5e11c83fc826b0b5c2588134897704ec82e44b18f9a0adc09dc0d701aa022c04487490efa49f209ac2d7251a04ec09a896b12aa4aa42d580d501a6021404389ef0126249451b42d7826a12c409d82d7097628dc4b58085010e250471d8954928327bc2d580d501a602140438093124b066c712837907de38da25dc08b010a17a4371842b09790b5e09a84b112d60f24524813b067e282c3ae85d7124a250416b8a670db2022c04486e30d9e18dc32290110ef2298216bc135096224944b5813b0b560354069808b010a0064044802b010e1b9c28384bb0bda28dc4aa819b14ae09a41f7828304b60b5c75349418a3628da492c5ab026a04ec258892513de282c4b5802d003200ac52b843304d2107c12d8eab06f63d4249cc25b0cc112c625887c701aa034c71344b193421f1c49c84b1128124e64f189a10f8e249409d85ab0962035c0698087141e181c49c49e3934212243bf8a0f0bea28524d0c9a113c5389e11583ef07f934ee69d8e2b092e389a69dc49d093e3b124f1c13b0aa224942d580d701aa034c1f7860d135f0f5c4d4cebf06f63e0a4d0c5fd0bee28aa4bac7c707f9256620490a49273066c74c837b1df1249606a881780560a0a2d1c4f1123112263e385bf20b904ee09a89cf027626bc0428087091224e471d85a28b4f490430e45a3891224e44db85cf12b24a641e487c7010a021c4d2875d20c226a42d181e1026648848f745a3936e26a42f980d701a6181c3da85a3011602243a486ce8b47256406a80c9003200ac3cc86bb067209a44de89c704b60c947ae44b18b4e487a244c19b20c226dc2e7895925320f2406b80d3010e181c4d490fd0be622cc69d88f4827704d44e787c70b56035c069802d010e4a3449c89af033607244d4813b0b5e41743be84530c1e17f48e18f1f0ab23c4209dd28d1272066c4ac8085005a006404389a5027617944d08093137a10cc944413b8f8e072494689390276256215bc5b920b907262d1921e8277066c06b80d3010a021c4d4860f0bfa38f40498eef134104d62d58e75102e25d41cf8939136e278c4d789a50bbe4a6449283c90eb2021403d8089010e066c3d488c5103a22ac8e692a91342024c2448e331c4a072c0e482b7027604d425888fea553179477749e3935e178c3b187cd13c61eda953c23903214a9611c8400a547141431a52a19ffe1ef2777c08b010a1b8c777529b8e724a561b781330a794a2620f8e3892eb4a344db928912e9391644d8538902f39d440b8e44a51f17b425d4e45873e39124bac0d701aa034c0108085010e08ac0ef81db238e1734099814d073a25d24c1c6df1305391630883c90eb20214043929912724a2494789a50bae23d444d822b03b604cc7225289810a021c71dc5eb0456077a40bce7507921d642d585db102e0e7c94c89a50f52231440e88ab135e066c87e89a90a464a242918085010e168471d80930f362682944c5db0b161e6c4d0809303960724099820f03214a062f890cca4fb1b3c36886e10e093bc62da854892df1bb43de48179cea176c2c98ef1113600644b788170e6e14ec099915b06dd205e2c985db07921d641cf9299137a230440b4f5b91f63d2e3b487929de30f243ac88f5073e4a62777c5050975257e36d895e909b23344264eed810a0224199929c9c6b1e0c8a34db39cf206d47054daf8d5a1acc52642d79b660b5c6d78ef09b673894718837d1c6d278e0cd82d101aa032400c802b0dc21b8c13483391c6a36cc12d89e29c6b021404480870336024c6d98e3505a638ca4c1c6dd13c525d61e48759130e25d44bd89830dbe4a02753cf5b1d4e0df47a54eeb8d62196a749c51b0a75391629d851b135d2276428889c9b67021404480871c5e3bb416a8eee9b5f3bac1be8e928b570354069927d251236cc2d583ef0052034c0bb815d010e41844aa89cf07960cfc94a83b310be214c722817b1b5d391604389cf02ba39140bf8daf9b5e0a643ba837ea52b066c51b46778cee1d522d5cdb324fa00a4069817725424a6c2d59294a5431f1c94a529ba4fa034c01481771b664a6a94fc8650fba1c5294ec6e905e13bde3508ef6a537487c94ac3d7139d49ee43288cd0cb13bde27684829cfb432c3de4db39b66034c06a83ef0f5e1ed473e896e9dcb1ebc94b4e7d811602241fe817906d61d443674e778d66196a73ac39f12b1391604280871c8a39d24b7c39f074225ba6d9c02901a636cc2d481769b6736cc94d4e45a4f639f40dc8e449b67034c0148177252a47dc944927d1b661f3411c86350c5e17c41cf8e769ceb39d47704e778eb224e44d283cb0baa066c28d85c5116623d44038505138e1b5c4d04db381a600a40bb929523ee4a2493e80871cee05fc772819b073e4a3c6d980d50056021c14c82831ded3b961cf89389cef034c0148177252a47dc944927d073e24e4947819b010a021c73b8ee5037a38ea94ac0d301aa0fbc94a529b873e26ba94cc6dd13794a5694b87ad25294a5e0bc83fca52b035c06a808b01121f2c948d17b0d9943fe2fa85c491d700e488690ff11d54a2694892890eb200a4069817720ca)))) (q (q (ReplayFast.packedGroup 6 0xe7c5bb5383873e300a9c0c5fd19994dfe1cf8a80a5fb1f2c97e532da65a06528ecc3c723b14df662d925518b14dee3e583faa6f3226c4818f4aa6ef227c9bac15d0ac14dce2c5905ca6e3467c0c8536f80be12fa9b6cafb027a33029b5c7590eba2eba931c6ef24c54da6199930a95630f1c1e78ab0a15f019485753678cd24002740c5911d014d9654983cb171d4d8e47d8792a6c30644237818ca6bf083c1fc535d873e24da97ec33307f5478e22f8fcb8d3e1af279cc3d718a535161c787889a83350430986191a893cde1e391e29d031bbc2fb90009cff162c73f86130c323ce429b8e809cff39fc7e586151e6d3a3e5c583cb151d36062c9858d177535066a086171b0139fe29b8e8f0c2a39fa755c5e71d55389e2f08e268adb082c2b650f983da43e20cfc1f1033d20d60f88834a4671a8c91947db89a21f6a96cc77125b14a6607a92989ebb01f47ae49298ee624a2936c4db24d9241e0fb8906a35b134c8d6491381ea244a775c6d51dd540be042902e838f0f2c0e341f38dca4bf20d0c1f30341499e2699266a2c703bc8b1526186224982935c20124d5475636b91d4a2131f2488451018dce44028cec0ef23390ae618182b8921f03e4487535b899e12329acc4cb121924261828908920b00e4482450b8bc6142a98ac05f262946ae18791aaa60b081c9825357840e06a297bc10125ed4b362f692cca6ab1f2c8f452558d464952921c31d248547be2eb91ee91ff019447f5351878e4d429a9c207260d4bee33d92fa83931f140e4495f8dbe257a0ecc05503b1403e18a900ea6a301fc04091d8a69f13a418c80e4a69b13c430d534b8ebe0f1c4325349847218ba16ec25f05b94d1e80482dca68b0d341c84eeb84ba3baa913c7b50f5a489a9a1c59d0a8d4d062d48580a67f1a9c12d86dd24254cf61878288a67700bc00d826a80eb01d4000800d226d4ce61218286a66f1b5432c5335871e272a999c7510d35492692486caa6631d4c1ca532f868e0efa21ec40508794cb68b78196a657040c057532989d24c9e106860a8e630904398532580b6056a991c3cf07a22c42990c5e30a914c7e087810b0c594c7645788b31196248432d87350f7d4c6e65f841f192940be03580fd205d4c6630c84f8a2af04640da80eb22ad46ce07e91b2a62f1ed416282f2a62b0b84989c24504d1071e2ea81c6a6231d54209930f8c9200d2800c76920021eea986c5d70b2643ca985c7cb0e5d4c261e183eea60f04bc83e51ab8d020a228abc1e922ae46aa982c4e10c154c0e371864b09221b22980d30114d2097453c530184b2096c5474419811601b41c6838520f21d5420c8034a5ff1a6434a838d0f0605da97ec2c705dd48ce31c92550dde48ca97dc7490e861d3c83c92f9861e0a1297bc2e300b202a23edc07f00d215540f987db22e54bd636d8658a5e74bcc4fc859113e14bce2c9858f14214bc62f681e2a5df1d143a08588a5db174428d8538a5d7189430352e98dee1a62938d0fb106e49c2973c1bd012b03ac04a52e58a5a1d52971c1f725c315740b252df8e3e0ce21ccc78707314b76038806f25b71e0c34d52d98dde19ba96bc1e904314b562e88e92a5a721ec85c9043217e00240b252d18e9e1d242c2469d8c72196234cc69d0e921a62967c7690f754b3637580a7097d3f3e0f78fcea597097c36e8660a59322fc8f7861d02664b1e107818ca58b125421949398dba24e2961c5cf219d4b063bf89a0a57f146429c52bd80de01ac70082991f1d46d620291b4a57701c403685230b094ae64d9827714754ade038806d00d638046d285591bed3e562df807100de01b403592b50b023e547008da51bc237dc1bd855920de269a7cac5bf1f2a417a815c2ab1ef93e562df92b520561df403680710b02037406d806f0d761c1414c8f8f1f123acc7ca855914361bbc51052b581ba036430552b384f220240b552b18f022682957c06f00da0d141ca52ad80de4ab415582a51e994ab6037806b1baa0a7c6e252ab913e22e294cc7e710f6446421c52898d8a1b1c34a52418bd6151a8e1c6450da145e6342926ea29b1c04887c6450d2942962078492a14307ac8504f5d85fe03b485f4eefa0f20a0a0d0c5c103413b160f7811902d53afe20c87548e630c0413c472d8e5a1eb43984eab83be46dc090907c9d4f01bc142802b01c93a663b587929ceb120488784848b6716cc3cd46318bce18c271ec1ff247938ee39c85330cbd314e2eb8c529c4f0f447134e37910e233a713c6df0126221643288850951128e2e785f50b850e5e2ec83970945389637580a705e1296e00d914c948701640584a0f811602248bc494187f623861908716897712ec09a8eed0d7a04d47768e25128223841cf89c291c3237c09a839f11c21b544de48e191c2021404486e5137a0bc4179832104ae1c5c92a89ef9196239a470c08b01121bb4470494191be035401582831282034c044808714c2273c13b8f751df60ebc1f78f8491c31b9436648df826a3bb435089ef11be268447086b50d562982470ca5b0d5a299a46fc9ef0d4203540158283128204d477685ab01ae034c46f89c714b61ab453387c70efe238451183ef1486183450748df8d6a27bc06a802b05061a844a085ab01ae035406986ab14c2270c3e388df11c2287c1f7860d147e283e2fb89ae93df04d47768a0f0efa) (ReplayFast.packedGroup 6 0x51161e69444aa0b146c2e89492aa07224427b55018e961e6aa7fc14f032153f63b88cdaa9f71d3482e54f9873a2c02a7bc7850d2d53d62dd8806a927524c46254f38ee643ac3dd54f18ee61dd460954ef8efa1f142dc86b90f2d492e3b985fd0a3a492c3dd52a38f8a16e495154ed81a2183a15bc7c5056d53ae48d87bca9d353a42e885d318e553a665685dd190545162829144a9cf146c28e8ca2a9cb17ac2a454e3873e0e845bc54e18b223272a6fc5d118293bc60a78ef0a7e31f2c9f854dd873e2dc2a6dc7830eaa4c3e323930ea2a31b9c2159150a72f17f49cb50eba1d61582a6cc73d0b89534609994d0a9af146c9cbc8fb11f222b47ff93970b89447e28e815d223d53562c885931685534e25888f8a9a310742a7543ba87e50ea8fbc59d23ed533e19d877511b94fae37393eaa0ef1e1c83b54cd8a52191ca1054cb8a5247aaa64c5d70bea43fc877906aa3031f2c8c0527185f249c2a63c51d223f447c2e252a1a542238aa62c7730a3a17f492587bea987029497854c191964952a5ac5eb296952fe35d8794a97b06640ee494d929a1efaa5ac99d0e9652d2a5dc6a113c552e639b9004a96f17d42fb8cc6969b17d45a654b5829e16dc2a454b382fa0772a58c5d70b9e2e924f7c9ef0e3519c613b8670a87f10aca2c511fa87e158227ec4fd223d52be019852ca95b095c82054ab883e4bb4a54d3ab0cc1529e2c1858509ca182aa52c31d1ddd528e068860ca9430c947bf48ed91da186aa4fc8e70e2d527629484450835526e1a38a5ea9330c9438b54978a521d52a4ac5f50a36175c1a38593292222bc48e90ff20ea06641ea932ea923225ca48853aa92722ac2e2549182660daaa47c8af112e4bb2a46c22b0321522e2fb939291db22fc47654898bba3222a43c5d90bae2e4a9d3c8c112361eea926d455249a4e9aa42c39f16dd51fe3c1947e90e30c7414147cf8f9e21c42115483889a4f4aa3fc44d0d3531f663e947ea903146c802439982ea0e62a3fd47f0bb2173c634547f98d6174c65250ff8a3643fa16cc32505b151f63c1860b0ae613a434f547b87363022a3cc5d70ba23392a3bc06b00da0652a3ad45d077951ce2e78caca8e301b40358192a8df1dbc3b68b72a8db17dc2fa8bb0a8d70e7c5be546986420fe2a33c1ff03b9519618681010671518e883818ca8c30efc1e0808928b9517e0438089078151761a98355006948fe041923ea8b708a40f180fd031d2fc62ec85cf17e1168e2ec85a2a687148c9a150b380ca42ca9e1c5f70b224f0c96754598bd6053c2da854ea81f053ca0754578dde41429a2c3e32689515637786a90e29514e18e869aa8a317dc2c89000a89f30542e98bf2a89b1cd43de544b8d72278a814c6b9205151263768716894b13c404984a4a88f430423f5311806a0d4c988544584be40e2a21c3e307f9510646287a18ee21bbc2fb87a0a87f228c457543d8b6e4f5a9e0c5f5278150eea1d85d30b9e322aa1dcce50bb2320aa1cc84b286f1cec1b25435879a29faa19c7850c921d52a18c5fd0bea3342a17d42f19ca1754578542f8b9e176c57454278e9e1d2ca13542da85a2a342ea8bbca85b173c2ed8a8aa8570f3c1e68a78a8531d8c37385e923e5509e13f869ea84b17f466554238ea20ef2a10c7830ea9507e5e685db15295076a0e8ac70bb22bc2a0ec5e10bb6322a642cc850bb2176c5604c85990a1784575541b8f0a4c42a0cd4191732178454654198bb2176c5425397a72e41d2a0bc3e7077950565ff85cf18014da6374936895972b2c2e785d515992b2e65285db159541368268f4a878b0d341e254138dba2302722ce45119d504628c8cc895c7177c571540f8456078a9c6c6bb2719503636d841f24fd2b8e2e885d715c5502e20f9214a8130e7c5bc501186b64042a03c0f9214150162e885d7177931f62e885dd0bae31f2a01c593183d500607f80a8a7ff143431953fd8bee1eea9fdc5dd10c94fe63b58b7aa7ef164c5e45103a2061cca9fac785072949fe3ae927ea73b4e741b253f38f0e05d42c153f1a0ae10029f7c39f16f54fb63c1844d0afd4fae28386b70e51197e2538e370cbd4fa63e587289d7f105c75f53e78b1e164c66553e58a1a1ca29f1c34d07c60efa55fc09311ea221c2534abb957e4f8c55d85d915994f8e2ed85e118d52afe2ee85d70bbe2afa9f0c05701554f7e56a85e118e54f764268364a7b71adc34c4f5ba42a3d6a9ecc4d709c61cba9b9c77f26e54f5e3e186bb20414886910853ea7ab33d42c68cd6a7a71e0c34a45a78bee169a9e8c47b00a6120a661c51b0a32330a9e7c58f15b14f363b4877119fd4f2e1de8205035140de81b865aa79305e42c053c78f061a7a9e2c7730bfa433a9e1c9490c35412e30e904b0f254f062fb8cc2a77f1d643ad8bd2a6e71f1c9b953bd8d721a629ddc01f04d54ee62948034a76f05d49a053b5826628f29d9c21d01c94ec65c383cb15154ebe1478670a75b14f49d5c89b119d4ea62958034a74f1aa474c53a58dde1aa484153a387264e86101939f824e06a29cec73d0a754e6e7fa905923dd4e663578716a72f0f540cc83bea72b18e435186d524f54e4e3b886ef0f754e4692a8717051a19c21f6c3ed07254e3e11183fca71b16fc23d4e839d060a646c94c998bea17dc64c538b8a36128a9c4c03506aa4e1e2958754a70b)) (q (ReplayFast.packedGroup 6 0x37406c860d00c2250c0378023125628cc0a7895103524ae449985591f1e3c7c1bd819b13964d144ec493380da4adc03782991d6524ae1d087731f2a250c03789951302164428e8f8f125625b44b8814f126525c64c080d9004606c40d48f1f03364f8c4b851918b1629649794fdd8bb223027c4c1150a421582778c6cb056a4762745c4870d913516037806d071d24ee2ed85d9127529162ec934c938b066c87e455b8bd63bc2030c55b074201824cfc9c509e2267a2adc943148a25f406e80d90c1a17dc7c48943148a25f42fb80dd01b21834030859100de01b47458f8f1d66156c929897987aa491c1c7896c8ab725f42ad85910f161a844be85f70b6a35144bc4e8b8ece01b4745898d0f0a25b449585190ab625e42da8ed49d1719b49b3492ba48e41d41bd90ea80c329144a18061132a25f42fb8f948f0303c48c8406192861e04a6b8a452576037406c860d140e2894a8b807100de01b40308f8f1daa3f7496487670f7e1eec1be866d13961e1452e406192861e04a6b8a452576037406c860d144a281c28c951712561d9c036806b00c2008c00b8d4508da4b243df87bb1d1622ec44a91ef026604f44a8822b03193a2e18585d70c36187426480f903d6031c43788250fc208540d8813d02b6364c8858e8aa593175c036806b1236248444a92c89a8b175c038806b1a8a246c4908895117e14e4ab0861a9a8b1d9c038806f00da1efc3dd83d50dda1a646a254d7948a4ef67ca89eb928617dc2fa8a0c8f0329143af874b128601bc03687811f2a0e6c4e5838f07aa0f8c4ec83c7277a27ac2da879aa77b1d9c2ec90cf0db6294a3c0d2bb0f020e6c95752bb8bee289295cc5f71f1301c4037806b1bee0a647c452af8bee269a923c06f00da48361bc83771d65291652280dd00da01ac2d08195207e491a6d4c39f12d929162d4947100da01ac011801702b628ee1158194942317d4a6b49f98b3a4aea4f1c5f124a526ce2ef853e930b01bc03687510e920e52339d2310ce5250e4a18a45297e278a4a1c0251b5228eca8a876b07420e7c4c289b3068a41cc4f2836b2a7e250c4fc813314224bcc2ef85190fbf1f7c3c94f8b8dd21f2c199872a9d6f225495f4da987420e7c75b898493c7278c4c283a1073629144d98a418b7e41ba4f1cda91482278c522839f1d6f26cc6fdc785255d29065208da90cfa4abc4d9839f0d7229126d4ca4101ba036c3824a41948201bc0368da9148a0e841cf898513660d144f2838f20ee4abc97983d50f0a4e9451d4da9a77a3e54038806f00da28ec3778da91d6e3e2c2ae9061142136a67ca85f100e201bc036806b25720a643c083951b5237ec3a9855d241a28429c8c6390daa246c48e891f1192235c3ee9390a77b01c403793bca84747941639422a3cb1b948f25561883a13b423f55178aa24bcc503858d14894efe3489522a5a741c413552338ee248ca951c6e12ac14a660539516a2a317949514ae38bd24542565cae3159540be106902ea3ab17648ea51bb8ebe4efa15bc781056d21160328844a0db1f34836513783d646ea25cc06525a512de25c87b5096d23ce94c904311e600440019136ab1301fc7e7558780a240d2a09c75b2825561630d89490f7d560e22685a9090556063ad88c0aaff0cc419580e4aafb16b4317557b821a437aa89c6a92a254976189925ca69316c49a45253a4a63d2aabcc5f520d555de365900f0d3d08863e4862b0c6a08848185575810a022c25e53d3aa4e54c2228c4510dfa4f4aab9c74b0e9a04c2056c0fd015927862e885dd13c1518ea3181daaae31e1c2c2556f8ea21d241c954fd8ed253f2ab6c1eb01291a3e3478754aab308cc8db4f718f0a1a6a7b0cf612ab23dc2ab5c52720f9078609281e0a8630d4483e4ca5a86232946725569806a0694a305567869a41daa4bc787292d24662fb8918a91f523c9c5426584ca55961219076a3d70d148f555638df6555439755618dee1b2a9c3c783270d557e043808907855576aae8cb50bb231caaaec5d70bba322aaa6c08b2a99556e10683beaab31ee47b655578bae1882aaac30d06261b2aaa9d2590d95554618682cea2c701148b1554f840a41f28e4c02f239155362078034965b0f341e38b2caa970594004886eaa930ccc17a5165878e4592aa3c76921e5551620b8492aa8701b4104812b277205daaa0c75306d553b606694eca6d71d7c9b554fd8ee653f2a9fc17520ee481ca9ec31b0509539e2ae8fcea823539ca088cacaa771e14a938754aa730c3c34b55378dbe0b7aa9ac39502561d52a99d527072154c63c39386aa5f1b3c37d82ceaa5b0d241a58034aa4f0d3ca93552b84160652a94cb630bea2d6aa93c351006954966d3855d1bf1548e18e82849f4b3e947e083af1e41073e0e781d3032d32962fb8cc899333264652552183e2244a947c0a7251d547e0ba838eaa3b05341b7551b8ea60e4279bc75f1e6d54662c98bdc994b326c2fe8ca480eb01a403a4ded9bda0ac4156829b1ba953c609181250ea94ece3b494f0845308a49d955178bda46baa8ac6ad147526fe4df86ad139520d61208834aa271b5c879551193d6298c4e58a450eea479e36b91e6a30f0f948c3550f83460f02a86c609229e0fe2a85c6e52a13179c8e7409d813a0cc41784027802e009c0358071086611f2a83c017004e01ac03884330901) (q (ReplayFast.packedGroup 6 0x560c37e80791499298e35087430e821d843a28a632b961134ac185850afe1a5434d807902ea05cc274831d102d0e6635089fd0d4e1acc35881330f661d0c3a087610eca1d141cc8a632b9628bc533844d027a16142bf86950d362bec0b984db063a08a489e80e4873304cc3d587610ec61ec43b285010a22141ca838a4d14c22f5c09e8af9147203941cc832f0e5528e63a0874502e608742c18a390b090e663b0876517ae29843a380e5063a0c7c1cc93f3873630ba526c7430e821d1422685850d2a1a6c0ba8173149936be37f957a94a71eac3d891030e521bf41144a4d8dfe205a315c58b13fa04cc3a087610eca1d143158bd3027a2bd4526858502ea294a07ec10301fa120a529c7610eca294c5e94a4d8ec21d945e9858b0e8a1134ae58a4d27e6294e1cd8c2a949b1d8452b8a530d4215e41158a398f66516c3d587b1031e575c2308207206118ae2c589fd0b261ab435a8a390c5601c42c586ad0d421eac3b087630f621134ad595cb1b5e583c56c8603206118ae2c587b30f561d843b1844d2b56583c3154a398e8a1d042c5857f0b0a082c35087431472583426d8a4d28a6583e3b087632b561434ae54a4d80da1d0c3a0960901ca1a6c526560d8a22143c679560980da05d440b4a39841601b43d987ab0f62120c0bf863519e628e403c903093fb1a843a187410f561d843b187b10e8a583c4ff8cbb13fa1ab435a8cb72c12583465c560f8d421d0c3a087ab0ec21d8c3d887450d4e1acc3588cbf140e282c660844d2c1b161434a857f041613a437f80e52c1714443998107090558263b1844d196d326e3b186b319392b663d987ab0a1e08dc31a49f18ec61d9456c8bb3027a326a4bec7630eca27c449f813d12f9581e3ba83d7079639f2b02c6e52c0719143655601858e0b3413446718ef219c2affc31b211a57f6141824d06d157eea788034abf348549b155f78eaa1a7c83c95f6a8a7514c34a55f786360e0414155f580aa02c2af9c34906d14f4e9e98034a4bb13a492e49ef93de1982af8c4e909c246f2aadc2072ab5506ea93941aabdf1ed40ef55ed8a4657ae3c381750b0957a62fa92cea1d71dcc87587beabcf14643b990e70bee163487555e58bce06a2af1c7b505e102b602680aca3f7148c8fd55e187ae0cfc1d855df858e2abaaeec3bd025a06a2aedc645254515362f5854cabb31bdc8de55d78f660772718c1bd036638c2a8dc74b2a35575612183872ba70c6c14154b983d603e43fd4f5f9ebe0ab4153829b1e993d7e7af828f053e3dfa7afcf5f05263d628b4c5f51ffe22aca5c87ba9dc717a42a74e478eba177c4604e399c7206e40d98e469c7338e40de8ee29ce739cc7064e7ba2d21c12739ce73036a39eaae5d5cd2b95574612c825b17a5573eae78b7904b22c7aae7c25d04b62bf2ae6c6ad0d661ad467e55cbab9634043558cfeab971a9c3588d02902f205c07255c9807a4432ae3c11902c9571612882ce9be337dc2e08df0aafb178cabe55c38d020a12ae0c25120a53a560f58e94ab7f1024265843aab7b0f549af53218b5a4c82addc12b02ed56e619f83b2ab6f461c1ff55b5870e0fe2ad9c08100fe38ca9eec1e92266058a965d3dd25953a961bb8ea4ab63014413555af8f8a18d280cc20b203156b61258315050556ae6788cb70b2633faad4c4df082a114aad3c267229256961a2805b06d51bd636c86f4ab471354264861aab431eb4177559f8dd20bbaacec6f10bf21eeaacdc31d05115666190871aab2f1e0c226869eab2b05d40ca55938896467a90dc5f32435564626184f6ab1f54b401a814506d5563628c858f26f214eaab2c3452aca54faac5c75b21e61cd481b556182aa16d42a55287a50e1efaa8ac7530e9a160a8f5c76523d5535e3719224a6cf1bbc909913f119225061ea88e512814d6e62b83d7183d4d361f483faa66b17a425f52c98c8a1a5a95cd3d90df21b2295bc0e5245b088c1f583f8a3b30c5c1f751598a56161289fd2632192495289dc22b07f143a61e588c0a0b70ccc6d4c7cb07fd28ee02f954c941b12b491649d19176246c30d870d0f7521b682d85c4907301b4a3081270069126e8e084d90afd12660fd81a6875703ec89f40078e1e03ec18284c300fe001c853888110da4314245935b0dea0af424c849b0b821dc41d783ab219d001e41c87fb000e0aea4cac24305052636262855922e52606084806b041a44ea4bcc4cb081210e2129c2cf04a61b224b8c12726ad25b60fb91589267040c26b84ad0156007c24948b98fce443240cc933117220642c580dd01b218340308943074217dc4b8896d130a36a24b8c06f00da25e24b6c5f700e201bc92986a10d361ab44c6493391720e844be492b8c8a479245cc8b91256289245cc81901ba03643068061128601bc03688b9026624cc7ca899512da272c1c7839507aa0d348738c5313b2246c503885d029e43a44a8819b146525b6099896d0b6a281a4b6d24718a524ce40c89430b7e4aea45cc8190b16037406c860d128601bc036806b031a083c49592bb045625442ed861d11723ffc87383d5248e4cd2495c5bf103301b4035881903250e5e36b83969033008c00b881902b601b40358a3a903301844f58f95125625f45128a0d026601bc036806b073a269c1c79345029e06541ea89d1127e083c83a81c71032246a495c9eb1f2a) (ReplayFast.packedGroup 6 0x35c0698089010e023c38287990ea2067e9848a1e811f0354015828b0116376c26580851b16021c6d680891ba601a406986a11bca199453086cd0da21eb437286e30ea21e5c4b189e726123414049808f033e375a682c0871b5a045c08c8d9102fa366a3cec7490f33035c06a808b011249f21e2c0d501a6022404383c50f321d343c293088f331a8488787990c8a0224951479981ae035404580890d4245ec3d687990f39085e0da8216878b52ec1e24a3fa17210ea50fd45f06590f1606a802b010e0f144cc932f13ba287c4e785ab07ae367c1bd82831bad287e1e2899914ae1e141a283910d62299c00c91a51dda45221e2ca5700320224015808706b2287c1e289dd04d609746e58dab075e371a50fc35914ae006401589cf28be277413583d704ba372a3cec79d14ad1e7e0448087242d1e763588a668efb1e743be8a1f010e36c40428d8d251a25540da82391b7d1df6350877d0f321eb4507479d8f3a1e7c3538a56943f035c069860b010e36c40458df1146d1e7e044808b01ae0354350813b0f321eb43e192908f3b035c06986a114c216fc3ce879f0efe28fc3068a1f0bee37da651c14702de16840c94a4d95aa175c5784a398bb6175c567497d8456053c51e490589c6124a0f9c2c703e6229e179810101551ffe820920f00b658023f1d27925f61b2a3abc3d10bb62302256c6d5273112ae30b81ed0431126e271914e881f08ac57a414182822eba1ccc48f0d910cb677681348573403492a4229920a3492110c39f177508761cf8b7281fb03f46ab837b1a5d050620f8ba081fb0de41bb8d2c81df0e845bd403b8e821d142c5840f194608a43ab8399045608d44be817f02ea088407e803b028215fc23e821d01c6130427084e9273e126c1f8832d1a1a34546888d131a3a341c18581f100d2020c4bc88772172431485f80ef1a0a016486392f70152342468582d1047e0ae224dc7430e8e1eac3b087b107f61cbc98486bd2b5a565a196c58b081e1d5c1cc82290456328c4be87450e8208d40ba822101fa00ec0a0857f043a4e7c27484e101c61d941f882a505320cb451c83330512099c6a4432d8e861d8435e86632b2e422c6a78d351aaa352c6a98d510616548210ec7430ec2039410e905722564974acb86bc843b1d0c3a087ab0ec21ec41fd917f06361cbc7e541418e861eac3b087b1089a112435e956301c900ee07e8757081e328c4be81751a7a14dc2c5822102fe08d41cc84690936343c071803b0282443407982991abe44ac6ac41418b16103c65182290eae25f40ba8221045608d424d80e302fe34f429b80fd08d2343c22f8d650e8a1d042bf83990f561ec43f087e310ea1ffc4bc8d6712e234dc0a08d21095a2834055932b20ae015c1fd8e3d05dd050608b8765037205044828d4d05a2099a07ec757043a103c651822912fa05d469e85370b1608ac110817f046a0e643d587b11a360cb401d88a7149a03f469480e9221a1f8443a84ab20ae1cac8ae83fa9a7b1d843b187651a7a51ec5d74d3d87421d8c3b294dc914f08742078ca30eae25f40bf8d1b0076162c0ba8765090635f42bc80f51b0a443430987e7114e1664529c3a1270925f62c583990e821d14a534757881e08ac5298ca30ead08a6651858b0ec21d14114897d232228924f8c4490b091d5e4f885930ead328e11c840f8b1604cc207819699372f1c12d8b0895b3097412c8b5c94c71b6c2548e370cc1209e88690d50435103e2c581330f5601ac0c8840f00f2294c20083fd0622209a529c7610ec61d9465183a11745209e3a187410f621d140ba8221233e11242bf917f09c21b22207c537043a103c23584771ad5103e10e8a6300ee1d8c5298ad91ad635f422d861901f235c4262821b1046209c85c8891081e4b1427a4ad98ec2119c2388d651ad2131430c80f90436208c41390b9112210fc27c86630e0e1af2531cd4708e234fa529c1b10b1604cc0c881b314a611c49d08d3694a7162c0998191043a4e8469e4a398d6e28e2257c2330c5d03f6240848301fa12bc8e24a4d88aa117c6b5440f92f2100c2078439098a35ca255cd6b065a120c6b8810d0a2a25e42558d76942f18e493d49fd81ea442a3abc7610eca1d5a4e0c0ad032d1d5e5dd87610ec6328c09e8ae089370e6411487410e8a126c072462ba5e6289229ac4e90d290e663a08745040207f42c1432d8e821d14224857f09b6120a110c747044108a63a0874500da01c42c24221aabe16aa10ec58b0ec21d8c10e853713fa18aa10ec399149a14d4350858b02661d843b289c1177628a466b8a25027a1a9c3588ae119b633741108cd1043a294c3028d41194a35ea10ec761144a1ec451487430e821eac27685010a22141c63d832d043a36bc11495390e550cb63b08cd70db62894514876517761ecc3d587572bae078c0468885078e0f346288b5703460cb4adb42218f661ec456c850d04412706350858b0f661eac3d885930d6a1acc6658cd51432285c28691091382201a526c7610ec618ae64d8ca28733162c1cc862a94731d043a1844d0d2a1d142bf84e90b0a082c34d87ab0f621bfcb05960887331a844fe86a70d661ac409987410f561d843d887650e8a0e6453191030e521ccc5268a6117ae297409e8af9147244f422484e90afd44f63d9822901ca04040f14a4d8f561ec4394874325ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5d40cb810f1c36039c90b84571c2e42dc43e87e92b92443414c8e0b006e37dc7065217821e386c0858e0901ce03440668e15249e442c3f4889109ea184430b86071c3d48360f582fd10dd44f61c38e13063a11740b6817100da0dc404584e301ca039c89e8e1d0302382443492078d8a383a434c1eb01020c0c06390a110d206c48af83e11c0e0e940d3517581020c0c85f513d80e6162c0cb810b0cff0aac708445d82e201b426090d51b1211748ba867f1c2e132c269913d1c32388c706808b063a039233fc06d02ea435422e81970cfe386c6c4845f23870ac4710467f898a130c26384c91c2e386470f8e23011656a492e867f1c21117686a8d8902ea117470d84c50986132470b8e191c4656a434891a38532383222ec4c102ea05c422e8e1709a24bac70f50d5830643528c8c29d1c4144be17d83011c2244bc707513589ba4baa86ac17f21aa44d470d50d582ea01b426284c30992385c70c8e2301161054ad490d50f0a1a4403b9532a2eb05d48ba8079032d45d6922810b098a130c2648e111c2e3864711867f2b5144d689a8109032d44d689a8196a27b130426584d31c32388c04580e506260a54708513582e201b426084611c2e132c2698e191c46022c0729115863a0c4c706910f8526384286ac08b098e132470f8e2300f245fa738c4132451223e07c820f00d2130c041888f1c2243ec86a888d217e07ac0f681e903ce384c70f8e051c0e39c46a981831c3939c63878e23274246dc994488f81f21024261806b020e11c49278e711c3e223c0f581e903ce384c7028e070306021c70e917f22ea388c44690b912f210ec2a8866d220e0e1c706488f88e2493c73480f9098618648ba888f2207209410c4e7188e2493c07c84c30c2e13d444690b91ce225e286ad0b912f2154486a81eb03d2079c7098e051c0e441c1c38980a1ab43ec0348083098603e4437888908f203e42618e1d21aa45d287dc2f705f20bec17f8e0f1c1a388c12595c2a1ab11c4927500d8486382c78dc2a71c413b762648e229d1b382c151c2a31c2139e60838e1108ce0a8c7104daf89a236bc70f43ab875626061498e0c892f21f48b943ab820a388c18e868124de0b4e14f8e0a820b39e40bf8e051d1a38441498e0d05fe134c08284711c2a45cc43b887b21724314821888d07560dc41bc95ad1c26383c0ff831b211a0a0c705823d05a644d487d43ab80d6059c0b4923703ca07d40fb80871c26387c18d898101ca386c270849707553a3673c84d308e238548b9887b20863a341bc8df09d1b05a40fa8df09cf71ee470f4e799cf205fc7024e798ab239a2738c5551cd311e470e4e43854e382a720c8a90b3138de8458df784864b4a6f8c3f11c25379607d871309f1376e072831d1b8f0a5c7064dbf88f238826d9c37107d60fc41f18e09260e07a491b81629b6311dc70d4daf8996131470c8e1b011626026d5ce09022207ac8bf8e128cff1a4433f8e0d1b3f0a5c7104d91855636226c6d2791c1d36161508e0a9afb207c07c81831c3a186410c421b843635ee14d8e208437119c70b8081061219b4269817f1c1211c470a840500ce11dc23c8e1b1c3a10ec30c80f910f642e441290bf043607b40f381b11c3e25c470346778cfa19da52cc54914b2252a6bbc6190c263c9a2bbc523234515be2c98b168acf15bc2b387548ae715cc2bb90789ae703c410a4d718afa1d526b5d527240d35a62f684b49acf125c746849f1c35125e25084971c3135662738d589acb1d946afc24304d535669df86910066114a6abc1e91aab15640b44d53898a4c626a8c115108935062648d4091d703a44754d4f892e352c445cd0f1115353602e815a9a97125cac84d4793c20bca6a0c0f509f244548864d3f8d66336a69bd27924ea0bca69ac6f7259134be3f884b9002210e2696cd2d1eb20ac46e24d2d854a0a9c6f149a9a41a26a2694c2250c59347610381aa9a271d443619308942b04b40d349f79e363efc7698f4322ae39a24b9c5df0bc231ba1e2c5232841008601086b30789256e2f3822d29e90f161e289f71315237e4ad89730792255a1e2c0190056237c1e28d12926b34744bd4931926a0f3c4984935926a0f444ab49fb811602248b349f393e6163c2c98a1493e727cc2c889fa9a4b17dc2af4d2189e2188268ec58f12fd345628c858f0a75344e13491a49a2321dc687c87f091516b62d6880692630f344984a4f8da6283a4fbc3a10041256e1e383cd12b5278600c802b04d5277e4f089f70ba6277a1e2c3c50041237e3cf88de878b3bb41e286b5149d0f16359802180420f12686c0850112408a010c02101ae00b435094bb2582114a685c6e5141d342637590149a0f022c04491c29a0b1d343a8869493cf0214044929c92c736cc73849599c823b740dc8e788f87021400c8089005609ac176479789962562010c2b100411df628e85c4833f06e4721408f8f3e04d2010c08f0efa1e5c52b86a714c2035c06a80d30042032404480870d42205c3588a67033e1e763a693328f2f1e5c3e186a1204211d4237938c8f2f035c06a80d30042032440b813b0d4216fc06b80d50116022473d87970f5a1b323bec6a125620f1652b80890d4e1ac453095db14cd023e04783c50d421df49588a608efb023c35086a72562295a047c3c50efa1a843ce808f0cd22684530408f81aa) (ReplayFast.packedGroup 6 0x38740af8e0d06120c047118e0f08de10fc70a90b9111a13d43628d66a33736fc70982051c0e01fc1068e1f1af6386c0fd8e09098a03e40af8e0d04ea539a6dfcd7b1c3607ec70484c501f223cc6c491331c3a057c7068307284219a46df41fb9af6386c262815f1c1a0eac0fd820103fe36247038e1f1c2603d42ae890aa26735ec70d84c502be38342ac91331c120eac0fd81ff1b12381c70980f5121544ce6bd8e1b03ca03e430c9133233535ee0af8e0d2c1e35ea8cdc15f1c1a355c8cd9590ac1f580423b8d88ac17117c70b560182be468aaebc29d1c1956461be8e12a97303dc07992e19c1204146c4519b83ca0824102820d1c0a48dc9708e1ea2231a14142498d807a382a0afc15f1c0a08241058e131c3e58048d5415f82be26348884f1b901a21f421f415fab5a383c04080df05060a2403280cd222204147048f1b08ce1a44232846102be38847118e1d1c36384c18284c90e1a03e430c919b29713c6e06f82830486382c14495d71c2e037c14191112b5a383c04082431c16079471184d3060a3c6c0828e0908f211dc70e8e1b0ab203e4697498d931a198cb0586810d0a388c70b84711c2a0dc40828e091b62134c20280f92b2210ec709887b040a0834821923712da387ab05c27f02ba4dc6710853528f5263606f926f0512382c1b8898d1e3541162698e22931b0414704847908e2119c23b8e1d1c2a385c70d8d57208a2632888c0df1b1244449379532a22355ec71086811c464444702820904164dc2888d57b1c421a0471186851c2e134cb07960b1c3e08341009110ac1f362406f8283048654ca888d1111c11582e70b855d0cc607941b8960aac1b41140b4560b82d25826406887d2b85580606f8171132a0a2470595d78d023c6aae1c55d087d56de1bc8e12a22336248889532ab23079418584d32b22157470f82071c0e48dcad5c07f1089564625c90af0102003470784410cc649e2888d57b1c42362407880df048644448bc926f1c2e198c3408e2309a646d470a805f25a555ee1588d88aa430abc6c453719cf6384a8d3c2e1067144461078565a1160fe20afc6910d0a057c7108d8904860aa4705415f863600ac082815f1c2e1194225937082bf0414704824b1c1e388c182808104fe090c18d8649005e198c68f843509a6057c21f91a71c0a082497f95630d0611dc83c8e1b0aca03e470f81ed2221469e0828e0902ba07a425c80f9234e386a0afc02f0aa2558c702815f0aba083470f45678496383c04082431c0a159c18d855d1c3e08342a8866329da057e7058e050ab238742ae8e1f047a00ac01280e509b6138470d8e1902be54846c4415f881201a401e90b7122621dc0af87d08acf092c70782431c161544019802b004a0c14711856722fe387c2ae8e170d224b5e27384528acf0c1471182f91c224b5c2b35563841205daaa5c24b2b5a552c29a4e4389c2387a29ace05020a38249c2830f1c4200841b8806f050a198c3c28e4303224d8423a84651c2a386c70b8405098a10ec43d9043215205a40b18e070aba044c70f8035040e191c29a91b69c87390c710554b9c4200848068e43061e0a141c6806f08c205c40b691b7006a13743238694aa7349d4a99c2a51c1512ae07a84aaa4771bb4386870f1c42384434292fb24f248ea3e9c4671c41012e025840501f21314034888d112242e44c69173087638142a885550cc6387c93c820b1c1e020411f83050fa61fec089938502ed379671086171bc936ce97d83891a3e0e043aa84711c2a101418d8daf087621ec8218db2aa430a9c6df54bb881210ea71bc3791c0904161d581051c420a9c1568e0b1c22014471b51ab8f72388a6aac7b91c2510f62328e16875738346bd810588ce385c08294bb1c46384c1d58e1108e20c4c23c8e151c3a46ac706837702fe38142ac81f51aaa203443e843d22e6130492751ab8e3a1a048d5906f0d79541e2388e14a9770fc41d58e109c870144721547b855a3842a2dc4651c39514e18e8e2301c6037c3dc860f1c3d50860fa806506fa4acc85f90d3105a003c13c52b38012002c959538da71a03ec04082f722231544331844d1c2e01a4888539f85ee0c3c1888e0d1c2609041be939984f22024762538d9c46134c2268e16a70b07a40f58e05070e384a96bc6811c42034406680cf01924b5c6c491b705454b5e34082a91c41449608382a51b11159e0838d89021e386c06782991c1a159c9c282848acf041c6c482991c1a033c8928e170ace0a12892c10b1c12041c6c481e90102018c0878e1b01ce034406688f30aba57242a88e1f0fc21fa43f2886f112245d41828e131c4645ac38391250c19159e07381071b12043c70d810b1c120a64706824d049e00cc0688d1f08a6159c70e95c90c321f9c41292d6a70b347c26184c5098e386470b8e1f0ae656a2999c31b1a3e00bc09693330eaa54c43c1828aa66700bc18d868905094076263901ca633386c084930788be4bde6c492f3855e388296ec20d0c1d4b260838e1108ce4b161568e20900f1f2439987b5100d4a8e4468889215a552a948c08b0042386471084771c3649f6233888f1c2d493e33186690e0a1c7471051b780d6041c0724971a36e25c2914c07f017a000470383e10f02485e1d281b1034d00de07380cb2b92443414c8e0b006e3834121954c9bef01cc085818d08ba)) (q (ReplayFast.packedGroup 6 0xc2471186c51c320c1c7098d8d0776381c1d282fb1c22057c01482f7071646dc6c4802324c2382406281130b82068440888150fca220424680051225363670682fb1c22057c01482f707160c1c709802301ca0c04707802f0662414a1c5c0231c1a363470d83011c1e0bec70883071c260c2471180b705ee044c0af8d1f09d2387c85b83ef07e20dc41a88e090d86185ca9a838b27ba381285bc3091c46138c70c84e71c2e10242748e1f0602383c1838e13018a044c1d283bb1c0e17040d08815110212326c6c3091c46057c26e912e9ab3385422c92f2911713242768e191ace427c203888a91df0c242ae866d27311f6e26484d3099e386c70b8e19011623da008c1f500ca03d43ed8a130fc21f9443a880302d2058c2a8800900220af47118d591c2e131447791750cc63632509c0f522191f6e0fa806501ea00040028003007a058c705880d215a49d443e866311de385c3488e23057b132418590be8097385c15e86630cca19b47108e0d08f249d470e8e0b00961bbc48742bd8c2e083c2f88e17080a131407a84ed02be10ec85c888d121e1c3471084791c3a18b42aa86f30f720af43ed8e130102284c7038e0f0b020eec0d74dab9c2a385c20284c500d2022c07a815f09c236ac71190b71c1242f40358107236e44ac85583111c1a383c709866d03d628fc8ba50bd811613846d58e231c2e38542768d8908fe42f4331866d1c1a0c3c97d9279050a00cc92450bd898a03d48da50b782be041408590b71b1136ae2708e171c2a13b40af8313236e362423f8dab1c12042c85bd12b234536ae38e815f09c20c4c8db8d89098a03d46d58663236936ae262806901ea1b148b58e0f1c2602040f58303217e1f948854d4190fa385430c80f509f6385c03484c51aa610148b987070e1e10ec2aa8e230cc6387c362916b1c1e384c04081eb241a207c10c44fb8c3203d427d8e1f098e539a27dce150c3213ec2338dab1b12388c01f870f1a8113ee30c80f51c421c4c90384fa9b57186410780f509da01c4190846708b2362470a910b0fce1fa44128891213e022c6d58218a13f03d42768e191ace130c27a47d389ce057c18991b700421f4a6bdc31321bd244e078910c8b2b134c0348305010216540fc823d1c25165626983050102244c2ca866d1af51656040830509a601a407a87fb10fa21bc3f08594922701a407a87fb10fa21bc3f086630b2b446447742bd81ea01a408284711c1238540f690bc847b03d41f88e0903da427c255419d861e0ce416886ed25f610d468f84e10b2a386485b8877218a21fc11e86832336383c182935912260af41d283db033a384c70393532bed466e1709532847b49e41428e0f047a222618282ba8b2b198c2ca8d89111235eea9c8e0c911340742cac15f020a3824948888f1c32138489591b71c1a0c4c3368e22897312e421c44f9899213e21d5c15f05ee0bfc1d544f983d2019407a86190e1a4a8c27c43aba36e38420fdc8310e61057e6bd8e1b01ea07ec70b815f1c1a0eac2638e1f041608341038e051c26381c1be85951b1242a414e90431c421f9c8994599a21638522cac1fb1c2e516c0af8e0d1af6386c1d584c71c3e0834709820b1c0a0df41008e09040e48dc07a843d8c324f721d5cd7b1c3603d40af8e0d03ca22241d58e092c0236248cd92e11c260824102820d1c0a381c91b8e1f0c2e10f470e855721f21fc40b281b70612203444888a9121e13d42cc85950dae391c3b494ea887b58046c481fb08794b866bd8e1b01ea2224b008d8923360eac704815f1c1a019c0f28307018e20949708e050416387c30b8218a5c3057c70680671af6386c07a919b03ca0c1c85f882d06fa09e40078844a33735ec70d80f503f6385c0af8e0d00fe02f47038203040a081c7028e131c3e50842ab945aa267442c22c8e148757057c70683ab203b0a646c440f581ea03e4970488983f6385c6bd8e1b02be383480e8d89020a3824233845b08ca388470a8e1d0cce18647118dbf03f6385c6bd8e1b02be383403381e52266466c437888929cf13d4903c4950b0d466e0af8e0d0602481a899cd7b1c3638646b38407111613d280ed01d02be09d4706501d83f6385c0af8e0d203a446e70a8459232140760af8e0d00ce079488587e104ee200c437807f0012381c0b182031c0936fe04080831c1e1b1470c41fb9af6386c0af8e0d00ce079407080df098a07ec70282090406082c0fe8e131c0e387c704830700fe03e485f90b92236362480e87071b7e155470e91331c46466c3318704a33710ec14e84051c4211b470a51339af6386c88d8d8902be383403381fb1c0a07f470480f9098a080c703807f03ca08247098307217e1f9485c866d221a001421d4dbf82be38340fd8e050412384c18381e50406381c03f8d7b1c3607f470480f90416387c033901d0e0e131485f90b901c2037c6df511b9af6386c26281fb1c0a080c703807f03ca057c706806703fa382407c82091c260c1c85f90b90416387c07080df203a1c1c88d8e1d0aaa36fe21f92670cc61c1471141fb9af6386c262815f1c1a07940fd8e0901f236fc2ae8e1f041a081c7098e07246e0c1c1be95aaa23711e42378e21223638526dfcd7b1c3607ec70480f9098a36fc70982051c0e56248cd8d7b1c3607ec7048dbf1c26083470f8617098a03e44798d892266) (q (ReplayFast.packedGroup 6 0x385470e8619213e350470882bf0fa63b7214ec29d22663882118c0131c0a19dc70986c1018607a415f8e091c2204146c48309063608c2360c0131c0a044c0b146778026381408981f502c515f61578e10857f004c7028065000a044c018857d06260c3c188830d1c4638347098e0f03ea020415f90bf01ea386c22f8e210cce1cc4418880b2351170640487308afb004c70280050226008c014815f01ca46dc073810b1b1238240f48163108a15ee8218001117108c6014802302be03940098e05005e347c0fb81e903de387c7048e07046204b413682848a27388c3488284899b004c71b42bfa15a20b40b591210e61004e00982bf222a388a15fc013099a3844188830d061e384c7078e0d057e20ac289866306ee1cc2289c2bf1056004c2668e11061e38341888e13061a383c2898e1706ee2422289c013099a384409383111c2604a4071803108a6411c73d42bf824e381c00984cd1c220c44709830d1c1e0ebc1878e0d0482001486282be899b364400982931c1a0c6c082946886130a5470640138052057c00983091c1a0a4c70881a1a36e4072009c1a10026384c1848127071a13346c480f301e23844267c3f11c11133670380f51c36135c70c84db1c3e170426c8e23020a076c26684770d3113360828e091c1a03d470d84d91c2e19b4573821309fe33820d0c3091c1a049c70381a103ce08f670481052039068626080131c260c247068067024e381c03f80050ff242fc3fd88b7217222040958e230342137c27084d71c2e387c70d866d099a101470a82931c2246b47108471047a3622266c4c1087506860938e0700fe001426083091c1a019c3fd88810256386471184c100fe001403387fb110242fc85c81a10b82387c2728e170cda52ea0d0c4c1091a10242038e171c2a116c22c91911b1104ae26084e709d2138c70b8e1f03423862009c3091c1a019c0938e0700fe00140f88013071a04ac26084e709d2138c3fd8e171c3e386444081a18b822432095c0130612383409581290052347c0d086771c420a5e0af8297053a38448db8d88834300c400981a1071a049c70383091c1a04a409580290046057c07284cd00ce057c68f84cf0eaa1b0c28944cf8af6183a0d0c013071a049c703807f000a07c41848e0d00ce00c4094812b0052008c0af80e5099a1fec44084cf1026044c68f8e1f0d8238642e081a1075e383c3618755091a102470b857d25ad1b0670380670d8a144e41a8e0e899b347c2898e1f09a2133470b8e1925ae1b046b8451382be347c3438e17098a386c28984cb1c31144e38285130d821d542bd860c8d0f15e496b44cf80260e340938e0703e20c24706806700fe04ac0948005004600a40af8d1f018e130407284cf1c3e1fdc26284c31c2e38642bc86872b511fde00981271c0e07c403f800506123834033838d018e00a4011815f098203942678e1f1c36450408487b99c221a4e14a8d88899f131c2688e1b1c2e043c98c8e10871b008c014815f01ce03d407284dd1c35004e011802902be388c00980e701ea039470d84db1cf5004e71181271c0e07c41848e0d00ce01fc002838d099e1fe485f883121721a4c2a887b91c2e19b422080130fed1ee62bc8e7a8d2739ec1848e0d00ce049c703807f000a07c426790bf21721fe441880312342385c336837709ab45b413c44cf8252049c26a84d3099e387c70b8e19208e56a21c6ce23061238340338127004600a40af838d0e921e0c34984c109aa132470f8e1b20061832349ce231c0e07c41ea807f000a00c400d8023005e031c41287b91c3e1a4c27095f10da21b94a3082ce8d2707c4011802902be03943068611046e0864704438d825604a468f86450ea90c2609581291a3e0c241c687550c8a1a3a345c7f910d6457a136c68b0d261d52002c2f7005e001413682828607386c08781092a423842136c3031c4609b470b8005018a044c0af8d1f06e20d4440786630d121c0417d9531025638143078e1f2c1225b2407c00505ee1a3e01782848607001417b802f0dda0c2c1828e131c1e0c0c1418285237a1b941f182ce8607001417b802f05060c1470786c705fe38441858e130dda09b470b8005018a030405b82f7022600bc1b883870712381414286630d2a0c0c6d98d88860746d40b18e1520864c543f395c91c1509b60028d1f04da38641c58e2306160c0c709438b806200bc92186910d820d44347430385ee0014017828300520bdc0af82ff1c2223dc70d826d1c32001406280c1016e044c1b883871c0a058c2c3880d24761254a81426d800a0bdc017848707160d441818e13070e09b44078e23060a383c82986e5237a0a12407c0310d224b5c295933302610c0e1a880050062347c18583031c46383c34886c30d1f54c496b426d874a0e2c1b880050182044c1c38e0504da36240b18805101e1a3c27384e51c46387c18281a11c1e0eec703468f85ee008c014815f25920392136c2f7004600a40af826d1c3623dc26c8e1126320392136c0c1071600141c38e0506e2044c0b190430fce483c017826d277e388a136c01b005e0c1470782c7142609b44c6438b800a0bdc184c02f05050c1e34091c285f71a2434740059c1a0c0470783071c2636341dd80310052008c00d945d07160c24711802f1a3e1b0c0028e1f25ba14ac9c4857b0261001670683011c1e) (ReplayFast.packedGroup 6 0x38243148604826303cc70f803102be020c0008e19221a138424987e90c0e12544489126825b03cc70f812b0172385c0098e05004600a40af8e1b2382136c70480e503d204246c483090aa215649758e1c8257008c014815f01ce03d407284db1c3503ce01780f31c1a04ac18d812d06e20a0a096c0f31c1a04ac18d80131c0a07dc05c8e170aba031c703812f025a0014089802f1a3e25b4406887d0262434c0408083001a383c70c84410cc60a2c36383890ea904c60178130825703cc706802f1c26133409594b91c220c3c098c29d0cc60a12095ce130172385c08980131c0a13340fb855d000a434c6df91aa81e703cc1498e110172385c0958e230cda04c40098e0503ee15740028113053a4acc86941318172385c0098e0502260c341888e0f1c260df42e0896c825736fc1498e1106260e340098e0503ee02e470b855d000a044c3f840c78172385c0098e0500ca001403f81ef0342384419494b90cc6031c8898e1e818f04ac70981a11c2208c40638e0d0172385c1c5812b1c2600a40d08e110462008c0af94b908ae039400981990062006c15f837107de517409842bf83423844a5c8302825706840958e1083430afc71180c71c1a00a40af8313071a068422bc2bf1c46004c70281ef00fe02e470b8065000a130427184e90ff6386470f887d0812157421c4329802638140638e0d06f6384411880c71c1a02e470b812b1c260ca41c5cdaf0d250ca6708812b1c2652e415f8e23002638140f7807f0172385c0028113004600a40af90d30aa215742ac8e1f1c3a13a48bf916b226a1b84306926b0222189c23c8732825708c4a5c82bf1c46031c70680131c0a07bc03f80b91c2e019400280230052057c19490a7121621fc2a8855d1c3e04ac1a8d4ed01c90ca605c8e17004600a40af84c1098a039470d81090d2508c6a5c82bf1c46031c7068013033255cc70280b91c2e057c071831f0632384c707837d046213442628e1f1c36183c86e852b21b10afe0638e0d221e0d4407180b91c2e031c706866d002638140af830d0622383c7098241273e0df447785510ab20ca470f8e1d01ea0afa1a8c0b91c2e031c706866d002638141a8837b05390d460098e05018e38341bd83298172385c26980131c0a07bc002807f00ca1fec43e87f91062031c706866d09a90a7605c8e170026381408980230052057c07380f501ca386c26d84d71c3e241c70c40c7805e031c14e94b925f2384214ec199018e0a740098e0506520c5418d8e0f1c260de41184329818e1a3a14ec0b91c2e004c0118029005e057c26084d309a2388c70f831d051603941a88131826214aca7640c7833202e470b8013004600a4017815f018e0c6c14e828306e20d44098852b0606130426880e529da387a181c0131c0a07bc03f80050226211214ec6630172385c0098e050226008c014802f02be039c07a94b901ca386c70884db09ae43d470f8e1906e2241a063c013033255cc01780c729720a72063c013033255cc01780c7053b384487a83510725031e0098e051c26031c71086811c46133405c8e1709a607bc002807f0226434c2a894530ab238742ae8e1f005e08c4707829d074a0b3c16886e52be202e470b84d3002638140f7807f00ca00140af83290e1e0afe30686251c350a760098e0500fe07bc0028065237108c60098e0500fe07bc00280650d15031e70981990172385c00980230052057c3508231063a031c26084c506060392063c013017206643508231063a0e3470281ef00fe01940028113018e410c2668162846355cc68286950e9e04c2079c01306f6381205cc2310026381414e80f31b1202e41188371005e1a1487a857d1c4103ce11880131c0a56dc05c80230052057c22584672592388407283110636371c70840c380263814011802902be13e205cc0131c0a044c01882bf08a615441c58e1b08c2362407980c30172059484d851281e70afc1c58e1b08c23624009845f1c423814011802902be116470f81f708ae039c07980e51c220c3caeb44598716386c15f823100263814011802902be116470884f9a30a043c709912b06fa383222cc38b1c361184983438b857e004c7028023005213b407a857b1c3e13e46c4838b018607a40fa8e091c26498470892f708b2385488587e9112213ec27b84950b0e359a27dc7070e1e45ac711438b80620afc229801309f2362407a85511c0a0014089816508ae48fc8218e190fce0e2c885911b1c1913e601882bf08a615ec70f856b1c3a15440098e05000a044c082846708b638247108e1503d2186427c81651c4620343e988911c2213ec84f457b81ea13b401882bf08a614ac2a880131c0a019400281130be207dc26384571b12041423384651c12388470e85830c5a1fc4951890f0c2a1dfc0e286a9148d115e01882bf08a61544184c0131c0a001408981650af61fc215fc23106e2004c702802f01c60a2c14ec37b1c1908c60098e0500ca001408982310982139426f84d909ce387c70c8e1b1c4607dc04180f50ff6434c44885571c3a115c2318e151c421c346a542318462410c3f383091b120a7470682bf1c221666a5c910b1ab1144e22a85988717347c264838b1c450afe017815f057e0c3c3ed8512853b0c246c4823120861f9c14a829d1c2202e415f430984622034448810508c2116c2328e091c36)))) (q (q (ReplayFast.packedGroup 6 0x8fe70681a11b3d08f610d8e17034238841188e0d0cd2012c7118021020a01ac0af80f51c221c4c70d84dd01ca0c7c1fc40f58436385c0258e230342388401081051c1201ac0af80b506260a7470d80e51c3203d426284e90812387c21d81ed0c2e440c43d42318096388c0d0900d2a45086e0d0804b1c461f4c9628e1080970684710802100d6001402586670cca383470b84611c3603d4264870d0436382c0288243006a100c20684151c2a353c70c421b8342388402586651c2e39e40d08e210096199470b84611c36199c7068021020a38240af845b08ca385470e86191116137c89582a280970684710804b05363832025c23d038a086c70b84d30096386c2358e15080a10ec43e8069020a382493c8e0f060a08fc9c287fb2972384493a8230847f0684710933d26723a3211ec21b1c2e134c0d08e210096386c2358e15080a10ec85c80690dda00840828e0900d600140af8699047a014412180350c8e1a5497f87851c0a422cad6908d03d238447078e13297245d211ec6ed0342086c34c8e210096386c70582312a960a8a118c1a11c42012c70d846b1c16086c70b84d31c2a101421d8877218a0424010815f1c1e3a3411f912b061e140419c82d11111012e11e8e1d0436385c0d08e21055a384438680f5020a38242378e1502d6012c85c8e1f111a36ac118423d8482071410d8e170342388438680f509a601a401081051c12354c4468891217210ec21f84090aa215542ac8e191c3e381411e84e107561fea120c21b1c2e068471082ad1c22041c38680f509a61bb401081051c12057c34c912b048238542378e1d1aa6223485c843b087e10242aa8e431c31090610d8e170dda068434c8e210042057c1568e11020e44ac38680f5020a38240b5804b2172387c44684e10463352c70c421b8436112c10d81a11c42136470d870d020a38242728e1f0c2e08c467b84650c5908c610d81a109b21b8437693e884370684710947b0342388401083ab020a3824035815f020e42ac8db912b1c1e0c4470680810482086c70980671c0a07ac230837d1c3609e407a882d05790686118828b1c2243ec0d08e0508ee386c0828e0901ea39a40fdc4c503d215640fd800d1a5d0a2e0828e0925220afc1458e22857f11dc70d81051c12057c3e9829d1c2e223c70c428b88e2385423b8e1b020a38242338e170096223c70f8dab1c3106866d8828b0342384423882d3057e387c2bc8daa85a70414704927d1c310afe0d08e11020a3824948815f053a388c23381a11c2211c470a81050096382214ec4e3062646da145c1051c1200140af817721aa060c70e846708ee385c70d888f1c3208f42388e15080a0a2c70f8555087221d46be428b88ee386c08284671c2e38244478e19034238442388daa847b38240af81ed03ce387c70384e112e2181a0d0c1a10463119c70b41a1aa0e11e44c090fb020a382470e888f1c32101426280f503f638140d082d283f707a42ac84b883430014035808b00a2090c01a8417020a38240af8d1f2baa10647099339132a56b40bb81eb0d024e34707416b898a445a098c1051c12131427184e91c32387c4478de4825f54e42728d1f1c2204bc22985510af215cc70285990fc2200c143828506e20c6c0b481f51c2504be07a80330806103420a8e151c32130ca918e230e1e353a095c0f106e2018c002815f0256384418788690fb604b671182b1054a3884705868124e904ae19095bc81e715b470f40c7807a244c70482a102163842061c31d0d023a9a05cc30f0172385c142866302be0c1c71187db236a03c426740b9861e0a0c1c391111c4214d4abd40b5821e35ea009cd89016a02e40af80130626450205cc08b0042386471084cb2c1502d603791a2802736447084005806202e470b80c71c0e001426084d10996131470f8e191c36124c2829304800b030c711812d1c1a03cc70f802300520014704810524ba1ee2002c0b50186388c6df80f31c3e04ac09780131c0a001408981e90fe1030e0798e1f016a04ac09780c71c0e02e470b80131c0a001408980230052057c0618e112296386c0988e0903d223cc6c491b709c2386404187f0826302d40798e1f0186384409780131c0a04b4706812b000a02e470b866d284237c2061c12d130102d6097812d1c1a02e470b80131c0a001405a81311c4619b4a108e130622443a05ac0e3025e04b470680f31c3e02e470b80131c0a044c05a80f52972386c70880c306260c340b58e231c1e202c33681fa826304bc0968e0d002638140028113063e0c647098e0f03ea0df489c412f81e6387c05c8e17002638140af85510ab2387409780f50256386c07192ea825f004c702812d1c1a04bc0f4823c825f004c702812d1c1a0dec0098e050aa20014089812f1c4636fc422412f825e04b470680b91c2e004c7028065000a19b409890bf217220b426a413181e6387c011802902be020c70c84e106a104be0798e1f02be038c307412d81e6387c09683151c1e0204002830f1c2252e40098e050636384c0fa80e30226057c3f885510c1d04b609680b91c2e004c7028113005e1a3c331843f10f6410c141837102cd04b60968d89018e381c09780130062006c0118029005e347c14182852a7619ec9b8412d8172385c0098e050ab238742a8812d01e6387c0958005022600bc09887f503d2) (q (ReplayFast.packedGroup 6 0x1e1c2918763085e116ca938ca320ee41e401a44d58796230c0e344cf81fe133602a80aa89071f24917445f8b52451a22ec5cf0bea49cc2e24459853634b222bcd2d05320a3c6e841318e8204c2220c02f003609a220cc6e5058e0bca206c4f10e290fb63e489d487c3370c30b8e0287572efc583933f17810e3637095d92bb6161c944438b82e20d341f643878f961ba41998732870b1bec8b84351883e4bd2145c645003e007434f82832b5a0a2a194c7af097d0c26ad291a4860f05d42d282bd04fe46941838529089e1612183c2d3057d0c0e323844f0d290b4e02d805103250afe01a814525a50af61a290768553178c31a42a3846e18ca150c08b09c2496a14ec7ad07f50a5e66285f719c10a56a5b8ce285230d34a18428b81c6492213cc74b0ea60e4a118c3d10dbe2afa10dc3d10dbe024c2f09346834310ac771419d8f96480a0afc51d272d04be2c78104825b1b94b0282ef0dda2382095c3c91711041628c841f0bba14e2079c20d0c19032637282c70d9d031e52685df0bb632d2061d47928e632d205cc75d2a0901d6375928e809732943dd403d8ea21d241c84037863e497a009d1f3067100463d781e280130164aa640058e0a138c36740038f0a0e4a000c04b1b12468c000804b1b12000c70982fd061604b47084003800203140258d8900060014a994001802238440258d89052a38340088e110002012c6c480091b09004600080c3009636240878e1b2346004470b804b1b12131c2648e1f1c461a4409740118096131426984d11c36388c0098e1e8013090c06180cf0096362414280091c220abc71091790d02411470b40098186033c0af810f0fb6386c71184c50d22385a002c0c3019e090c1428785019603240258d89000a347c1c08e710556385405c8e108003030c06580c9009636240028d1f00020684706800307020e2415582a51c22382c12180c701723852001c0371c0a030c07380cf009636241418289211a382c15082a91c223884087810b0d0a386c7048e170ace23ca000c0371c0a030c073804b1b12018c70981f5001238440008e0d06fa0a440018e0a8003002470880011c26012c6c4908b1c1600f406180371c0a043c70d81f501ce018cad68e0f22ea1f9450940098002012c6c482a1052a002470582431c19002606180cf0096362414a82831c19000670980751c1a0044004800106e200dc70281f50186039c0258d8924ee4432008c371006e38140fa80c301ce012c6c4806310de42fc40f90ad002200dc70281f50186039c0258d8900c600140af8e1b248a043c7048e11215244dc70392171ae500460258d89002219fa063c2431ce100460258d89006e38141b880108007031c43788450fc2000c88640c7818600dc70280e70096362404080091c1e058c98a90431c2a1f9c8854075806e09c41c74037843600dc03a8371018e219c061810502163824087804b1b12347ca9c8387070a4e1470980f3074a0f841858e230d220bec3408569090503ce0258d89018604140858e0900ea0e1c709812b1c1e54e413f83312aa101d603a82311c1901d60618105021600dc025819d018e21d40618105021638240878e1b006e1544073804b1b120014262926712f2388c70c86c51c1e0c0403a81ed01e508c6061810521164494705419d832e15c470b40c7806e030c0258d89020a068470695390f061f8407380cb0192001468f80c72216382c70a908b04860e147384105820a384201bc04b1b1219fc002815f02ee012c6c480371c260e1c8d140378186067470b800502be05dc22e837101a2033c01b8e0d046219b49278e228463030c073804b1b120a44705810b1c1207ac03191b51c2a4c5413c8e0e806f030c0858e0903d6067470b804b1b12043c70d800502be05dc22e837101ce018ca9c8663236a37dc70a8e19006e44f43f087e51c46219c91482bc833b012c6c4819d08c6470a0cec0c3009606749228196833b030c0258231033a3842118c04b09da030c19082350221067608581968187030c082c04b1b21030e0258d891c22041471080c303423834342953882631bac8e740c38262057c0618e0f01120672061c04b1b12468c15a823102620414710815f25f6030c3684279a2ea09064168730847f0c348d342318262057c045819da256086a098ce17047e086c12083330f6a041409884c101c6037406b8e2102be34dc3408e23033a386c8a08e1f046238241f88d548463012c6c480f1236a08c20cec241020a38840258d89033a387c2ca919b1c1d09060258d8903423834a9995a7211508fe08280e31c42012c6c4823f06721c8c38f9203054a099c705423f8096362411f82eb2a6508fe0258d891a3e46643db8e0907e60a9414c8e131c163834170908b0256383a118c4691c2904c6098821b9c1a0686025901c8263198c02595391b110416025957a81eb41e4142404b820a198c118804b01ea3842025c2310096388c0d08e21004201ac0af81311c3613746ed413184620414331821b1c2e012c71181a11c420084035815f098a08fc18e80e509c604c470c888d047b102451f423183423884083947a820b068471080210462383408280cf01a20a5a082c21b1c2e068471082311c1a19a40258e2300420414704806b02be08f411f8e11016a0c4c14e8e1b01ca386426284e90812387c21d901f121d) (ReplayFast.packedGroup 6 0x2e1255fc1292ac52ac65588a8d15620f2c5c44a4d8a3a17f42af4a3f87ae41aa509c14702a600d2506c16d2835085e0f382168fe31b6c3f84797821a1e5a22fc78308bd114635b845093ab1344ae141fb81f207ea4d9c77327f90f163b183c4931b1b8495c42dd879a0b72461c5df118516be2f185ae902316d4408477f8f9a1dfa257c7cd095d0a8e28782a2826317940984981898a45ca4bcc2e328c90c0e3c1830292e301448a4496d8666567a4b3c5a12bd9243e26b8a0c899f1ba4aa441d783ae133a486c6e12bb1080e03e95b2835f080c0d7490b9f2a5442484c76b2a25241e035958691ef1b84a9744a58bb6129232fc6db0cbd23ce2d8906c91df03dc89b48e38db652aa470c75f299d0b7636e82dc91870f3c8f648b98bca451219ac5d9066922de2e890fe911f0d3ca19488b81fe4712444c05b2069085e075821690ff07bcae3486f84460fe23fcc06503ea1fe20eac207024207540d4486b8e964cc233bc7c70ced21a623b847125990a2618d828890cf176420f85932bf11a4e34983b6909b1764690484b864213b438d48358bee56123e7c5bf2035190631c86410f9d1e76350879c906317dc1eb90ce905b1ba419986072a9120ae37786c0902b145c9ba827890271544302481182a610bc2a5440d8dae103212ac27f04a9203e35186ef27224e4a405c75d23e916be2d78548901356ec8b7854890071f342f38c4714391fde21385468feb534c3c947f38baa066ca4945c58a363a4c2e2813329791fc62ee940a8fc31ef482787188fb711343c185230afd12be2f384ae8fa71e94acc84008f8318e433847b987a21b643fe479789ba00da3bfc5e326910fb63b183ec85b31b6416c4741827a26ca391c65b109a1a2a38ac3092b1d1c4e0f681eb24a51c361e880930bc2402416f46fb8dbe1d5a363c6cf0d920c6438246c1a5421c52354c5e90a8d1a4e04090da8d170cf41e3836481eb0e4c1ca831b01e919dea7d83688cdb1bbc2ca45fb815a0632146c1bf0c390996132828d0d1616342fd906116a117ee9b985fb0daa163435086b916a618e4377871711ca239c46488d724aa19c412b91a5163117ee2c6858b20de1f1c90f8b0507362c622fcc6e3202914c61f1834d24110a3614685930ced0a365a585d70d420a34588853116ce17e412e86d50eba21943fe903b119a212c29b94371dd517e62c68b570f062c441e38b3507362c940ba83e304f2117a298c28d162217e41468b1116961a8421c85308bf30e6c592428d8e0e0a3435e432387ae2cd2146c3230e060c8c1328b4b0bae16345ab866d0f06113414686450d3e0c3cad68327853a1b2a191c61104ca2d2c2eb858d16ae19b43c1844d16ce1b543ae86a10646095c1938645132a1a7a193c6d50dda1c5c47288e311923ffc32d87352a521eea191c76520820da4a8e8b350ea61d4453f90e91dde0c8c34f428d96ce1b543b28b4b0eba1a84146904106d2547459a87530ea229fc87495f706472394a24428d87aa2d9c36a896b12ce162c350870704ae1104846828d261e1a7c376871711ca238c4648fff289a196a146c05b00ee017c169836b032e11f43a8823522ba478a132c68b0b261634354896712d62d5c1468b2504ca1d9490591a520e20af41a2830907d205149378243299600d2132c68b0d52164c588858b0c2216345ab828d164a10e4190922d02ea1e1c4b5896912ce175c350832706460994298844d08be2d9c9db852b0a5209e412e85f126522d6c1ea94270c1600d498e90ff098201dc1558fcf1b3114c62c9858d16ae2da42fc95670a6117e62c98b6924f22abc298cb35078e1a4a132c17521020b4ca93826489df56b4365428d8d16164c354828d08731b545b3428d8bae164c354858d06460c9c30884392a521d742eb85930b1a2d5c5b48645089a1e0c3ba837106420a34376869f2b5a1b2c3d6829d08020f5411590cf2bfe4c8c53f428d8b262d9c3ba8323064e16343ae858b0d4241443dd84ed09e213bc48d891d119222b4429828d0cb63bac32c8257162214c482086c116690a365b48b670c8a2d5c226878312ca25ac4b489670d421ce431d85f904e20a3434f86610e061c0420e847d16b601e425180e5091607943f945f996ce18ec39d87390eea25944b485d716b6128c87f848b2b1222041bf83df0ff510e63ba896512d21a8413b86ef0bf24e4c828891b123a13c427788ad11ae19d4338840b0e722d6c21c8d110b8517e637782770eea17ec2fc86130ff61c5443e88e711ae19d4338840b08711b0619f88f08d271bbc2eb875d0d251aa635c858d0b1641845a98b5120de417c58c874d04ee48cc12b825d06d22c12349c8c1253e246c347c61327251a2e2c586a10d161ae45a38b4920de2c5c3bc90611686522c37793908d172d2c33bc67729a919feab291a48cef0e841cf8b03162e19b68d295a7057919a611a84008ccf1b7412f88c9109250dc32d46658c6e1cd44b786ca807b00f434b46298b1a0412313c5eb03c5189682b8da88c0f099c13586e922091166346916688af116422b45c18bba433a2cac5950e2d1666226879c8b2b238c7ff87c08afb41d448d885d115a53641d9457b87a20f2c59a45798eba48822b9cd3b1d8515ae07f80ae8ad3161c23e856789ae124a29cc0830f2d14d609293b88a271f2411c91e889f71b9491244f9888a))) (q (ReplayFast.packedGroup 6 0xc26195b100a201ac846838106d641cc0c282fd08c2111cac78087010a022c01084b702c638b475082031d350bf668382fc88eb1c9c1218003098656c423a807900a201ac18e89950d2211ec26e831d04864524438823f05d61c548bd487188f6137468592b68e4f090c26195b108ca06241b5834510e111d6261824300a21c9c23a846503122414ad8836b25a621c64388d04920b090c97c95230e591c9e261890508c21434283824300a201ac49e95b122921ba44b8908d070241c452f815513ce1c9c2f7920293cf279c37b82fc92e3090c49e95b10fae422c141831d12e11f5e3c287d692e324f448284610986341402891490dd2090cad8850700d6279c17e95ad05e2297c8d9493d920a141c121805125f24ce493c95b120e646cc94e9148920b130c001824300a211ec9df93692291207e509854a8faf0d141c944c38486130c99c805125a6090c261953d0d134be42b944c3848601448a484c325a6061434487ad05d61002344c24300a209ac261806b0d121c5604583890e291a2634091bc8ae706141fc44c380a2452434084a1ab5a581224ecff72ac110fe22f8529275106e602081b88713105c8f541639a7615cc0b18e28862b2abc83e41678f5e10020b1c4a11d99000e238800308d6090c0b392f92672548c39692b12b95001e0038162842f3eb47978f051cb6186410b416780d60144238845b000600840b382fd0d121e146b2824304d64b4c1b38db285fb1e14121869504d6191c38a416788b611c41218283063a34147488051030a059a17dc4c50992130c7eb423d83f63ec210cc60f0c65059e12187ee8007000c0b3800300a2090c969800304864ce422d8d0500a21fba0b3c31d1c862652092c4d31e35026e48286ce800f156478d40038006014412182fa800701ac1218a3b024a3a741b8816708de116c23580511aca000c734808701aa49bc33180071fb23f94265823c800f0864042807b010e049474e837102ce11bc22d80f912e2001c168809a843303549378663010a021c0928e9d06e2059c237845b08d6031411e8fd904320b444b8423d847a21ec8218d5721523c8211ec43f297615647f44219816e026e7318fd51e2612740da90270135080e0da893c800f07a426281fb108a046479040039d3a0144958806b048628ec0b3812503d205740328371030a11bc22d846b0e9a1e141c4800324f20a14a9180d501be0bdc3968035229209ac201842505a239040a691b3129627dc1018219000e3a4c26281fb1aaa23ba003cd6f1fc63e7c7ea80071e25086674a8fae824b3a740b3846f08b604940bd82fd03d60f5423580511aca090c0358ed31d96381475d84c501f249d433187852ade53c451d82191d9e08f441142fd88d601446b2824300d605ec7698ecb1d82381475d84c52a7a0e241c091830cc638b417d8a3b1ce23b3c04394bb1d3621ec412821685f7051413541259d3a059c22d846b00a23594121806b01ee0bf40bd8ed31d963b0426280692a7a0e241c08663062a04840928e9b05f601fc0f391491db60b4417f87d6862b01a407b8a3b1ce23b3c043808929763a6c75c90b903ce36c217ec17b08b63b2c2358ed302ce0bf40f580f71d3a11bc0288d65048601ac03484c5062a207c3c2926e903f07ac1ea80f71c0a55bca788e69043201ec906881e862b0c540bd8eb91c0a020484e4e9d830a3a4274acfb503f63ee2749cfbf03f63f020b3c18502ce3a468458e8da11a0fe20b3c46f030a3d1c22d8f3d02f63a842ac846b1e8613140288d65048601ac0b38e7ba5f239e6a9e83f882cf0dc43318785087e21ec8218ec502ce3b9c08980871cd339c41b3826a9c87090c02892d2800749d40bd80029c83090c02891db04d5150e2a1902c921317742c789089c6f032427191e49c47246c9c94e2187960f1c54a4e1f846e044270ecff919f633742c68cc09c3733cc2fb8cd49c331b9432682c50d9507c60f881ef03d207d477041f19c32079c0f88e9e9c333a547484e179c2e3a8c0f38e9c9c2f07bc0f48ee89c2b0b1c8114aef95de2b142ed8c8893032604709cffd01313846044934e9c1f155c43f4a15840a0ee450a4e0da2a6100411a80369b5318e412e8da89c1717f45d94e098c9619345094e078ec6462a492c37b1249381676b86191da537de03280671d6937c61bd8ec09bcb01ac02795fa9bb70f1c53641db8286076a6e8d3df0bbe177456341bb8376391a594c3d11651200602080ed05aa06e608b81b91001371e0d781da9b7f553c0ed4db38eaa0dac0928e709b63020417c90be9b5f1d343a886969b5736ac64886df16cd36ae36e86db168136a6353865c9b3f16d40d04d998eb61b548744d9190ba22b41d9873d200935c6278871a824716a40ba81911ae200bc295812308be54fa6c6c6f727d536262c992d49b0b17d42be4d7d889a259a6bdc46b2b2935ce018801f02b5354e3c38d529ae305d40c89595009e056a6b3c2b52bb521b62ef819b0a3621b4adc4d599c8220322bec19b0baa15f26aad5cb0d7a3e926a9c5851a9f09e418d886a9a830354a938d409a973c243878f229a831e1c84a8d6a9a6f148c4b04d21a2ee5072577c5d90bc22bba68fc1bd110934462eb8a8c99c71b545cf4c4782de4b425e0cc73027a2b1a44ec53f113a1a2a5a9c89d06c92ade9b283c7079e2ada5a1c3cf0796) (q (ReplayFast.packedGroup 6 0x37ac1f0917d218e11b41c784bf133d0c06037806d00d6365c6dd8dc106f60a4c9578dbd22fa3512173c959100a09d406e80d900de01ac0c388190eca0dbc173860d13d637841498dea85cf005c8cc82eb22b509d6402895903f6037406c807100da01ac6d18df504ea15743068e0084eb07ec035806f1bbe01b46d1947705260dec6f489a707e235120fdd5170c5507de4ac880501ba0364306820f00da01ac0c68565041e20144ac9477128601c4037806b0046005c0ad8765130225c4512893f042626fc0fd8dd91bba0e7c239896303ed07ee4df8971124e07b4037806b03f611cc1738ded0d6a1c8451041fb80e201ac6f984d1073e07ec13a81f685cf032c038806f00d611cc6f684571bf21c8411f839f05ce134418090ae937f01bc036806b137d25c6037806d00d625c44dfcd9b1b420a6c2398da6930301bc0358de11bfa0a6c2398e0292e301c4037806d00d615746f98dd908e60a6ca92495980e201b44ac934092c71ab46f145ad80de01b443585ac92b3201495a495180de01b4758894c927b0e7c49b89a3137e176c2c9904a920b4d744a8488d87961fca436c3cb10d921f630689eb25791596115856490f7314c5124565900a15342b288188b8b175c2fa85c490e71b94365419d8dce0672341c8050d0521c6012801704d5132e2658299255920162dd88048a9b01b4035822b0a99219e2de880580da01ac3f5c23903291c9e353869c8d2314540134689814e1bac17a468380e201b440c867ba56a4d02320c5bf0b52289231fc6db10cd17ee2da815528e116b6038806d0b5255c22b2c06d00d616a40ca454d829a063227bc1572a821532265c06b255a0a3c25cc2931b9112861bc83771d69127e6f88f84893b18fc320443d8c721a8c32c44058bc616b2201c75b27290e06a158b0b07a22a3a182ca7d079e2c3a17ec76d0ede269a17dc3c9079629fa17bc5f720950b9e7ba82991bcd05ae3a8874d0ea61a6ca528d0482d316d44f287510e9a1d4c0aa907120c61d8c2a5947102d203542d58eef0976064c238845b0d3505a64f2875302d205aa150d1070bf5085e58983d1152d05ae408958f084e12720b4c34913c9058ea6a8b4f0b1e2d12092c593160503ee8bf82a10d91031656c8c9a816f02dc4b140c18f621eac39440b792b206f40d98e2e813351b47058bbc800f178c296400380a23594121806b0006058c0ae82fd094201e42b2847708ce03ec17b80c1018a49bc4ca86630d061adc33d868106e24524135814d0fae0bec2028007010a0ba417291b3122212542018389013202dc2ac960d087502de05b8fb1060a3e5a05bc2f905fe3e8204cc0c5016e02640b48fad05f23e7204cc87b2172410c44690a91a9613da003c0510486359417e856508ce03ec17b926f132a1a0c33d868104d605340b1815d0fae1014250807908ee1adc17d914905a20dc433180c50182061400182e7024a001c7ef8fd11cda384c0b4400782d604648548007100a3f1c73287eb013105ae78a8f0d070238fa092c0c501820c1417f816b042e10f42ac8124887b3c1411f8efc842f04648548007100a42b43f58823042e08fc72c80991f3105ae0b590a9101a42b443e882302d2085c11f8f9c880b1a24afb416b9e1208fc780416982d656fc7e44125824a05a217dc3710cc603140608d652bee1a2421e830505fe101411f8fab1f660bec783443d9e3a3fbc17d8fda880b3e8c77f8f9b05f7046400342e781f60bdc937899504860144135806b0e2907de0fb855d2c1a2752148ce611fa6127c7e2423d805a14b20fdcd2f001a12e20f8c07f216503ee2b2846708ee0bf4250818502c6000c121805100d60b9c34881f101f639e4121868104d63fbc7ed8f451f6e3f3438a855903d203dc2028fe7099612e20f8c2fd030a3a3207dc2e70d22159423382fd094206140b1806500a2090c035837103f649e4142953d2a46037c11e80fb03e23f0c7a48fdf1f4e07d42628081108a23bc850811302320e940d881a71e4507c61b881f102420a441de907c83e303ec0ae81f105f61c9c2628f151e7e046421e472780ca211485f8119215a3c546ab8ee885f7020403f8f0283f70dc40ae8d650486198c341867b0d0209ac0a683670eaa1c5434482fb1c2e08f407d87271fd63f5c0fd8f40847b08f47dd4727810601943fd884510fa0464adf8f148d23159403c9275061e1adc3408339047e5812344d00720490b9e12180510aca1a2413591490cf61bb403586912b5a0b9c38a86c88d231bb4b024689848654f434482fc8acb0bf40c282431cf601448a482fd048656c40a2807902c6057403585650f0a0a043eb83eb1a1600d40728447229915ce67a8cd718a632ea2b2ce9d05f912860c482fc88eb1e1c2c292d10ea61282211c80510e6108a17ec24305fa11d2269c75b0eba32ea261c40504051286a4b93d2847b08f479942fd80a20bf412191490d024b4c25043818ab2260217ec24300a201acad8836b068a0a0c06a831d0701058e121805100d6130c0b1817b05fa56c41b5920f02520d1414185ab2b1e037c18e830302ed0bf60bd82fc88eb0144969933882c7090c0b192f92a7a15cc0b182fd9c864ce20b1c4c30486014403595b108ea058c3eb828301aa0bf40c2836b07033414223952c85fb090cad881630fae1592101c06909a642ea0b1c4750486) (ReplayFast.packedGroup 6 0xf2c876857c807b0fa4140803d07f10a8ea7682a2807b1e141888313007934de20482029a5f16ec25747118e22341e83986b51a0b0e845e847098bee1d6438447118e2257343dfc7850f1b0d341f193a327c51c264e88709118105b60b680348e231ad43c647098e221c249e1478d9a0a1e343c88c5f15e60f2c2ed83a117a21d941a291a520e204ccae687850c8a1d5428b81691a0e32e440594910da622f448e861d259e1efc10786ed07aa554c1fc4b538a3204f45a9853a9a0f17d46744d058d6a33ca64dca390bbe2baa5a7c34520e22d16433836895b314a44d64a7d87960f5cabc85f50336364448d445d833629f487b845c8b37166c69b4a7d8796361252ec3d1282528ee1e494129467029c2f681de944b17d49614a218366438a401c19b0baa200a50dc7cd2549200e462885b21c512be119928d100612ba381c7010e06039226fc701229a137c8de4a1380ae09aa506c75b24f524460a7822b03c6077405681af03190bb648882ec940f148c4d64a018be6419a425c84b259927e6104858893ef017c8ad49eb840a519a07dc1a9204a110490840af820202ba00bc01701f5279e00b8e1088eb005c23a4715802e1c5240fc017103d10fe00b843e93cb005c70649d9802e3822444c0171111275600b8a129397005c6a049bf802e28323cbc0170f2d200e00b880288b3005c22c44f9802e13e2183c017060d0afe00b82be8a6b005c29a49af802e4c3a4d6c01729b5189600b8624870b005c1c249a7802e42c2004c017001102d600b80b4806f005c01b49a3802e35aa4cfc0172a75266e00b9474902f005c40b4985802e55fa4c0c0172b1d25c600b956892c7005caa64959802e461a4a8c0172a59250e00b952689fb005c27e493f802e4fc249ec017262124ee00b8e3c926f005c8554927802e48f2492c01724a123ce00b88f29223005c8e5490b802e471a482c01722fd21f600b918490f7005c82b4871802e40c2433c0171221039600b80e49033005c8014035802e00d2402c0171fed1ede00b8ffa8f3b0fd496a4737841e073238fc30123c91a463b2922e8d1b1abc3d3841f0c561cd439b8e45266d1a0e27687d28cf71bac91246418bba107c31f87350e6e391497a462b8fe24d8a310c6452aed17ee2f694d68b5b1bac05382f28acb00bca57454d841e419a265c6d51e6d0fd6099920e87771d54180c0170d190bf61a893ab020909d62c8904a83c30b0c2f680a703c2104420b91ae83c3005cab48035077607820fdc4290d5107de08b80f703ce06cc84c40dd877606aa06dc7c927c9036613f94f681971a8c9b34017802e418443393bc80e324947528ea880df1464405406d8f9a0b5a035c6e30bca4812030c6e71c0d009e3e690c2804b13b4985402388e64c2a00bc683002e1ebc3da8805128617ec011858b0b52009c8388d45234a26146fd8133030e0f541f18401004a496403085f718a6494c3568a0080c3286c35690830dda1b2a013c0230b521a0c2fd80170f5e20144a1802700c2483c099818707fa0f54035839f18a6268a030c02700c20e7c4cd4061804616a40138805128601ac438806080d70e7c4d34061804e1a0c2fd854d100a250c0308133073e268c49b91ef112626b445589c480c3008c2d4802705fa162c34185fb0a9a005c2e68805128601c4037806d00d606341b5820f20961e7449e4027804616a434185fb100a19044e5894301ba036c06c806f00da18342fb80270266483c1f789af13b1009e2fb92470049008e34185fb100a01c403680230cf607ea011c80501ba036401185ad10f9009643d8a0680471a0ca38813300d601b40ca820f0bf620144a18023140e009451291ef112a22ec90d8a32804b1a0c2fd8023140e272ca38813300d601b40ca820f002e1734402894300e24d042f8861d1176225429d85170e6e117c52e827712a1008e3419471026601ac0368195041e17ec2a680170b9a20144a1807100464d042f8861d117622541cf89a30a76145c39b845f1279008e107807100d60e7c4d189a723de226c44a89031176009c77b8620802f201400b802300c227e440c40238bf6005e0fb82b100d601bc011801707ee37b403683f5071e256440285650f9607ec4a186bd004a21c4035806f0046005c1fb8ded00da0fd41c78959100a036406e860d0f5a159410781fb12864af42368473096a241424385db0c3a22ec45e88ad11fa009c5128ff51465009e17e8792804b206406e80cb041e250c038806f12761454013818706d619143a6869f0dda27ac180890a802f005c0128275237e1edc372826884eb20144ac802301960374037806b0996115c13a83330d060dbc90181870dd61a42180c2fd209509d606d80cb06721c7c9018818804707dc40289590aca2064180827501b2201406e860d0f9620644a180cb00de01b4011947705560a6431590c707e608fc1c791db034e21c472a8ef91e563acc8ab8f8290e34abc1cf92ba8c5701bc0358ded1e523df423986171ef109d600b802504e90c0606e80d900de18344f582e7854a0a647ab41f792b2201406e80d900de01ac0fb860d13d637841478dce83ef0b9c00b802503ee21c413ad20308020bac13441f792b2201413a80d901ba18343e587ad004a005c8df82e70aca250c18081f7004a005c8df806f00da01ac27686171b4a37841bd82930536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3962154c7cd0551036632480d881bb081406e443d8daa10f2208c4110a85134e3ac84d287070e0c55f43078f060c1a15fc2bf04d514e63ad87fc80d301a429c42318bc208c2689c31f1a253c1e358939096531d3ca3e4a59aad629620f9c6e503e52b361a2953e9073517c41c44a58dbe12924cdd45f13352b2656685930b222b22556caad07962ca2556caad079229c2782c3cb14d53c0e3c187511e062542285c41300bb017421941498292142a781c44f0d3d2b962e785db15c93c06a0a85d729bd05262178427029220149904eff975a0f1c6214efdaa9e2872090c2330bce556409081de9df3053c2f581dc94231e9c5084ef7900a156a53cca7915660f445974a7987920f2c53c416b829a1d943508a5f04560dbc0b58ee1089a014402b94629dd308348344b2b85d22caa3f9c51d0bfa1fca3edc59d0fb53b9e11c806d1dc74cb410481949dc31d9401086a102d6111c4a84edf8be218ca76ec5bb243137ee3e6823911712a0e6fd8a6907922a0a76dc5170b524fb2605cedb1816300276dc5930b222ff2769cc230b26301a767cecf0bae177c5764ecf9962176c5684ec59d8a2a1c2ee8a849d8b177c2f08b929d872a441e88b0c9d8304f468a4eb98b26163c5d94e6d9cda29aa75bc3a128d5200e1e588029d672b3c68a8ada9d53065c08f81949d4f16749004ea5885e016c2a747f78b6a15242da87f713a91a969e086a49d472f1c2c98ba89817163c6054e7388c2000c34c4df58dd237d44b64225844a18ca5a2c347168a483a718c74702d52b062888235066e01e4088419f9ce638c40cf8ede85af2b0416b44eb888613aa6aad3e71aa91dbe3b793f8852f0a5c2fa938085af0b5c5674b318dce141c8bb85e908562b8c25f95a9288d2ad655a8a7b07962cc255ac3d107922ad274fd3f717553a766108593180903be1cf80c10d5a03ba4a5ca15040a252c1b54e9b885e109c4a84b1396260f241e38afc96272c4c1e68b6c9d2b521c5d385dd17313a4e0b9845e9d23083410485809cab39545c583c9161539ee73d85db0bc22fca560c5df0bba2b02746c39f193537ee1e883cb15fd34ee69d91531bf61cca73dca990bb22a82692c5191a4939e664d8e791cf60e745434e7b8bc20e745c94e798bbe17741ce8a849937326c5f685e11535326e2ef85dd153128e651c8c9b195d39c611c8404815b4cac0564e6d879a0f445404e698ba617646704e659bea0bba1ffc95907fd03fe07f82f09c0f1bac70342a18bd641940a7822b03c60a840ee4a078ec6281a731c9d523ed39863b487bc9cb716942574e3fa5da2f0a182c3051c7e0f445494b53879e2d4a72cc3d1079a2a0a72ac3c7079a2cba722c3e712b208d449f4e438f960fec1fe822310f5382693c8e089c83015c02d81e299ab335454385db174d1c262ed87089c7f0d641e683049c7b176486589b29c5338a465985d918e138a62eb94889c2f0ff4317887d0c69384e2dd8e118472065a706c17b10d50e3e94b838e9c17037c066c0cd067137e627e8df908fd3826142830f05dd38161d08bd49bf71e5c20045838b3a37ec2c14c758b26163c63a4e01a4f2548c3654dfb841a529a4f8c5a913e1188e1f58622843f0fac10f4c3d9876164461e42818f0a1bfc1408696959b4f3c5664df9ab5212da6fad3e105e1014e029819294874d5401086a1070f3e2c1c3879725f902b652180ad090937c600184809bb314642fb85d721d6314c4a6813302ba4b1a6e4c6db1fb91c46019801f04d119a69d0838e85af178463640c18e220b5c060850d07d60fa411c86690c6613a46e442d78e2203043e582d69b931c4406086a11b47036c3da8da1847253d2396ccd319e247bc65b40c181821c4439683e907d61be4334472d81821c44010872d26f635be19b83848e5b368c38846a5a84a337a060c0c10e221a843e580211ade1b8439440c18e221f2c9498da10e221a843e58dd90e521b9c3968f8b065e1b4c06083fd041e088c3348df10d4a469483895a70f2305e41c746a59b921a942da86050f22099c1538f608d4b2aec3524df180421a842d4844902ea41ec9e884748d4b1d643c886a50b4e1acc6f5c3a1178d1a963528de787422ed2352c78b0d4a34fa6ecc71100421a846ec832f1b4635926ecc7cb053a1caa6d1c7cb271d094e12986cc9b431c446d087850716368a6e4c6b307010aa62d88239055137062da81908cd31f2c010887b0cd203926dec345234a569c1c8421f843e0ff26d0cda10e2136ce3e584009b471f2c01086a10dc2137c37b887b0e55368635087852bb61bdc69a8f8b201d365e06680d10c15364606694a29b0b1b8437b87289adf0fac1f48d649ad71d8c3aa4d658a0214440724d579d6e246a136c4470a5a09b26aad4e1195d188e0b8838e82b31f243da86230e5105260ac81489a9717a4214c4310a92151c21489d4886317a4292880513aa10c42a74d458c921d3c32389d50a9135061778a1305e134ee3da87af0e5534468cf81949a0f1bf48cf4cd58bbe3442579c6e109bd1a56226878702ea16a422f93b725a209e49948694835b04840d647118d661c42313c14f0c4d1c463c595cb15e61c440ba80210d42117c226874f276e3dc430186010502039440c80792b051c3636f870c8293052401a4af38d6a1c443e682392886317c66a8d0715e608e43e68ce90bfa) (ReplayFast.packedGroup 6 0xda41a487510e9a1d4c1b7876520da11147db85850be205ec0bc90cd259e0f5437683fd07f21f2c7778fcb1f752c5636d86dd16293a6e1cf836f2bea4e0c5f28aa3163e2fd43b490050b521b7c04990431e460a9c7264b19963205a42698dd11b564ecc17d88f51136427c1b78133200a3fbc74d8c1317f630243148c24a13f37446308c4518a230e420f851925293a6e1eb8ca5219d2c661b487650ed23a6c1b7813302a221f48028c0b213a2c6477095cd12bf1f2c4af4b19963243ca802c239143601b484f8ee927fd2c6659b958d200a0e7c58c509f8f9a427a43ec5cd15763b743e68239143601b42dd887ca1471b8437b86b701b53a6e1b487531d35427e11c80cca13b0e7c10b509b8dee576c48695ad0b0e1a6268ac17b09011fd63b687f4944713f425f4a05944634545024d3b8dca34ea33cc67925a138be0cd8e2ea12b1ac457d423d805208f2848c50708f94236786920e89d73594275508180aa484283cc48f01c941b60a28151006903ee1a383c3282e03ea831c2d322b5415e62e8c450b1a3142205c40b0405414e3588cee9b7f32ec3588cc09657297c0a6822b06de0d2c20083fd1b7e015c595504f873e2fb2823c22d117119ce3bc82770d4e19cc99f4f0599261b6c67e4c5f98b630dc62f86411885085e10b83c91e0930ee80e8c28986731943588c608d1b30ec3468c329cf70e7c73d504584b631c2821cc1f15460f2c9865037850e4ce4af95035a7aa32ea818cc0315363664603502d89fa12da813c3cb1531407e1e58a9aa03b1b6c36a8bf89213309c6068c03185224245fa4e9b9d36558280dd1b11df540566b29368a01b56a423d5009873e3ca2605c39f1815401636e86df18ed3e665788ad50b1a2b8271dc4411f312bae23d848109ae38ea572cae515d5400e65a841f19153f8e5b08fe29ffb0b1c7864ffb94fe176c5b144d58baa13527fbd4c10ff93fbe66b8cbb23de33d259fcb3f192d3fae66d8cbf0b1a33e202ac1f300aa1062242c48508921452164c2c901c93fa620992e49fcf0e143654f15884a12da3b5c76d0ed6334a25acf1509692f7e5ee858f17bd3f96a8c8be296671b745914b2f965e1b5436e8b32965f2cbc36c8c5e987b30f42c7859318913f8e67986d916b93f7e37b864529052cee36d86dd16753f7636f90f29fb71b9c283842b26693f6620f93ad06a13f162ee940c88733f1421c8b6a96c31b7436a8b608c6b11a431a46bf8c9a1afa7ebd52b26591afe18086bf01123e02337c6390cde48c432d4fd18e961d2420d4f458ea63d127a1c75106d538ee08485148e0b3f447ea8d008d8721942bc927f119a38ea35fc3010d861afc06a8704846f08dc0ca4b379e861b6c36e8b36882b105422186c69fab1b5436d8c96914f229c1774f43968e1b7c63649839e8632b42ea8ad492bf17bc917495d9306257c4ae4fd3998233ec6298cdc9fa31b5c36a8c909f9f18e46384fcd93f60e147c04c718eb640da47bc6e111ee1b22229c45308f9282e644859318e127ce4f98a0b149216345144fc9a766433a4fcc74d0ea608344fc482b8ee220aa382c64b1f0240f43824df18922465a674c75b0eba32e2647c447082637c434d45678ace161c23d4b6599724b546744b3f883e33021fbc7af07ee077a59ecb3f0db21b5c36a8b3c967f2cfc5b286df191d2cfe36d86dd167d071e40e81c69f8f1b4c0024fc58db21b746804fc38e9a1d4c8784fb59f6a0a4c7c64faf8dc6001269dca0f1f5d15ee3e58d3a85f70bec2bd8ab89f7f3efc15282991ea53ede7db85889f7f37341478ddc9f770da422b834921e93ede0be857e9ddf0c3c7774fb381c6034419c4117822e42627d8c3d1012654da7d7c6451f553eb637087329f574e1c56c80349f4f429436344c789a2131c6f94fa58c8a0f127d1d1a520820fba310c7030c413d86115814d1ec13e8612d870c870f0e1c9aa4f9fa11249d41fd4f9da18e42427cdc79f0975380e70182991f253e669898f809f2f0a3c6f04005800a1b2a304cf810c120014325903c9f031b2c366808b06013d867b083fc870f3bb41c34f7baac63b926f4c0eb2139377e6ef8293053237a26efcddf05563dea75ecf8106f60ddc75e4f819d623e027cac3f11dc53e2e77183fc8fe70f2c3f94f83a11642341fd487d90fa18ba7bece6901c93de60d493089e9b0aac15282991e993d861b5838303193d2666e85fd19dd0a56a5b82949e8b1d4420d4f438bbe17445744295999e17f414a4e6981c64342476c8ed0e350436086851490171464915880a819b10041fe906906220332640ce691902173c6434a2d993a177c56d4947928e17545164f418eda16448794f3f980e56346084f3d8b1e43ca799c41f15313cbe55085d518292fc65f8944e9e532f745f18be50c822f6a791d40318053c861eb92628a7323f429c4f1d91922254426c6590e7214f217fc4f10dae10344268a450e36568c17f81ed2145351e044808505e5337e3748089010a351a575ccdf0baa2baa633cc6b0b22319a75cceb9174616445d34f1b829e557c78989d49e2b56a423e4f1386a60b0c786c3c3282e409227bc4ed09ed3c264a883689ce74cf4acd872e89ef4b344b1807482af475c0ab89f709ed212e42586889cb32c5c96a8b1a957f11dc73946418b261902526c7731499199e1e68666901f1dc440745438792)) (q (ReplayFast.packedGroup 6 0x3f2cae544558076036ca7181358d5e3ada01dc135047200ec2f185b105521dfc22a8fd708d6151c23084770f6e00ac47944558bc60aa42cd845504721f347d286351c6100ee11c8135007610cc3b283692082286c03685bb0ea61d343a890691dc63bbc1068d2908c211dc34d4433a9c601361d094dd290a51bc315858f043900ee09a803b06d2410450d806d089a27e4834403b8f9a08e4a71803b07fa036c2d28135089a3a4421987cd04720ff450d804d20d110ce50d87cd04720ff418889311f6620648db8e111d52353423e403b81b604d401d8a1b06560cc43e6823907fa16942268d0b009a3a447be403b87423adc74694dd290a107c36a85a50aa208e43ac954711ea1ff444d88cb089a4bd481c8739260214f4099803b0322065c0b793a1218201dc71c90b3086638c456c42ed960a0f4454441f392760bb20a4c98f1d1d04d606d87cd0f161d6435e81f3206e0da41b79041011e1d4c3a88349026612ec0a48239143601b42dd887d06420cac7d18e691c2e083410487b51a5254547d384ed026a14e4301871b24462394473889511fa3d2c34193831d66163c1e58c4a8d070e7c5ef903107963cca301c7a50daa0e7c4844539873e3cfa267c39f187510660498e5083e707cc499872083e70e843018a1b06560cc43e6823907fa39e406d8eb70eb2502429c84cf0b16013436a82390f9a41a4343820d11ca1a0c694404d80aa07cc20c804d1c211a1e25d90a9220639a48cf841f254e04cc78e44cf81b63adc29c87cd04721dbc3c989010fba1f4c276860307fa133c319453981b63adca0486d50ede1f3411c860307fa286c1908e790eb214e42c5922309da18b4267c20d14360cac3e6823907fa133c1f74539a8121e4c06d85391d6d180e06d82390f9a1e2c50d83fd06221e6229ccec50daa14e21ffcbd10dae2e6a09acf87051e3da206dc513026a1b84350850d01b616ec3439108826b1f3409a83ff0dfe1bf411c86b70a1a4ffc2dd88070d0e0ff419b83ef102e24942cc860e87ff04d435b8da2826b0ffc3e682390a1a36849ff85bb0f6a13a450d871d0d0e04d21ffc3ff011f1e2c047904116310ffe11c8405047239e403683d5143614346d093ff0b761a1c0ac90692162278c4ae823927fe17c483a891b119243344988a7107020ffc2c786031e3a1a741af8bb692bb257459b8b1507420ffc2c78bb493c708e44f193fe962b1b7436d94f9162927de4fb82669657526c595412b965a04aa339c6390ce51f0635387c09dc30d147704b458f3e2d1212ac64904a9391635b8fde9beb15449d94df18c9637c20fdc52503f537663b98dd88e131dcc384426d889a09b22c1c5230b05168e36b85a290631dcc41844f989f2259a065c6d501952b660168ad882d741cc0b549f786ce27da4f2c7af13c92d4e1998df496771e7c72241f18bbe2d4a0f0c08903c107be0f781f0906b1dcc41a457d879615f259ccb3b0db617d459c510f846a0fe2886c6e51a1657c44c2479985121af43cc907f1ebd1e6635e8798a2171d64a0c88fb22061904a0c8ab10a7144168768b9ea2072a148748b8099c71b6c6714e1396122c043208b02986f0c943864ac5858e07cc00d801f15661d449e591f89567032471b8492931f0f3c1e38ab2899f07cc02a8419009a384a0ebc4cf06de075c9aa49338ec6263a2c3c6a1234a3f2c1c395ca88ff2b148748c36801346cc3a6875106961b242c3800912661a7c35e847e83b31cbc39581d908e6152a87fd2790d7a3d7a87dc6db0c7251541a884f1174d43c637282c723ca505c3818004a1db2f2c3208bac9f970dbc1b481511dc1263e372898e9f5b16d44e040f58ec6148c3c3817512ce204407a84451285387e12e8b0e9adf56b41e04d13864a35c231fc63f083e03143304abd8f9648ba390c2a90bc61d8c4798a1b0e424a123ccc28908ad1cce062825b04ba0492343c22701c218b410687cd143e0ff4113887a8a1f143c03c8e1e8c070e04538858f083e3f2c55e41358e6621ec043813528be344c3cc43ff84724ffc30186011b421ed428685a50f9a21ec1ff930b00f2387c23e95f5088a1a1c0c743ff90f60ffa057c0af26563eb206dc50d0f9a1a8401086e11f5a35bc06d468592ce1a1483b50dfa9da4c7a745c6ed1d15436e29185a1103d43661158400a1ab547c83d92f8a1a70a8c19c50d18472048a52cc5eb245a053c1158a5903b927060a7822b1382376e2f5940e922317ac4884a83aa8e150e5418543079e376a12ac34f04a9432e7d580350ea6113c2c450c587425062755c77f22460aa274dc5230b421e1c0ba94a6990308cc7554aef8ed21d6473e8aef1d364332577caef0dde320274ac3a11d29430e11595948cd32abc9f192790cd142fe93c951a8c6b11b431a50bd8bb2488a71fce3f175942ee58083c9170104ae0958b08a16f0e845b84fbf84724ffa234c46908e23efa859c239216311c423681971d523532857cb0707a22a2a855cb43151142a654390e91705429e1e783c7152d429623b8fd6a13b42745464a71a14a0f3c1e68a70a14b2c0c1e88a86a13f3f2c542509d87a20f3c5844fcb87a20f3c5804fbb87f2454c0c291f684a30944ae0955107f101660f980590831064e0cb819303fa05da74dc2970dde0a5258cc759163242740b4839f19363a6c3598b152a8e23042c5891b1f6f) (q (ReplayFast.packedGroup 6 0x153655b84f10f4a10346b886ed06420a7c15586e5237a0bd448791b31b99075e3b494550dde075a182ca8707962e0a13ad1a52bbe2ac206dc0c10f4e150c182909d07c60d34278920905da17dc2c8904c8163002406091a501561e9c01d87cb0756150c1f1834d2886083c1d0876924120bb484e85f704e9002605586b300120444820839f204e2f6a004c0db01561e9401d878b01624104047839f06a21904347800911ca05a420cc7a720622f721a8caa107962f8a0ebc4bb11cd036e05880c583ae023a058c0ab07420e7c54083cb07a22db45628afc815700ec05580b1234a030486280db0742031432c8f41172a551c2c98d7d1725031601d80b1234a431406d87590742106405588c111ca030406283511e8215346be8bb9151235c414f8c710e72577c5c28099111a2ec22a6c0c11e8219043ac9105174613c422681230a9a4eda1a8c03b015602c48d290c501b60e8420c80c50eb2230447287fd11960304546954706a246946be8bb32bbe2e243f98bbc86a3162c8d28987179603045d3858f06a22ecc31b86e5025a05d42268123058238d49db82350d5d03163ac80c501821d644608f4111ca1a0c6be8b051a262ee2341d1051a26384a062ca8d1796031461b8b0888330e8406d803b0162469486280c101561a0caa384190f1e19649868f41172635f45ca46838f961a6a20cc0b1018200ec8d290c5074202ac06d86f71e82551c2c586b7015a1a0c6be8b051512096c20c4683874202c406091a500761a0c709873308311bde1d080b1234a00ec0558759151a160c0628b091ace086a357c01704f11a6e1998eed26aa4bf411a81ff07d20394322898c81b702c48d280ab0da6089c1d080db066625b49aa890d0dee48b498582c1046a269a32cc3a1173102c635980b1011e075c1648659073e1e2c01d808f03ae39ec3ac876911824c34472868f001205a45f6468f82d2301a004c369069210346b886ed06421b9417a82ef2b5a002232cc03b0162023c0eb82c90f16410473d8169073e26dc7948aa118463664aa3891b0b163edc60540b1807602ac52981110db602c475b86af0c821a3c32c454d8be21532347c1110076294c2788e7b0eb2551c7a0929f0b161bb41d094dd043a148c71a8fa5158a38640b783568cb3044473d8eb714a61abc36d8759118223941d0839f1a262bf2058c0ab0162160e35b838681631acc08886db007639ec05595470b161adc05683a1073e573c540841915f902ae01d80b1015646941d584cf844e431406084cf074203047a087591182551c2c185771d3e14445db458381822e7c8768511177115de48d88e50d1e5152267d0c50eb20e845e58bc90ed21bbc3fe84bb8c72232c46b93af2425089e1d0822687573bb44b6935525fa0c5c11182351aca249c37c936882230e84a4240ab807639ec058878b01560dbc81b81d72b961af4164904109760da41a4874d0ea61da4879858b02d2044483642c98daa133a088cc0b088a16140bd845681570e8452980ef1cf61d64a4286db0c8223047a094dd11ca087429180df10223adc4169355046a02aa058c03b01620b248d290c50742469459e878b2b960444aa385910b261d643fe88c1119623941d58511220a3a7c87d8b928a2305d43c389670a46111440889cb0b060a16a8f907b05090b260588b3d00761d6473d808f14a63adc46088e50742037ea4284f128aa4fba058c03b016246941d090c50182036c08880c101be164406080df01b61d643fe88cb05920eac253c9670a4605d422288111d36034c1f589a287572c1499f8bb685933a7c99f8e12822303147e78bc881bf036caa340b18076023c5298e7b162a03bcaa385910b26162c05883a1162a1d640778769290a537410e852310221ff446583ab144a0f5450f81111c861d24325864d107227c2058c3a1097600ec73d808f162a294c3ac87fd11961da407795470b2634f42c8858b290a537410e8523102202c406f8337065e129cae282c90dc23f9c36581730dda15dc2f893a6894f12ec3fe88cb0e9204441d583d51449044637088f5110e1f2c72183fd08921be4364848709c24f24900841d142e129c58680931521037e088852301be0b2631b864b0c9a196420e881e81bf037c1644111846a01e4288811081bf1f2c4c680df01ca088c20040df8dc2037c18b8fe685931f2c4c686e1102221bc7dd83f922a6328c11a87f705923f32343cb6d07962a02341ca870c822a12315cbd1179e13c4a2a460f84be562a301c6db0daa282a1ffcabb0eb223ec88590a8844f338c1ff403b847200ec11382a90efe136c2be860f01a623ca2bec5b11af6166a113c227007646941d090d104721f34a2180c11d8a11ac5c58bb517a22e6c5478ba90ed21b5c1e58f3c88d7434411c87cd28860304671846b21560ff43b683d50c06163c5d28b83150e17f42be46039d8a1d643c988fb21521fc4881446b99c63b1486882390f9a0304235893507fa08e41ea83e907d6433440c8ede844f39c41d0823900761f34a2191a5044e150c0608ec521a2180c5858bb517362ea43b4858f1fb9180e01d91a51d8a08e43e69443044e150c06d806d07aa4a049ff4555864a3e8229cd3930aaa4b62235cec52a8d11565cd86df1615089e776935525fa089c11d83e901ca140c1c2936881b71b7436d8b0080771e2c06d803b08aa) (ReplayFast.packedGroup 6 0x207c07d8ed30daa1e2c3328c0b0b162b2c02686e30eb6230448d819d0b2615dc5ff89a51d3a57a47db844d0f061bb43b7828b1c75067640f8acb0eb6009407d8ed30daa230448d866507da3f943c58c0b0b161da455089b7182a30044da89b11f6e146c12b8c7120761cec29b88f511661ea4431881d1182246c0cd888d09aa0ecc2ff81cb03f20f646f440fb873e207c012819d1e96240c45f88fb115a2b2c3b4804d047606ec36a90f301f60ea420c40fb8ed22b2c8798f4b11f6225424180fb07530b1c6f88b4481f73d2c47d88ad112a0ea41e580fb17c10ea67a588fb115a2a5c54f85f5116e0ea49294483982a1e741a841bb98461bfc3478c1b154e24945f4419d9e9623ec4848a531d6e1b541cf88ad112a0e845ba8a8101f74b540dd88b6804b207c02687cb004a19940ce8d8d073e19945658e9d01f618e424186dd2089120e2b784828ccb24242c98a52804b207c0268f4b11f6240c45f8025033a0e7c11d419d8a0e067419986651dda4bf449ad3691cd2279211dc8ad112a2b2c07d94130475009648188bf009a1b8c4848a53004a0e7c49a402586663bb497e935503fe083c11a8385004a555a49ac903117e23ec4568895159608eca098a5d1cd924c65c48593170524960cd88b6921f0a4c9194909a16e0e74a6e48398b26407a40fcdfb0099205e36a8b32885317a42da84288fb70b344cd47b7859a3c323ccc36906de0d24836476f8f0611343b293031c320a2c4a88d3a8ccb141c9b486f91dda0b1c33291dc8e6f1bac2f292a9239e1d1c3a186868e431b5436e8b0e8dff308c603949518351bf6ade904a8def57a474584a28d3742bc1e790af079a29d2343c2c723c238dc332c0a112b1159e85386868a7b3cbc2ed85cf153d0fd65658a9317862eb45e585931b1217d445b81b30c3908ee5358b1d162e2c6c2c98d89047622da164c50726d108ee0d9921c842f1bb415a9238809b1acc026800904ae08ec10b875b1cf6159c29e81690ed2413c2c9879311f6232444a86650592196c874873920120fd429d453d873e2fca277c4ef164e0f4455544ef87920f2c537423b8d6601340b4823a89070e7c58e423b809a08ec37b8483009a085c11d800904c2098c332853d1cf6095c27783cb201113be32087690db61d6443290f318e21f7460586370c720e7c3728765134a1a3c602840d1a761bb42778f028907013410b823b001239ec12b869b09061bde1a386af858e423234dc6db2072107c341c39f1801120e1cf8350847714f410b8e7b0012095c3ac86830d3619041cf823b09051a6e73d800904ae1d641cf848307a22c7229ec217073e14f2341c04d042e19963b2895e89f317dc56b447f8dfa112c9ed42178d66085c026800902d201b411c85bb14360f5419084f91d1a4d5417082c908fd159e1cf8a9888ff1e2c00482630ace1bb4730800904ae1d6448d891f11921f7432d84ad0c6e163c23f42178d660e7c10b464b8e1a23d4190881b0e6e1002315c3210e19163e1a382c723f22acca0b80310351161e56883cb1881085e10b804d0012161c2c780fa8c0f0d1c846458f84c624cc36d82570f161da403685bb14360f5419082e10ace1bb43de891b123e23243ee8661095a107c34745678dca1b2cb028f810d9a192c35e8a5b0acd161e026858f0db6002412b95810b0e246c3728c7100da286c1ea82e10cc9163e0b48c9a8b0f0024026821704ae1d640b484838db640e420f8c07162e30dc54d43eda41e1ffc1a38f0c84772c5c1e88a9a842f013400482570a1a1d94370848321460fb42e6821701f6161a10bceed26d24bf49aa86f9047600da07dc0fb042d161e36d8c71207218e420f8c0489f3401407dc7ff01f50136026811081bf1074753404d8d660e843b484f90bc21b6c004804d0b0e037c133933b14a64fbc2c18eb709e2163c82690510b221bb410e892b1c320d5c7d2458f8be217dc3ed821c81bf161c36d800904ae198c90988cd119224044728f4b04ce294c06f85911d6e087419993550a4608d440893e10c0d161ea6e864114a515365e486411755013600485870a9a1f34004858f27de1914685933b009a3e0c9928a1b0b4a4a9c19881730e06565a2c7c2670011161e3e6800904ae032c00482670a263ada2a6c93304cd14f654d8641154113e61d0937e87571adc84d42758f5a46f20ebc487056a1b3a06dc6ed274d031627c859a8163107c29e40ab8dda3862047c645133d00ee37787c08013002404791a500760e04aef81488077002404791a5018200ec64283a1178e2a3c0558227018a02c45c540c5a34a0e845cd8bc7044e03043ac90e91e8223945da95470c5635f475140ab8076023c8d28009075602aa058c3e3069a48247a08bb481570e845cd8b0b0dbe2f1c0608c851e822ed4aa384a71d45023e004803b0f16538c820808f0b0e05a49c1876901561e941cf904317c902ae004878b29c61da40b49383011e161c062803b073e2fd460f8c290dae4c32004c0ab0012469405883a1213e2a141e595df170102c60588009234a02ac01d83a101b6577c00480c1007602ac05891a50742036c13a86410f4a2adc27883050b1e0f2c3b481d7171a153447388fd0f2616446be8b428b1f02ac00491a50742030401d80b101b609d43208305156e13c43d2876903ae2a442a688e711fa1e4c2c88d7d2155)))) (q (q (ReplayFast.packedGroup 6 0x16d40e745ff8f161af42ff86671a1641c443384250e8f12446f8930305ca0b8438089e5235d199e2ff878b0d7a1e14168933b05fe278433384190dfe06c4053822b08da21a451e8483045222242b2826a8dff4cec12b8785018206a434746b387423352347c4190dd6191434786d50ed21e4c47d8903112a22b445f869787420fd2347cacb0832562c5588f4b11f623e446488ad1ffe196c39c86f707424ec2333c9e105fe1af43c285b51b3e10ac3cd89d50ea6091413f80a10c464fd41c8817b07d2039427e856e8bff1e2c35e85ff0cce08ac83984192bbe02ae83989e105fe1e14060868d04d6250c13f839107aa02ac841468d8146052c03b8dc70319199e3c586bd1a161b943c586bd04ae17fc1ff826304c21e1483881450352199c340c76504c2098c3c2834520e205144d783bb0e2a17248de82e10d0221ac0bd817d1bbd199e3b28785068a41c40a289af157603043ad8603187a2b241e588c518e2216c39d86e507761c542e491bd056a1a041d883d52a350ffe06095df044e10641d083ff1e95073e6ed822b28b211c40e78ef88bff05a44f086e50bfd06a69f1838b035119963c2816926760bfc32085b5048a0b84135922d00ee017c0cb8569046a1c0c8de46418c8a1d8c4ea8641111117fe3c586bd02d20bfc2da87630f0a17fc3d78ea51a8a09ac4a187550c8309142e445ff8f161af40b482ff267616d42bb85ff04fe1a04001826b00be15a48de45ff8f1616d435e87850c4617fc03b805f1022065c3a7951b046a0fa4072844b0ade1e5c34f45ff8f161af40b482ff26761e141358943135e09146b585c9ac0a1b3c38095448aef1e140a989d5128626bc13f93f50c4605e420089850662112c381869e8a9b261c2c9897a8a7f272c2228d528a7b3ae488293a5051715345ce423b8ed21e4c47c8fff11f60a2c464875b21e608ec1ae868d21ce4df229cc8d5123614e2299c35d0739118e44a86d50f461e9423186390a66195c1b0853e8a67225442488c90eb619749ce835b0a6623c226acca1196617dc87395bd0c39118e66c8af71d8232f2146cbc9176e2eac54885f7051a47ba219c0c10f2623ec46492132b022a441e595df17190e7644a88c92426196cac08739079e0d7c29d8ad086a31e4c47e904b15621ff2166c65d0cc218e436a8f04814b17b4052936e833b5014a588ba6826b027c16680252a3a067409a42cd813e0444012421d8e7218dc63586f718d106760a6822b29362cac52f87af00220d2c0ee82e92a9e0fe209ac14d04562cac8ad87af1c81048634f84630d2d04460a6822b2a3a120c51e915a813f027c088819d0d42426c0774111826a027e012809f02224a3425788f30b4a04842194111804a08ac088814f20ca0e7477c41118222027c012822b26aa17b4053897d147a077c0998eb714a6242436a85d7059a107494c86652b1a4c143b484d506a21f7c10e8edb27dd13563b486d51e9643cc3ef88fb06ba1ce48ff409f804a34bc012809f0542044225ec7fd287231c2088ca5312121904088439da20e370204fc09f287e009204fcdfb004a08ac04f43519e96240446c88fb11921da431c92130dde4eba04fc0250bda027c20e86e3073a1f2c29e839907fa47c480b862514a6199416683d506a2082436e92530b922d321cec09f083a0e74166ca53121219942eb8f5a83a711c47c541a38bda4bc40ef81432a9d027e01285ed013e1f2c1cc83fd0c4a294c33283d513d63d2c929813311f617fc2fa85770dba2c1a04fc0250bda1b8caba84830cce074c97881dd013e06940d1830109aa0b34347950c83a7199c01284830bda1b8caba814306020b3434786b30376124425e81d3077e10547a246b3804a17b4aba83e507ce039404f8a228d1f1b8c24784dd1ad1199e2ff839d8e420e7440b45ff94a624243b485ff2619189641783fc8bff0e7c5894577912a0e743338e58882b111c20a456f8d7a112c23e41af8bda06bc0ef45678dd6029c2f68e250d120b14160826b085a288a236c46d08e64b32114c2291a2d14f637387cb20a90b369819239059a00d226ac7030765120e0a594c288330e8475c43b38dc648e436482cb20f10ea65c48b830b8a2e1a1ccc6e30f9641544fd83a907ce0e64068893e87330f9c4fd86e312b20e141cc43a98bda2af43a387cb07f60efc19b81a30dc61f2c82a89fb070a0e6431241218bda029c11981df02421cdc77e4351841a0fbc18b831f24710bfe01993ba857302744ac428b8eb638a462f823b878e23020fcc903117e24043ee88fb1106475417f41bb8fb625c2097cbb3174e04bc5cc40258d6600920cec7cb1b1a03ba07dc2b91d3101362d88155034100960128169004a013407d85b5047503ee0ce80fb03760e74a168025009a1d6c0fc917701320a2c855859115610a2e3c58fc907ae2e247a08b8483f350b437185e92a8e150c21591770b6a1e6caba8099086202ac80041bb809a03ec01285e90ec61d6c0ce81bb0b1607e411dc6e30bd2367c215879b2aea1d4c3db843083f3013401280fb033a14f42b383a116ee3d048bb8b72837714f47a5954711f223f42b38a531ffe2af41d08eb716ea2a043dc85f52bd22bf49c986ed12562dea0cec6d5009a00942f48763157a3ada07dc04d004a1d8c2f487cd216900961cf881f01f619941f68fe5004a20e41a84025804a) (q (ReplayFast.packedGroup 6 0xe4c223842525123d12125c22b07c6068a021cf471ede360c735917d008655b47e0412f866204540f9822b0f0a0e1c097834d07c62abc1c59443072625e449b87ab0f5e078c225850b02fa345211dc11501f6011c05581f3070e44ec34483e3025d07ce115821d1bb6028c0f982e304aa3bda0f9c5b5073902ae07d81150d2a03ec02381e1083207cc1708aaf045602aa0f9c0fb008e078420c822b22760f8c05541e184561d8c6ed814f1df2028c17482e525a648b4557956b111d011e07d81150d2a03ec08a838703c207cc023800883e7078407d8115070e1bfc1ff416d8f0a250c1c8839304fe05b20f0c0fb0b6a078400486eb0861078607d87850b6a045499d82ff13c202840f0833106560bac1a787af0aee07cc1fe819109be467a0f9c5b50ec6088c1f88985089607cc0bf8481085e15044df41f385a609e4ab7899e814327842da85e91a960d3c12280a083c3278417f933b0b6a1e140f0823500f210040cb87ad0c8107864f085b5069e4f843da86652bc503ee125811501f61e1c0ba85a903c207cc11590c3032201dc29f828507d608ec1f9821d236e27c42ba823d8b5205d43c3844913e24edc3a2875309b6142c23d423b82ea16a486180770a7e0a141f580790f0e1f0c86c80e50f5a08ea0f9c1750f0e048c0048223046a1bac11e83e907e207cc11dc2ef13e249e443541e193c2078207dc24b022a0e1c06080fb051a08ec195828b060a1bac2d68d4724f2188c4c284fd091e01d2182c3a122090a2e11d832101821da412584190f2624043ee822b0daa1c6c276828b0bda16b40538a3d0906212c03a81df24f2050c4b18623058641f2145c0c10ed210643c989010fba12b437780c107420a2a11dc24b083204541c380c122761a241ea83e31d2a089c11d853c851b092c20c8115070e03043b4879311f6240c44a88ad117e0c14190869701821da420c879312021f7436a84ad0dde1da420c8793120622fc47d88fd05190c1607d80090dd604541c3878b21fe0bba07dc115070e4cec17f89e101f608ac182832b05d649d41708623155e2614346903d04920012182c22b022a0e1c86c913b0f5a1ebc1f48e4104d60924122800481f703044f08769049610643c98903117e23e47ff88fb119204541c3933b04ae1acc1ff80fb1c0a18e490983050cba0cac93a82e105d210743118faf1bf201dc1804305915a22543b484d508c60fd207dc0c101f60d42125c511022a0e241258305001208ac6ed9459029e156c9b08ef905c6149c0b88314860b16d43b186eb1b3e17a43cd842b03f639d48be817b04f1092e2da87c3073a002437585e90856352c0fd82ef1cea092c1824389822a0e1c12b82ff13c21da41ca822707120b841748aaf1bb643142678ab1074210cc2c890aa8713045417f89e1072a16d41c4839da2760f8c52c43958b6a17a42158d4b1cea090c182438985fe16d408a83891cea37b42178d5e871301dc8d9826b048a408a1a8c6d50ed20d42146c8950eb63b3c3fe853305190d46060879311f63b3c1ce8432869f35143c282ff1d4a0afc4a180d904fe0e541c88f71063e564a186d00d22a90c163548e0d0a9d08f6904951f069e3822100d1fb12ce13942d08e9b264e0804a8f80038006565211bc6e5071246f20fac0e5130a4d3208ac11503ea05d42d28237234a0af400187ea846f04540fa85a50f16286c257833321a235f435e42198b4a05d422f844d0e8a09e44358d4f276e3a4413f860108ea039403b823683eb0454060878b03ea1d941a29071234a04cc0aa82570f9a286c11c851300da0c8445c86bd07d61e1411480d7149e08f44ef821909da1d5431b8e77119e232444d88e50e362812114c5130d7a1e1403683eb0b761f3411c88b914360cac838814502aa05448d283450eca2d3c4d789851032111c319850b09d215bc001869e83eb04543c587cd143608e4199832b07fa1af41f587851bf634bc2dd800926760bfc4f088f31c2e261440c90b30f66001c483856e83c305d417f82d31346250c844907680a705d42d0896701ea1a14227834f1286436c4ea8052822b045477681cf86664d5497e922d07d208d41c29014835f4d5411a8b52822b1e2c35e8115089a16a40ba93b72bd6354c295852904f221ac748827f035e073c3758d47087e13f403b842d08f9073e004822b07c61a3481e9326835f0b4c81e860a822b17fc8d2878b0bfe073c32886eb0d7a1e141688419008e06c42f680a70d1216b423688691a8e0c34114822b090606547548171144606bc0f084251279011e3c2878d01821a3c35984190eb6195caa3865906ba2ac455b90ab008e0c1404c904d0eda14643fa835124a613cc08a81f5037e426232bc4190daa195c3b4879311f622541d08e3e8cb31acc20c954706ba42acac683048ca31bac35e85b5086317a4215879b2aea10c41d3c2c504a9073e2ff8009039e577c097421d810e022404295ef05e504be00490731d2a030420c822703621d6c10e86671e96551c47d88f90ed2196444a8fff0fe248540978b81172a19448738519074e23c2333c35d2a8d0876372821c8cb310647a588fb112a3bfc1d08b9312ee07e4097421d844e10647a588fb1192196c39c86370cc2240c45f88f91ffe22b444a8c7d2b16087420f853b0cb20d7c37b8b96843b106477f8c99043a0e84522812e839f) (ReplayFast.packedGroup 6 0xd745b18b6b16d249543778b5b22d2231a1c8c19b17890e2e5ad8a7f166a1fcc5ab43898dc61054248841a86a31d6c36a9440860b53a4823898285ef1d6c81c87fd06c2232c44b884c85db38845c883cf15710afe5d783c718890a2e1458b1107922e42145c3cd078e2cd213fc13d0d1509ee115848284f3355c4d9421d8dde4a7a100c519202201ba0fdd0c9087907363ad857906c21b0a0e3cbcd1b022eba0dfc2c3155d06a63d783fc825716dc837411598f6322c61c8ac7138a320a021cd771ed5004e08a80190056010c134812b0086045400c802b04d2021c06093e3234a06a400986b3038e1b7446f81bf2a8d004e0d48043022a00640158269234a071c36e8013037f0e842a641a9822a034c0428ddb1d36010c08a8019005609a48d28315038e1b7404393e3018206a40df41c78742255a0d4c8df0eb606a4aa341bf874225fa095d28d025506a62c889d314561fcc4a24171838e22d20b1c75b212d049612f821d29a20b2a08ac043022a41c48d28309028a1c4415f93132b4e092415e8623024a1f3411c806d143616ec1f48e1721a61ed41518fcc824b010c08a91a52b4e188c15e830926262abc38882bf049241c40a2816920e6030456581250da61b740b18f4b051623ec45683050f963e745608fcc824b045402191a52b4e0af43889071028a05a4296830926262abc8398acb057e092412b876501821d6c09281710f1e058c56483d12472023c63886ed0c720a5c9d341719596095c0608f4b2a8e23ec04788c924262ad2092c257026605a43ad887d024a058c56483d111ea206c0b880930e1a07341908325041e36cc7fc417198ea319a092cf4b2a8e23ec55687f109dd04560218125022a057e133812b9bf6002208ac1250086099c004811502be1b4c095817108321e1c0ba81230a0e088c11a81a9089227c49db827921ba0fc498541a990f6039498583e9063a547a0b8c6dd008603047a588fb115a05c429883a1160e2c0c5348b09124a2bfa0b8cf4b11f622b43b486dd0d660e845818b0514d22c24ac685f720962c1c0d990fc82bf049408a86b30086099c00480c10eb6057c20c87870a62150c43288cd0742048c3998223046a484c74f86e3089a18820afc125022a1acc02180c102be14c4541415f824a045435980430182057c3b4954714e20e845828a69161256340df82f682bf049408a86b3008603043b48f4b2a8e080447d88f914e20f44176909d1192227c49c958d0bee413482584211f1203e43899098822b0494021826700120454a14812a822b010c097812504ce00240af83150742162c6a5802f03f617a404c8d9f0f3610ac3a581a90a8643341ea82792a3605c40bc817b04fe09ecada84fd022a12d496f8e74869f097c165415f808604bc09280c11e960c54aa385430d360d341d0815f05d90c561d0942c861b1bf492943058dba1b545b08b2f16aa27145ac428b94ee29b44978a73125a0a2a092cd2f0249095608780e50a060ce2092c22b0086030409286d302561f2c86c929328860cbc19b83d507d6039412a83050b1610646b284490f0e05d44f893b725a221ac86e887108a21f8a182c6dd01ca1b4c929908316721bb4146c48f04a5095611587cb288650fc488412b87421c82092c22b0086030412a858b051a10640ba85310322052c0ce83a112621ccc1668e9f0c7231c409583c902490b360ba845f087e09fc43542cb8eb612f2146c14f0342270212ac22b0086030412a8f4b11f6225445683a100262c1c5818b091c2617b42e240138182010c7a588fb119222543b4819d2a8e0e84456883d04ce08ac0d883c9051a0f8c557853128860fe415a82cb013218143d687ab0f5e0c84009810704b624e416d810f1b9e46747b5428d87522e0c2f6863f217506761d0819c85173d2c48188bf11f23ffc3b490e70bee26cc1ec904b0c36568ca0342558086092ea1f8fac843b1b74a2242018dba0f34307412fa2ee4194062820100110456068850908a503ee381923881571b847f3408b9f021b3c2718036808703ec06b80d5011600a4044812f00864694838805b022a41cc1c380ab143503ee0978043234a0984838805b068a1d9408a8145169e03ec12585e50b761414212821d0619092e0608115008641c48d28b4f028a04bc12b805b068a1d941c3806d143608e42dd83d507d20fac198821d1032039431984e50be211ec20e82cd122e231a10ec785135e323a055c0ab043908ee3c28c8e825f1b9408a8043234a0e1c838814500b604bc044808b01aa035c10ed17b1f0104be0218115070e41c40a291a504c2016c097832b05c20c0430487150d9d04be02191a5169e48b4097816d884a37c424882e5058240b2097c04320e641c40aa887d018204548d2826101f62d3c1c3814500b60d143b28301025e1e1411b8c8f0dda162c0c3908507f104beaef907102aa41cc8d2826104ae0304700812f07aa1e441fc412f825e494c14b913f052904be3018c3d15920f2c57740fb828a016c1a287652aca14d44d640ab8dd60bac00440478112021417840438086011c0558d2f001102ae6fd8042808f010c11c87cd07fa0fac50d9443022a0e1c4f082e911e637ec64083a108d5010e08a80fb0d2a02ac02380fb03e6106411d822b043a04540d8878505a2030409786eb0bda16b40538483147a010c0be824b02da))) (q (ReplayFast.packedGroup 6 0x6fc0ef86dd14fe2cd45a584bb0d16211c455892516b5077e1658c710c72391409241bf84ba06fc36e8a7f166a2d5c5a5833d09a906fe06384db04ba0b2c6388639024a1adc2364125997e04f457c40df8f9611d4297825d04ce01142a8817500a647ec2d08ead1ede347477a887f101a22a42cb4075859640e409980de808b50bc2da84db04ce097437080451b56141c7ed8d8d0bd210ac86084b4808b1b843ad82cb18e2560481c81330c6e1cd448d841d0a963294302804b219e3dcc37683d50d6e42fc36540158026290400a8bd9179a049416883710746215c21f8bd7008a06c40df8baf0bae01d41d28531155e0f8c1e981c722760b8421840759482004c00a812517b22f3421f8bd7008a06fc5d7822b03be07845e286d500ea238c1908ba1245a159a0f0c6d5053e118a0efcd810d1a0b320dfc1e103e501160098a41002a2f6421f8bd70f0a1e345208013002a2a54a0f8bd9179a1b543ad8b9105da23d44598045175e24945e2404580260054520941f17b22a545e68b911b32239417681250daa011414f8452814f2eec3f98bc4808b1c5c6b886ed174238642144015824a00540d882d11482004c11580a7069a14c455783e328861814161913b194a1eac3d782e105c6078c0a5897104ba3d8c7b98f271c9e1af40f580950f0a01142098f66814f049400a80a30456290400981bf0f4a1b547ea8cfb1982319405385ed147a097419e81df02660d940cc8847115622dc67741bf824a00540518a410026030c09280150146004c520822b037e319412e83c720720b2c9da8b3e837f004c520822b037e0d7c1e382bf18ba10fc63182b30bea3152159ca410026275c4ed8c5d03620dc434682cd18a2415c494872518a61bc437988ef214203e447641bf80262904115825d03621d6c81c82cb18e2107409987350c7228f4801931b0d1a0b343028ca51182246c47288bb2b3a0acc02590cf244635c437984ed09e631cc4f489ed18f6320c73f90a12435028e1158ddb1df2028c2ad8805037e0e56803956a802b04945208013072a005436a8cfb15f633049b695df04ba31943458847115624946774015824a577c5208013072a031c176801526da0bde12e82ca802b29040098395018e1d6c17688f51166219446688c1123611445788953129e2b5412e8eeb05ee0b2c39a863b0c7a108420f81372b3a0054440848b27162ba2228ca410026031c176875b10ca233412e8eeb05961ce409e8cb5188a11446564395802629040928483285e0e52241c7a50daa3f54aef825d18ca0cf457d8cfb19de066c241884706ca04cc6cf44838bd222ac8b490fd0dda337470c93031cc50e56520801304ba0e54aef82ec872b1d6cac082cb18e240e447a88e5123604cc31b87350e7210744598ea7072a11d416ccea7194a0b64241439595e22b84574804b0dca3a2c7fa42d99d4e329447a88b305b20acc6b88d9f02290b6662e888d19c90ace190804b219e1c3c1ea935f20cd04965208013087204941598bd9072a06c45208013179a2ebc2eb8b1106e210fc5eb8785095a0a2c1a6853127c60f8c5dd81c728da06641c982d9178912b612d875b2b02219481c884104810e56520801305662f6421c8a4100260dc41d1885510b210fc41487e709710ace0928a41002612b415987a705160f341ca834d0a624f8c1f18b6316961e145ab819907262d6c870858d05b31dcc88f42b380262904115825d08720dc426780c32b0206c43ad82cb10ca31c481c87fd11ea210431c88971166090467d8cc1167e14dc2f685c519dd09064728833064a0b6438d82df22c646743f682410565133e520801304ba10e45b1896916d625945a585d7087e56041658c7120722da4450891b009204dc29b87350c7618f420f959d0fa22d0443b827b08760b346928b56895b04940098a4109b6031c2568aaf056a133a26dd3232869133e12e8439099e12f226ac58d03e1133e3ad82cb10ca4db442082d8897b12ec16544ad818e097421c875b05160b2c638863709764db406388650fba210416c8325095a0ad438b86ed24722f0225dcb4b027a29fa092c013148204945ec843906e20e8c42a8859087e20a43f3824b09732c4412d8bcd064a1d6ca0f8a9526461d5c81c9223201620cc4fe8731056511eea1d942e824b049455783e308ea376c4bc913a88eb0f8c3df8668824b092c0098a410516097421c875b08ea11ec2da942f1afa0494638958111ea32942f4873911ca22cc08a84ad0907120c63244ad864a344c3868af089072bec4468cee88f70a2c23a825d087216d4a178c712b02049431c88e50bd233e46818d13192911d612e84390eb63fec165903902661074753838a83eb07d41c2850126d111b63c295db201e34d2235c3cd0dba0d3a231cbc500eb175c2fa88ed09da13c403a8ba088632ebc36a875b118210c4472841d10960502229c6d50eb631c439c95df178a2e44228c5f5111901d69668075083a121ca4741a3814e068a21fc6d5087d112e20d835f101510fe35887710dde12ec4738717053e243a219d2ab0ac110be3b886d50dde10bc0654431a4fe1ce4506442f89760a7ca4f441b8bee1dcc2d390f7219d105612d8e1e87ff0b9c6e743f59e4a0a646dc43d987523d3425c8dc487530a7c14782a51ba90e76991828b07c62874a1a8a94872b4f8c0cc8013079a) (q (ReplayFast.packedGroup 6 0xa04053c0d927ea2b04683408f802a01143e59071234a3e7c311838f07d23594047935526d208d41c2408f808a1f2c00a91a51f3e188c8399071061209a49898f9d04922b0404786d31fcd023e00a9073002629048d2830920e205a409980a6808b005452080130eb641cc0b48075011e011484a95cb0f0a1e348298ca528222234619408fa0e2051418491a50da610e47ea8b4f04c2109418087471c02188c0b6407586120b3433f404580260dc400a83590746215443a9071028a41cc52080750cc61e140478b4f088e1e343028ca5016e011420b80c5002a41c40a28309234a10440098a4120e61e143c68b4f135e05a409987470dca08dc2e49259245a1c0c11a83f907aa1a0482b83cb15e22b546298ae0818b3f84adf8fec816f05a46529073018e469412b875b18e21cd49d386ed046d023e0b491a506121d9413487110aca023a03aca41002a41cc0098169018e41c409991a504ae0c240538075002a46941308a410d7a41c40a290730612004caef83010dca3804022886b0c0a32940bd8e0280eb1d6c03a40a7818e095c3ad9313155e0bec03acc710ffa1ce431c8897197e3fac29d40459482005418483450eca004c03a83cb15f610fc0228af880eb290400a8309068a1d940098c65087e318c022c785077500565208013002a021c00c8029010a26644f0825d27c62774022928d0472255405b813302b61a2c154877f108e28dc2be85f11156066c2ea877d145101165208015002601d4776896b0dba266404393e313ba0f1c12e802101ae03540698085014e011203ac013148200544cc808727c627741e3825d14ce01d436a802101ae03540698085010e029e945822b0c4e04cc485955d059501d652080150026292453386d51332021c9f189dd078e0974010875b12aa176c2289581059631c481d88e5123604cc39a8739083a0b62022ca491dda25ac36e87cb1332021c9f189dd078e09740108955037e176c03a8044807b57d40cb4015802a34bc5208013007a2a5400a82390f9a510c6fd8b91014e10149aa93ff015a05041338b111a3a42c45e2825b03363bca053ca41002600f400a8dfb17421b6c11c87cd28862e443ad8bd9087e2f5c10c80a6807b0054697801504721f3401e83fd07d60f5450d832b11e64d54520801328861d6c1768dfb10323f546e886330f5217c4428825d018a30cc84a827f1b7d03166e88fd50eb631c439a90ce807b005469780151482004c01e80c50d4202b2062c25d073a39c46d08dfb015a17346d586b7059631c431c8124807b005411c8a41018a1a84ae5803d0432434c50d40c5802a03d406290d081eb03d452080130872097400a839d04ce1f3411c94430eb60dc42dd8dfb1d5637443d488c1059631c481c84bd108604cc9b686390322065c8d890c1016e090207ace0b245902b63e682390b7614346d093ff100e05641fe83371209010e868857d055100565208043002600543538bd70f0a28bc3508a4308da0f8c5798e428087010c00a86a1148208ac056834d0a624f8c55783e32886069489d87ab0f5e1f2c4bc95cb1bb6078c3c2814b268a0e4c4d7826d02fa05ec7f48480815b010c5208015015a02843e590d9043e0cdc43d86a10a0202ba056c0430456004c52080150d4202b41c38c3301ea36fc1e3825d0d6233ec66e8e1d0bae14647e28c97147a04cc44e865300dd03d62ad83951df102b60098a41002a010c350828b0d6202b43e590d9043e0cbc19b87cb1aca02be37083850e5102b60098a410eb610e467d8cdd04961dcc6df8e1d0bae07343278200808711d400a8a41008602845218a41002a010c05087cb0d421b8423680f50246088c11a83850e560fc486a40a18d421a54ae54043802a1a84520801300860e1c05086b119f50286520801500261a84021838718660cf484a82ed0eb6176c0508dbf027a02b43d48851054e1a2a056c6d50caa337470e81f081431a841c395cb0c8a1b943ad9053194a066c0508fd511ea3cdc45982b50b8e121c36740a18b6a02841d38d4a80870bb4350826700861ac43538cfb08da33e2021c25d0d421d6c05687cb08da53f414f80af0bb6010c6d587fd112e1a9c69f8cbf0c523252021c5db0dc21f2c350875b0a0e44043948605194a0cdc37683850f764e9c111891b0dba194c02188950e822d2a057c75b166250bc6d580af11ea22cc1c58605194a094c08a429f8d4e2be2056c25d0d421d6c6198439212a176c3d488f510a222cc3458133027a36fc2da8d9f071618146528115015a094e0498e4e83eb1d6c6e441e19246439a06fc33d0ee6176c0cd851d2496271437688af116a237443186371de1005600a8a4100261f2c06f81e10f962c4412d82530456436410f81f328860cbc19b887b051607d2129cb110dba2f343ad941f152a4c8c47a8c7111661ce431c8bd7121a121c2518bc481bf00543e58a410026037c11590d9043e4d54a21832f066e21ec12e828b03e607d6370838504a6123c26b80c31b561ca463890390c721adc98d41f384564d5412540df802a1f2c520801301be07861999355245a077e11a81f481bf1d6c12e84db01be2d8c57881e103be2abca1482b50436322a0f0c6dd15e2031c65a813d069d077e5b186dd09b609740ef8d2100e9077e5b18af118ba1b743ad8cd10fe6339206fc0df08ea06fe06384db04ba) (ReplayFast.packedGroup 6 0x10c8398043234a0c24838814500a61f3450d806d047216ec1888e1707d60f8c3da881924b2023a029c04302d229048388133234a001c02980a1018a4d543e5862303bd0286ae580a10ed635543c988fb11f222547ff872d112a3554352939316c9028667a8cff1fde335c68087a11125014e0038a4115ca41c40a281690266469418482692b4e4c4c1248623155e29e402987cb071e3e741ea8ac10ae603043b58d5521e61b4c7e6405394f2134cae580530ed6355487986d31fc63f1caaa814a80a733d467f8cd71a0210e4a20404380a61f34050823907fa0f54a21813726aa0adc479936b0086001c0a187730b7637ec69784ff02920b5c31685f1219e089c382405380a602bc05080a320c208ac0ba85310b524d54aca81910d1a01e4166853f0d7a0a141f580e5034608f2057c0af00a6028400380a32896160c009815901ea175c0a1815f0ee617dc0978201024a030451789d10e0a2254460835f1fdd0496003814302b2175c09281cc8403341468041258bee1b5c2788835024a23b20e6cc9107422e6a0a1cde719ad04be1158a3d028604cc13d85d70ee617dc62991ef07aa224c44a9293113e22ec3d588150c36223c27b40af80a6028400380a3148208ac9aa95cb01ea07340578d01092a04ba057d5cb039a335c67f8d010bee02bc71140a3814602820f9c133039f464c0c641bf8dae38f20b8c3f101fd05b62fa84f8826f0ff420083eb1309048e36b866c81ff03fc732405380a6073c05040f59bd633d2029c007037e048c02980f4824737ac8308cf481eb11d4003906102ea056409b858b0b26048c6758c6117a62bd407a820f02e2249209bc00702b205b45e98ceb18c204dc57a415982b232ea029c1bf0a22014c34a41bf800e06fc68281f31bcd07361d081cc83e7001c6f585f701820c5423a814903e33d04a2885910e1641320dfca412376001c67a8bd3000e335c2fb8af508ea33ac11d8c61033b1b4c06f415f9aaa163465d40af912a1ddc8dd8bd314aa294465d8fef0bae163428c80ae825f4f346488cd70e0a33fc27885f728ad028609780a11a5e057a09fcd2f1bf616ec01e82390f9a04fc50d833907d20ff209fc0cf21a6143a021c2390b4a12bc021412f8142001c09794ef23762f4c5b382591a5e37ec57a8c91186e3404056c6b7015904be05087cd04ce001c15b8bd316ce096411c8d2f1bf616eca218af5007a32446308093025e4ffc68e8e2f19d504be35e95cb1ca1028605080c1000e04fc3c381f1025e164c2eb819d0f9605d42988e552a8e1b4c0df820102d904be09780a1000e05620f8c0a1000e37aa0cec13f025e02840038d0502b2164c10f412f825e028209fc0a1027e07c40ce80a1000e37ac050813f03e21064060800706e207cc7a58903117e23e444f8fff02b226245da876928a217dcac6851921ce568c826904b1f121fd418580f90e2621120f9c3a1014107c63e581f30b6a099c1298008827f02840038d051bd604fc2eb8ae50496056209fc007014204fc36c8deb03e210640ac821f800e04fc36c80c12a8e3d2c1d08e55069a28445df41f1800e37ac060824b07023d046f3413f87422c2a050ca41000e33d409f82370142129c52085a90a620a2c0ba800723762f4c5b395d118c232ec07a868b108e214445587a91b5605d43e587870dce07c4100c22b202e087c4f8893e83e3001c65d853118c22bd44928cea81eb04cc09e840f0321028609f8a41000e46ec5e98b6719ea5744680843901ea0c9429880a118c24d2c80592230fba0ad4278871719221bb437792390c8a33fa01ed0c10ad600f209fca41000e04fca1781b119ea175c114413f84021f2c520800723762f4c5b38cf52ba2335c1208cbb0b1a07c41159293043e112ca21893f07d21b4c09f8daa83e3001c57a81f1067a11d46304241800e33d466b85f70f9607cc2da82411b56094e6c68ae308563f6cad490c12121090629782290477001c67584750a3a22346304201840208de520847b018508a60038af5049632ea100ca41000e33d452084390401086658886d917b10806520800723762f4c5b395d11a02335c19283cd0ee617dc867944111ea402c9d383d519fe221c15a86ed0c8a1b2c36892390f5a121c6489293094a2bd20e6cbd1176a3a045e741bf874211520b6c0c11e9623ec456800707422e2c5478925177d05661d08ba882972b94352830c827f1be41464137827a249482c92d4824b0f54190913a822b0574a4640f58a620a2a06cc6d925065262057c137027e0d6c95f849d11e1011630d8949272500661fa828f054a36ea00ac3ff05ce3e5a009c75d0ebe2ea2003c015000e00ac00c91a504d2342c003802b1482004c530801500324694134843f1dda299a003c015008a001c8d283072ac9001e00a8045148202bc00380c7969e191c8d283450eca08a42dd823a800f02bc02280150eca469418482390f9a286c38884410b76385c4d78007133d02be00a8045234a0c2483882390f9a3e7c50d806d0b760514a2186231c2e496418888190f6a023e1518633120a3e02022c01500ea00548d28045018a1f2c838808f071e0fa41f58d65015e41cc00a40af94861a843e58f9d158202ba062c7cb2b4e160c7cf40b78eca4602047c0450f9600548388309234a0d148398145011e1e1435b8583135e36f413491491f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x444115950916562fec6128011083e13c40468a62809b000c168804d014630c421f86b1002619140568aa9029a055c9078c0917d60f2417940ad8d620c9412d875b018204bc5fd404d80061734056804d15520534a8e822d1c82456a026c0030bc2177c5fd804d181102b60018c25014a176c0ab8aa88147000c05186a7055a004c056816b155102b636e825b0eb60f446b3900a8147000c0518aa9015a0c060b48c08815b0f4436e800304b60c0461280ad1f9e004a056c003139e02b2180c6dd0006096c4e6806f18e2304c31c8e450025028e36e800304b60b440a6951d241e2fac1e48c710c72028c00942f3864a1b7412d875b01b240ec80586ed083e0ad491c8bfa85db1d7472389411cf90b9e87282f085bf11343c1858925de3f0c3a78faa85b31f2c6c6909a85af1c0c49542cf8eba1d7c5b842cd80063072037c7730bee14642c6875d0b4e01bc48c88f5274e433c0f580f9114a13241858d510ac10b0e3ad903911ea283412b889b25350afe00190f52ba60fea15ec43f185503b607580ed1e61094e2648252856709dc5be40a18a360282151c0031d6d0a16ab1819084f732bc142827b0f2a1aec0b64285a89609ee0018683196905b6659827b02da32d213dc7c719621a8c21740af8f5a450c1fe8311067100c60578bcc805300c4014802f1301071e0319093122500fe03180f1212600fa0ddc4c525c6157424b880c807f00fc4894097a31e03a404b414b9d72071a061c6192252244a05bc75b0daa231204fc003013e538a052cc7d1596000c780839f0bf6030a009c003185e004c05240618dca478416387510009004e0308c632936018463183470d5e004a030c27b19fe018468186d5037633b400986e5000630bc3b295092b9633e41eb9579123623240b481112a3a095c0a5406183761f2c0308bd7016e2caa0ddcced00261b9467f875b000630bc19f8af90796066c0dd8cbf0a361dd41eb90e310be218443188dd1166248c31b91cd090e25bc36441bb99da004c0018c2f126629f467c41598eea0f5c5124013802601840b48bd681831d6c2aa40a587362f5a009c01315f2029467c85db16d20f4465f875d0182340c36c88650fba056464a8d03064a1b641e88cff2b96096c6388637025d056636c95cb1a2503060528cf900c22f5c65f875d00262be42ed8b6907a2000c61787cb0182056464a81bb050a096c67f41bb8dbe1dd43ae83d1026614dc9078e2718c6184c1eb812481831f2c0308bd7018205660528cf900262be40018c2f19da29f46318347241e41040ac8f0c818301845eb8003206e029467c8cbf0eba004c57c85db16d20f4464a86df0126030420d884119b616a401e8e5305260a3c16f40a584f6000c8028347241e0da40dd8257068e004c57c8b6900d6325461b8d03014a3c32009cd2f00250a7e74593a68027004c13dcbd700c3000c9f94013802633e45b480612936318a030c003185e1dd464a86df07920f5c67f875b0545004e67c8b69000630bc0098d030db20184a4d8c6307920acc0ddc75b19fd01865b48cf9053e004c68186d917ae0f343af8cf9000630bc5308775056623146318fff19da55e42fa83d5274e1bb4981827b0375004e2f68b69000630bc3e5869100c22f5c0098cff079a1b741598c6304560e62159c77507ae0a8e5128cec853f33e42e78cec850b024c36f864a8147028caed428181e2209a13fca0f0e0509e6554813d1811010601c80411b2909b61d08b7284430e6c11040138eb6004a129c0812319092e250849e8483208c856881310fd08f611e95d104ba2c4211ed5d116cd08ee26d9323152908de36c949884531b84163833312da38546a0933b05fe015c124835308b238dc3438492844f2e841cd8bfa843f2d6c5928b6314fa2cd210bcac91f31080614d82b11bad07ee1918b2483bf1eb419441cd9b2e16020d1c4471c6105b60018134814b1f2434880a30f6a14343e480a50e5e0c641f6925682bf1adc1c687852135056605186e70a0e4c4c2168057096e12fc36287af0e5e099c052c3ed24b1028e05186e70a0e029498940a384ce4c4c02d801f048a028c16780e309263d0c47b414ba4264c6c330414999da09dc60e41438daa3fda09fc63904b61b743538c70826f07ec9c9412f8db20f440638217201503268fc8751019104963ae85c081eb174c60e40d78666009a063c3d101b1031628c87710bae17dc2c689b304f253cc48d891d1242225445188bf23de157c30e804911fe10dc21140c18eba4fea057c39b1849029e32286cb24b20b84051c7ff04cd028647d88f9115a3ffc37b408f877248d2029c2c105e5010e1e7816c800f13a443c400380a60d141b48043047216ec00380030579010e029804301ae0284003920b02ea16a422693270b01001e0299071026605a452090730086001c04740a180a641c40998169148241cc021802b000e2b34047c021143227fc52b89472b19014e021800713160e845208a568087014c03a804280a7014c3c28043068a4694184907120e605144d7808f0d6e160c14087cb04d245246de8f9d014d023e021907102d241cc09980532896001c04780a114723554060847501464de4661853a814728e464e8acf197230fc6578c99079607c2050ccd719761dcc28c8cf50ae63fbc0af85f707aa224c9bb87d6811f512c063813e80a7) (ReplayFast.packedGroup 6 0x2a945fb8c2d184230641e786d709e2347c50040438f8e41743a581330a921ed483787d50b5e152ca72811527ae1d9c3a4874d2052408490f8069083a2fc43af804318222a9c4e38bf918363e9c06f80e301a22fa48788b2306c2075a021c6a100862fbc2fb813717e9010e377875f0dae13c410e804320a104569eb87c720ba1d34099836b20421a843b3874b2052487c8378b7b16fa1bbc08a85af0faa08c45b7809923cd045683790290f8e41743a6813306d62dec9eb8b7d0dde487c5b990210d421d9c1678b71022a177c5bc8f07018e055c4d98afd16de04c4118412b8f8e41743a6921f20de09e41158ee3080206440958311020e441c104801b03b60ce45199265261101162fb858d27261bbc022891b09e22324062925506c60d4208ac7c720ba1d341b590292042487c8378b7116e62a045bd8519095e08c42fb858d0d762df4377811529e5069e5bc813d154504ae3e3906f050a0ff208ec58d0bae1f1c82e874d06d604cc8f788951176187410783fd07aa314a08dca1b00da0c44869411382260a4c14c8d9c8227366c1558eae821b1ffc92c4109800602461cd8bf680d301a46128c1f0122308c0b4944b0f8e08c4610810384ba032a048c069287a3092034c1690435019658f8135164900fe1e585db0bee1dcc0f8806f092a1b5c27882af0dde1bc437981030b461fcc86790e9118a23d441890670b1a0f6c45088870426475401f83ad036a07bc08983350a3e123444087fb13ea28c409589aa807f17dc2ed806f0dae13c43b983cb092a0abc37886f30206168c867883120ce0f6c47a888704264754377881b21d222842c6858b0fe600fc19a84a9039610742618407026635442b1848d0a2e22042a589f50ff500fe2fb85db00de1b5c27886110ee60f2c24a82af0de21bcc08185a3219e20c483383db118a216c47a88870426475438386ef1036019401f90e911421ff40d883a50122024c97381c70212043403481130aa6046c8d88db508c23c4208dcec908c23692089c56308161f62034c5f70de61bbc3b9873d0682158c2618069072d04362908343023900fe1e581b1074a00fc04981b51e3246c476881098ff2211441b800f02360aec1db403f892a12a4733803f236637f2032c49503620e942a8926d1b22019430684e109ca04240da84a9083a00fc2618291236637ca084c109021a46c478b8d371e1d04367668d371d8d04262ac88451e1e044c0d34065892a0f2c103820b02123a5c0328d51108a072c007811b01261a4a084c1b1036606d40f78e6f099a38aa081c6110aa218141e5806f092a1b5c27882af0de61bc437786110bee176c3838d790206350c30f810d1176136426b88ad1ada35d44e28409225a56fa081c6110426084408184d909ae35b46ba84090106080a081c51524d204240818d611a32349c031918f0fca3d72157c7070bb617dc3b985510c2226cc9d39051123e24843ee88bf0e32187c1668d871af2137428a8109055e3462166c1b124da36446bf84e90c1a081c69c81b3036a34ac2668d2280df0c642fb82cd06e20d7c48d8a3f06ca01bc5208c2686e3512c166406f838a0f2c2ed875b0daa1fcc0378ca886cb0d943ad86d50fe604ac60c43658256309a1afc3190796176c456834d138a339a166c3cb03e217dc1af891b147e0d943ad86d50fe60b321b2c00318550d7e1e581f10bb622b41a689c519d50c6618c83cb03e2176c377948b06a2246c490885d112a22b445f89c506be33ac65385b30e96267218cc3190796176c2fb836507020dc451f4381a89629045fb437192360d34a258c8c86330f2c0f8870719221c143ad87f3190507c62ed85f7063207c21b2c5db07960d44a45891b115a271463f435f8796176c2fb858d0a32031429d8a210c390d6e174915a84db000c1368c12869b1d6c86b40978072025a029c6e500a502c62ee80b0815727ec0554345823e3dea151c2a317b1023e102808e867b1e0c86541d98f6a0762016c02d09d50ca670b8400864701f46f443198b221c2218ac7b50af50c3636b8d1286131b5c6b843078bba3f62180c6450d7d07263e281c9056f477c2de82b72b5e429431742fd84720aa4852877e840308046f782991f090bce27890bc846308c45e582f3179210fc5e342f38436512c5e64231843652fc5e6421b8006294a0ebc21b03ae08c213cc7c7252502de001839b186100ee001803b04f2317201dcc57289631648308c490c721a9c52080b704f6029428c82f3007604cc7ec8c3484f30e7c5f140b797c605a413c403b85fa316c5f1839f18ba16fc3ca86b918b212243a583730f36029401d88d3016d0bf65f1839f297e3172179c5bf20de417c5f1874d06d609e61cd8b88845b151c2a787530a4a1edc4ea41f9836e53120abc41f0c721a8c21e82fd119214e207ac7c124621a72056c5d903f1028e1cd8bc4811b16ec7eb404d84f22dfa008c0031856000c5bf804d164a000c5bf808d17d6483c1a380111ff90236001801115520e941e581691812177c0468bfb0db6107c0518c310d620b0a051c00326aa4bf40d78223046a39a4493408d874a000c3758dfb011a30c43e5833326aa4bf4283872f044644c2046c003184a2aa42ef83cb016e22ac4928c1c8023000ca8e8257002204443e58b2a80231b9461886b10022044407a8bfa80230c04618814d0eca)) (q (ReplayFast.packedGroup 6 0x24673e88c1128101be1fd82e1077900063e3905d0e960244000812b00de010c814902120de0424350846b02a904ae2e6854701490426048806f06b2010c3e390210d4241743a4874d2052487c83781091386303c6138c2116420974095805d17cd04ae3e383c70d16211c4278fff1136439c8f783d5180a13ec97e8e070b9a40741654109873601ba02ec2291c6e47948a791e080034f5c000809100de010c3e390210d4240a4837812b083a0174084839b1641042636c83cd0ebe0c941cd8c2708d60bcc052842b021101766108cf116be0cec1e6825f25950006048806f06b21f1c8149021243e41bc3b0812308e2072400081d700ba3424302829702ae35320ebc7c7243e41bc6b9822b1f1500060e487c7204211c490f906f0002296c0c9400185a2024402187c72052487c24a867b0966181414b800111d6364a0e4c7c7204241bc81480910086487c3e384710246181414b84fb0a8a3a0a048c091033f1f1c810921f20de0bf2048c09100de1f1c814902120de1aec095c39b18590246037902920de04ac36b8091025f08e48a8412b825601bc814906f07363012095c4af00de010c3e390210d424174814921f033e04bc257812b15ba146417b83cd14f604c4561835d034d067e037902920de05561cd8c26825f177c2e88ae682570f3c17b406f8f8e40843509029025e067c03784af025619dc35d825702aa32f465b8ad10daa1d6c0e4865b0e7232a41f685fd111a31020e4c155205204ac0378dfb095e04bc56889730f8e408465b875b0d7632f436a88cd10ca0fb42c3415582d204ae095806fa05201bc5e7902900de05545ce8231033e17dc0978bab0f8e4084350905d0ece1d2436d94b515221aec5ea80c109e200fc5869051171a1bb48f2415580de40a40978bab0f8e540482e406f833e04bc3e3905d0e9a1d2c81490210d76055424a879b04f632f452f8ad100de0fb462041558f8e41743a6836b025e40a40e4815518dd07263e3905d0e9a0dac09781c902aa09ea0e4c19f0bee1f1c81086bb025e1a8482e87670e921d3481481c9197a32dc36b84f120a21bb452f8ad1007e030462091e5169107263e38a4b20b9067e09787c72052487c5db8169193d04be3e39029243e41bc0978c0f176e067c63c8dfb199a17ec1f68cc515ba29f4626419f8f8e487c81490210d76336466986d50cee095c02186a1034e146c662412f80861f1c81086a12052146409786770d76095c09c819f19ee33f46fd8f05034e324a0cfd029033e010c09c81c719e1067e3e3902920421a84021867704ae04e428c86d5033e069c64381c78cee1f1c82e874d06d6016c81086bb20de40a47cd921f00da286c0a2811b01be45ac38f8ee8834f107ca5480b0833f1b543e39029008604e428c875d243e37ec2fd83ed052e3384576888d007504e68f788951176175c2c685f718a618741ea820f12e904be02190290f8e011454885df0256474c118412b8f8e487c11c80df056e40a44c887c720ba1d243a6921f20de06a40b390df06223ba49eb8115a1e20ce206fc2390f8e408490f906f0c5a11dc7c54045808612bc1188c5307aa09e2021c13327ae04ac06f87c720ba1d34099836b2052067c0228bab022a408490f906f1522010c2c68537046237ec11c92a71c2246cc85891071c71010e3e3905d0e9a04cc1b580df205201148108bcf033e2eac9eb811500861a845ea86d51522177c28c875d0e9204e47618b0d1f8a096c192812f173904e63ae89910e921d34372922502720cc4195800521e20ad45c6837322c2578209cc75d0f8e10048a98a1b041e0f541188a030b4d045606f87c720ba1d34099836b0e9640a490f8bb70ebe045464f94e50b5e15243ea854b15ba33342e68c79052e107409c83cf27ae336427886d7034e419a08ac7c720ba1d34099836b243e40a406f8bb7027a045456e40df8f8e41743a6813306d6010c06f819f20420e6c35d8bad087e2ea20d3ce27110a0844973419fa0de1f1c814905d0e9604cc09185af243e18142a580430e9a0dac810839b013211c40c98157a6760052091c289267a0fea06fc13301be067c0228157095e1f1c82e874d06d640843508239039217940d48167150a2a2c1ea832127ae17f40918a9282af037c25780430f8e04cc814921f20de055a0cfc0430736037c25780430f8e41743a6813306d640a490f906f1512055e70892a7220e08e413b81c90bca06a48d98289033d037e3e390210d761f1c90f80df008a41743a6813306d62ee40a1c43f176904569eb812a81bf010c1cd852f014a1f1c82e874d02660dac11885f70b1a146402187c720ba04cc3b38749205241bc06f86ed022a579c2b083d5114622f48e8411582ba0644107894d07aa0df47589279267a0c9a06fc5f7136653cc490815d117e47f40c840458736010e3e3921f20de4f5c08a804301be071c0a1813d153a2a9c0ab80a5008a2a820abd3d720de071c08a8143027a2a9c3e3921f153a037c82e874d02660dac11c81a702ae454454c4143838e037c021811527ae1f1c90f906f17fa301c54d83cf039608e4601814322a2326a0a1c75f04ba050a0e5c0a504f60d4460141c7a7ae04cc09540df808604549eb8133205241bc602813d02562a92021c1150ebe4f5c09987c720ba1d2c814921f20de53942d787d50a962fc420e8043181e) (q (ReplayFast.packedGroup 6 0x2440b48997018b000c1cd89cc8137291c048c5bf000101be19986e92616279c5a9405f8b72000202cc3f922860b9a02ac3911721014e24284808057014c7539177006600ac291956119be276486d949d26861ebc3da88110666350441686c503b100ce01980588057014c29188112686558401590db00a6148cab082ff00a64d0c3d7859f1d4e051c3da85232ac2166c40890650b3a45dc001876300aa351c45389d9058a436c1ab94cd088a527435e8aea80b31b94326805880a71d8c0298abd0135014e0298169084e148c40890650b3a45dc001854500be00ae015806e80bf1b9402f888b03fe0fc40b88e1505820fba02fc6e50122229c16280dd006a05bc0c7957300bd014e029905b0352026e37284270a4620448bb91f7028e0c0404d8035011201a204dc6e5084e45dc02c40538dca109c291881120ca45dc3b1888b00a647dc8cc81471a1a408c17a82450069014e11a822320ca45dc44581690dca109c29188110b3a15140488d4700a50246372826b04920166162806880a7014c02c931701ca06ac01a844902de55cc2c2408d985633d4675815918c101be3da826b1a8d01a604d86ca80bf116c237915880bb377430c8dba808b017c028847c808707744f581a507dd00ee1218a1280031f1c81086bb008a071c02e80450cee095c00087c70076032c377902120ba1d341b5902920de3e6c35087670e921d2c90f80431996297c0b48adb145a32743ae80c716a2219c034891f0fba10340468c7680d31bbc3de8f2107aa01bc6254043808a19dc12b80010f8e00ec06586ef20ba1d9c3a6906f008626cc3de83d526b60fec08683bc80870174022867704ae00043e3803b01961bbc810905d0e9a0dac814906f1f36010c35087670e921d2c48d891d123e225442988d70fba05a40348139081a31b411b8b4710ce0236212838880d30294377836b04f609dc33882370a3214ec33a873b16ba15641bf8a5f1ffa4d6a02ec0450cee095c00087c70076032c377902100861a8482e874b243e41bc606805d183e522c09c891f18061f743cd840d17e901760e3804580d241bc0228b79007610fc00040458f8e4084034803b00021a8482e87670e921d34814921f20de1bbc0a180452726246c48e891f10ba214c46b87dd024602444c5808d04ee19c433a873b00ba1b941b98b8b07ae0ec41bf82b502ba156436786cb09363af2048c001008a203a046c2371615011603485f10bee037c118403b80d200ec5e8808d008605a40628139197100ee01d87c720ba1d340228a5f07d9011601d87c720ba04ec3a4874d20520114048805d04cd02460468069046217dc00087c720ba04ec3a4874d205241bc159812300ba10548198f56808b000431c808d00d2010c3e390210d42067c0978bad173e1464183403b811a01a400087c720ba1d9c90f906f007619dc5be8b8f17a218e402280df04720adc0d48ee902cd01163ad833f07ae08c42fb92870a3a2f0a01dc069007601140488bd1018b071c6794091811a01a402187c7243e41bc30880c51972386c08e404580d241bc022403b80d241bc01d804582d252d40cf8b7d15262e3c1188a7d178500ee3e3905d011a01a4021874d20de00ec0488a5f008a2eb201dc0010c72023403480430f8e4084350803b175a08c428c812f060e2e7a01dc0010c721d6c12b87c720ba04ec046804320421a843b3874d205241bc1b581c7184605b401d82770a320cfc18381630e7e32247f186ed2606219a062cb7d171e3ce45d640918272301c6218ad314fa32aa046c0690f8e41743a6921f20de30445dc8a5f15be071c66783ed189e29f46634069873601a49eb906f138e1f1c82e87490e9a024404680df00da286c0838ee906220452048c0c500d241bc9eb8c070f8e487c6088091008641743a5812b23a6308a062d3d7012201a43e390210d4241743a4874b2052487c83789610a961aa4913812b052a181409180c508ce01e40c2840107fa0f5418883390206121c1cd8c111852306c12e901d263a3fca081c7490e9a3f4478d8e690d8d03160a98359002a0bfc1358569048a1b3a048c7c720421aec1cd809100d241bc614409180d20d6400080430f8e4084350905d0e9a40a490f906f0c720e6c9eb809116461b7412f872317d211c4091826707b2382c7d98f8b1f2a08d449b83bc812301a41cd906f27ae271c3e3841d06b20004021905d0e921d348148da904ba2344428868b00ba2fa2034c09102aa04c41cd841d0ebe00043e3921f20de040c03480c5079e10fc55140c5814a1f1c82e902100021bbc350876720de100c08481cb1546031417640698dde10743af842b00d217dc09b8aa317ea0f3c0df41558f8e408490f906f0456074a046c7c7243e41bc04641318f8e408490f906f01be08e42388fd6811b037c11c808c8207040c6064091873600043e3921f20de024421f8c0c8123055483787c720ba1d2c021800107361d7c0628091079e0d740658aa3095e490460f922b1805024600086ef0f8e4084350905d0ece055c2e68090818b1bbc3a586d50dae2fd43cd81311806031460f415780021bbc3e390210d4241743b3874b20de151c33d92250da6024409584af1935055683787c720ba1d2c81086a100020e6c377875f06b2487cae780cb163e0f3406c85cd025608e415b410995462c7c60185df01b1) (ReplayFast.packedGroup 6 0x57402f83a1043616442f987f50d4203bc35a82d90545017e0019107012201f400b803101c60e6c07c858d1812039402f8aa881cb0244001807d139e1d7c1e7810307aa03945f5819d0fe5040e0488003139e173c03e90e7298a246c0cd808301ca0f9c8b781a117f607d461540f981c60e6c00b809100fa000c01881030016024400189c9139e17cc2e7910702ba14743028df51e3e158487588a329e60f5445e95a30616039490e861b17d603e40cd90a08207002c00189c900fa17cc2e7815d0a3a30246fa856121d6228445194f3112a22f4ad1830b23de487430d813d280d038e0488011002e01f400180310be6441c0ae851d0c0a038c0a58103010629f402f8a94820702444cc807d0006441c07283d507ce0e0c8738809123617ac2f48a95010246ec8fc86fb162103960019107077e1d4c1a983550fee05dc11181a881c7004400190eb07aa0ddc1eb8f8f1ade2e4206fc027007a099c11e8e4a81af083403640c58ef608c4ac2861b06f210ca02fc22b1df1005e05f839f002e02446754029803600a200bc0bf073e0e6c0018091146e2f1406280d719de1f2c00b8cc900be0dbc1b5920f0696064c03b915b06661ba41c392fd240611dc49a405f826605341f6809102d232b40018c5507ae314c6728a1b00da3ba47df4017817e0e7c04880d719de1f2c062839b178a000c0728103002e0da482087530e9a16140b981790c49005e04880bf073e0e6c5e280c501ca040c06f8169029a260c574815101ae33bc3e58a3700063e0c02f86e926aa4bf411a817926824b4481f80e3002d017e5ad826900be092400986b725b5040e0a88a37086a1134222801320da3c24339826116b5039605f839f0122035c67787cb018a0e6c5e28a3700060dbc1b58f83069203940098103086a1114339898104c62d6a081c36b0e9a1d4c1b780df0b0a15fc80c817321ba01149b4915a81cb1adc2cc40d7818a024405f839f07362f140b48cad000610fc358801301ae33243c1844d01be51e4072836f06d61d4c3a8857f1d26182c0718995000d039636a8a370eb6000c0a68151028a2ba44d780e518aa581c1e586ed05864f1c20f95ad2472320a072c765068e410478682451f55037e0018a1b1cb601b41888e911f4641a4086860681af1b540488169195a000c2a8851901ae339477387cd00da12bc6fd830500ee2ba46418029083e558c16192a7079604cc62a94ad034d035e0488169195a15443ba86110bae16342fb86051fe2035c06ec94d2bce314c107815d03e5031604880bf073e0e6c5e28169195a000c2c585bb0b52339466480c519de10fc00980d71bb211e40c484651c620daa06bc3d718aa032ea4d83ec818b16ec2d48605012202fc1cf8cc9194a33942c5839b178a05a465680030f9603140098149206e1a9c7c984791ec237641f683d718a9031600180c18d6e0b6205fc0030182306c05f8c1d182e10fca258c18817f000c05f40c1800652fc60e80bf826a305a05ec78302de05d401a9543089e0c0c482857e817741c4907908e81130c5c044893b1a2102e63ee830c816f0e6c5888bd30dba4cfc3538163118e0dd425840a38006028c60e409b866e443a041c00317d60e6c5c840818006089a03fc0b7054501f6110826c80f757740d54075858e191416b80b32a1d01ae1e582c280bf0f4409f402797422a540498b108017002c0018135073e26ea006c86303c1002e005805f001a254c005802712d203144cb806b13da01d43708a650182295203ac02712d2002c062899700d627b436f800d12a617841e8807f010648142f18a35141247343ae9012804f003400589331412009c430807513b61cdc4f689530bbe01fc041807d146a473445a881d1186265c2c790810c6e095c52a841f0cbd01d6006895300161f3403f807d01020e941e59351076a0edc4cb83d5067e27348d29071035a0fec86382e11c65009e03f8083116601d2006c00b00f601fc040800d004e026c4cb950b14aa1d0c05c8a650daa02ec0598f3713b502ce71b80b28177009c00589331412174451a40b9804e035c00540b38dca0b1c15c409b804e002c2f387cd0eca421a03ad1cd1469009e0058027001629544b4825b0dba01f4040832105b620fc465933f038a428c040807d12d2096c36e832105b620ec455883f11960034188800b04661f3403d807f0106299470586b104aa196c31887390be2172c51a400d943a002e04d809100ea276c06e808300fe28d40658a09239a22cc49080b3144e14c44e6957907aa002c4cb949b068e476c997920f2b5a4e84812955b1351002e041807f0136024451a80cb14124734459892101ba01d44ed80b3144e14c44e687750f761bb4abc83d5115e146c47080bb284601f403f8083239a22c4420800d001602044b482dd0172190c46d40b9817e02f403f83cd0dea02e205dc09100fe020c51a80cb1412473403a89db0166289c29889cd115e146c470863914a902ce04d809100ea276c06e808300fe28d40658a09239a22b445d88b5103a22bc451851b0b9e02cc00680bf017601f42c6924b0ee64e6c90d8a4d298e04cc90789971186085441190b9215a10ec47f866b11c101d606e808300fe026c0488a35019628248e688b3124222d443188af112e01ec9a88997147e27348388075026647bc51340dd813602442fa8a348197)))) (q (q (ReplayFast.packedGroup 6 0x2760088765157901fe10f8a7e80eb2654afe406f994a26a2032c6e926d2141c07f403180221f2c018804d07f500c6820920f0f3e05a43e580250eca000c59d80d10a0200c49aa93690b062d140c38179030a2414273847d26821e2448a4031a41e054482083470f9600949898f0c805b1f2c01280031f7e286c03683ed1dd100460088005001a0e7c35d86b71332004c3bc802d175e019411e80310b1616ec2d4823100fa17dc28c80b680cb4bf49aa8223045608d41c293690a02141c49d81ae806300b400280110d6e0e7c35d801304ee1f2c0068bd32376000c133823d16224cfc36e88cd0dc200c46fd8507014a39cc4328d490bf208ea018c0110d6e00141cf86bb002600345e98b11267e233436e823d04ce00b45d787cb237602040a085dd006208c44ad82392162037a018c005073e004c13b800310ca08ec091822b1ea23d54792861908d100b6002839f001a004435d8bd30d6e004c31c86a11ce200b4015917720ca08f46d5942f047631c2016c5b5001a39c4013401180221f2c016838704ce115c6c2846125d100b600880032b5a576a008c005001a0e7c00187cf17a6004c3e583870d4e09dc133823d02463d62004c4571ebe00141f8817f04960a9c0384005800a003404880110062000c09a87cb02d2300c0128aa3001237ec7918c1f002e146ca4a845d17c90026001800d0122004409a8031000a1f2c0128aa30eb200245fa825700de00b42898a1b0c560192037c005001a02440088003026a1ab41d58c26805b000c09a8c1f02d23c8c5fa87cb004a00245518029137a1d647a588fb0df6019497e935506661ba40d7826304c20f5418b8223046a24ec01a90831aca01bc9ec86ed005900960888b2a800b003404880110062000c0028169026a2a8c61489b902222cac35a8bf50f9a3c8c60f80ad1e9500160188169000a02940488003001a00440d880250eb23c8c6148c030d6a3d2c47e87b900ca01d447c8fff000600340488011004a307c03f8c270dde57a405f407f8dd6003404880110c8a028400b4075836200947918f4b12021f7447d8c1f014a1d645fa86d709e21034874924d0dda2f944958c26800b00340488011000606c40128031143637ec004806d18521f3411c85bb137a005c19487b5021a2fd412b80290eb230dc032833104c6000c6148bf50dae26f418881b10eca0fb40198301000a39a47748be5233e0cf43f98c0c809b410408691da8063000c0068091013e2dfa006c3a101220d64001800d009a00c2006c3590736030403f80b3000603e40068c2b0c8a0e6c00180b1164a1b9435880750146027408140b380061b54615400d8c2203941ac80c100fe0e6c00180b1164a02cc07c8645056a56b4163947f17d609b401f8aa9045600341ea83f907fa0b8c1fb8199099630aa006c00d22c903e61ac80c100fe0e6c00182bd002502ce060839b000630ac350835900fe0e6c00180b1164a273c36a86bd0c8a03e411a833107f2423c05180b302070f3c55440f98daa01d61cd800301622c9403a8645014501d600189cf06b20f3c1e38aa900ea020a051c04d01ca0d64001803104ba0e6c0588b250dca1d7c63888f50e6a1ce445980a30bea0a7c25140e586b2000c018839b01c903be38182d723b25812060c39b000602c459289cf26aa290c2c18223047208ac11a8013155250bc61583cf04ba18e463886db17f60e1416440b186b2000c02680310146173c1cd80b118620f34615813f0182004a058c00307360d640268031016203962e780be81630d64001804d00620e6c05886b1185502c63af86d9064a0f3412c900b056a230447287fd1196036418686ed17f648e431b8eeb185501361cd80031a5e2aa40778c090bbe0d6402680e500fe0f3c3af8dfb17f61b5c3fe88970146146c0588c2a81df0e6c00189cf11e50396001839b01ca39c460440e580060e6c615823926aa2c9436e8359047a34bc55483cf0ebe177c09e8865069e21041568fb11bf62fea02fc5b70001009e00b809100fa000c04f80310be6017c008802702961d8c01e8a950c0a29f45c880e507aa26a4ad683c1077a01ec3a9874d1dde21ba072c091007a2a5400b801100fa17cc53e8b91133241ac48d80e5054650a48dd80810df608a458840e5802e17cc008906b123622b47fa8487124222fc2e794c503322a5453e8b911332039430f84ed09e22e8421581a11a9612dc0a98f132092500411e8d7681cb531454a81b701c70d345e94027812201f404f80110ef6005c00180310be6173c02f851d004e0a8c0718baf01ca06c4115819102664b549cd8893112a227c45d855f0ac2187430d8a45098a10240b0826f1a1e2082072c07d00221dec00b8003006217cc2e78a950c0a3b541bc94c5129a06cc62940e38122009c151809f1332004400b807d000600c42f985cf00be147401e8a95018a29f42788b91174210ac2f4822c807b08aca7f40278122027c02f800301c6039437386e90542099c11e803d004e3932072c7cb00fa004400b8003006217cc2e7851d0c0a031476a84ed06f63e3c0608e7281c7024404f8011002e01f400180310be62f4c071850701ca160c3028267047a3db2072c6e70f96005c03e8003006217cc0098e7304ee18147c740e3975e01f404081410db6041444c88cd0e4e057c009405f802e024403e851d0006) (q (ReplayFast.packedGroup 6 0x99c220874f11120daa012c7512aa9007e004803900e6003c10081eb000a0ac41258d2d25ce025474281b1036a016c77d91b123b60bfc4cd400f8f2a002415880731bda0fc4796831107e60044002839f0006003c014801f019a0ce4a4d8101021e395c7c6918f0fce20942558f93004a2bec0da93571df50096002839f002200241ea82b100e637b41f88f2d001e05a400f83f300060334a4d83110672040472b810f1f1a463c3f38825095600943f488910fca03c46ad82a50556018c01a8039050213c404b40358db2070c0e08093018e402c2648253042213d2012cb6b14fe2d2c47587750dae0704092401f801e002415880731bda0fc479680f107e634b4006800305a20ba41708e57004a00e4032801f06ce3c34312400f80120ac40398ded07e23cb46968005073e00340018999001e0b4419882e9006e395c01c80ef003f07941028095036a3bea007c00900e6099c6964009803e378c002839f0006002403f8f2d001e0dbc1b490412a3a3d7c0bd818904963ad47c88a151dd23bec7c985570c2a3564707400f80fe002400f8de3000a024403c80710f9a00d4099814d02f606241258df71d6a12847c883f3001e021426690c105ca37c4433400f9e5a3dfc07b81e9000a0e7c0b480031cae012477d808700b2252c87283a512b23dd426082f905aa36c41918b4b24e242b4629800f02c901260f48119036a43e410a82411f2500d603f80710f5e007c7968005073e00240488011001a483c74280351cae078c07581bd15f62ae41eb8f8507e65284032403580fe01c400f8de300ee00d41ad83f8806b002400f8de3005201dc1b58349010a00d43d7807f001a0fcc7bf808f1d0a3cb477d81dd03ee46cc02484251f0d01fe004801f1bc6001403c800d0006088c115818502fe0dac9078e8504961d4450a83f11cd20fbc4938efb1efe0c7c7ba88011cae21cc86040718012007c6f18005073e024403b807900523574008800d00063cb41fe8401062208fc8c183391cae0b4413082eb004a03ac901806506ce05ec0c48eb51f2201c404382052bca075401a89851f26110c2ab86150b023342038c0eb1df64c2408c81b5041a43e47c9406586d63a1450a81b91df501160de8a94801302440048037800a0e7c0098011001a0a8c21f8bd280130044006800501220a8c1cf8999003e378c03b80790eea2f4c36a802d00123d641358267048e091402283d52c0a1c0c38086ed006e24143608f2d1f2613b430b822504610116002839f1f0a0ef41eb8082805b16a4a3f844d188e26ba004c01f000a00340488de300220e7c5e9823d04ae00247af86e51e5a0a8c36a8003005a092c0d4817b220e07747428efb03662a52016c00d012201f47968d5d1ab60f548be85cd004208c42fb8f93041a4432010c005001a024403e839f2a12005c54a81f92789007e008800d003e02440108a2e804701f4002839f001a08c42fb8baf02961464062402181220044ae58023000a0e7c048807700f200a40b480210022000c7e5816b1dc226bc1b5947f026605ec0c4802d1c3a3ac47e9402d86d600141cf801115f605a46608a1b00da08fc1ea80171e1a3d244368c32804700141cf809100ee01e401481690042004400186b10d56004c7e5816b1dc226bc1b5947f026605ec0c4802d10ce36fc57a84d3088e177c34c86ed004637ec50d87050656581c8788c32805b05a408d8023a06a3ac42b9401f8122001400f820106f2366c6f68d2d00420044011802d02e6572c018d583089a02d434c402d800a0de46cd8011073e000c883932f1b5a49646e983af1865008e008800d145d007e008800d012228bc6f68003000a0e7c696809107e236ec1f983d5004200440b4801f019a3ba4834826104c60ba41048205004a572c16f8d8b031a06546d681330b7606d484a8572803f000c002839f1bda0244014816907aa0084008920f02660544ae589af28fe3e542dd8fd30d6215ca008d4bf00221f2c001801f206e0afc13e8074803f02743da800300620cb4002839f0f96007c04d81a925fa0fec7218223065e11fc00980231b560e141464023802200141cf809d003e4bf40018031065a390c28080450f96009417d83fb035200b413b80650046095c28080290f96009424c816909a61bb4274871d01190196008800506de01c40c282a51bae0de46cd4023813a1ed4008801f25fa06a4111802302a238ea011c7cb07f6043404d8022808b06a4111802900063b940bb818106de456c2248044803f00440188003065a39a4847801f041224fc493817900470dac3a880aa803f00443e58005073e00940188003065a39a4847806505f6252c04e802d02d2134c00f879904ae008c989808b1dd2027c05086ed0e3a576c0098017011a02a436e807e81532bd467a8a7d18c102363bc8277011a1a9c07a80a91df63ad47c98f8d023206ea054c6a70cdd028e63d8c7318a6322a050c0310022000c84787cb004a0cb47348065013a1e6401187b51c75027e28385ee811700440018031065a007c3cc809d1cd2423c011898104921f2c012806526261ed4014808b0801008e3da815100ee0b4c0c683f1006e008c18a401f80221f2c012800300620cb4734908f00ca02740168169003e027c05485ef0a0e3c52032d355066600dc49d8064813f00443e58025013a00b40b484910bdd) (ReplayFast.packedGroup 6 0x1c372910f04fd00960b48ce900da02943ba8a6702ba05e40a8814d07f226bc57d804d003e3194acb802507ae0f2c37684391cf9008600d8005073e002c00780090d420044001816900da0294269802102f205440a683f9009a16ac4d78775005a565c376802508720bec06c81fb1cf900960038529004900b6002839f00220024350814d0642054400185ab135e1dd40bb8e0b004a111c34f86ed002e012c054891f0daa23a2012c15110ce3c22010c01b00160dac3a88003241e16ac002839f06de00841318951088e1a7c37687750ea605a403680a50022003c01283f906560b84175800702ee03848bd8487002e3294025941121de170a003c1730b52261400393ec804b000c0fe818102ee43749f64021800a1dd4005836b0ea21d4c1cf920f06de05a4269806d014a004400d800f0006456c21c805700420bec01281fd030205dc9f695970be2036a012c36f22b601dc02b836b13ee1c443a88753241e1d94004819707fa094423987ad03be01a2010c22b1b8d006e005800f00121d3400d87830cfa000c883932f02ee07f41b5836910de0ff40a892590f5a3e0200fccdd18ca01b40b483d719f6579c660401b8012006600886bc8017002c036800f0006006c0bb81fd0352000c883800d0462009ca598018803700141cf800d01220044151800b00da08c400780090d4205cc00b85f5003208ac1fc832106620cac00d808320fa28fc519891f01021f74184401b801a00141cf899900220b5c0304019800a0e7c0068091002e4e8454a8a7d17220b1c1e0400b800a0034008839f00360064830801f04320c847d9800b000a0e7c00690610eea00441518993033205cc00486a1002e4e840d890650456396c5d782310c1617d4a4094c9116222cc1bb83dd0fba2484795871b2b3a501a00cc01b0b52006c830801f02e600447d98005073e003c0048267047a006414c83771b9605fc0838077232a02bc49b8f80803300141cf800d00223d547a783df07ae2e441e0806d126e25e411880e7020e042c0878e4900ba00647a980390185007e1fc817f04ce0f6200dc00f0022000c0bb8e0b10dd003e094800d023e003c1b6816f00da181404c80150306009a007c11f0252006c01787ee80130044002839f0006002414d8293051e09dc1bb800f003e008412582011f5201440bd81071c164a1419c80910626004c6d7802d06d600da010c01100120a6c147800506ee003c00f837b052600846f68ebb02f64474004829b052600141bd80211d7600441478377001e007c6f6805104ee0e7c00195632582004c8c4802c80430044004829b000a003c1bd827705320e7c00183111c163ecc94283f1067246dc0738101021e369c6c7802502fa45bc0008020804b002414c829b1b8600346ca8041037a00946db81e7022d0096004829b053237fc6e1800506f6369c13980670006441c093856d032e380c1f0857103da131c191401f9ebe115c7b2831120fd003e002800906f60ddc13b828f05360e7c0068003001e3d7c22b8f651d5a05ec083820906de060c0008013133203ba007c2d1000a00241bd837705260a6c0068003001e0b841728ded1f523aec72e817f02f603b474381b921ca3c2a007c00500120ddc13b829b073e000c007826304c2007c125820123b605ec04885ab06d6004c0d18980803f09841318005001209dc1cf801f004a37b40bf817b0122450c05d836b0026011c1c181830179009600f8209000a002413b839f00060bac1f990692406483c3cf817b068a4b04010c0310025007e1308263000a00241bd82930536000c75d82e9066238b400f80d30f3e41a200fc005001209dc1cf829b05320dec6d3809100260a4c75d83f11d4209cc03380031302111c7658e310d320dac48281891db23b5c0f684d10c2a0c8a007c00500120dec1bb827705320a4c14d8011073e0034007801f1d76369c6998d3105d60fc4028917d1d4202442e68013133200b403e80251bf61c140104025846217dc3028ed8803f003c002800d001209dc149829b073e007c6f68a1b030605fc11880011f723cc48a180130c3218541788fb51f7a40bc55f401f801e0824001801f13424b04834874d220e0f0a00fc00f0412000c1f883f305d20bac002800d001209dc14c829b00220e7c15180131332007c68d8d8f1b8645f401285cd1bb6179c6848231010213c40188022804b266454a81b5037a36dc6ca8a15220e049c02d8a0702b5007e104800300a200b48838383078641a2007c005001a00241bb829305360e7c12582011f5205fc0bd818305d206a479a8e890002397c0f1804480130044002800d001201cc1588d2d1bda3574007824b003e3cb408581fd02f208fc742802505a20bac17491991cae03a40dc8efb03a201ea012c00900e634b41338009056201cc6f68011003e3cb408583391a5a0014007824b000605e40fe836b025200940bb86e300da06044fb8052803f0024039800f04020014158824b1bda34b40f5801f019e04041988e57007200d402491db0f0206c40da901a809300240398d2d1bda007c1988266806b495c0268266803f083c00480731bda34b41588011047e00d416882e9003e395a01ac011001201cc6f68d2d047e0ce40578034806f47240bb4035802200240398ded05620c4c0128d2d250a357401a87492aa900d636686cb1d7e))) (q (ReplayFast.packedGroup 6 0x2c99e90f5003619241268083078a0cfc1eb807d21ce00fc48e8a9510a60dfc0ae80128017003c3d78009000e000c005822b029e419400a83f9008627ac0bb80138b6a00f2005c00f0f5a00141cf800d0122004415180010006001cad6941f152a002c009801705de00ec17840138dde580c00940178022003404882a3000a0e7c58883250006001c000800f283e2a540058d63145e031a005c2a32b5a1bb418e8995145e46ecad0800a801f00640078005073e003404880010462006c041801d07fa08ac00b401d812200141cf800f0036020c003830f001a0004118800900060fc41f782051df2005e54a8a7d002d006e003800321ea0934324800d0122000411880092b5a0ef41e183c507aa066403e90e7123622b487e80168033003c00180072b5a0afc20083fb005e093413e822304563de2007c0030246001a000c0090b6200040048005001a001c1cf899904720aa43bf801501ae2062004c005001a000c00395ad00220e7c04882a326d6002411c8dfb0b76005404084af05061b5c54a801d005e093400b815b10064a9c5c893a107850026004800d000a0e7c048899900220a8c00180072b5a19140078223046a03ec38180810dae006a007c009000a0e7c00680910eea00441518003000e56b400a89950032003c1ea801b0dda1ef448f8a2f0fba04b411b8b1080370024322800d0462004400280910546000c00395ad073e48e4b028a2f17a602040a08b11047a13c419289ee801f0034002839f0122004415180090006001c00a899500320a0c126802f003a19144cc95ad07f20ef4190800f0dda48e4b0286d10d96006c7d995450f6226b200cc6d517a5003e002839f001a024404183d7014a08c43ba801126d60a8c00180072b5a1f84b038e7d09e22a54007828a802b0c6c18783f8801f16b4040400b818e2c42004c003000e56b499e82892b360a1c14e824f0d95001e0078009000e1f3411c82a90bc655f431a80d70b36448a003c005001a002c00785b5002e0e7c02f80110546001c1ea80090d4208c40139579005645dc48f8b1101720202007c00b000a0e7c006801520c2004400c823126d62ebc00383d5002e146ca6495790332246c45684a3090e003c1158a9500aa032458882190ead003e006800b003208c400b8005073e00548308baf0a36001c1ea9579123622b42518487123e1f74a6481990bea1dd4004800f00224dac15186a1003e008404084f10dae0494206882b0fa61bb413a8012804308c42fa8999054628cc1178b1104320c9411b8a250cda1bb414580130c8a0eca00fc00d001600641188017000a0e7c00a9061175e146c00383d52af2246c45684a3090e53240cc8011014a0a8c54a805501c60324991401980160034002801520c24dac1cf8baf13320044151800707aa002472d87cd04722a543ba80171bf6003c04086d710062e441f28819080218cc2f88601024a26149914015800a003400580190472001c0048011073e000c04885bb13323b8c23b8edd0c661ed40b380d7062246dcaf88014803702940068231002200141cf82a30036008a00cc0a5001a002c1188005000e0f54004839f0006024403e814b27662ebc2fb80dc8017002c0048011002b024435e400f8b5208240ff8e9108ce0652005c0070006032c322800b0b521134acb8e912261002e32280070006032c84780290012558c00581cf06d60dbc0ff874d07de035418f80ef0242418a005c0070006032c7348009000a0e7ca25800b01e60044847816907aa1a840998fd30ae61b54007847900320c841888339194a1b9400a85950dda029a00cc009001e00141cf944b08f2001c065800b000639a407980292ac6044c1bd8ca520563782007c005073e004400480072896032c005816907aa04cc7e985730daa000c0149563005a1914734908f09a61a8400780191bbe022477183a9042e27cc82b81ff01de03ec0518025186e099200cc00f030a450c0048467000a0e7c00880072896032c005816907aa04cc7e985730daa000c73480f3014a00a4ab1802d2766134c35080172822329400c86ed0b2a008414990571f1d006632283d50d3e46f43a6848706d2170c12b931c801f00141cf80110012001ca2580cb001605a41ea81331fa615cc36a80030052558c016908f0eca1a84190831107e60ce48438d0b194a165400786ed260617ba005c003143608e42dd8f951dd211dc31640078012004404886bd000a0e7c048800b045600340048007005a26641fc801f1cb603f43c185a91c6a073c22681950cf214a4acb81cd08e211dc6f29195259a00ca005c01f0122001c00480110016006435e85a91c6a073c0ca86790a4614ac2949597009e041c0ad91951a16003a00cc0110122007c0048019089a1af200cc091003e16a411c8223000e0064004400b803e0244003800910de0fe400582390316119c00cc58100322ca422f400b800e0014089837b06f2002a016c14d0456073a00fc005000e0e7c048806d003e01ba012c0a515e209ec801806a80430f5c05296071cfa2b54578892915c1007e0368604803713c40404007800e25d40c08000801f3cec78482611301002e6eb82ab1eed001e0048019003600141cf800b001e0574008802114ce1dd40368169014a3404012920f06d6007c63287530ea205ccacb83d70dda1ef448d8a3b16d6) (q (ReplayFast.packedGroup 1 0x40dc004831b063a0a74b0140098002001c0018074800b00040038003211657cc87a4001800e09c40088005073e00340018009000208c404882a30eea) (ReplayFast.packedGroup 0 0x6001cad68001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38707 : (runProg 6 (evenMask 217) (s38707,get4 s38707 0) p38707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h84 h94 h96 h100 h109 h114 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4570,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5466,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2432,Z6878,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,Z4937,Z961,Z961⟩,⟨(R u100 Z1868 100),(R Z5727 u109 109),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2646,Z7079,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5197,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),(R Z5860 u114 114),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u117 Z2863 117),Z7339,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4282 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,Z5329,Z1378,Z1378⟩,⟨Z2237,Z6690,Z2237,Z2237⟩,⟨(R u121 Z3048 121),Z7601,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z788,Z4610,Z788,Z788⟩,⟨Z1732,Z5489,Z1732,Z1732⟩,⟨(R Z2480 u64 64),Z6899,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,⟨(R u20 Z982 20),Z4959,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1937,Z5758,Z1937,Z1937⟩,⟨Z2666,Z7200,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z6070,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2920,Z7393,Z2920,Z2920⟩⟩,⟨⟨Z625,Z4328,Z625,Z625⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5371,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u76 Z2272 76),Z6759,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3190 62),Z7672,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4662,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5546,Z1791,Z1791⟩,⟨(R u57 Z2522 57),Z6932,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),(R Z5006 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R u117 Z2757 117),Z7263,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z461 u12 12),Z4088,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),Z5266,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2167,Z6334,Z2167,Z2167⟩,⟨(R u121 Z2949 121),Z7478,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z666,Z4351,Z666,Z666⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5392 u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7792,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨Z895,Z4704,Z895,Z895⟩,⟨(R u100 Z1851 100),(R Z5575 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2586,Z7017,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,Z5027,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5818 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7298,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z512,Z4235,Z512,Z512⟩,⟨(R u28 Z1302 28),Z5295,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,Z6521,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7535,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4524 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1574 u32 32),(R Z5423 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2368 62),Z6815,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,Z7830,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4583,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5471,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6886,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3689,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),Z4943,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z5735,Z1876,Z1876⟩,⟨Z2652,Z7143,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z3873,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5201,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),Z5974,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2879,Z7349,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z587 76),(R Z4291 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1385,Z5333,Z1385,Z1385⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,⟨(R Z3069 u127 127),Z7615,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z795 76),Z4616,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,(R Z5496 u114 114),Z1743,Z1743⟩,⟨Z2487,Z6911,Z2487,Z2487⟩⟩,⟨⟨Z294,Z3732,Z294,Z294⟩,⟨(R u20 Z986 20),Z4964,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1950,(R Z5763 u109 109),Z1950,Z1950⟩,⟨Z2671,Z7206,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),Z5225,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2925,Z7412,Z2925,Z2925⟩⟩,⟨⟨(R Z647 u109 109),Z4336,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1450,(R Z5376 u114 114),Z1450,Z1450⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6763,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7703,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1796 100),Z5552,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2548 121),Z6946,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3776,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1062 117),Z5012,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),(R Z5794 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7275,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5272,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R u121 Z2955 121),Z7485,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z676,Z4361,Z676,Z676⟩,⟨(R u62 Z1509 62),Z5398,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u61 61),Z6795,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3304 126),Z7804,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),Z4921,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1856 100),(R Z5709 u109 109),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2623,Z7029,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5034 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z5825 u109 109) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),Z7306,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4247,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5305,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7544,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4545,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1584 96),Z5428,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2391 126),Z6835,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,Z7838,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z762,Z4594,Z762,Z762⟩,⟨(R u65 Z1694 65),Z5478,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6890,Z2454,Z2454⟩⟩,⟨⟨Z265,Z3696,Z265,Z265⟩,⟨(R u20 Z973 20),Z4947,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1903 117),(R Z5741 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z7173,Z2658,Z2658⟩⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,⟨(R u71 Z1163 71),Z5206,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2075 100),Z6002,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2890,Z7380,Z2890,Z2890⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4296,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5338,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z6735,Z2248,Z2248⟩,⟨(R u28 Z3091 28),Z7628,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,(R Z4641 u109 109),Z799,Z799⟩,⟨Z1756,Z5506,Z1756,Z1756⟩,⟨Z2504,Z6919,Z2504,Z2504⟩⟩,⟨⟨Z298,Z3738,Z298,Z298⟩,⟨(R u28 (R u20 Z990 20) 28),Z4972,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1965,Z5769,Z1965,Z1965⟩,⟨(R u20 Z2679 20),Z7223,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,⟨(R u96 Z1222 96),Z5230,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2138,Z6225,Z2138,Z2138⟩,⟨Z2929,Z7442,Z2929,Z2929⟩⟩,⟨⟨Z652,Z4341,Z652,Z652⟩,⟨(R Z1469 u61 61),(R Z5382 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u76 Z2281 76),Z6772,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3204 126),Z7717,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z4685 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z5557,Z1808,Z1808⟩,⟨Z2570,Z6957,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z322 71),Z3783,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7284,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),Z4114,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R Z5279 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z7493,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z682,Z4386,Z682,Z682⟩,⟨(R u62 Z1520 62),(R Z5405 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z6804,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,Z7814,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4927,Z917,Z917⟩,⟨(R u100 Z1860 100),Z5714,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2635,Z7054,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z339 7),Z3835,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5040,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,(R Z5838 u114 114),Z2044,Z2044⟩,⟨(R u63 Z2833 63),Z7311,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4258,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,Z5317,Z1341,Z1341⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7563,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z719 7),Z4554,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1640 96),(R Z5456 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2401,Z6863,Z2401,Z2401⟩,⟨Z3382,Z7849,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z4600 u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),(R Z5483 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩⟩,⟨⟨Z270,Z3712,Z270,Z270⟩,⟨(R u28 (R u20 Z978 20) 28),Z4955,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1926,(R Z5753 u109 109),Z1926,Z1926⟩,⟨Z2662,Z7185,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5213,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6017,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2902 u64 64),Z7389,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z599,Z4308,Z599,Z599⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨(R (R Z2267 u12 12) u36 36),Z6750,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3119 u92 92),Z7660,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z4652 u114 114),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R Z1787 u36 36),Z5540,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),Z6924,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3758,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨Z1973,(R Z5776 u114 114),Z1973,Z1973⟩,⟨(R u100 Z2700 100),Z7236,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z457,Z4064,Z457,Z457⟩,⟨(R Z1231 u84 84),(R Z5260 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2157,Z6273,Z2157,Z2157⟩,⟨(R u57 Z2945 57),Z7464,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R Z4345 u114 114),Z657,Z657⟩,⟨Z1485,Z5387,Z1485,Z1485⟩,⟨(R u100 Z2285 100),Z6779,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3231 63),Z7728,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z875 20),Z4699,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1847 100),Z5567,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2581,Z6975,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z327 71),Z3789,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1098,Z5022,Z1098,Z1098⟩,⟨(R u71 Z2010 71),Z5808,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2787 62),Z7290,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z486,Z4196,Z486,Z486⟩,⟨Z1288,(R Z5289 u109 109),Z1288,Z1288⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7499,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z696,Z4414,Z696,Z696⟩,⟨(R u63 Z1568 63),Z5415,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2362 62),Z6811,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3327,Z7825,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3645,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z943,(R Z4931 u114 114),Z943,Z943⟩,⟨(R u100 Z1864 100),Z5720,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2642,Z7068,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5049,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z5845,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2854 117),Z7329,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z573 76),Z4274,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1347 28),(R Z5321 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z6677,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z7583,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4562,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5461,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u63 Z2409 63),Z6867,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5467 u114 114),Z1659,Z1659⟩,⟨Z2434,Z6881,Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),Z4938,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1869 100),(R Z5730 u109 109),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2648,Z7104,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5198,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z5866,Z2064,Z2064⟩,⟨(R u117 Z2864 117),Z7342,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4284 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,Z5330,Z1379,Z1379⟩,⟨Z2238,Z6694,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z7602,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u76 Z790 76) 96),Z4612,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R Z1735 u36 36),Z5491,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2482,Z6900,Z2482,Z2482⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨(R u20 Z983 20),(R Z4960 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1945,Z5759,Z1945,Z1945⟩,⟨Z2667,Z7201,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1189 20),Z5219,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2112 121),Z6081,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2922,Z7394,Z2922,Z2922⟩⟩,⟨⟨Z628,Z4330,Z628,Z628⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5373,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2274,Z6760,Z2274,Z2274⟩,⟨(R u62 Z3191 62),Z7678,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4664,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1792 100),Z5548,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2530 u53 53),Z6933,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u7 Z315 7),Z3764,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5007,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R (R Z5790 u109 109) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2758 117),Z7266,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z467 76),Z4094,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),Z5268,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z6337,Z2171,Z2171⟩,⟨(R u121 Z2951 121),Z7481,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z667,Z4352,Z667,Z667⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5394 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z6791,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3301 126),Z7793,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z4722,Z907,Z907⟩,⟨(R u100 Z1852 100),Z5579,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2613,Z7020,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5029 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5820 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7299,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4236,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1305,Z5296,Z1305,Z1305⟩,⟨Z2215,Z6529,Z2215,Z2215⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7536,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4532 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 Z1580 96),Z5424,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2386 126),Z6816,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,Z7832,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z5474,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6887,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3690,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4944 u109 109),Z969,Z969⟩,⟨(R Z1894 u53 53),Z5736,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z7149,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5202 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z5982,Z2070,Z2070⟩,⟨Z2881,Z7351,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z590 76),(R Z4292 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1386,(R Z5334 u114 114),Z1386,Z1386⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,⟨Z3071,Z7617,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u76 Z796 76) 96),(R Z4624 u109 109),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u100 Z1749 100),(R Z5497 u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z6912,Z2501,Z2501⟩⟩,⟨⟨Z295,Z3733,Z295,Z295⟩,⟨(R u28 (R u20 Z987 20) 28),Z4968,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1951,(R Z5765 u109 109),Z1951,Z1951⟩,⟨(R u20 Z2673 20),Z7207,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u65 Z428 65),Z3967,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z5226,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z6149,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2926,Z7420,Z2926,Z2926⟩⟩,⟨⟨(R Z649 u109 109),(R Z4337 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1455,Z5377,Z1455,Z1455⟩,⟨(R u76 Z2278 76),Z6765,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3200 126),Z7713,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z4675 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1797 100),(R Z5553 u114 114),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6951,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3778,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R Z5013 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),(R Z5796 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7276,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4103,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5275,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6366,Z2186,Z2186⟩,⟨(R u121 Z2956 121),Z7489,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z677,Z4362,Z677,Z677⟩,⟨(R u62 Z1510 62),Z5400,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2321 u61 61),Z6797,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7809,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3611,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u114 114),Z4922,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1857 100),Z5710,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2625,Z7032,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,(R Z5036 u114 114),Z1115,Z1115⟩,⟨Z2024,(R (R Z5826 u109 109) u114 114),Z2024,Z2024⟩,⟨(R u126 Z2818 126),Z7307,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,Z4248,Z519,Z519⟩,⟨(R (R Z1337 u92 92) u94 94),Z5310,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R u57 Z3020 57),Z7558,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4546,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1585 96),Z5429,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2393 126),Z6836,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z7839,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,Z4595,Z773,Z773⟩,⟨(R u65 Z1695 65),Z5479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6892,Z2459,Z2459⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨(R u28 (R u20 Z975 20) 28),Z4949,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1919 u109 109),Z5744,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2659,Z7174,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u71 Z1165 71),Z5208,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z6006,Z2076,Z2076⟩,⟨Z2897,Z7381,Z2897,Z2897⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4305,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5363,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z6745,Z2254,Z2254⟩,⟨(R Z3092 u64 64),Z7630,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z800 96),(R Z4642 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1763 u114 114),Z5533,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2505,Z6920,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z302 7),Z3739,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z993 20),(R Z4973 u114 114),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1968,Z5771,Z1968,Z1968⟩,⟨(R u20 Z2681 20),Z7224,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,⟨(R u96 Z1223 96),Z5232,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2145,Z6226,Z2145,Z2145⟩,⟨Z2930,Z7443,Z2930,Z2930⟩⟩,⟨⟨Z653,Z4342,Z653,Z653⟩,⟨(R Z1470 u61 61),Z5383,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2282 100),Z6775,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3205 126),Z7723,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z4686 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R Z5561 u109 109),Z1817,Z1817⟩,⟨Z2572,Z6967,Z2572,Z2572⟩⟩,⟨⟨(R u71 Z324 71),Z3784,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,Z5018,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5802 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7285,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z481 76),Z4115,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5280,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6382,Z2191,Z2191⟩,⟨(R u121 Z2963 121),Z7496,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4396,Z683,Z683⟩,⟨(R Z1521 u32 32),(R Z5406 u114 114),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u62 Z2356 62),Z6806,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3321,Z7818,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u20 Z922 20),Z4928,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1861 100),Z5715,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2637,Z7055,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5044 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2050,(R Z5840 u114 114),Z2050,Z2050⟩,⟨(R u63 Z2834 63),Z7312,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4260,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1342 28),Z5318,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2226,Z6654,Z2226,Z2226⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7564,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4556,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1641 96),Z5457,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2402,Z6864,Z2402,Z2402⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z784 u12 12) u32 32),Z4602,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1706,(R Z5485 u109 109),Z1706,Z1706⟩,⟨(R Z2475 u64 64),Z6896,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z271,Z3713,Z271,Z271⟩,⟨(R u28 (R u20 Z979 20) 28),Z4956,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1927,Z5754,Z1927,Z1927⟩,⟨Z2663,Z7186,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z401 1),Z3882,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R Z5214 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2904 u64 64),Z7390,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z609,Z4314,Z609,Z609⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5367 u114 114),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2269,Z6751,Z2269,Z2269⟩,⟨(R Z3120 u92 92),Z7668,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z804 96),Z4654,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1788 u36 36),Z5542,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2515 57),Z6928,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3759,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),Z5002,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,(R Z5777 u114 114),Z1974,Z1974⟩,⟨(R u100 Z2709 100),Z7246,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z458,Z4078,Z458,Z458⟩,⟨(R u57 Z1239 57),Z5261,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z6281,Z2159,Z2159⟩,⟨(R u57 Z2946 57),Z7465,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z658,(R Z4347 u114 114),Z658,Z658⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6780,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7729,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z877 20),Z4700,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1848 100),Z5569,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2582,Z6985,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z328 71),Z3821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1099,(R Z5023 u114 114),Z1099,Z1099⟩,⟨(R u71 Z2012 71),Z5809,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2789 62),Z7292,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z491,Z4200,Z491,Z491⟩,⟨(R u28 Z1291 28),(R Z5290 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2204,Z6441,Z2204,Z2204⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7503,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1569 63),Z5420,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2364 62),Z6812,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,Z7826,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3647,Z194,Z194⟩,⟨Z954,Z4932,Z954,Z954⟩,⟨(R u100 Z1865 100),Z5723,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2643,Z7069,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z344 7),Z3859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5054,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u36 36),Z5850,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u117 Z2855 117),Z7330,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z574 76),Z4276,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1349 28),Z5322,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z6678,Z2234,Z2234⟩,⟨(R u57 Z3034 57),Z7584,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4564,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5462,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u63 Z2411 63),Z6868,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4580,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5468,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6884,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),Z4941,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1870 100),(R Z5732 u114 114),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2649,Z7105,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5199,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z5954,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2876 u127 127),Z7346,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4286,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,Z5331,Z1381,Z1381⟩,⟨Z2239,Z6702,Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z7603,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z791 76),Z4614,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1739 100),Z5492,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2485,Z6901,Z2485,Z2485⟩⟩,⟨⟨Z291,Z3722,Z291,Z291⟩,⟨(R u28 (R u20 Z984 20) 28),Z4961,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1948,(R Z5761 u109 109),Z1948,Z1948⟩,⟨Z2668,Z7202,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3914,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1195 20),Z5220,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2117 121),Z6086,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2923,Z7398,Z2923,Z2923⟩⟩,⟨⟨Z631,Z4332,Z631,Z631⟩,⟨Z1447,(R Z5374 u109 109),Z1447,Z1447⟩,⟨(R u76 Z2275 76),Z6761,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3192 62),Z7683,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1793 100),Z5549,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6937,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3769,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),Z5009,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z5791 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),Z7267,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z469 76),Z4096,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),Z5270,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z6338,Z2180,Z2180⟩,⟨(R u121 Z2952 121),Z7482,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z674,Z4358,Z674,Z674⟩,⟨(R Z1499 u125 125),(R Z5395 u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2318 u61 61),Z6793,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),Z7798,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3599,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z911 u84 84),Z4723,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1853 100),Z5584,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2619,Z7021,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z3827,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R (R Z5030 u109 109) u114 114),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5821 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7303,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4245,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1313,(R Z5300 u114 114),Z1313,Z1313⟩,⟨Z2216,Z6602,Z2216,Z2216⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7537,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z705,Z4535,Z705,Z705⟩,⟨(R u96 Z1581 96),(R Z5425 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2388 126),Z6817,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z4590 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5475 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6888,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z247,Z3691,Z247,Z247⟩,⟨(R u20 Z971 20),Z4945,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1897 u53 53),(R Z5738 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z7158,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5203,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2073 100),Z5994,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2884,Z7376,Z2884,Z2884⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4294,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1387,Z5335,Z1387,Z1387⟩,⟨Z2243,Z6724,Z2243,Z2243⟩,⟨(R u28 Z3080 28),Z7625,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z797 76),(R (R Z4628 u109 109) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1751 100),Z5500,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2502,Z6915,Z2502,Z2502⟩⟩,⟨⟨Z296,Z3735,Z296,Z296⟩,⟨(R u28 (R u20 Z988 20) 28),Z4969,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1954,(R Z5766 u109 109),Z1954,Z1954⟩,⟨(R u20 Z2675 20),Z7213,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z430 65),Z4053,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨(R Z2131 u109 109),Z6182,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2927,Z7421,Z2927,Z2927⟩⟩,⟨⟨(R Z650 u109 109),(R Z4338 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1459,Z5379,Z1459,Z1459⟩,⟨(R u100 Z2279 100),Z6766,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3201 126),Z7714,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z4676 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1799 100),Z5554,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6955,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3780,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),Z5014,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),Z5797,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7278,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4104,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5277 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6370,Z2187,Z2187⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z678,Z4363,Z678,Z678⟩,⟨(R u62 Z1518 62),Z5401,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2348,Z6801,Z2348,Z2348⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7811,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u114 114),Z4923,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1858 100),(R Z5711 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2632,Z7033,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3831,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5037,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R Z5830 u109 109),Z2030,Z2030⟩,⟨Z2825,Z7308,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z522 76),Z4254,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1339 u94 94),Z5313,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2222,Z6641,Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z7561,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5454,Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z6837,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z7840,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z4596,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5481 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6893,Z2461,Z2461⟩⟩,⟨⟨Z268,Z3708,Z268,Z268⟩,⟨(R u20 Z976 20),Z4950,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨Z2660,Z7179,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z6010,Z2080,Z2080⟩,⟨(R Z2899 u64 64),Z7382,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4306,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5364,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6746,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3105,Z7631,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z4643 u109 109),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2506,Z6921,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z304 7),Z3741,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z4974,Z1023,Z1023⟩,⟨Z1971,Z5772,Z1971,Z1971⟩,⟨(R u20 Z2684 20),Z7225,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z447,Z4060,Z447,Z447⟩,⟨Z1224,Z5233,Z1224,Z1224⟩,⟨Z2149,Z6238,Z2149,Z2149⟩,⟨(R u57 Z2939 57),Z7459,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4343,Z654,Z654⟩,⟨(R Z1471 u61 61),(R Z5384 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6776,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3207 126),Z7725,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z4687 u114 114),Z859,Z859⟩,⟨(R u100 Z1845 100),(R Z5564 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2573,Z6968,Z2573,Z2573⟩⟩,⟨⟨(R u71 Z325 71),Z3786,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5804 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2783 62),Z7287,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z482 76),Z4116,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),Z5282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6398,Z2194,Z2194⟩,⟨(R (R u121 Z2964 121) u125 125),Z7497,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z685,Z4403,Z685,Z685⟩,⟨Z1553,Z5409,Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6807,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,Z7821,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3642,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z924 20),(R Z4929 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1862 100),Z5718,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2638,Z7059,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z341 7),Z3839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R Z5045 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5841 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2848 u53 53),Z7318,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z529 76),Z4272,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1344 28),(R Z5319 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2228,Z6661,Z2228,Z2228⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7576,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4557 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1642 96),(R Z5458 u114 114),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u63 Z2404 63),Z6865,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z4603,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z5486 u109 109),Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z6897,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,⟨(R u20 Z980 20),Z4957,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1928,(R Z5755 u114 114),Z1928,Z1928⟩,⟨Z2664,Z7187,Z2664,Z2664⟩⟩,⟨⟨Z410,Z3883,Z410,Z410⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6026,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,Z7391,Z2911,Z2911⟩⟩,⟨⟨Z615,Z4316,Z615,Z615⟩,⟨(R u28 Z1398 28),Z5368,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2270 100),Z6753,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3121 u92 92),Z7669,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4655,Z811,Z811⟩,⟨(R Z1789 u36 36),Z5544,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2516 57),Z6929,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3760,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1047 u53 53),Z5003,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,Z5780,Z1975,Z1975⟩,⟨(R (R Z2714 u84 84) u114 114),Z7261,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5262 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z6286,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4348 u114 114),Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5390 u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z6782,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7730,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z879 20),Z4702,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1849 100),Z5570,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2584,Z6990,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z329 71),Z3823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1101,Z5024,Z1101,Z1101⟩,⟨(R u71 Z2013 71),Z5814,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),Z7293,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z493,Z4212,Z493,Z493⟩,⟨(R u28 Z1299 28),(R Z5292 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2207,Z6442,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7519,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z701 u94 94),Z4416,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1571 63),Z5421,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2365 62),Z6813,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3335,Z7827,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z956,Z4934,Z956,Z956⟩,⟨(R u100 Z1866 100),(R Z5725 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2644,Z7073,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5193,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),(R Z5854 u114 114),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2857,Z7336,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z576 76),Z4278,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,Z5324,Z1358,Z1358⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,⟨(R u121 Z3046 121),Z7585,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4566 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5464,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u63 Z2413 63),Z6875,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5470,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),Z6885,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3677,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),Z4942,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2651,Z7126,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5200 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2068 100),Z5966,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,Z7348,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z585 76),Z4288,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,(R Z5332 u109 109),Z1384,Z1384⟩,⟨Z2240,Z6705,Z2240,Z2240⟩,⟨(R u121 Z3060 121),Z7610,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3475,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z794 96),Z4615,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1740 100),(R Z5494 u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2486,Z6909,Z2486,Z2486⟩⟩,⟨⟨Z293,Z3729,Z293,Z293⟩,⟨(R u28 (R u20 Z985 20) 28),Z4963,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1949,(R (R Z5762 u109 109) u114 114),Z1949,Z1949⟩,⟨(R u20 Z2670 20),Z7203,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z424 65),Z3939,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1201 20),Z5224,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2119 121),Z6089,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2924,Z7408,Z2924,Z2924⟩⟩,⟨⟨Z646,Z4334,Z646,Z646⟩,⟨Z1448,Z5375,Z1448,Z1448⟩,⟨(R u100 Z2276 100),Z6762,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 Z3193 62),Z7684,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1794 100),(R Z5551 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3775,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),Z5010,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1986 7),(R Z5793 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2764 117),Z7273,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4100 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),(R Z5271 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,Z6342,Z2183,Z2183⟩,⟨(R u121 Z2953 121),Z7484,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z675,Z4360,Z675,Z675⟩,⟨(R u62 Z1507 62),(R Z5397 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2319 u61 61),Z6794,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7802,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u114 114),Z4724,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u100 Z1854 100),Z5708,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2620,Z7028,Z2620,Z2620⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1109,(R Z5031 u109 109),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R (R Z5823 u109 109) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2812 126),Z7305,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4246,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1322,(R Z5301 u114 114),Z1322,Z1322⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨Z3018,Z7543,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),Z4536,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1582 96),Z5426,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2390 126),Z6827,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z7836,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R Z4592 u109 109),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6889,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨Z263,Z3692,Z263,Z263⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4946 u114 114),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u117 Z1900 117),(R Z5740 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2657,Z7164,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5205,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),Z5998,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z7378,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z594 76),Z4295,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1388 u92 92),Z5337,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,Z6729,Z2245,Z2245⟩,⟨(R u28 Z3081 28),Z7627,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z798 96),(R Z4631 u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1753 100),Z5501,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2503,Z6918,Z2503,Z2503⟩⟩,⟨⟨Z297,Z3737,Z297,Z297⟩,⟨(R u20 Z989 20),Z4970,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1963,(R Z5768 u114 114),Z1963,Z1963⟩,⟨Z2677,Z7216,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z431 65),Z4055,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1217 96),(R Z5229 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨Z2928,Z7437,Z2928,Z2928⟩⟩,⟨⟨(R Z651 u109 109),(R Z4340 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1461,Z5380,Z1461,Z1461⟩,⟨Z2280,Z6770,Z2280,Z2280⟩,⟨(R u126 Z3202 126),Z7716,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z4684 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5556,Z1805,Z1805⟩,⟨Z2563,Z6956,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z321 71),Z3782,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R Z5015 u114 114),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z5799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7281,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4113,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),Z5278,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,Z6374,Z2188,Z2188⟩,⟨(R u121 Z2961 121),Z7492,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨(R u62 Z1519 62),(R Z5403 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z6803,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,Z7812,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u114 114),Z4926,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1859 100),Z5712,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2634,Z7048,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z338 7),Z3833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),Z5039,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,(R Z5835 u109 109),Z2038,Z2038⟩,⟨(R u63 Z2830 63),Z7309,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4256,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5316,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2223,Z6645,Z2223,Z2223⟩,⟨(R u57 Z3022 57),Z7562,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4548,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),Z5455,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2396 u109 109),Z6854,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3376,Z7845,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z4598 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5482 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩⟩,⟨⟨Z269,Z3710,Z269,Z269⟩,⟨(R u20 Z977 20),Z4952,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨Z2661,Z7183,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5212,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R Z2900 u64 64),Z7383,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4307,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),(R Z5365 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6749,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3118,Z7636,Z3118,Z3118⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R u76 Z802 76),(R Z4644 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1779,Z5539,Z1779,Z1779⟩,⟨Z2507,Z6923,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1028,Z4976,Z1028,Z1028⟩,⟨Z1972,(R Z5774 u114 114),Z1972,Z1972⟩,⟨(R u100 Z2698 100),Z7226,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z450,Z4062,Z450,Z450⟩,⟨(R u96 Z1228 96),Z5258,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,Z6262,Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z7463,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z655,Z4344,Z655,Z655⟩,⟨(R Z1472 u61 61),Z5385,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2284 76),Z6777,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7726,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z4688 u114 114),Z864,Z864⟩,⟨(R u100 Z1846 100),(R Z5566 u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2579,Z6969,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z326 71),Z3787,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z5021 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z5805 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2786 62),Z7288,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z485,Z4192,Z485,Z485⟩,⟨Z1282,Z5283,Z1282,Z1282⟩,⟨Z2196,Z6414,Z2196,Z2196⟩,⟨Z2965,Z7498,Z2965,Z2965⟩⟩,⟨⟨Z689,Z4413,Z689,Z689⟩,⟨(R u63 Z1566 63),Z5410,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2360 62),Z6809,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,Z7822,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3644,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z926 20),Z4930,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1863 100),(R Z5719 u114 114),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2640,Z7064,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5048,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z5844,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2852 117),Z7328,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z545,Z4273,Z545,Z545⟩,⟨(R u28 Z1346 28),Z5320,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z6666,Z2232,Z2232⟩,⟨(R u57 Z3032 57),Z7579,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4560 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1652 96),Z5459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u63 Z2407 63),Z6866,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z787 96),Z4604,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1729,(R Z5488 u114 114),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z6898,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4958 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1931,Z5756,Z1931,Z1931⟩,⟨Z2665,Z7193,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5216 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z6030,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2917,Z7392,Z2917,Z2917⟩⟩,⟨⟨Z620,Z4326,Z620,Z620⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5370,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2271,Z6755,Z2271,Z2271⟩,⟨(R Z3123 u92 92),Z7671,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4656,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),(R Z5545 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2521 57),Z6931,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3762,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1049 u53 53),Z5005,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1976,Z5781,Z1976,Z1976⟩,⟨(R u117 Z2746 117),Z7262,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,⟨(R u57 Z1248 57),Z5265,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,Z6318,Z2162,Z2162⟩,⟨(R (R u57 Z2948 57) u61 61),Z7473,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z664,Z4350,Z664,Z664⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5391 u109 109) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6786,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7789,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4703,Z882,Z882⟩,⟨(R u100 Z1850 100),(R Z5574 u114 114),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2585,Z7007,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1102,Z5026,Z1102,Z1102⟩,⟨(R u71 Z2016 71),(R (R Z5817 u109 109) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),Z7294,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z506,(R Z4232 u114 114),Z506,Z506⟩,⟨(R u28 Z1300 28),Z5293,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2210,Z6502,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7520,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z702 u94 94),Z4516,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1572 63),Z5422,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2367 62),Z6814,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,Z7829,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,Z4935,Z958,Z958⟩,⟨(R u100 Z1867 100),(R (R Z5726 u109 109) u114 114),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2645,Z7077,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5194,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),(R Z5855 u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2858,Z7338,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z577 76),Z4280,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1367,Z5325,Z1367,Z1367⟩,⟨Z2236,Z6685,Z2236,Z2236⟩,⟨(R u121 Z3047 121),Z7586,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4568 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5465 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u63 Z2415 63),Z6876,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38707 ok38707)
