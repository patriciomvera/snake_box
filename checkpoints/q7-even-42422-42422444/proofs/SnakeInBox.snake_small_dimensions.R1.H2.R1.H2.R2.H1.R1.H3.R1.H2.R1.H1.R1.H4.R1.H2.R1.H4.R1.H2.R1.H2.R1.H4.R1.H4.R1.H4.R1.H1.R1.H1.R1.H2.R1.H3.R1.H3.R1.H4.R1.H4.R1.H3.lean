import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s40999 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 8191237178713918963774) (lf 90117)) (node (lf 2885984291) (lf 8265060179407863906358) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114897932) (lf 8855419057754612645974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 855785093665898508) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 83572548509830) (lf 128652189450298) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879702699) (lf 1144026463994478650) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 792710508485935116) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 8781442893991406600212) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1144031962157006934) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1053959967663112256) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 7674566195271317061658) (lf 3195157) (lf 3195157))) (node (node (lf 6789122479188201341064) (lf 9150503878454858579992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55530505150469) (lf 1117021358502264904) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925347) (lf 7674755336560062316552) (lf 1925347) (lf 1925347)) (node (lf 3457353) (lf 855785095276511268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 9371909859828724056118) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 9372062999808240975958) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7231799298206673846292) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 139646432968715) (lf 253969) (lf 253969)) (node (lf 925745) (lf 1053962166686400570) (lf 925745) (lf 925745)) (node (lf 14295802005) (lf 936845487368699952) (lf 14295802005) (lf 14295802005)) (node (lf 25233924212) (lf 8781541973183208931348) (lf 25233924212) (lf 25233924212))) (node (node (lf 10268876933) (lf 1117024658043895920) (lf 10268876933) (lf 10268876933)) (node (lf 11585104749883086422042) (lf 1080989262411497536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 6125057697579801018376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 8191210137324945391642) (lf 3522845) (lf 3522845))) (node (node (lf 6241345557) (lf 9371927857734559154200) (lf 6241345557) (lf 6241345557)) (node (lf 8412670172895966150788) (lf 8855401037858544992332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115)) (node (lf 3260753) (lf 891813892429758502) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 9060286475) (lf 2483200005) (lf 2483200005)) (node (lf 162730942447624) (lf 9371999931821271629878) (lf 162730942447624) (lf 162730942447624)) (node (lf 53331750412361) (lf 8634103170363527299168) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194289) (lf 7010483405318030360596) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 128652189450312) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1117024657037197370) (lf 12282388643) (lf 12282388643)) (node (lf 16577650839) (lf 828739306377019400) (lf 16577650839) (lf 16577650839)) (node (lf 140204310388959) (lf 7674584207470803320854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100615985504407) (lf 918817891968040984) (lf 100615985504407) (lf 100615985504407)) (node (lf 139650796011678) (lf 1117004865827602504) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202833862871) (lf 8781397851398063046664) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391789) (lf 828759099197227040) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 954863182198292534) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142154308) (lf 9150611993433217990732) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1974501) (lf 7305604284502109274124) (lf 1974501) (lf 1974501)) (node (lf 3473755) (lf 936849888971980842) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1026904286984699928) (lf 188423) (lf 188423)) (node (lf 3288637453) (lf 116553870278714) (lf 3288637453) (lf 3288637453)) (node (lf 123709085556881) (lf 9372063010803357253738) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 7231871355800711905300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1026932874287022156) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 1026932871938015296) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950489) (lf 7231790284410349322248) (lf 16711950489) (lf 16711950489)) (node (lf 3482023) (lf 7305766419586253045782) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527668744) (lf 1080947480969347096) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6644359235) (lf 1008926169741606984) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 936849886690279432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 7674737335355692335136) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 1053942375476887606) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 8855446078252865290324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857656139946) (lf 6494001588452941152268) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506533) (lf 7674755358550294872112) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 8191291225207982391364) (lf 155659)) (node (lf 11208532131) (lf 9371864823832450269238) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 8634085150467459645526) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332567638062) (lf 999900281742016524) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 614411) (lf 9060286528) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1053958868151468090) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 101165137043478) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 909828289731313684) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 1144034161448697946) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1008926169741606976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 7305604282303086018568) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 6494019610548032061466) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 8412670144302153367576) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681115943860034904068) (lf 1144050653250650184) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7231979450987862016036) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 3691307043) (lf 8855419040162426601526) (lf 3691307043) (lf 3691307043)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 6051225691885624573972) (lf 17114718383) (lf 17114718383))) (node (node (lf 647199) (lf 116557292929096) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1026943867054456890) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 107764488560708) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 8781587009179482718228) (lf 1007723) (lf 1007723))) (node (node (lf 954846693886673028) (lf 819738699360550936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 1117021358502264896) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7231862342004387381256) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 6493992592248802672672) (lf 3211559) (lf 3211559))) (node (node (lf 6241296397) (lf 9150593950447406153752) (lf 6241296397) (lf 6241296397)) (node (lf 47834058006599) (lf 8412697194487219961932) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958087) (lf 6272568601973985820684) (lf 1958087) (lf 1958087)) (node (lf 3391829) (lf 1071957877524906022) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 131950455947275) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 4832362554) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 9150639026026098540640) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 8191075026037589147668) (lf 974965) (lf 974965))) (node (node (lf 1695919) (lf 131950724382792) (lf 1695919) (lf 1695919)) (node (lf 12416606357) (lf 116553870278720) (lf 12416606357) (lf 12416606357)) (node (lf 135804653068487) (lf 7453115184498247565320) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204243271870) (lf 7674593214670058078230) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6715326495144419672198) (lf 1008889885857628184) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 1026937269984591944) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 828759097586614280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359031) (lf 855785095008075808) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 1026920777309962294) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964580) (lf 6493974566855176880140) (lf 16644964580) (lf 16644964580)) (node (lf 3277151) (lf 855785096081817648) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 1116976279800709144) (lf 1237127) (lf 1237127)) (node (lf 1351139265060569100) (lf 125351037042746) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1080987069898670224) (lf 666607519896076296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 8781397857995132813332) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 963886877550231636) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 1144026463994478656) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354475983000) (lf 8191020976244990836744) (lf 136354475983000) (lf 136354475983000)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349911) (lf 954846689523990552) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235326147) (lf 1117012562409111624) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323032608) (lf 7305766411889671651336) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3506497) (lf 8781587015776552484896) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 918834384642572342) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 8855464092651374805076) (lf 1679437) (lf 1679437)) (node (lf 7584194667) (lf 8191102043237306908684) (lf 7584194667) (lf 7584194667)) (node (lf 3441003) (lf 891820490707484740) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8412670160794827784246) (lf 11476983971) (lf 11476983971)) (node (lf 112713499443340) (lf 8855464093750886432854) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735787) (lf 7674737324360576057356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1663115) (lf 123154362794048) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 981902372551442490) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 101165808181280) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 7674701299961603538964) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1117012562409111616) (lf 12416639129) (lf 12416639129)) (node (lf 761947) (lf 828750301493461000) (lf 761947) (lf 761947)) (node (lf 3490073) (lf 7010555466210603302938) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 8634040080386325397528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 8634031101774372962380) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426148) (lf 6272559594774731063308) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391821) (lf 8191291207615796346916) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 8634085132875273601078) (lf 12282290339) (lf 12282290339)) (node (lf 16040730831) (lf 9150612001129799385178) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7231817312605183361044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 117656804573256) (lf 1187975) (lf 1187975)) (node (lf 131953275027600) (lf 1144037459110920250) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038163) (lf 5460866824533992112136) (lf 14967038163) (lf 14967038163)) (node (lf 1007709) (lf 6125039690877872898070) (lf 1007709) (lf 1007709))) (node (node (lf 47832447000599) (lf 8043600154838469885976) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 1144050653250650176) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 6494001586253917896712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375401) (lf 828753601639006240) (lf 3375401) (lf 3375401))) (node (node (lf 2214846491) (lf 9371972893730832941080) (lf 2214846491) (lf 2214846491)) (node (lf 12027664488512300269574) (lf 9371927886321861476428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630375) (lf 7674521151578461880332) (lf 1630375) (lf 1630375)) (node (lf 3539285) (lf 8191237165519779430438) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 83571943997464) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 119852807749690) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843385361) (lf 9372063005305799114848) (lf 62127843385361) (lf 62127843385361)) (node (lf 974947) (lf 828752501322055700) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 136348770959432) (lf 2214731789) (lf 2214731789)) (node (lf 1515685) (lf 125351037042752) (lf 1515685) (lf 1515685)) (node (lf 16711868629) (lf 5534689829625983565832) (lf 16711868629) (lf 16711868629)) (node (lf 3162371) (lf 7231916392896497319958) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 1116976278525132824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047604256) (lf 1144030862041055304) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161194702) (lf 7453277314084833198088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3359035) (lf 999900283084193824) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 1144014369366425654) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 9150548947436481200212) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176133265261609034) (lf 7305631306099873546252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 999900284157935664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 1053942377423388726) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 139646433034298) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 792708309462679560) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 8191120062033862934548) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 1026937272333533268) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 1026937269984591936) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1026904284635660312) (lf 12416393367) (lf 12416393367)) (node (lf 14161633475) (lf 1080987063388209224) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 8781505937789120135176) (lf 15101206689) (lf 15101206689)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205))) (node (node (lf 88521290481808) (lf 1008906378532159542) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928551710789) (lf 9150639019429028773972) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194661) (lf 7010528436916257636364) (lf 7584194661) (lf 7584194661)) (node (lf 3260783) (lf 936857586492899398) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 9371900852629469298742) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 9150639020528540401750) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 8781587004781436207116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918813498284261508) (lf 128649974513675) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477615) (lf 1117010363385823290) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509764628) (lf 101166210834470) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 8191237155624174780436) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1117018061242564708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 1080987063388209216) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 7453205256490795139080) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 909828290133966874) (lf 3375389) (lf 3375389))) (node (node (lf 2214813717) (lf 8265123213309972791320) (lf 2214813717) (lf 2214813717)) (node (lf 1026937276964839618) (lf 8043744298613848326220) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789637) (lf 7231790286609372577804) (lf 15369789637) (lf 15369789637)) (node (lf 3539277) (lf 7305703377987562766374) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 3288653833) (lf 9150611981338590085174) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 9371999951612480929882) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510795824) (lf 6051252713483388846100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302667) (lf 123154362794056) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1144039658134208570) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 6051162634893771505672) (lf 16577716439) (lf 16577716439)) (node (lf 69826438225983) (lf 6125057705276382412822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546404981246148614) (lf 9150404799263056248856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 140200551833775) (lf 1008918473160097864) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424395685918) (lf 7305658325498614562824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 8191102054232423186464) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 9372062965723380514840) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 9150593979034708475980) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847463) (lf 6272586616372495335436) (lf 16577847463) (lf 16577847463)) (node (lf 3490135) (lf 8191291208715307974694) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 963853892201398296) (lf 13221798021) (lf 13221798021)) (node (lf 3288686629) (lf 131948912050234) (lf 3288686629) (lf 3288686629)) (node (lf 101553901350691461298454544) (lf 9150666049822886068324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007699) (lf 6272640663966070390804) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 954875280517398604) (lf 3288473609) (lf 3288473609)) (node (lf 101167016476820) (lf 139646433034304) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711868569) (lf 6124985639985762959368) (lf 16711868569) (lf 16711868569)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 981868287690801176) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 1053959967663112264) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918370892693662) (lf 855785093397463048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3506491) (lf 7674701306558673305632) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 963870381587300406) (lf 1318945) (lf 1318945)) (node (lf 120410416439491) (lf 9150566961834990714964) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962059) (lf 6493992581253686394892) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375461) (lf 7674728336952530599984) (lf 3375461) (lf 3375461)))) (node (node (node (lf 684626317392527492) (lf 112155286781963) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468971) (lf 1026932871938015290) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 666609718919331852) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 7231916391796985692180) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 981902375571374166) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1144030862041055296) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 7231799291609604079624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 828750302701420570) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349897) (lf 1143997876692123672) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 1080989262411497544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 8781532959386884407304) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 7010555471708161441828) (lf 3227975) (lf 3227975))) (node (node (lf 1008894837821472912) (lf 1116992771199664182) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162573) (lf 9372062998708729348180) (lf 59928820162573) (lf 59928820162573)) (node (lf 893029) (lf 828759097855049740) (lf 893029) (lf 893029)) (node (lf 3408241) (lf 999910180299456586) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 8191264200311683235902) (lf 155653)) (node (lf 2886000675) (lf 8412634131997808754742) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 9150566962934502342742) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 882806691430170636) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 106507) (lf 131950455947322) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 981901273039798330) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 855760903269236748) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 855785094202769428) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1008926172627337306) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1080981565829988416) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 6125012661583527231496) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162391) (lf 828752501724708890) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 9371864807339775852568) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1144042956669141064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 8781559980984648679432) (lf 1859779) (lf 1859779)) (node (lf 3490121) (lf 882806693040783396) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 8265123229802647207990) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 7305586274501646270484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385041) (lf 112159246352456) (lf 385041) (lf 385041)) (node (lf 4362477585) (lf 1080983764853276730) (lf 4362477585) (lf 4362477585)) (node (lf 117112082825364) (lf 936845487771353136) (lf 117112082825364) (lf 117112082825364)) (node (lf 2040055) (lf 7674755343157132083220) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235077) (lf 1144046255808168048) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 1117018059967332416) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 6272631650169745866760) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 8191264180520473935898) (lf 3178785) (lf 3178785))) (node (node (lf 2214764557) (lf 8412724187497681911832) (lf 2214764557) (lf 2214764557)) (node (lf 1026937276964839556) (lf 9150548943038434689100) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859783) (lf 8781316788803793485836) (lf 1859783) (lf 1859783)) (node (lf 3293521) (lf 909828290939273254) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 112159246352395) (lf 4630683653) (lf 4630683653)) (node (lf 162730942431240) (lf 9150666024534118629430) (lf 162730942431240) (lf 162730942431240)) (node (lf 62127843434569) (lf 8855464099248444571744) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 7231844334202947633172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 131948912115719) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1144046255204073530) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7010393326728413020168) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310257855) (lf 6494001593950499291158) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782161559) (lf 954846689523875864) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650795946142) (lf 963886874261880904) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862863) (lf 6494019600652427411464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 7231916398394055458848) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 963870381587251254) (lf 6375858207) (lf 6375858207)) (node (lf 1477220814650114056) (lf 9371972922318135263308) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2040037) (lf 7674539165976971395084) (lf 2040037) (lf 2040037)) (node (lf 3490139) (lf 7231979454286396899370) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1053925884748972056) (lf 319495) (lf 319495)) (node (lf 1351139265060618276) (lf 117653516124218) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1080987069898670284) (lf 9372063014101892137072) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 7305658332095684329492) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1080976069815566412) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 1053954470104891456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354475983060) (lf 7305577260705321746440) (lf 136354475983060) (lf 136354475983060)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929301) (lf 1116976278525181976) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277955) (lf 1026940568519524424) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 999900281473581064) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 8191246169420499304480) (lf 3408193) (lf 3408193))) (node (node (lf 6509830169) (lf 1080963973643763766) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456714) (lf 9150593983432754987092) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857655943338) (lf 828753600296828940) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539301) (lf 882809992917844030) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 8191291228506517274698) (lf 286731)) (node (lf 11476967587) (lf 7896161326730020814902) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260804) (lf 8855446079352376918102) (lf 114362968260804) (lf 114362968260804)) (node (lf 13503584177088541343790) (lf 7231979437793722482700) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1155211) (lf 9328721984) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1080980466318344250) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 792721503199559712) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 936849887495585812) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1026940568519524416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 6051252706886319079432) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 9150539907251877609496) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 8043735291414593568844) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 7305793448880598712356) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 3691372583) (lf 9150566945342316298294) (lf 3691372583) (lf 3691372583)) (node (lf 14027448523) (lf 9371954915616207143002) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762365821102) (lf 6125012668180596998164) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 647215) (lf 116553870278667) (lf 647215) (lf 647215)) (node (lf 11879694480) (lf 1053965465221333050) (lf 11879694480) (lf 11879694480)) (node (lf 65426780905495) (lf 936856482887630916) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007707) (lf 6051225692985136201750) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 819738699897421848) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1144042956669141056) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 7305649318299359805448) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 828752502127362080) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873855795220) (lf 9371954879332323426328) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 98530627489893313900199942) (lf 8634058123372137234508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958055) (lf 6493929530858903093260) (lf 1958055) (lf 1958055)) (node (lf 3424597) (lf 7231979452087373643814) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 83566776221703) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 112155286831162) (lf 58827831861283) (lf 58827831861283)) (node (lf 62127843418129) (lf 9371999954911015813216) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 6125057704176870785044) (lf 958563) (lf 958563))) (node (node (lf 7600842271574581133446) (lf 136347495497735) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466533) (lf 117653516124224) (lf 1466533) (lf 1466533)) (node (lf 122609976533143) (lf 7674476113383164837896) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204243140798) (lf 6494019608349008805910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7895918115861830975622) (lf 1026904284635545624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187619047604256) (lf 1053958868151468104) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 7010555456314998652936) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 882806692772347936) (lf 3408183) (lf 3408183))) (node (node (lf 14966595743) (lf 1053942375476838454) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 9372062994310682837068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 828750301761896460) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1143997877296545816) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 128649974579258) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 720650715021967368) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859763) (lf 6494019607249497178132) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 1008922871206674439) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 963886874261880896) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966616) (lf 8781316786604770230280) (lf 136354475966616) (lf 136354475966616)) (node (lf 3211529) (lf 8191237156723686408214) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 963853888912949272) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 1144034160575987784) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 7453340364479616499720) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 828753601907441700) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 954863182198407222) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 8781397853597086302220) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 936856486981271620) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8634031089679745056822) (lf 12013854883) (lf 12013854883)) (node (lf 114362968211596) (lf 9150611998930776129622) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090799) (lf 8191246158425383026700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 123151745286155) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1008923970718318650) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 792723702625468452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 8191210134026410508308) (lf 2023639) (lf 2023639))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1144034160575987776) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 7010483398720960593928) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 855785094605422618) (lf 3522841) (lf 3522841))) (node (node (lf 119857371897994) (lf 8855401009271242670104) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289221) (lf 8855392030659290234956) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 6493920523659648335884) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440973) (lf 828755801064947750) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9150593966940080570422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 9371972930014716657754) (lf 13893198023) (lf 13893198023)) (node (lf 62129722499121) (lf 7305604288900155785236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302673) (lf 119855827861576) (lf 1302673) (lf 1302673)) (node (lf 131953275027600) (lf 1053967664244621370) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134471) (lf 5534653800828964536328) (lf 14430134471) (lf 14430134471)) (node (lf 893021) (lf 6493974572352735019030) (lf 893021) (lf 893021))) (node (node (lf 47832447049751) (lf 8264961083723387158552) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 954875276826345544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938719) (lf 828753600028393480) (lf 52232909938719) (lf 52232909938719)) (node (lf 3408169) (lf 7231871362397781671968) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 8855491081263790243864) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 8412724216084984234060) (lf 14430036163) (lf 14430036163)) (node (lf 16040878279) (lf 8781325796003048243212) (lf 16040878279) (lf 16040878279)) (node (lf 3359063) (lf 7674737338654227218470) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 83567715745803) (lf 13221601413) (lf 13221601413)) (node (lf 128654538793098) (lf 123151745286202) (lf 128654538793098) (lf 128654538793098)) (node (lf 101553310987325458780586000) (lf 8855491123045232099428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7305649324896429572116) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 139647037456456) (lf 3288473613) (lf 3288473613)) (node (lf 1515669) (lf 128649974579264) (lf 1515669) (lf 1515669)) (node (lf 14430150809) (lf 5682263782215928414216) (lf 14430150809) (lf 14430150809)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 1143997876692008984) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 981902372551442504) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 7674638242969750470664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391803) (lf 1071957877122252832) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 100060390490166) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 8265123246295321624660) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 7674566187574735667212) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899086345) (lf 1053942377691824182) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 954875276826345530) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 101164197519368) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 8781415872393642328084) (lf 958565) (lf 958565))) (node (node (lf 14027071633) (lf 1080980467862077524) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 1053958868151468096) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 6493929528659879837704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 8781587010278994346006) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 1053925882802536472) (lf 10805780629) (lf 10805780629)) (node (lf 15235375299) (lf 1117015860944044104) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 7453367386077380771848) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227973) (lf 7010528450110397169700) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821472912) (lf 1026920777310076982) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 9371999948313946046548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7453250294686092181516) (lf 7584194637) (lf 7584194637)) (node (lf 3285391) (lf 999907981276201030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8043744286519220420662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 9371999949413457674326) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 6124994653782087483412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112159850864778) (lf 128652189450304) (lf 112159850864778) (lf 112159850864778)) (node (lf 4362477615) (lf 1144031961552699450) (lf 4362477615) (lf 4362477615)) (node (lf 14295916741) (lf 101166881873968) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 7453376399873705295892) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10268876947) (lf 1080992562489983082) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 1117015860944044096) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761941) (lf 7674566185375712411656) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 936849887898239002) (lf 3391773) (lf 3391773))) (node (node (lf 2214813709) (lf 8412697165899917639704) (lf 2214813709) (lf 2214813709)) (node (lf 954875284410613892) (lf 8265105227498765598796) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789605) (lf 7305577262904345001996) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7674638259462424887334) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 9371972910223507357750) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 9150666044325327929434) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 6125039689778361270292) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433739) (lf 123151745351691) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 1080992560946430010) (lf 1499315) (lf 1499315)) (node (lf 14967038103) (lf 6124949611188743929864) (lf 14967038103) (lf 14967038103)) (node (lf 14093884496544902529118) (lf 6272631657866327261206) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546408279848181766) (lf 9371765728147973521432) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551833759) (lf 1026932871938015304) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 7453232278088559411208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 6494019613846566944800) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 100059853570102) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 9371954907919625748556) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040648871) (lf 828747003226963980) (lf 16040648871) (lf 16040648871)) (node (lf 3359067) (lf 828759099868315690) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 981868290710913048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686605) (lf 136347495432250) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573325) (lf 9372063007504822370404) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 6494001592850987663380) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 963882479503720524) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 954875276826345536) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 6493920521460625080328) (lf 16711950549) (lf 16711950549)) (node (lf 3326211) (lf 891813891356016662) (lf 3326211) (lf 3326211))) (node (node (lf 18143619751945) (lf 1008889885857677336) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 1080981565829988424) (lf 5033730115) (lf 5033730115)) (node (lf 9371950412022486253726) (lf 882806691161735176) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875))) (node (node (lf 2214846489) (lf 981884780365217846) (lf 2214846489) (lf 2214846489)) (node (lf 129207314800843) (lf 9371927890719907987540) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 828752500785184780) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391845) (lf 8191237171017337569328) (lf 3391845) (lf 3391845)))) (node (node (node (lf 684626317392527492) (lf 123154362794042) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 1053954470104891450) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 738667312957390860) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 7305703368091958116372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 981902372551442496) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 7305586267904576503816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 10805780617) (lf 7896125281440327368728) (lf 10805780617) (lf 10805780617)) (node (lf 55530505183301) (lf 1117018059967332424) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7453376393276635529224) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 7305703376888051138596) (lf 3260743) (lf 3260743))) (node (node (lf 123156108083344) (lf 1144014369366540342) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114947140) (lf 8265123247394833252438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893005) (lf 7010555458514021908492) (lf 893005) (lf 893005)) (node (lf 3441009) (lf 999913478834339920) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 8781650082664010203198) (lf 548869)) (node (lf 3422871587) (lf 8633995060882726027318) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 891813890684928012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 221195) (lf 131950724382778) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1008922871206674490) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 936830094205911060) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 882806691967041556) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 1080983766396960858) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1117010363385823296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 828747002958528520) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 3959676955) (lf 8043735262827291246616) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 1117024657037197384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 8191291192222633558024) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 891813892295540772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 8412697182392592056374) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 8634085152666482901082) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 7674521155976508391444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647185) (lf 112159514787912) (lf 647185) (lf 647185)) (node (lf 7583834161) (lf 1117012562409111610) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 104465953628222) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 8191264177221939052564) (lf 2039993) (lf 2039993))) (node (node (lf 14295441557) (lf 1144050654123114616) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 1144039658134208576) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 8191291202118238208026) (lf 3244321) (lf 3244321))) (node (node (lf 6241394709) (lf 8634085116382599184408) (lf 6241394709) (lf 6241394709)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 1859751) (lf 6051207673089068548108) (lf 1859751) (lf 1859751)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 117656804573195) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9372026953419035902006) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 9150612004428334268512) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 7305631310497920057364) (lf 16174948529) (lf 16174948529))) (node (node (lf 1433759) (lf 131950455947336) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 1144050653250650170) (lf 1515699) (lf 1515699)) (node (lf 122609976631447) (lf 7231754255613330292744) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773386943) (lf 828753600967917590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782145171) (lf 963853888912834584) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019320927797406) (lf 981901273039798344) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862815) (lf 828755799051681800) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 981884780365168694) (lf 10805829787) (lf 10805829787)) (node (lf 1477224663142137864) (lf 8855491109851092566092) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2040049) (lf 6051252709085342334988) (lf 2040049) (lf 2040049)) (node (lf 3162463) (lf 8191210146121038413866) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 1080947482513244184) (lf 581639) (lf 581639)) (node (lf 1351139265060618252) (lf 119852807815226) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1008921229322190992) (lf 630578722877046792) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7674593213570546450452) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1080976068271767563) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 1080976068271767616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159665344664) (lf 7453151213295266594824) (lf 123159665344664) (lf 123159665344664)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 1143997876692058136) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 1053962166686400584) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348688) (lf 1071957875511640072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 8781541979780278698016) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 1116992771199598646) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 9371954912317672259668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207784521898) (lf 7231871351402665394188) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359083) (lf 891817192172601406) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 8781650092559614853200) (lf 548875)) (node (lf 12013838499) (lf 8043735279319965663286) (lf 12013838499) (lf 12013838499)) (node (lf 936861435992506508) (lf 9150593984532266614870) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584176538449985582) (lf 8191210129628363997196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269899) (lf 116557561364544) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1117009263874179130) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 792721503602212896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089207) (lf 1071957876316946452) (lf 2089207) (lf 2089207))) (node (node (lf 12013756563) (lf 1053965467167572064) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1053962166686400576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 6125039683181291503624) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 8191120065332397817882) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 8043744270026546003992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 8265096220299510841420) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162520133) (lf 6051198665889813790732) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293515) (lf 7674728330355460833316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 9371927874227233570870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448519) (lf 8634103167064992415834) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 828747003763834900) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 116557561364552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16107577518) (lf 1080987063388209210) (lf 16107577518) (lf 16107577518)) (node (lf 12618104422856248672326) (lf 999906877268279364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007675) (lf 7010456384819777716246) (lf 1007675) (lf 1007675))) (node (node (lf 30238650343447) (lf 7527091320773662916632) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956079) (lf 1117024657037197376) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701855) (lf 7674584199774221926408) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 7674584212968361459744) (lf 3260711) (lf 3260711))) (node (node (lf 1279072873855795212) (lf 8855464059666025971736) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12027628456416746422278) (lf 8855419052257054507084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023623) (lf 7231799293808627335180) (lf 2023623) (lf 2023623)) (node (lf 3473749) (lf 7305793449980110340134) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 83566776221707) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 116553870213178) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 9150666047623862812768) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 6272631656766815633428) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 136348502523976) (lf 1187857) (lf 1187857)) (node (lf 1466517) (lf 119852807815232) (lf 1466517) (lf 1466517)) (node (lf 9076798001593970114710) (lf 8190984947447971807240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203706269886) (lf 8781415873493153955862) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7896026202252887867526) (lf 1053925882802421784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028272) (lf 1080980466318344264) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699579599) (lf 7231916385199915925512) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 1080963973643714614) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 8043744303011894837332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 7010483400919983849484) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342687) (lf 891813893100847152) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 100064618414134) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 131948912115770) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 720650715424620552) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 828755799856988180) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1008922871206674443) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 981901273039798336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8781532967083465801750) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 981868287690866712) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 1026943867054456904) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 7674701293364533772296) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 963870381587365942) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 9371972926716181774420) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 6494019602851450667020) (lf 7315742797) (lf 7315742797)) (node (lf 3162479) (lf 999906881764573252) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8855392018564662329398) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 9371972927815693402198) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 8191264172823892541452) (lf 17114734831) (lf 17114734831))) (node (node (lf 630797) (lf 123154631229504) (lf 630797) (lf 630797)) (node (lf 1450033) (lf 1053959967663112250) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 855774097408770084) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023607) (lf 7305793440084505690132) (lf 2023607) (lf 2023607))) (node (node (lf 5704458261) (lf 1144037459715145824) (lf 5704458261) (lf 5704458261)) (node (lf 16711622809) (lf 1026943867054456896) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 7231844327605877866504) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 882806692369694746) (lf 3195163) (lf 3195163))) (node (node (lf 119857170497674) (lf 9150548914451132366872) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 828743704692031500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 7010528451209908797478) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 3288653861) (lf 9371954895824997842998) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 8855491117547673960538) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662171728) (lf 7674539170375017906196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1433745) (lf 119856096297032) (lf 1433745) (lf 1433745)) (node (lf 16107577488) (lf 1080989262411497530) (lf 16107577488) (lf 16107577488)) (node (lf 14430134423) (lf 5682227753418909384712) (lf 14430134423) (lf 14430134423)) (node (lf 1711434936395595868) (lf 828750302432985110) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84022336846697872777953286) (lf 8412535036313332006936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 963882476215304264) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105784551419033653416149022) (lf 7010510420318724866056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424553) (lf 7305658338692754096160) (lf 3424553) (lf 3424553))) (node (node (lf 4228128799) (lf 9150638986443679940632) (lf 4228128799) (lf 4228128799)) (node (lf 14430101703) (lf 8634085144969901506636) (lf 14430101703) (lf 14430101703)) (node (lf 16040878247) (lf 6051225687487578062860) (lf 16040878247) (lf 16040878247)) (node (lf 3408215) (lf 8191246172719034187814) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 918817895927611416) (lf 11074183301) (lf 11074183301)) (node (lf 128654337392778) (lf 125351036977210) (lf 128654337392778) (lf 128654337392778)) (node (lf 101553901283135817486237712) (lf 9150639028225121796196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 139647305891912) (lf 5435957261) (lf 5435957261)) (node (lf 12416491669) (lf 131948912115776) (lf 12416491669) (lf 12416491669)) (node (lf 16711950551) (lf 5903624711100845686792) (lf 16711950551) (lf 16711950551)) (node (lf 3227907) (lf 8781442895090918227990) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 83567716073496) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1008923970718318664) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161194654) (lf 8191147077034557440008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440955) (lf 7231979448788838760480) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 918834384642506806) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 8412697198885266473044) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261412394) (lf 8781370831999322030092) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 7231979457584931782704) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899151881) (lf 9060286522) (lf 4899151881) (lf 4899151881)) (node (lf 3154468903) (lf 981896874993221690) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 101164197568520) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 828759098391920660) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 1080980468130512980) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 1080980466318344256) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 828744803935240200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 6051252716781923729434) (lf 3211535) (lf 3211535))) (node (node (lf 10268876937) (lf 1080947480969412632) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 1144037459110920264) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7674728314962298044424) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7453250307880231714852) (lf 3162439) (lf 3162439))) (node (node (lf 123156108132504) (lf 1053942375476953142) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388872717) (lf 9150666041026793046100) (lf 44535388872717) (lf 44535388872717)) (node (lf 925805) (lf 8191120057635816423436) (lf 925805) (lf 925805)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8634040096878999814198) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 9150666042126304673878) (lf 7449747535) (lf 7449747535)) (node (lf 17114718443) (lf 6493929535256949604372) (lf 17114718443) (lf 17114718443))) (node (node (lf 112159649513604) (lf 131950455947328) (lf 112159649513604) (lf 112159649513604)) (node (lf 62126769446959) (lf 1008926169741606970) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 101166881923120) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 7674737328758622568468) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108257235091) (lf 1080992562758418538) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 1144037459110920256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761933) (lf 8191075019440519381000) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 999900282681540634) (lf 3440925) (lf 3440925))) (node (node (lf 6241394715) (lf 8634058094784834912280) (lf 6241394715) (lf 6241394715)) (node (lf 1026932878448541828) (lf 8412679180088710447180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 7453151215494289850380) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 83571943604235) (lf 1409392645) (lf 1409392645)) (node (lf 162730942447652) (lf 8855491097756464660534) (lf 162730942447652) (lf 162730942447652)) (node (lf 16040845519) (lf 9372026973210245202010) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792527724592) (lf 6493974571253223391252) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695883) (lf 125353386082376) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 1117021358502264890) (lf 1466531) (lf 1466531)) (node (lf 16577650887) (lf 6272523563778688778248) (lf 16577650887) (lf 16577650887)) (node (lf 14093884496544902529086) (lf 6493992586751244533782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546408279781031942) (lf 83567179153432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 1053954470104891464) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202833862875) (lf 7674593206973476683784) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 828755800662294560) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 100060390441014) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 8634103159368411021388) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577519783) (lf 7010456379322219577356) (lf 16577519783) (lf 16577519783)) (node (lf 3391835) (lf 7010555475006696325162) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1008889888475185176) (lf 1105927) (lf 1105927)) (node (lf 7315267627) (lf 139646432968762) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595533) (lf 9150666053121420951658) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 981896878281670732) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 981896874993221696) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239449) (lf 828743704423596040) (lf 15101239449) (lf 15101239449)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 1261021641035644936) (lf 1026904284635594776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5033746499) (lf 1117010363385823304) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 7674728328156437577760) (lf 3309887) (lf 3309887))) (node (node (lf 4362346527) (lf 1008906378532094006) (lf 4362346527) (lf 4362346527)) (node (lf 129207314768067) (lf 8412724220483030745172) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 7010501415318493364236) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424613) (lf 7674737344151785357360) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 123154631229498) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1080976068271767610) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 747674512212148236) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 7453277320681902964756) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 1080981567373705302) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 1008923970718318656) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 12416458905) (lf 8265060162915189489688) (lf 12416458905) (lf 12416458905)) (node (lf 55531042054213) (lf 1144039658134208584) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7453277329477995986980) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 7822338321638029361206) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947084) (lf 8412697199984778100822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7231916387398939181068) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 1071971072872398928) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 8191246189211708604484) (lf 548871)) (node (lf 6644097059) (lf 9150503894947532996662) (lf 6644097059) (lf 6644097059)) (node (lf 112713566560397) (lf 8412724221582542372950) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666798638) (lf 936849886958714892) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 352267) (lf 136348770959418) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1026937269984591930) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 936830094608564244) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 891813891221798932) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1144031961552699456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 7231817306008113594376) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 7305658335394219212826) (lf 3227927) (lf 3227927))) (node (node (lf 6107389979) (lf 8265096191712208519192) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 1144046255204073544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 936849888569327652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8634058111277509328950) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8855446081551400173658) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 8191029990041315360788) (lf 17114718415) (lf 17114718415))) (node (node (lf 385055) (lf 116553870278663) (lf 385055) (lf 385055)) (node (lf 7583834161) (lf 1144034160575987770) (lf 7583834161) (lf 7583834161)) (node (lf 47834326425623) (lf 107764488511556) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8191291198819703324692) (lf 1040507) (lf 1040507))) (node (node (lf 14295408773) (lf 819738698957897752) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244527) (lf 1080992560946430016) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034719) (lf 828752500516749320) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089))) (node (node (lf 6241394701) (lf 8855446045267516456984) (lf 6241394701) (lf 6241394701)) (node (lf 47833655337027) (lf 8265123241897275113548) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023663) (lf 6124994649384040972300) (lf 2023663) (lf 2023663)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 123154362793995) (lf 9463472261) (lf 9463472261)) (node (lf 7181131819) (lf 9372062982216054931510) (lf 7181131819) (lf 7181131819)) (node (lf 62127843418185) (lf 9371972933313251541088) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 7674566191972782178324) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695903) (lf 131948912115723) (lf 1695903) (lf 1695903)) (node (lf 12416606373) (lf 112155286896704) (lf 12416606373) (lf 12416606373)) (node (lf 118211661586583) (lf 7305541231908302716936) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204243271902) (lf 7231871356900223533078) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 118209782210711) (lf 981868287690752024) (lf 118209782210711) (lf 118209782210711)) (node (lf 1144019320927797406) (lf 1008922871206674504) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 7231889363602151653384) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522861) (lf 8781442900588476366880) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 1008906378532044854) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 6125039685380314759180) (lf 16712081637) (lf 16712081637)) (node (lf 3244383) (lf 8191291210914331230250) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 1351139264657915916) (lf 123151745351738) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1080978823360118928) (lf 666607519493423112) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 8191102047635353419796) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1144026464867303500) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1117004865827602496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136353804877976) (lf 7674512142180183867400) (lf 136353804877976) (lf 136353804877976)) (node (lf 3383707) (lf 7453367393773962166294) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929289) (lf 918817891968155672) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 1080983764853276744) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348640) (lf 7231979435594699227144) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473729) (lf 8191291205416773091360) (lf 3473729) (lf 3473729))) (node (node (lf 6509830161) (lf 1144014369366474806) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8634103163766457532500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 7453232280287582666764) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391851) (lf 936853188446388286) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8265096208204882935862) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260748) (lf 9371954913417183887446) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194347) (lf 7674728317161321299980) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400971) (lf 123151745286151) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1144030862041055290) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 101165808132128) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 7231979442191768993812) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 1080987064931844192) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080983764853276736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 6493974564656153624584) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 828759098794573850) (lf 3424537) (lf 3424537))) (node (node (lf 86871821664394) (lf 8265105198911463276568) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 8412670172889455689804) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 6124985642184786214924) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342667) (lf 7674737337554715590692) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 8412724203990356328502) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 8855464095949909688410) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946225) (lf 7010456383720266088468) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187979) (lf 117653516124167) (lf 1187979) (lf 1187979)) (node (lf 131953275027600) (lf 1117015860944044090) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104422856248672278) (lf 999906877670932548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007725) (lf 8191048005539336503318) (lf 1007725) (lf 1007725))) (node (node (lf 47830836387863) (lf 7822239225953552613400) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576148527) (lf 1144046255204073536) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 6272640657369000624136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 6494001599448057430048) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 9150611964845915668504) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419398) (lf 9150566957436944203852) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2023591) (lf 7453160222693544607756) (lf 2023591) (lf 2023591)) (node (lf 3490133) (lf 7674728331454972461094) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 83572212318232) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 117653516058682) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 9372026976508780085344) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007735) (lf 6493992585651732906004) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 136347495497739) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 123151745351744) (lf 12013838485) (lf 12013838485)) (node (lf 15101255893) (lf 8781280757807751200776) (lf 15101255893) (lf 15101255893)) (node (lf 1148553160883421374) (lf 828759098526138390) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7896026205551489900678) (lf 1080947480969297944) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 175926223028256) (lf 1117009263874179144) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699579551) (lf 7305703361494888349704) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522871) (lf 936849888300892192) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 1116992771199549494) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 8855401042256591503444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 7231844329804901122060) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 936849889374634032) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 136347495497786) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 738665113934135304) (lf 5839167571) (lf 5839167571)) (node (lf 135255098540210) (lf 7305676346494193844244) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 1008922874092453972) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 1008922871206674496) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398212635) (lf 6051207670890045292552) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 7674737329858134196246) (lf 3260681) (lf 3260681))) (node (node (lf 10268893321) (lf 1008889885857742872) (lf 10268893321) (lf 10268893321)) (node (lf 15235342531) (lf 1053965465221333064) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 8191210127429340741640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 7674593222366639472676) (lf 3178821) (lf 3178821))) (node (node (lf 123705863905425) (lf 981884780365283382) (lf 123705863905425) (lf 123705863905425)) (node (lf 51132458688581) (lf 8855491114249139077204) (lf 51132458688581) (lf 51132458688581)) (node (lf 893035) (lf 828755799320117260) (lf 893035) (lf 893035)) (node (lf 3244399) (lf 1071964475802632260) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 9150539923744552026166) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 8855491115348650704982) (lf 5436465227) (lf 5436465227)) (node (lf 16175194319) (lf 8191291194421656813580) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174300680324) (lf 128649974513671) (lf 79174300680324) (lf 79174300680324)) (node (lf 401455) (lf 1080981565829988410) (lf 401455) (lf 401455)) (node (lf 12544308434414017740820) (lf 101166210785318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 7674728321559367811092) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704425477) (lf 1117018060974129252) (lf 5704425477) (lf 5704425477)) (node (lf 136351858475160) (lf 1053965465221333056) (lf 136351858475160) (lf 136351858475160)) (node (lf 794717) (lf 7305631303900850290696) (lf 794717) (lf 794717)) (node (lf 3277083) (lf 891813891624452122) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 9371909843336049639448) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 9371900864724097204300) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 7010429357724455305228) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490125) (lf 828759099599880230) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 2617548809) (lf 8855464076158700388406) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 9150639022727563657306) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171696) (lf 8191048004439824875540) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695889) (lf 123151745351687) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1117018059967332410) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 5903588682303826657288) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 7305631311597431685142) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 8633895965198249279512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 981896874993221704) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 7231871349203642138632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7674593220167616217120) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 9150666008041444212760) (lf 6375612447) (lf 6375612447)) (node (lf 963883583311200390) (lf 8855446073854818779212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15235342503) (lf 6125012663782550487052) (lf 15235342503) (lf 15235342503)) (node (lf 3424599) (lf 8781559997477323096102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 954846692946640920) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 128649974513722) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298487312) (lf 9371999957110039068772) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007715) (lf 8191093040436098662420) (lf 1007715) (lf 1007715))) (node (node (lf 2214731785) (lf 954875280248963148) (lf 2214731785) (lf 2214731785)) (node (lf 1351829) (lf 136347495497792) (lf 1351829) (lf 1351829)) (node (lf 15101255833) (lf 6051198663690790535176) (lf 15101255833) (lf 15101255833)) (node (lf 3260675) (lf 855785094336987158) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 963853888912883736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1026938369496236104) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 8781442887394336833544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473723) (lf 7305766425083811184672) (lf 3473723) (lf 3473723))) (node (node (lf 14966841503) (lf 954863182198341686) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 8855419056655101018196) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288167125515646877738) (lf 6125057699778824273932) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 9328721978) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1008918473160097850) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 666609718516678668) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7010555462912068419604) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1117009265149542484) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1117009263874179136) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 7010438362724686807048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 6125039693076896153626) (lf 3244303) (lf 3244303))) (node (node (lf 12416393365) (lf 1116976278525247512) (lf 12416393365) (lf 12416393365)) (node (lf 55530505150531) (lf 1053967664244621384) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 828759099465662500) (lf 3211591) (lf 3211591))) (node (node (lf 123156108132496) (lf 1080963973643829302) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140365) (lf 9372026969911710318676) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 8781415867995595816972) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 827429) (lf 9150548930943806783542) (lf 827429) (lf 827429)) (node (lf 5302214727) (lf 9372026971011221946454) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 828744804740546580) (lf 16040943823) (lf 16040943823))) (node (node (lf 139275) (lf 136348770959424) (lf 139275) (lf 139275)) (node (lf 532529) (lf 1026940568519524410) (lf 532529) (lf 532529)) (node (lf 117112149942421) (lf 855780694075883568) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 8191246162823429537812) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295408787) (lf 1117021359777448042) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 1053967664244621376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 8781370829800298774536) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7231979445490303877146) (lf 3490077) (lf 3490077))) (node (node (lf 1812111373) (lf 9150566928849641881624) (lf 1812111373) (lf 1812111373)) (node (lf 1026937276495052932) (lf 8634040108973627719756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909249589412) (lf 7674512144379207122956) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 4630618117) (lf 4630618117)) (node (lf 162730271342600) (lf 9150639002936354357302) (lf 162730271342600) (lf 162730271342600)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 828750302298767380) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302663) (lf 128651921014856) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 1144042956669141050) (lf 1466515) (lf 1466515)) (node (lf 14430036119) (lf 6493884492663606050824) (lf 14430036119) (lf 14430036119)) (node (lf 14093884496544902398014) (lf 828752501456273430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615582834835) (lf 83567716024344) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650796011694) (lf 1080976068271767624) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025195679) (lf 8191102041038283653128) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 8781415878990712094752) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 918834384642457654) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 8855464088253328293964) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365385072806) (lf 7231817308207136849932) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3440987) (lf 891813892698193962) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 1008889888743620632) (lf 73735) (lf 73735)) (node (lf 2885984269) (lf 112155286896698) (lf 2885984269) (lf 2885984269)) (node (lf 132506252353741) (lf 9372026982006338224234) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1008918475777507404) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 1008918473160097856) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711852185) (lf 7010429355525432049672) (lf 16711852185) (lf 16711852185)) (node (lf 3449251) (lf 7231979443291280621590) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685128) (lf 1053925882802470936) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5570617411) (lf 1144031961552699464) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 909828288926007304) (lf 53332690051105) (lf 53332690051105)) (node (lf 3350935) (lf 8191237162221244547104) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 1026920777310011446) (lf 2214797329) (lf 2214797329)) (node (lf 8043708269824413548682) (lf 8634085149367948017748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139978) (lf 7453223273088327909388) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457381) (lf 8191246178216592326704) (lf 3457381) (lf 3457381)))) (node (node (node (lf 83572078723204) (lf 125351036928011) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449600047) (lf 1117004865827602490) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 792710508083281932) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 7674638249566820237332) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1026938369496236096) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 8191029983444245594120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7305631313796454940698) (lf 3178773) (lf 3178773))) (node (node (lf 12416393353) (lf 8412634115505134338072) (lf 12416393353) (lf 12416393353)) (node (lf 55531042086981) (lf 1080992560946430024) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 8781541966586139164680) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7674638258362913259556) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 8043699250522946633782) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939107644646129676) (lf 8634058128869695373398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574827) (lf 8781442889593360089100) (lf 69826572574827) (lf 69826572574827)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p40999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b41528456a31701448c4c08b01ca025a8c3c57108d146160e5856d03e5460e2b881f4a30315b40fa517f8aae15642418508a2fb1844366475d8f961d723c7c75f0f1d42060259080a2f74334116517981f2055409a43a1805e0e828bbc08d03a245ba8bac1c7019545ce10482248e771cec1265037811e40da8b8c4390b7d02b6070841b01591be637c80aca2df03d48b6c42f019545ae1de91698c6211528b3c7750dd1459602f808921ce45328b1c8030eda1dac1aa46f5815a1e1c37a511da23a07b21e7c35d079d458661c8c250a522ffa8afc7770f0f207c3c3515d811e0a0406543e381220f8a8adc0f103e5436605690d9026d456617f834687cf02441f3515780d60a0c0655155877e114a8a9c1bb010a03ec16f90f8a2a302dc1595149a2920f9a8a6c41700be0d748a6514f80be45361de83aca2971e6c22a5149804a032a37ec6fd0159451e02f8159026d0f3e2e783cea097158482551458dda1e7a8a1c6f30159201e41288070cc145061888308a27f158422c513d8c5a0aca89dc329138944e632282aea19f005405690cf0da51cfe3e5873e84af023c12b513780d2075425d814a8ee720343b951358c82413a3bfc75f0efd44ce32082b2a2631bd4056504b815a116482586f2a25f44641aa50d38412434a896c50b08ee148427a50c580d64312895c285068544a68889127847a449639b8816a22319c48885123853e0d52890c3290699447e4198753904a1d4a88ec7070e49446e07382aaa1db022c07390eca233204c3b246dd8dba1e9288bc28304651a7634e91158d6a204441288228e6f1ffc39b469f8ce211c4286869e8dc71b8c3d750c585064312889c46b0acd444633c869ca21f20cc3dec8250f7942ee153834c8ea31d4441890ba9027205440946fb8df602b23d4c8250f5144361a686e78dce1d42885c45f0c8d1afe33f85290d7d44260e78346a20f0ae4198831ca20b039486a482f906220bc85a51038862032a874c0e321d1432605980b92191440603481d305e2052287fc0eb03e11cee05690cf0e7543f6025807ea1f7080c116472b901a1caa376c80d0dd943e603080ad21b204f287bc8310ea143d6079857103f143ce0638346a073198435a9039100943c635f90ef8d6a40e441750ed80a2025a875c81f0e7543a60458047012d439e3bf86dd815a1b7437e46f78dee02b2872c359015a0eb437b8779901a1de2871c35d09520ec2870c04b20a1437e04890dd8856032a86dd0d90159435e86b80ac8e0f203438350d98e0e203437b50d78df241dc09a50d581164322381c81d0e05434e147806b05de08ca38bc7f30e2d43460dc813480f3019c03c4715903e1c5212bc20b04ad1dd640e8774a19f207c37a4193811a064a396c0b305551c2638487f30e59432e381881d0dd11c0640f8700a0d7023c865472f812241aa36cc6d90e5d1f9e41287e6a19b1cbc05686d90df5432e1458252832f02340838196a193013c04b50c7816602d41a350c5841208ca861c8370ffb18dc370c6e10ff9430633c86bd2047408c34d50bf809a411a812c08d032d0d0633c9024867f0d04062833ea11b031c1a1474f8c2a1b22372c44d21190856372874e8427084c10a866e8d3f12543d7869f0dc71b8c40c50bd8a2e078c2b350bb8ec20d3a85cc143061542de0c381aaa16b19e4853509ba1361d4236fc8130dbe1d941a650b38ed20d3a858c2a71e8142be10780328dcf1b9c3b050ad80a20892855c6810d7d42a63b0874990621d22853c6a70d7d429609882e490132024330471d8e3a1eae40a87aa8f771eec4188718a1471a1436450a19ab2351418c8d048e231b8c388509f8f861f5c3ac509d90621eea84dc831101d426607882aaa12f1b7c3a682e48f6720c43d950958516093a849c28904a142461c8840aa11f0f5c205508d8d36422e2b2846b902620543e9446388c602dc23550898cea11bc2495087803600bc1cd50858416093a841c4cb09860442840c06701da01e203fc06700fd15561b58554a0ff0244219836b07cd41f605b80c703e541ee0368693076d41e63bd90778fe61c2283ac5a30b5a19ba839c0bd018600ca838c6730b2e41be35a87dd102a209a107c20d041e19ba836c06d08660eda835c43507cd41a6352817d09d5419e21e80caa0cb04142465063885e41860e58552a0bf105c22b505d81d6071c0b381f280f703ac033817b00f5416e0b984ea8f8b20743e2505982c603fc09441fb816202fc0fb41f583f602cc0fa50578ade41562178468a0a703140fb407d80ce03b403e505180ce01f2827c0f1056541362298775209720743cd4555812210cc1ef45518aaa031c2a85049885a11a2823c06701de01f2822c42d076d410e35a834d104620943b1504184460884019503f8a1e1aac1e485ed207b13cc81dc6b50f7640e64188820a06f0a3412950358422093a2eac6ab0bda0f242ea50338ce21a742c8903190221f6e41287daa05f098c816c6b50e8a1ffc414502b8d56143c1e484f8a053142c27a50278ce219e435385bf0bfa409634e86bd2047203c810c831105d407e338867b0d3d064608781908d4319c4350501d8ce219f434f501b88fe120401950198bea0a9431e50178d5a0ae4192831aa02b142c355852108ee13ca809c5f30a2a0fea808c2a50bea098a34dc6710d35403e223844d1771) (ReplayFast.packedGroup 6 0x4a1e28f8504a50b1eac3aa52838af6177a940c3d70a0549fe059818ea4fb206434d527b8f56125293cc28b068549de408869aa4eb1f443e987a910261254329869aa4e711f42815271839e063a92ac50d24a949be30d80caa4db19ec34d926ba2320d3a934c1d90ae51e663cc874704cd499e1ba840aa4cb073c9134719a1ee1c62931c6b50c9e1a6a930c8130fd1497e0f481aca25b44b492ed2590f7d496e3aa925990261a6a92bc5770bad495623884f8a2130a2c88452538d1e1b3a928c08b01ca032a927c363076d3b8e0298098866f0c6419b4ead9d5a06e47714eada49e3ab40e08f20a49f06fc0dd81c31d5d3b8e0de81bb1dc549360e580f322d9492e03084a9104641e409e52498b02177a199c27106921bec3ae8332a48f00ec1dd9245875a490e8b38076a4830a149064047808e026291fc08d0a8614f4065923d8042409291dc1cd09fb041c0c7419189fa064291cc10d031d48de0769235809a4142919c1bf05be04d2918c59d073948be241853b0a0548b625d8150a4570404914c1c5031d489e0c78193021e140a912c0f123a1488e0768080a44303d4159518f8b12463a90fc6b70ab5486e0e4921aa43b054c90dc0f103e1486606281f08c87190c15952178d221b1a90ac0f103e20314155436f86de0db4337473b810e09dc39d86fd00261dfc1d5473b810e09dc18c873aa427454c1cd52118c321b1a907c47109e51cb6062872ca41b03d489c520b88361f5a904c363097e4112903c0e721a9481603481d30195480e34785410d9547460e391d08c47188c3635201802e025a8ffc01b00f146fe0e98285237d47f630885e2a3f7012482851f9850e44ca8bac06922e947de1429098a3eb032423251f38c8a11a28f8c1d7067947be14281d722dd419e0eb9066a3db18ac8f5c5810bc947a61ac83aaa3cf0a14155519583a601a48ca51e5a2a60e7a8f1c5190d690c0e18182fd0cdd419e1499066a3c315ec2f251df88720eda8eec59b0cdd476e024807ea3b342743e78564a3af012c0bf807ea3ab0b1c33751d3885a11928e8c16903e1473e87b8820a39b014418651cb86c6472625b83b6a38f00c41ce51c5841e08928e1c6a509cd4706254813ca2971f5c8a546098f9618228dfc2f1067946c68d8833ca37b1b1419f51bb8a3a45928dcc4c720e946de0258078a36b1b141a151b3867e0cf434791b185261b1a8d7c359075946b634786c6a35703fc0a451a98ed61ad28d3c79b08a5469636282930689468e8378594a34316741cf519fa13a13ca8cec0e9081202628bcc59d22d70d8c1cf51658d6a45563b5834ea2a70da41b3866ea29f06f43eb5147839207c28a1c68f227f15043635107809201e287dc8270faa1592878c0f308c9438e3cb8826a1830564868430d81d2025a182c3050cce0c32855c0e503e102b607080aca0531a9c878501381c245aa418c41f22c920b606d91549057106c89f43cf81120f3a414c27b22a5209603290fa9047108487143418d4e0d0240fc1b322f120760d99146902b10648a7480d8d5a441a404c6a721811ffe35390aa80ef017c03b45d78d52175a2e9c6a90ba5174635485d089ef1aac27b44f38d5613ca2c9c6730b2516563398594831b02140c643ad80ca0eb21e6c08907990eae03283aa876301941d843af80ca0eba116c063045904f6030813c826f018409b413980c204e209dc061027504d60308134879702241e547f78892404a24bc675092d126633a8498892b19d424a424d810e093235dc6a70d750c6e356831a89f31aac27c44f58d5613d23fac6ab20510c863568320863f1ab418f431d8d5a0c72249c67509251af635386bc8b2f19cc2cb458f8ce6163a2c8c6730b211fce40a88088f6f20543db474d902a1d3239ac8150e691c3e40a870e8fbb20543ee47ed904a208a3c8c8250f211d0641287408e37209438d46d5901a1b523ebc81d22851b4640e86d08f0b20743f6476d903a1e123b5c76d0ed51d6e3b6875a8e8f1db43a347398eda1ce2390c76d0e411c4e3b687128fab1f5c3ea47c38fae1f0a3dcc7d70f711ebe3eb87ae8f2f1f5c3cb47838fae1e0a38fc7d70e3d1fae3ff87ea8f2b1ffc3ca47818ffe1e023efc7ff0fbd1b6e41886da8fcb20c43f2475f8ebe1fda3e6c75f0f991e963af87a48f971f2c3fa47c98fe61f22393c7f30e4d1b4e40f86d28ee3207c3b846b5905a1ad2413c82b0d69208e41186b49043208435a480b90521ad2402c8270d69198640586608db7201433040158db6005236bc6d700291b5636a80148da71b4c00a46d18da20052868c0fb00c243428cdc0e3008e01e288bc06b222d44b6355912c8d7f1a9c35f5093811e424a84ac08f212942160479084a08b01b4822505781e6415a1efc09107bd0276045809c846701ac11943e181220f821f2c09107c9093e047824e84a3023c1284253811e094a81ac08f206909560478254829301a40a4414f80d2053a0a8c06902a1020603380808133022c04c409b8116026a0a6c0690299052e034814a832302340c8418f811a063a0cac08d03290ede03683b6a0db0dac836407d809601f28ccc0ef21c1465e026807aa32b0a4c881519380d2071c0b48148a3231a9418b518f8b0e00ca3a2c7ff0e8946360e381f0812f022c04b506382da01fa379c56f20c502b6056841b0ac21bcc40e87230f36)) (q (ReplayFast.packedGroup 6 0x45629cdc40727330d941ef53938d221b229c6c27301a61bda9c4c21304654d561e686070f961e32986c4f1031949a60dc80fb027944fe03081c10df52a5e242891d86e619ba0b1c1630295246e13a822c910b06fc09e4883872e01542cf4759a4d61a821f8c67d0ca619c454b920322861504191829307e2133c4428883139a296454586270c3a0cec0658abb14da246c53e84610ae607640f7894f0a361d6248dc6530c9e14642f693548eb304541a784950eaf1eac3b243f1952e480c33e914324d24e2419d913f0eae0c8c32a86530c9e19c4313861d186a061c18e87550eb21d6c3d587c30d6a13e41e3920322860a4c48d891d0196150432984cf17de0fc45e284610ae6494420743f187e2124a934c757152e480c1919392a27f1d5c54b92030646150432a864f0ce24acc0c1831d0ea61d8c9868a97228644fc93453898c3a28f2934c61d164d44fe54b92030a824acc0e783230cee49a489f4757952e480c19185410cf619f432a86510d66133c9c884ed2566060c18e87570ea61fac3b1938d271249a69cc9269069d4e6654b8677266e120c2a092b3228648bc21b9203039e0a4c9cc84cd00da0dac30e80cb08c20f829ccca97228610dc90182930cee0bf490284610cde10dc2ec837307c14e46288851b17ad2a5e33d86772722300429e86cb0d8e0c8c2fe861d152e305c9c986b3264a11f428d8bcea64b195432885050a06060c1e3831d264a17429c9c6550c9e19c498653918cf6195433b86530ca24e4c9c88a96a72b160432a8653249217841e3824509e6427c18d5391a72a1b1c2fe861d27214e5e40587eb0ba14e56191851f030e0c743ac87c30a2213d29c9c67b0ca219dc32a86c90bfa18749c88a968f831fac3e05391982e061c993538f83060c729c6cb03228617f430e8b2714b24e2e12385d2a713450c2fe8a290c3a48bc51e83c70ba11eee40887db0b1d06b627a87bb03594e1e30a93858d1a1b1a9c1c47b27031a5c337537b8bee4dea9bfc37d26fb15dc2c7537b86f6163a9bcc37d25414ab62bd91e1255a177a9bbc3d708214dd61fd87970fc1438e2fd809510161e5420047f78a2a438c3fb43a180360e829b9c5f9043e0a7c134537186560d3a9b7c053013947ae048808f23d53fd67f78d6507763fd29b6cd331f3e0eec7d0536b9f263e8c2e78fa8a6d31f743fd53679d9e3e5c16f8fc8a6cb19c428b869ca6c71e9c3d984aea6c3146c08a92b4a6bf0c8c3a7c68d0e9d4d7619186c89bdf09846f7535b843e165a998c5ed26614d6622386349b634d646d883eb1b594d661f683f31dd14d5e31f8468a1f7112487d535586f24a929a9d2cf0acd4d466dd825f1e054d2e048808f23c2022c015801926954d3e3d78492a69b17f435e4e2d9c7e38b40cd8d94a6970e7c20848dd8a3a144446e534988464d1e30587cb0df54d1671c819b1b194d0e338833106814d0612f82591bf54cfe6ee825b1ef14cf6048808b08be103a99dc6710d394ce62bb8590a66f0244046853d0a0d4cd61e484f2a66711c424a532f8122023499750a58d064292998c577048e0f242eb532f88fa1422996c5a10cdd4cae40593298dc218d2993c5ef048e0c842e993258fd61d5a3fec7fd10154c8e40587df0b1d43be87786bc8c73202c3708638a643024404791fca63f17bc2fa891ca6231ab49864dbd9b9a36f2720c67d263d37369888e41033e373284bc7530e953bee84b88349b7b36f477d4215842a0b9298fc2e50d36085610a881aa39f061c8e7831ca63b11a4207531b8dc612526e1c1a30332370a98cc6e1101549ee93d8804a54b4a9424953178ce21a6c40893158fb61fb432b8590a627206c34d4e2f82e205226dece2f034636f2988c1990336365a987c6510cb612b2986c5ef048e208487b831aa617085c10c866ea613021c13686faa60f15b42ac46d180c607fc368530588460d741d8530381f64362980d2b307cd4bfe04484210fad4bf606980dd196d4bee2e58250a5f303c497bc1c901954bd632282aca5e703c4978c1cb01954bbe1409084a5db3d347e68fe525d7072496352e9805e4ae480d8128a5cf03ac8db52e58a1a410a417c82f101d4b8e818869aa5c315dc2ca48e180b24792451d2e111460df447052e186fe0de445e52df87da0fac6cc52d3a5a60c5a88ac671222a407296ec2a520854b6e31b92d98dc2205a969c68925a5490e92183aaa21f443c27a52d781e603946cf4e6984de09cc73445b3896e16cc36352d589e20f2a969c1c9067a44fc05a81f8a5a30a3c19e52cf8faa209a966c0db082e4362965c28f04654b2607c80fb1b114b1e142833ca58b043481252c383920cf2960c6d30dd54afe05a833ca1b3018486c52bd80b200ca89fc33d067e0a4c89f52bb8a820cfa95cc583256f1a543374e279c4e12dc71150db8366436c09d42b5839e0a2c19e42ad856a02d415652b588de1252959c4830a094ac62ff86bca55f1c6c3e852ad851a42121d1c7dd0fd10e661cc801f07454aae40586e10c794aa60748098a54f014c203836507354a963d78826a5470f5c91752a18f521f6c2c7865b09254a7e23e84a2a52719e42bd83d70a064a4c2ef529d88fa4a6e1c884a2a533050c94bc69709994a5634b8308a52717f428f86baa523202c3f585d6a51f0aec16c528d8722167a945c101031d4a2634b81430611) (q (ReplayFast.packedGroup 6 0x33fc9e593f11dca35ee0ac8f5a99ff158c0a9884908e602fc05880691af607cc67f4d7b82b605647134cff80da01a475b81571c89158e42483bf08e601b40358025002e008c2b18cff09a635ec1cf8fad046e08947c54d7b9af60efc036806b200e3eb425c84b1046e3e2c2cd91d49af701b4035817d1af63cd4731806d00d602fc0108199031e3c1a6bdc59d018202c4036823704720aac7bd4cff877e1114226866110ce21543508811101e1f6c8108cff10c213ac6b9c47b253533fe4328cff0bfa18544358d698cf21aea684c2370b2533fe036806b0d2616fc2ba85810b1e17ac431492387ae177a2b1c849077e11cc220844f089a19840bb886710ca1a84408880f10321ea481087d50ac6241628b85668ac720f408984a5087e0304058806d00d601a402e85630932215c25090071dca3eb44798fff216a21ac36282ab0c8d23ce16f827b21b52126226847300ce01b46be88f300d634e40348cfb0882113c06180bf00ba21240a9817702fa338c68b80f90366241425285590d6e248c86b86fd05be1d7c6b486c50c1635fa491c06b00da019c69c827d04f635fc3628d68920b019c036806919f606cc07c806b1a72030405f90d904fa09ec6bf91b51ad123ce033806d011202146bd8d09113b13fc91e484980da11cc03380bf016221240f98d169093019c239806d00d233ec0d9866109d21294275806b1a721104227884905a6338c07c8155258209f41378d7f0c82353a424c1e327b511ce220844f089a19841de83b91ae624843508811101e20643d490210faa227447985132112126424985670ca611d42398471120a21240aa93f710c9212647e884900d601a4033805d19fe33c42a38923214e06d413d90e707614fde0a981b3026e4fd638688e38efe0ec244ec89d088a11346b988e30cc20ee41de93f709a605dc9fa80c3017e019c6bb93f9894611f42a953f7889a35cc9ed8661124242f635088190faa42f29fac3910b914fc60bb84a109d54fa60be81f88deb0d7437a83ca9af3126c2714d7387720ef42208445089e113433080c3017e019c01093e91ab635dc6b993f50aa6155c25293f10d6e019c0348cf900d634dc02e8085037220a46b386c51af209f49a353f588fa4c0e16984a29ae7019c1dc8069077a33e427584e320d2054c0bb84a51a2a4f8c0d980f9026e1c143c3930309da066468384ff1ae64fce1ae83caa607019c0348cf9036601ac69b80c3017e00842ab930327e340946835303810a20a49818d6704fa1b146bc53ef83724c0a9f4d3e9004a005c9f6c5c1073d48f605f923ca7d7030405f8344a7d30ef405f80b103ee128405f80b100ce008400b8097031e4f029f3c2df21ad4f069db8cd51962066c66953b7a76e32dc0cf8d00a76f068c0cc8cb4913b0ee41de844500ce356c250884300ce01a467a8cdd01f201ac6998441089e1134330805d27824edc490889d10ca1a840c0881b03b21dac1a781bf05be09ec86b53b7a78201ac0338d331aca4eda9e0c0bf0162054c0fc93d4a76f019c0348cf519ba03e405f80b1276e129426992c103f206cc68853b780ce01a427481fb0301210e03380830112210c66084071abd4b0686c884509a620f26b2c27d04de35943208d488cc302fc058806727561a9433092c109be07e49db83bd0772356c25093d50b8a4f6a9dbc4df0d4a01b40358fa127724f6c2e393a7275d4b0606080b100da01ac0338025002e4b046ae8fa127be0e7c2e382b327594b0606080b100d6019c0128017077a0ee46998d5b073e171c2ce82b3276d46969ef8d5c913b2244226889c8cc317143304841a58201da330c84127b221b442884d911621a0c26f88a908de19d445c86a511124f9c35180c1017e02c4036806b00d20acc46282a71f2e3b3c7e88c9d05ba0b7c3308fc90aea46942df4841a7b202fc058815303f21a949d5806d00d601a4033805d10824f044368f4d1e62344475a8f5108320b7c06d812d02623d248d28f5304fa439c1d753e78a2601a403387af0faa4ad42b3811303b206029f2c03b00ee0e143b886eaa6b717e49ad53e380da4f8c1de83bf1d294f8e036806719c3338c1dc8ce0a7ab01a403393d4a7c30df46ad53df877a0efc7f453dd8be24d4a9edc85d089a21929ecc68b06264ec2923c2a706a93e6e1ac92469f3301b403580671a723db67b6823b1f313dbe03580671a7a3dbc11d8f9aa7ab4f449ea8cdd00d2019c9ebc15519e94f5603493d100ce34429e9c021002e04a29e8d3d102b2056c70f53d19c7e055c75a53cf845a1c2409e53cd80d2019c67f8d1d02aa33a29e5c0bf016207e29e4c0c1017e01ac034834306094f1e19587ff278b0d349e1c76b10754f0645c885103d622229dfc15902b638929d5c6a527554ef619190a28c8703040588642a77701d468853b980da01a40338edb1aba05647a653b79a4e4ed611a8d48a75301ac0338d3327523e5a9d9c239046e3dda9d8c06b00d20aec18553ab818602c49d585c508d2019c6b080c1016208e41598fcea75f01b40338d5d046e3e129d6c06d00ce357411c8fcca757030c058806b00ce3e9469984690c8a171c7cb93a7275308ec7b553a7802e008c1125357818602c49ab53a58dde1dec1de83ab000a01da854d0a9069d4e8e026807ea743105c1f583cb07064e7e3b98788a73b16042f35159851e) (ReplayFast.packedGroup 6 0xeec1de8e5486bf01d442e4341840e0eec1de806b00d20d041af856b1d16399474b86a50ada391c06b93bf0db613748d046db990a321c0358e651d1601a4712805d10b220f443384a709560ea434d880f040a0d8413e827b1d523a4440493b886bf01ac7538e671d3215c4724891708061b6c71b923d0a06126c1af4917818602c4012801708ce24062e0839c8db710240cd8da0868301ac26783411cce3a641afcfbf046e395a1a0c4cf00d615ac73291a11d2d081e103834109aa19821a0ce6900ce33a4103834109ae24444238153094a31a40358cd900d233446338cdd018202fc02e859306be339c20c84d320d233540d980df11e6436c16e8cdf05b633ac362834686bf054c2528067281a39b21a0c4a500ce01ac66c806919a212c425c83410a8214ec2b6856b19aa339c0d980df0832164c91e8cd3010a03ec41490f919be0b6c9f5434180ce337448890e719ce106436d835f108e0d021afc0bf0162019c06f835e8db701a40338cd1017e02c40d9835f83f233521a0c0670b2631a40358cd900d23344633805d05ba0d7c67582b72659081e0338ce9120233fc033806b19b201a46688cdd018601742b68cd5036615ac67393e308320ee406f86a50682129c25582070b260d840418089010a32c46728cd309fe4e6a2c9c06700d6336406080b104fa09bc675913319b50d860d986fb0db20d82103c06719ba1a94634806b19b2319c0ff8207040a335c3ec880f0b3a164c34d891686c308b416d8316840b081c10286da8683019c634806b19b201a46688c6700ba211447f82dd068209ec16f86f721f21de400883b08683019c6758c6706810d7e37b8779076200441b0835f21f20b848bd42dd84fa1bdc3bc83b100220d841af90f905c20b748bdc69b0db6203a480c06719ba2404736c17d19a92406033806b19b233a40348cd100da01740128017036639b42b584dd19ce4f8c20c80df073e3efc2cc8cd703fe2404675827d0b7e1a3434a93eb19be0b7c41f917a9203019c2b58ce727c613740128017073e166466e80c30182008401185c12822123427d853d049e47b21a0ccdf06821b1448054118b4e503e162866e9cdb01a40338cd1036631a40358cd919d2319c73480c3017e01b402e8661108e23ec2ac85531222138c25384ab075211f4251868d1cda339c06f869b10221f6c9ff866f0b7e0adc362880719be081c13d82df22f54ffe1ba85750b321604485890d0bd6163a736c6b700d2019c66881b300d6336406180b100ba11a4232862d0c2a100c2048ceb19ca32c413e80d1269139a606180bf016201b4035806900ce01742ae85631cda19849ff8ce719c633746688ce908d211941f490e702fa33540d9940f09c6154c276847d0946100c2048ce51962022420f835d0796034432293570f1e336c73486fca81f054c0338ce70aba1294a06c06900ce33440d980c3016211a4035806d19c60174322935719b633ac73480dd084e502c1d8800d00224362a05c77b0ef241dc37b8009026d439e06180b108ca11a4033806b00d233440368ce300ba13ac27484a508f63a242518cd5080610240d98ce51962022420f80d10c8a4d5c66d8ceb1cd2439c98253ff8aba0b4c73693ff00ce0b5c69354098aee17ac2c854078d42219aa02c06b00ce34cc9f88d36a807030405882aaa7ff030c0588e6d27fe11a43229402a76b01ac03393b4a80701ac03382d3276b4ed469954018d420f143c1c78310314ffe033856327fb0b4c6b053fb8b924fde2bc859ea7b713fc81253ad8f0e1ca2736ce6d05a64eb29dcc6c510d54eb62b180c3016201b49d68e9d08d201b474e86451cf601ac11c8e62a75b158c1dd8e591cab3a5c9d693b9274e39529dcc06b046e39929d6c06b1cca167475b51a19f7e3ade11b8e549cb3030c058846508d24d5c72c806b1cc23a363228e7d847239e272cc3e90c8a18b420184091cfa3962744c17d279539660358e5b1b1e01ac0608023049e096c72c4e7d9cfa08e47404e7d9d1208e473e4e8984fa109c060802306ba4d542e585cf04a208e47354e6d8ac6030c06080b100da01ac0118eb71d163a1c72e846908ca0eec31683e91d0a100c9ab8e891d1a107c1ae827d26aa172c2e782511cd93ade75b817327953ade33080691d6e054c9dc83bb09d612847ffced902b23d2a75bc5630cc23adc8d088670d4220643ea85170ac93ade33084e30942030c058806d0ac64ea4234806b0c8a3adc1dd8ffea7533fc494dc3bb1fd546862b1806b09a63cd41dd91a11f4a3fac900cfbf23ab08dc7c351a18776030c058806b08d219147da8fbf1fff3e7c7efc2391f953efe012801723413ed69d993a89e6b030c058806d1fe23c1e2348eb780da01ac7d086452759384e05f928a8ac7158c036847300ce357470993de9c4f3efc12d8fcc9c27019c0368d5d00d63e8411b8f85109316749d3456388e62124169856327c601ac0368e63002e008c11b8e531b8316741124d7d816248022b1c473109235f40be806d0ac63d8c0d18e1300d601b47da80c10472446c7ef45638ac611cc6be817d087e030c05f85531b8202fc058806d0042005c04c8dd1831e35fa6e0c0b1002e025c036840f09fe35fe6bf8eff033e37426bfc1a3033237023ddc6a10aee17ac3dd4d7d8ac633fe33084e88ac721241df84730cc201b4034856302a6)))) (q (q (ReplayFast.packedGroup 6 0x2c403686db19d23a74056855d0ac24fa472240ad80da019c6718e1f0d4a01a471181c10836036c0358e6300ba009400b80ad1c261bf43d28e49073a0fa422b8e378c5a1722056c06d00ce338c0358e63004a005c7198e451ca601b40338ce300d6398c28f83e9015a366c203850308fa38da056c06d00d2388c0338ce302b2387c0e0841b01b6017404186fd0f4a02b422b8e7b0c5a23c2719c0bf016205f40f84e1f80d601b4731826f04fa39ec750864111e1384e061806d010602246cd939b1d3533a665688e898eb091c80b4c738dc61a82634c06d00d219a433184cc8db723a410386db195a01b42b880bf0042005c7228c692552063c6744c6980da147c05f84030812366c0cd92271c651b6e36d88e898cf1e0c1e046db995a1b6a474c0c3016201b4012801718d2319c1cd840911d23a1c7028f0700da15c47a68e1303363c5a474cc69004a005c633839b0806019c103851f00d223a466e8cf51abe12a463993d31c26135c682850709e223e2639c067018602c42348fbf0c8a4ed469348e998e631a463382070a3e01ac0348fbf18ea23a42548ec5046e3afa63ac0c3016211a43228fb491d3009400b839b08060dd49e98e1309ae138428388e911fe23e473386a098e7319c0358e5d1f7e08dc7284c6798d2019c10380c3016201b40358069094233747438e1f1cba12a46398e3f0ae211a43228c6698e701ac72e80691c3e019c66e80c3016207640ac818110b208e426791f31ce931a6036806718d2128466e8e87077a3a2a634c06700d631a47488d6098d3081c63480670a3e0ef466e8e571a22037c2b0857300ce395c688806919ea12a40e08025002e0e6c1f4884318ea31cc0358d33084a017447d93d31c26054c26c8d0511e6244407d82dd026e202438687cd0a7131a60368c691fe1395e0b98e5698d3019c0368c691ab939a61698e629203009400b845f120134be2b084a911f5342606080bf0679235e14a82391f3120be4179110912301ac033826f04da34ba1afc0c100ce008c127835f1972096465e435f84b60984691420786be081c033889111ae15ac1698d6291af224410380671a12235c6c28d63077205dc72b8d7691e3030405882b291af081c1af88911a1239a406080b100d6019c2b688d7077223c40bb84dd1a66344474f826f0556352274fc3b900ce356c012801707360fa4421806b1a663efc69380df00d233d40d98419018202c402e87d70f36115c316823505663522478c06705a6395c6ad48d7840e224403393fc9147228c46b837b11e13a6628693329cdb133c9e94e558bb60942684c89100ce01b46848d5c91230d7c103806d00d622441ba83bf077639549d48fb3046e0b547c74e5580da15ac1698ff291230d7c103806d00d622442b58e6d02ee137472a8c691d2348047d24c6980da01ac1de8c689cdb0d7c10388910ad601b46848e571cab4f7c7f54e099e9e0ef47a64caf9eb60ef47ae4891912232bc1de8e091caa395e25093d29cab05dc0b98f509c1340242b88f5e995f01b48038ff3195b1284736489180da008400b8891200e39547f9489181ae2244035806900ba0ef472b8e09099e137426d84a110b220f44338eeb195a32bc7f68fb1075219ec253869b101e08141b0827b04de40049208fda9c1338247f68e6d82ee4f4a704c025002e0e6c20493d302ee384c78e819b1c11395e010801720123fec72ac4a102ee04a2448c021002e054c4488d7b894204a2448c06d00d222441de90071dca15b46bd489191224024774856d02b23d72448c56b0ae23bac0ac8f5e86bf224473486611222211c10380c3016201b4035806900ce0174012801706be39541ba93f1094250146b18cf509c6416c275839f094a1a4c68881530b821664234890f0b7e358422885fd083223cc6ac88090d8a245272ace69040e22441af80c3016201ac0338d091a66356c1dc8d6108d219142e08d49046a4e9c6934d0985a6081a1afc3bd0cc2030c058806b004a005c1af93f109420e7c7df85c108d247547d2435f87760ef406180b100da342423493a902ee0d7a684c06d00d601d442e817727523e7c486c6451fbd242e1ba806d00d6204440b87db0f024ffc1e285bf0cde185430e82b7121e243440384470aee237c1c8890a9123081c68488910cc201b403384eb02ee35749ef8f34912322441038e69024a0d7a448c2071cd201b40338d5d02ee217403680671d12345c0f088909a13081c250866100da01ac9f88c699f423efc9d7420780da01ac0338025002e081c7318ce318d23a749f18e531caa081c036806719c639a41af8e69040e01b40338ce318d23a7474386a51caa24441df93e300d6398c72b84d3072223ec684890a9caf01b40338ce327c601ac71b8e629cab081c036806719c631a474e83bf27c601ac7318e551cae137471bcfbf1c6d395e033806d19c601a47118e9f0ada39140ac8e870d4a01ac73188671cae139c42b85410a7621ac42d91111ccf143440887a90931395e267839110b22184684c67b0d36204440787db0f664c3c6844e5580da019c67193e300d6398c01280171ca70e74724c59d1c6f08dc7294c6980da081c74f856b18d133a60368cd39c6639140cd8d9a98d3081c36dc06700da338c0358e63018602c42348645068308e473d4207840e0eec1a08e590db5319e11c8e748db7) (q (ReplayFast.packedGroup 6 0x4eac37984e308fa23f42844e5180e2019c6688d5d198215c40d18d109c97030c0588025002e11941cd84cf0ae23926033806919a233d43c180710226060442c84a90ad6358a668c783077a01b40358017004633449d48fa5046e37047c34cd18f060eec06080b100d633447cf823922723f2a668c35f10923ed246bc4a910b120fe0e084a9026d1e0e05f80b100da1e0c66888d7107e4f7c7f8857103ed38962b881fa907f01c4034806d11ae3b6c07c878302ae01ac7d08037107e1bfc11b8dd11f0920fe46b878300e201a40368edb02ae03e46688e251fe2036c724856d1fe6070420d883f06460764381813505b64bb4036806b04723e82724c1fb19a120fe034806d1db601ac7d0805d060a3f9413d82df107e435a712c0c3016215c47834e138162005c04c4dd19f7e123c08c4d5d802e4672697c5711d1132b62ae8cac9a2f068c0384cfd895a1ee493e48d78f060b44a0188d699d71c1c07c881f04521b5246bc8d700da3e64674c2371ef5334603880bf00da00846be8dd0995b15842b14c85810e080c36948fd817e00840c7478391fa1e0c639c0bf016207c247ec06700da35740be878380e2019c0368d1700da019c0d18c7285ab09bc36e42078cd2128a056c783078501c60368067040e01c405682d511fa32b4642806900ce1a9474482d319a23354254940d02a6339627584e919c711ec2514cad81860b5405888fd08d202b4038820700da01ac034806700ba35746998cf51ab610940e084a906b219146a483b10efe32a465648fd815a01c4036806711fa35746ad83b91ac123f603880ad11f93366036806719af345468d83b91a2d331e1dc8d3c88eb332c1dc8cc4868335341dc8d5285ab02b4038834108ea019c47e857105aa343c1afc64511e10b5603388fd0ae2335416a8d7d06bd23f616988fc9953020c13780d30df911d61a080ad00e201b40338d5d1ab634441dc85711ac10d061a080ad00e2081c0368067036e11d46ae8d5b084a0d646438ca9195b35f46604ca980ce0174010808301a21bf413d8d590336329e9388d04990f019c0368d5d00d233d4254842511c532161698ce298e735f4663447580e202b423a8206924301a40338cf9121b0ee467e48fd80ce4f8c67348e9a5b218d223ac2d10a3e07642b980170d4a11d4954884588be4fea23ac1d90ae603041af920d00ce0b4c66d4341815a01ac0338d3305a63362056c06d00d602b41a08e691f410d06056806d08ea0d0474382d7275d0d06060806d05a648341a0447588ea0efc056806d1fe20b4c74e45938d26133223ac06d00e202b47f482d31d290b7640b86a0815b01d405683bd0776081c03880c3016201b403588e90b264ea47cf82dd121a11a216ec06b1f3e32a465384a90382109402e845f0ae211d47a584d709c2035c47e8845047223fc16e86a125b218ea2c9c071077601ac2c981771cc2500c73e4593840e01c41dd83bd015a23a425488590b26248422f8e6d1d2d24861698e591d2d164e103807107760ef447484a9084a030c058847508d23a5c03883bb040e23a4254851f0b26216223ac8590382157426a84cf10ce215c35088110f52125c23a8471026e240629a87cd0e19164e03680690d26133424e86a50b2631cc43348e980d23b641698e208b2705dc2738857059231a4349849708da19ba056c07107760ef405682d3077a0eec03880c3016201b403593a91f3e243423340ad818602c40358e971cc23a342334071804a005c2c9839b09420e7405688e9040e030c058806900ce167403884dd09a605f4232890119a233546978ce6920301ac1de8eb71cc901c647486a5004a005c2c9839b09420e7410380ad084a030c058806b00d201744908901077a17042338e251cca321c64281c10952236c42288ff10b223f435080710be6205c16e9328920323a4352892109d2005c012859300ce0e6c25080ad040e147c0348cd1095232b44808ce90ae532b646d80c30162019c23388fd088e339a490c2070a3e01b40348025002e164c1cd849b099a1a5c8c888e88b2723a465685928db701ac0338d3d01be34322c9c207015a23a42c986db19d612a41ba80670d4a339467383c508be1e0440b86a1124223fc70984cf1f7e335a672c8e90b26339436d4e1f9b1e386e11c8d9299cb1a94a018ce508be17242ce8e1b00d608e411d8e4a9c3701ac72d82371c9d33966728e7e99d703040348e2519d6483470e4ceb80d2019c668806b0472386a36dc59300ce02b41ba820700d21b6c2548cd11cb2389236dc593040e02b41ba806b0db639647329403047239fa672c06b0472399236dc067084a01a46738cd11c3e100c20481c119ca32c406180b108d2019c02e93570c8a33ac66d93050ef24e322c9c207015a10944748067077a1b6c1c885930aba15848348cd48b27019c70f859d19ae164c0348cd103820fa406080b100ba384c36e80e10556336a36ec6dd08ad387e04180891962101c6724e138c5a019c0358cd9046a23c466d46db815a0ef447480670d4a081c0348cd109520fa42128025002e0e7c36d8e3700ce164c352806919a20704061805d19d2335406f84570f361f1497f87d70a6a339404184ed273632c2674c1d902fa3a24267885911fe0584389881b0d411b6e47480ad00ce0ef410380bf016215742b093e919a902b64748207017e) (ReplayFast.packedGroup 6 0x11949ab84051a0e48f468484ff06860bcc36346c381f2019c02e86c306b233ac05580a9014a109c2128cc71aa2355465a8d1f1a9634726aac0671aae352c6aa4d5180ce35c46b78d4b8ad64d5a65ac0c3017e02c40338021069207b42ae81a30332063c232840519691b0e07c80c3016201ac033805d1a6e34546a68d6704de06cc06e8349198e07b42ae81a30d8611926a2c78304520d0423a940303f605f40a9807101f201ac033805d1a8a354420f835d19d634dc68a8d4d1ace09bc0d980dd27cd33ae07c806b00ce01746758d0d1a1e344c13781bf05be435c6be92fc99d703e4035806700ba06cc6758d4b1a620b7c13d90d701a2357e6be8cbe99d706cc02180f90226030c05f806b00ce017406e8ceb1a6a1a941a482711a8e331c25284a903da34fc2ae93f909c533ae06e81b300ba09bc67586f69aa301ac033805d1a3234ec6a88d6b03660374137834905be331c0f690d70aba109c9ab8d829a8b35140fd4d478366037486c4d4586223422683c067276d1b4e0e084a901ba09bc86c44758106021c0608067004635f41278cbc868308a43c180670682020c23a43418f0608a4662806728060d0413781fb02fa336406e81b302a601c407c805d0752341c033805d1aea0d6402186d303fe0b4469643a98e0a0ea48984d078f0608a4662806728060d040fd817d19b2054c03880f900420ee46568d450692359c0cc92711a0d351613780dd0366019c02e802303da1c946638707010e48cc6a390951acd11d66be8474998f1c9439187070fae0ea61d48136998b01ac0338cc71a6d08a666282290f060eec0fd817d00d6351479988491e4e0d7c11d8f2e9a8b500c66281fb1a8a05f411c8d5e9acb030c0588025002e119426e839a9abf08dc4248f289a8b33143c183bb03f605f467fc2391e8533161148783077601c40a98cc5047233fc6be80c3016211a411c83bb1a8a19140d18dfc9a8b08e401b80f91a8a1c1438081a3046e500c6e88dd89a8b030c058846900ba08e407c881f24660b6c0d186451a1237ea67fc0c1004a005c26e8d7d19a20e6c22f81a3018202c411b82b31f7e3762668c1a3241a37f2662c2290f060eec038815319a213746be807100d633142b5807101f21e0c035805d004a005c1cd84030346379c6f4883f0e1a1dfc4114cd19afa334406180b108ca100c23481b301f201ac9ab86451aca33fc0d18de099ff01ac6af8d4519fd3596213841f1f6d357e04180891bcd35160358273034637aa67fc0d7006e01ac02e91310e02068c6e8823b1bad33460358cc583463792114c783077a0eec03881fb02fa054c0358ca7198a08a47d7940310923dba657c4ed079508a61de8239045208dc657422987760ef411486ffa80608e47ec4229877a00dc07c805d004a005c6e8859d0dfe500c1ce8703080e08e47f08089045133161dd83bd198a068c4248e0e845306cc06b803701f2207c40e822b04520e9c1d490ce998b0ef466294031edd33161de8237047232bea018f7e994f0eec1de806d00d632bc79b8849046e3cb2643c7a90925321611b8f7e91fb0a5403582391ede3efc7d7486f85b634223b4c48d0cdd1c2e11a8d528d871014662447386aa15a4170c7d50ed10ac6332866d061d07ee0fd807102264f540a98c7283f71e0c0388067002e008c668870b1ac20ee46ad81fb0082370469341fb83f61b0c0338cd100e201a467a80f90e1635843c184190772356c17081c1095211cc6a48c850e0a23f40358d33018202c402e886f1f7e349c0ff86d306ba357c2038cc101aa43646b282b090df02fc05881f71087133c26e885883f7019c668870b1ac21e0c1dc8d5b11fa02fc0588025002e0e6c0fd84dd03e11b0e66880670f061c2c6b083b91ab6020c4218cc107d2384a239c06700d233d40358d33004a005c13780e121b24b0442183e907350b8647e8cd100ce1e0c3858d610772356c035806d00d2358c2b684730cc22444170886f060a0c8c41789150d8a1b0c185866b0b7d0b86330891100ce358c0348cf500d634cc03682df05c23564417869b122a204436286c30fb64ffc2df4c8591fa334403387830e1635841dc8d5b00e201a467a80f900d634cc03692331ab220fc6b1856d08e61984488882f122a1b1436185bf0cd64ffc18587df10de205c170869a91fb3344033870b1ac21e0c20c807100d233d407c806b1a66044c06080bf016201740c08d11107a06cc06f8cad10ba23f43839233103e04dc6ac82db0952358c0cc8345247e341247ec06700d233d40d9806b1a66017401086f704f606646538d588e17019c0348cd10f0601c408988fd1ab60d64642870b0e1a41dc3e5877f19fe0604688883d1a8a15ac6438d629a8b019c0348cf503661e0c0358d33018602c4036805d08d24d5c6b286451fea352421380dd0df133fe3c180671ab60d640348cf500d634cc06180bf016201b42b8846926ae18b46b28ff5084e182c1d886b7094a12a49838d62990b38940338cd10f0601c40348cf501f2044c0c08d11036604dc25284a91c9233fa47ec07100ce01a46688cf501f21e0c6ae8cc1007a392c1f484031abe107c1ae8c850e0a39440dc88fd1a09321603580671a66030402e80230f0e32141e692fb1a893946668806700e201a467a8d5d1982392c3c1840303463444728843f01f204dc25284a91ac6))) (q (ReplayFast.packedGroup 6 0x3efc27385790b821a4c2df88650d4217f440b87810dc20f1431d823904763c9a1b0c1fb0d4a00540388783004614041a0837506c20f143c08817280d0d86038878303f600540118501068201ac653835f06c2210c2b584a91e7208e47a2436180e21e0c0fd8015004614041a086a506c114060fd86a5004600543c180711a5e212428081570a720d840ab806b0ada210c2548fb9046e3e4229cc3750182009400b839f0b82413c47e8c851edd14060fd88491a5e1a940118375002a1e0c060806d00d6019c1e28d3d1a5a1e0440b93cb0ada361425485010d2631a42df91350e15140635088fe894f1434238849286831a9407c8113018602c4035806702ae343468d8d5d06be32dc68792fd08ea13ac2328391068111d6033806b1a1a09bc041805d0aba15ac9e681c1084a12a465490f90f9a0b6c16f85391a261adc9f5445791ae19821b0c85d280e20643ea85170ad10ba616881fa85ab20442868471190d0a7681186ba804700540388025002e0ba40aa8023073a215422385c110c9008e03882e90346008a11fc15504de1402011c1fb0d4a0fa400a807105d2055441e8cad01be06cc3c18419077a03e403380230722139c252813721b21c3438387a50e4a115c0f6862d053a23c46af402380e20ba40aa801503f61a94433867107d232b442e883d01be06cc3c18419077a0dd407c805d004a005c1cf886110860e9c25584a70d36204440b880f10361f6c39b876b047e0b54020802306c21b4423a872304f60d340f6436180d6019c423402382aa030401182350ac6093c44842d580d6019c02e8d2118de500c1028d2504de0d8211fc83d00ba08742cb85f104860b5411f46c3846a34321d4c6a50b910ba600a8c730f0607ec00a8025077a019c00b82e9073a16746858783077a019c0358d0d280608d468742e9877a019c0358d0d05d20e44a018d0f06834e9c11a8d0a85d310fc0128017073e08a4352859909ce31cc2b984b10972503a114c6a509d500563c1807103f608a417483410752106421f817d00d6019c00a86db1a1a34ec65680890d86211ea018d308d87019c035817d1a1a06cc0a980f900421b0c86c82711a6a06649388d028d87019c035817d1a1a054c06080bf095234fc2b1827104e634d48da8d408ac706cc07c806b00ce017466390d703da0b6c1a48d091a6900561748025002e005426e839b00e21e0c0fd822906820ea421f8d7d081d140606f81b3083203e402e8cc7113a1b7200ac78300e207ec11482e906820ea420c817d02a603e402e8501094a134c26c80150366037c6568137108e244438388f321b21c9413781ed0dbe1a8200ac41901f2019c02e8d1901120d747df8d0b008207fc47180148a031e0c03881fb04520ba41a083a9083205f40a980f900ce140468c80890d86158c22781c10952436413794031a1d1b0e17481fb02fa08a43c186a509c6126c0338c6b18da030c05f88fb122212a425584a70d3634742ac868d12151406038878303f608a417483410752009400b8cad11f612a425584a70cc2138c28083e9088e1b0c1ce45018f0601c40fd822905d20d041d48cad0cc2244434d881b0ed620443a9849b108e037c0d9841902a603e402e850110f61b746638475113b0a9c0f6487b8cc2244434d867100ce09ec137827d105e31c46ab89150b4e242a280c0710f0607ec11482e906820ea4656884702a603e402e829508ea09d413d8199063e21ea23ac0df0366106466390d703da0b7c1a643a982fa019c1d48501075205f40a9835f08e921be967856888eb01ac03384750346343223ac09300ce068c6878d1925fa09bc20f8475037206fc6808d13004249c223ac05d0346024c04180f900ce008486b82df1a2649c49db43a982fa054c07c80c3017e01ac033805d08ea35746b28cc9196e32ec1f48089083e0d740d9835f197e03741378d47075212942548787199a0f2c369c56b09da154a23ac17d00ce346c23a94031aa511d60d980671b02107c044806b1a7a054c07c805d01ba09bc86b82db05be34246b6434185d208a40fd817d00e202c40338025002e0d0423a839b073a137426986d30a02026466546d38f061b4c46f88db0952158a369c445088e1b0e2e0890e8a03068c68d4475a8060ba42038341045207ec0be806b00ce11d40418ccb196e32ec65f8cad108e13747df8235197111d61748407068208a40fd817d02a61e0c038806708ea346c6878cb701c214040e081b91a3a22746804501807a019c0358d0d04de03e402e83a90e0209846e88d0a88eb0ba42038341045207ec0be815300e203e43c180bf00d6019c0108d17199632ec65f841904de351c2548ccd27b64eda1a0c4031ac90ba611481fb02fa054c038878328060d0423a8d450d8632d417480c30162119420280670a02109c0d19357199d140606180b108ca10140d980f900d6019c02e81a3197632fc13780dd10de435a174c15302fa11d465a86c301f215ac26e850105d2019c20286d3084a068c66646d380ce1b4c0d18cbe8da703e40358067034632ec3698ccc85d3005c95482e88a0306cc03580671a6e35346bb826f01ba12a421290d885d3030c01283e107be228c683857b1a12140417982e90cdd32d636180f900d6019c00b8d0d1a1e09bc65a856b1a3a070421284a921b24bf420292a8996b030c06080bf0162) (q (ReplayFast.packedGroup 6 0x11ae2b3846b0d35357e2948bfc9abb07846a24d57864a333a6aac01511a5354600a88cc911300544444d4b83d235161958cce9a83427c190469d8cf61a72170c2e106a934fe2f88d169a7707641a74d35890a00ca698d12f0d3534be2f592569a431a0419586bc9a3f1a342bc85be9a3b1ebc3f04d1ba0764952666c68d0b7d20d66668834832f07340cb4d1981e611a268bc7ed1a2b20443504a97952e0f9a689c7f90c693436243866e9a13121c0a292969a0f31242928c369a0703848a54d01a2321a6a67fc5eb16291f3e84e87ce8d3f045434f4cf1a3520d42319c7d50ed615a4319835499df17fc14e4ced86522ada675c7b7095933a61be908899c70edc2df4cd98bfe2022668c1e9199f49ac80e4ccd90264442665c1c50195332603090da998f1aa49484cc583d221ba65dc6a70fda32de4089110996b19e4819495d83c62572454c015115132163398c84996707a42b492af035532b634286ca995307a45964ca7838a07da643d11f0d79321635485eb0aee4a42315c28d0c5506b628881ac98e3108c9aa4c6f8a3a438a2d9c4bd0b6531b602c923098d707549164c6981b64e924c2c35b274124869a0933e9237020c9c649178382492a19bc277066d245620e90129063036c418491180c632a2487c1bd2619242e2f5937e91ff109c1d748fd850a4be247dc1cb260d20ae06f882a879f107c1e7482584f22092411c06510451b4602c86d086bf105c1af48f982f608fa0fdc1d103f523ce0e893da91c70a1c89a4163838e058a46fc5eb25c1236e0e9915891af0cac3ff481f80c2207a451c28b210906460e8819091230a2481a43e387c60f8423e8365094521ee0b5907c90d710e48e5486788921592371c6e3203d2196104823290c719fc35d48618e82099242ec2832235216e930869a90b318f442bd2d90d412156336830a9093432c03b484781d2026a421c203123520f62a392b28f071e0c41e85f30be22ef241ec78318a617dc5e247838bd217b42f58bbe8e1717d45f747018a22261237fc5f10b2e1b6e9b486368daf05bc8cd404781c6011a368c59d0ac7082c112453988fa1412280c1d12515124628890b688eb19bc8a984578b0a00ca14ec67905390f161b1904486bf0d6c1f583ca8683084484942e98b3a016411242d59eda08e4674423f81d60202114c343242e0cf20fdc43509fe155a08cc58707aa177a061c053012d01c6026807880bb020403f80b7004b007c1db40238bee163a00ac025002a07ec3c180711d12008c1dd8d7d00ce01a40618cec804707ec0128e8900d2019c00a87830046017467640c3834632ca02ec067002a01a468b8d7d1965008e034806b077a030c0118ec910920172061c0c300d201ac1af8849023208dc11d8ec2823301ac0348eb904723af2061c06900d63b1c1af82391da1009600a878300e20094061857100d201ac08c8eb106be08e47594119877601a40d181191afa36b208cc06900d635746d3835f047236aa061c06900ce00546be8cb300d2019c00a80250ae2345c6764025802a009403480670f06008c061884919dd030e034801500ce0094061940319e5030e033806900d608d4678405d846e3b02012c0150f0601a41de802528063b4a012c01500d21e0c1de806b04723b22011c06912420eec1de8ee8802b1e0c01283bb077a008c00a806b0dfe3eba00ac1fb1a5e0054038802502ae1e0c01181fb0226017411f811880bb01c401287830776008c060806b0ad601740d980c31f6208e46be8cd081871574038802502ae1e0c1dd801501f21094254883f10b2210c38684d510ae1f34433853505aa1a8202ec06b1e660d7c67f40258046005403880f903f61e0c0898067002e01740aa86a50452009406185710ad60d7c6348d0f05d24aa422f85c905a2167a174c0670ae20ba2061c02300e2005402e815518e63362012c6a509ce128c23e80251c663362012c0c300ce00942b8856b1a3a0d7c2548d0f11f248f468084f11a320f7c20282e9996e4bf423a42298d4a08a4274423f8d4a338c275405d804600540fd878300e2017408c82298452044c671411988ae13a202ec01503f60174352886680bb157400a883d00461e0c038811300da01ac033869900ba216427384a90956128c34d86650cd2205c40785bf0dc240842fe86bb10d6185430e886510c617a431a8637087e0ee42238cc51aee08fc2b68d1480bb0054011807101f21e0c26788570d4220443d4805d0772106425384a50aba019c42d853b1aee0704480883e80bb005401186a1102e1e044078071099e215c338883d01f21e0c035806700ba0f141ac804309220df443082e910d619e41a08d3d0ad604621a0c6a72042081436b9077107e48cc85342e9802a133c42b837d10c2008c2a0811998d20ba42cf4023802a07ec038837500461a941a0815510ce50040fd86a5002a01c41a08155036603e401b850109d213ac252848f026e1c1438081188a030d0403881fb0d4a00540aa886700461e0c280884309561a6c40888170fb61b841ba853926b6218229cc3910b3a170442a891710ca17cc31e829504723dba280c34100e207ec352801502aa219c1ba8025002e0e7c42b84e70b32069418b86a10d2e0aec408866f0f520d862368492868307ec352802306ea00543c1807100da01ac01280170a020d044338361073e) (ReplayFast.packedGroup 6 0xbb43375421898212d433753b3a8424ecaa14c2c30065509e2178464a84b296c19889e4a84714a46015421847608d4699541d8d2e121c161866e8d771af4a0e86baa83f147c14e541d9a420ca44e38525138942e634b90b8a83719b418349c386520cac4e1541986520c6aa0bc32512a550566ac8e8302b63d2297cd2f9133214c44c74997934214844cb53b39f2e4ecc6a45413949a0cc44eb49cf86560ca44e7541194322a3c80b8af8a81f051c94b540d94a214c452754078206041433753ab8cf24eaaa02c1c90685500e1948fc8a803143c6b54ca199424aaa9ffc44d1fbe2cda9fec48907c13ba62ff832b10113b96238850d239533e67748cf9077a3b929fccacb13a604c44aa53f193c2257c0988b00a7d719e433d8c1ea7d319e433e8a44a7cf267c2878980a7c715dc2e853d59a4e3dac11c8f76a79b0f245d153cb89ba0c5a9e3c32b06994f16238846f15f54efe3398d3ea74f0dfc9d353b98a824e1a9dbc323240540e62bb9038a75f1a0419593ae8db7087c36d51cba39620829dad2e104d14ebe2ff82a51f6d4eae33f8681143d36161958d851a414ea605b855aa74f0df45a053a586fa4d6a815c37f06fa2cda230c47108ee2f4222dc46108b6032a3e0c7c120554e86338869c9fe71aa42878ff2a7371a4c33784578b06115a9cbcf3900654e3633e8e62a6ff0e2c251535788f6128c02c839d26ab00c411244758d2611d2731c5770bd6398a9a7c2dd0b2120d641a86bea237147c88d534180b2128a99fc0592389216e1e3885aa673054c18b53338e821d8a98ec4850b063b2236fc2a50dbd0b763ef82dca0631a848189338a61f0dfc1be8b3ea61b0dfc1be8b38a33f467c3ec53078df21f2429a46db8bd60a9c36d9338a47f1f8c3ed876b0ff20d3491f8636a21f19fc23b8531221e429a8a4c09122914c16224886ea5fb0dd42084f6f8bde3dba97dc5250a52300297cc5250a522632976c5770ba541be354906f26f94b863a387e2a59f498c31e5163a2c618f2966c2a520324b06931834ca56f4da431e52af854a4b743f683230ff23dfc85152a9886a154a952c437123a0f9a81cc68320712ef62f78bbca52319cc6c14d1d9a3a165a748c37f1d2149f622383faa4d702dc2ac4859889a2162931c6e10ecd44b633d912ca4c3031c232525f8bfa147c7125257890a4102925c2a710b118e61528638a4831a3436446398c72410c91fc5fd277948f63b19122a46312146bb522da5b218f231cc2a50c71485e0f58e570d6948061508636a3db121433751d9854221628eac5ff1f611ff615287fca397427427a48018faa20028dac51f23530c8c65651a1879240ac27b865b0a3e17442fe8e24a2f717fc6905155854a18da8a8c29f278d0ff61e383fca2731fb441986baa26b1a9c3548c60a26710d41f0512f86f2422288dc5fd0d8d43ee2fd85ef14091fd623887f4a1cf0074018839aa1c7194c72850db8af24ada865cb330a2a2d1a85bc5ef0bf62ed2385c5ef0e1542ce1508262a1270a7c1a6508ba1d20602834c08b012202bc05e931ca07711bc7284851802a214281ac513093133ae21a84371c491f4e67587d2a04702dc2a9501581124b32809c69b0cfa19ec4ec5009819245424c8c991079225ea803c3230d95400640d92629acb35942084ff5850209427f9c821213a40aa7f5c51521f53fa61b283e09fc314848ec9014978b17bc5e24fdf889211145b348e991d244427edc5f50bde30d27bdc5ef1ef53efe2f785fb178d3ee6222900a9f6f4f1435e48638a62218a7dac5311ad13ec696d91109f3310ec1db4d6d88ee35b2733c6ab1ccd3e463f6876306a93dfe2fe86369ef717d462e4bc58bea17ec5e243e586ca0f923dbc4ad0f6e1efa7b7c5f50bf2314a7b6c5150a162eaa7aec29f1e8132ce28b8cb29eb711dc2794d5f8a4a357a7a2ca2b16220cac61f4f398d2a16143374f358a6214946064f338a2e14446144f2d80ea0582775c6690cca3baa78ec32b20513c1e22285649dd708c42df4c078a62301a769c37509453b4628b8b1a9d931a4c337471f8e3e42ca763c51d0a2e2ee2761c5171d852b7e28b851d15bd3b0e28e8bb29d83145c28e8bba9d7311f402c805509453ade19590429d630a7c8214bd38a22145c5e946df8dbe1a6a750c5fd052a191a74fd08b22213a6e2f592e326f93a5e2fc87ec9d233a449be4e9586fa242c748d34f0fc13a362388e8988de300a73fc37f06fa2cf273ec5f706fe3942736c37d092539a602c839e9ccf11c47284e6586fe4a82731c21f2065398611a8d8e9cb707ac4374e598d2a0c2a72bc76b2245394e3b2870f02c1394633a92a490b7216c6974e4b88be15ca389c7b10e260582724c1e1224538ce0f4925f04b60d42712c6850d8d37466e883e09c27014404e491d86e224726e8c0c9016e3742707c09507fd2ef62fc85fb177937461558dd0904f02543cbc8270f2e0ffa6f5c39b0b3d37a600a886c9bcf146c28b851d1719379628e8b949bc3147456d4dd983d245926ebc32b22c9374621584370c8d36b621583e09b4f0dac21983e09b0b455441d48b9802a22e26c1c6a90aee17ac6c0d06f0b2135f635485770bd64e5a450c3490d7222826bbc68f0cdd35d634385be9ae307a40f089a29adf1a4c2df4d6d8a6213ca6b5c67f0a6240a26b3c1311c8135961f3842b0825))))) (q (q (q (ReplayFast.packedGroup 6 0x532a6fc1d3029d537628b9352a9b7146c08a8498a62f19cc98b86510c9e3602a6cc6790d4e4cea389c7130931535e34786c70a8e535621a83dea9a70c8c113830698cf319c34d54d18a221fb265dc6710a3a32eaa67c5ff1f61345e338851d1a2d533602c945ca13f427c27a51a98fda4d4c3b1851f23520d3a9f1d3e322213bee3408efb0ffd43760e2808d01e64372a65c0e122d1132626484c3261545b6077806703ae45b2a64c41f06ba0eaa10cc253049e08642ef51c183824702315c5db0c55531e0ad81591c3953162bd85e0a98718442f054c18a3e159aa5cc6d904591fde2f987f6a96b4f0ca2554b3878e177aa58c5db07c1219e28a8866a95b03f407c8494a95711bc25654a98ea60c6aa41c68f00da01a42418547099952067d084a91f4d4d3e2fc934ea81701ac034866b0cc60c2a9f7c51b26754c6e98d869aa7c720443d49088a7bb081c2cf4fb1854217d47d8537da6160942634c41918d10cde0dd83369d2f055474b53498bd64f8a976c5eb25d92f4e28d8bd2a65317ac9be53158d4e5202974c6a72905058e07f8162a5b300c4974473b83761cea92cc67327b9490e0449348a1af018486b4333836a0cca87dc06128153a5e0d9945a947b0efc01d8076944f056463483bd20ee207400880032485287604293ee9427012c8574a058ce63a5a438c67326291efea548871294a289c5028a3f139628f450984cf0ae6287428f90fb0a221efc23b818709e943ee33d9258947b52a443894a5144e28f450e85410ae528f65028a3f0cf61a7ca554a0593c252ac0f084db142621c4a5485730a7a289ca5894aa90e7015c84381288e3b078438e4871a1f6281422f8a3d25b2278499488030ed621c431490a3064642ea438d0fb140a117c51e92d910e221cc22d854513c232b419194b4a653278487d8a0508be52ca96cd0fb140a4b6422f843f147e287480f88170dc252b44f052d9a1f6281422f843f09aa278451f86a1102e1b84a5650fba5b20fa42678a13139619d428c86ad09aa28fc87d8d16a5b34b6431f94c0a5b352e42fe8a3d0be6287421f89f525b228fc26d8a13225e4ca43d652d98c6a4b6480f54c1a956450c50e94bd147e15ac366832313c2407c40d94bf8ed607841a754b9a97252f62b58e24a9771d7c30654b9947a17cc21f8a3f24962782a5bc68d0c521b22916d22d0d3552d621f92cca95724dc2708a3f29562782a59c43f295952aea55843f126e137426b8a1313ea287433d869b1022205c3d486e1225e281422f94ada03228f2897c519225d52ae49b94a92956450c50e85730a7a13742708a27142628fc4fa84770cf652b2a57c057073552aea5584e1147d52aea559203143a19ec26e8a1313ea11bca56d27729521ea43de85730a3e14f4513850d094e13cc1ba8379078e102c50254aba9521b142b954a9a9524b0c4f08541143a14f451384770a3e52ac51e81d90a220a9c1aa87630f7a13d40c389caa95752a40ec887310e252b450994af0a7a151451394ab0d9218640f7893729631c744e554aba95652bea5492c38d8e1b2c14992c2a95b52a40ec84cf143a15b4365832313c2136c9368a3ea95715bc2a1887310e21b1447e8646a953278433b8685147e076434d8e579cae206a937c2a506a1186630c926e8e3b14442388115092a1c7424854a7850e4bcaa52c53d0ae524160f48904a947528c62e85f3178d528e2f485ed1791528629287fea93f178444885bea93b022c0488410a93705141855499884213c49f95497a85250c2179c2f30cdd525609f830aa9270c941a654918cca199c0884e678a1a399a679c15b02aa33ca2dcc5b90cdd523e1948926a91b075c1a1548ba80a0602865d0cb0a26146459c54239e6a508c614544fa89e2cc2a44cf9d046e35626f5c57f1bd547b634b91eca8e30aec95c42f985f219ba309c61328e2191aa43c24704c514ee29d92b2a7af4f4468893d719b911d623d8474a90b09641a654838d5a1aa455f4fe18a163f82a40c6ab0d5a2a9aa3fc38f28fb11fc2514a7b8bf617bc53d547b8c1e1782a29c655214d3fbe2fd85ef15c534363498d0c9efb0724a1a81f89eeb0914a294ddf9bbe3df412d8f749bdf3eec6f78f709fdb3f8c7f686b91fdd37c64908fbd1be209847b9545d81225172a3cc329063951de2178558a8eb144c2b45473815e02ec155538189064e028bfd17f0a0d518e0649462a8e30a0414385e0a8df0a04127546d848e0c6a930c0b324c151ae0e6814aa8d33f2470082611f01519e14f8242a8cb50d48f35463816e0aaaa30c1cd020e0522a2fc4650c8d4f3660193cd183151761b280329bd700740188deaa8b703e409b545986e20f7aa2bc30b060e074c0a554559fba495ea189256a75302cc9d454538bfa1782a28c4a927dd513e5628325148d51363388d16a8970ca41a75449877e090aa23c51326213f7615d93809fb30f4c2054e8987ba4a0a6a9cd531fb20eec7ee4e099c123442230c4611d122f6210ac679042a4442a12c695285219ba4e7c9cf28495116a16866ea8870ca44de5441864a2afaa1fc03700ed4f562fd8268a7674ecc9ea543d853e08f2a1dcaf706522a32a1cc30b286f042c3375435816a02cc1a1543398c2091c56244b9896212e410754318d2e3432a17c5e50c26093aa16c2bd057e00caa14c2c128514676029919ca857) (q (ReplayFast.packedGroup 6 0x145c28e8b38aafb124c3d687df00450b860f582e10acd55ee076957982fe0202abbc4e109b21542abac01d00620e7aab9c32907dd3fce2f68ff2aae311ec764556f8ce2410aab6c311251d4c4615c832526214c1628a9304aad7091c84dc2a52a2936e62388903822a125246ed01d2136405a440c2470122022c047808d012a37cc6dc83c9030e220246cc8dd265e146c28e851711b24cf447748dd8a2e144446e933d120555a61c8949ca73b009c00c8128a68b091c443517f817a02e4048808d22fd393e12f825b1c9d35f63398d7c9e33061c78c4ef58122023c9ce4e398bea4b72714d0f7202d389e7a481591dad371e0ab8e829b8b4d147144d7f9b8a3bd40cf8e389a4b145c35681e91f21334e0cf8dc6997f389c7024cbd9afe334a65cccbd1a4a32e412c8cbe9a4b096c12f8d24998b145c6624df18116023c6f85567815e006482855658a12154a6a1c4a1073d348e05d80b9067932f665e8d2304c2350aab1c0bb01720d0aa87c5792a1d55861c882072519557e35485ed0a3a1fb2aaec67b1d35556e28b851b150955660178489298f1424a638502aaaf145c57755558a22146c54155538a22145c54e55518a2e30aaaa7c5170a222c22aa6c08f01224782aa5c6a90bd24ceaaa4c5472359551e28b87ecaa8b17c431b5543878e4d22aa0c51f250154fe07c81c1026d54f627f9060827303e409c5167a2ce5322a9dc40501d210ac233476f8eea1dbaa9cc4091dc554de0df945aaa6b036c51e552b8bd641ba97cc54d2421265e97c89971355524e34a830ea5c3091c19050318d021a9c19890ee934716042f049338b02132630e85e085bb13244d39493134624cc16e4d83864a0fba16ec2dd0992269ca4989a32a561a3436486c70542087c4a48d83134a521c97094089b0716049249527293e17841b5821129fe130c67143ef8d5a410a16ed4931346087ca4989a307de54ac18989a912b640c426489a7054e524c4d1952b0d6e0b742cb85910ca21a6c40b87370dc2090c11e86370c7a036c51e827d083a1ba43c2860c87df13244d3949313460fbc499c61d12650fbe1f784c9134e524c4d19249126726944ad8949043e1fa6123940925c240421f7c3ef13521a341e389330fd238944c78d830b021784a87c2110b7d360e1f789a90992269ca959493134626944ad82a7247e261a4c7c4b720d91fa6a4989a30bfa18744d293490fd21f744c3c21f281124ce34682bb126618742d585a1254a0c1ca1c830b0cde120c4bec33b029524ce15d83ef135233aca49868d2146389419d894912fa1eeca38866f1e720f9c2d285470616052c00d80ff044a4a3a3ddc37109f60f9a1f7c3ef134a1eec499894912fb1ab42c0868d057619bc30e92492a56524c4d186730d921b1c19d851f2a4e13ec4cc85532706543c4c347bb87de269430e85810bc2256c33e82450d3620443a99017129113be183830b03a650e49c1814a87df524c4d1867307de087c6c143ef8f76524c4d185772a56252412383ef0caa19ec4c784ef0fb2175e10f859089df43dc3f284ee87df0dd4a4989a30aee13244d3952b0d36204440b87e70dc2175c1e383ef12fa102c21f901912b51eeea4987bb134513be12383210bae060c277883d1331140628485010a054d761a685fd26b94a869509276aa6719bc2df952f842654baa98c5fd0c69471e00e91c6aa5f0a3c17d823290bf013c04e44c98b8a54bc1ba84c90b0216142c18669270e524c4d1885f117225bc1bd837d12fa261c25184e90a8e3594027811f006554be2648581134a1d3ca4989a326521f8c3b583232126256a264c4c90b8a26a2264d493134654b44d2874f29860a2ca8d8615270e1a34a4f824f099241b2a96c21f05ba5022a95d4930bf2268aa49c5c1134e0a842e189a90b82269c35088170dc225bca49897d0be6111c31e5493a92615e445c885f0b8654ac4c3847f09024104946552b891e13aaa49c5c3135217044d385790d42206c3b5868d0cde0a844ad82bb1266524c4a45497a92e00caa53c43d294d54a630e8e24a56f4adc2cb5527887a10d4924552580be01840328cfaaa47017c06c826d0df1548623e94e69ad314946b4539f86b60f349cf8384a33f1434238857706fe008c1e4919ea5c74b8c485551986620ae418d533588ee4cd2a88c5ff0ba551ee2c0947a9b775464a888dbaaa3f04040828504aa3b117c205551b8c1e4922a8cc1a31b7536de0d181991b6d506e332941aa597082417f92caaa2f06d406f86fcaa2b405c192910caa274f0c9b84dcf8cea146c3f64dbf9b7e067c0cc8dce9b7f36fc0d18efc9b97372c6c74e3ba08a007c8284e2b9c62066c7214dcb9c56066c71d4dbb9b9606646dd5511833e3be2a87c1871dc954362e788c0aa1700e403b550981f604daa83d30b049d541621a84ff2731540e21a9398aa030da41ce54ffa6164252a7ec5a50cdd0ea62ce83a8a9f70d7420f83aca9f300d403b54f78cfa19ec4f64fe988563fa2a7ac18f29df006ca7754f385720c72a63c1d1031d33ce0ea814e99b7531c6798cdaa9e326045d18131140d53be017839ca23b06cc88e8134a9db03bc04054eb81de11a4874846308561042108c211051208caa35c10728d547fe0a7814d016647fa899c365226553a6214860ca9cf0f5c28454e58a7a1412a71c9b117da137462354e181fe) (ReplayFast.packedGroup 6 0x31c059802520a10ba605980c51992361c8b682e92b8608cc00e932d00f1570e66495c2a2db33246c380b3018a054c8b68cb100f200743cb8232abf3488c6c9516d9992361c062947d1b463654afc82f510c933268b682db199232c4174947d02b201d46d18d8b038a072c9648da10b76366c8e084a9084a57f6386877f075d45b605980c504660074104916d02a601e4658947d2bf2368a8b6c0c504660074059905105d1332605985ab0b62368c6cd95fd084e02cc91a8d9905b605e46c580c52c12367c8b68d9719920374b05d20d1b255826213835901be0ee466483ad1b2e1dec0e781d720ee4b248e08da0ab67109c6d142e99962017c0d780b3018a16ac2d88da31b36109c1748d8703a607340ea81c71b2e36246d08d8b04fe1ae404280d70df61f2c305862d054257fa174c5ab1b4616c46cd842719625824ad98da103ae072c1745609996202cc06282330412363411d82ab1b250ba61748d8aab67366c2548da3035e0b6c09d870d0efe580c1d88073001a004486b827f04f256cc6cb5607a0f204eaafccd8d047657e46c9560581660202afec153010151f6a3e95fd1b1551f606381532c0a05646c38d950d4a581c6cd80d7035e017c0e98d9704fe07346c480850df21f2437d87cb0dee1de40ea8da10d7253a42e59609094a51f2b04c07511fd51f66d08d89035e031c27484e70aba14e429b84f11b3a0f9c1b2947cac0f12fc92783b709ce58061b684a2abfb581402f80c5038a072c0e48d891b42365cb00960701b2036cafe8d92ac0f09fc35c8085035e4d1ab02c4270852108c6cd8da1131e3672b01c4a9075d580606380b3018a18b48278d930c62461c6cf55ff8566364a174ccb101ae365c0d780c500be0ba416d8865042236346c885b10b5608ec6cd8da31b26109cae686ed2a160ef4afed20d1b3d0ba665880d71b2e0ba46c6823b1b2657e46d18cc92bf716c46cd55f9816647e2664c1af04fe109c66484a91b4207446c492c9010a435a664d0fb199257de00683b085d332c406b82090b62366c2d58da3084e3e6c1748d98abeb0b6c11947bb8bc21eeaaf9c1d302a156cead98d90abe309c413f8d931b4603d42189156abdf054c09a81b302fa362aaf6c7a50e1937061048dc0abd703c48ba5567882e0d6c1e6516d851e05e46c581b32ace42fc8b68d991b420d6425493f502754c260bd8080a5a757a46cf82891b220a0c6c982911b46018413580c9016a4c24ae687cb0ef25724305860d0c5a173c6ce85b11b360ec41ac92d308cd572606480c50d6e1ae4ae48da0abd30a246c880870506364c1488da300c209ac06480c501c2107431886fd22621d7c38a86070c16173c35b86b91b3a36842ad84ed09fe3624964831903194f3e0df806105be002c37b90f9001f1cac007822c8017002400593ceabcf09ac14182851b1e365c10182df24d308b43849268abcb18c468155e39b46109c2148d9b2bc312dc6d055df80f232c2aeec109286d412e20d904aabb7075c36285db0a12156aaeccd9521a63632aebd57b1b25575603380ed0195574e1de856b1b3d57460da82710fad573e0c78d88ab9b021c13b86f6ab9705c46ca55c98ad61562ae3c2391b1d57166ca82f51b1d4af68a992bcab87365417a8d86ab7b56e406f8065082e0224abd8d932b7656f437b81b7036606c46d08d871b12041c0b79136aaf755ec6ca55c183aa052aadfc16f244556f620b835d0ef20eb2730c5b11cc156ee13782731b1e16ac6d155b98772366402695b7aa0601faad5c0eb047632c28c2c17b23091e16658817981d602040bc8d948a5756ac6c780e10f0a1e6c3f78779084e0ef429584588f2f0bd46ca452b877a109c40a914d075e1e5c6ce852b11b63682adac141061156ce10895b185de3652ad7c2db1b220ad46c455ad846a3634ad5c2391962475e8eb8d94aa0705fc6ca4fe988063fa2969c4031b3149c630383e90b960f828acc10724e1236e20c88db0fde1e143bc879b075a532c1ab835907d24b4c6cc48db84e618c407084190c0e182c2e586b722b20eb43bc879f08b215740fd8d89037606e46cb88db1b0d45660d783570e5e13fc6c481bb0372365c8ac8d86a5a7540c27f8d8918da06ec0dc8d8d1b2e361c73082ff02d236523cbc00d04e618c4070841900ca1bf48a587a50ebe11643cb8606a32708ec6c647978a2a0d741ac8c7718f217b43cb4169835e56ac6c5919302d2041c0a78d8903764b4c6cb55ab836236240b89460ab5348946c555a781da523e040932d82da365271fc5a7265918660658619242210bc3234e2d8d5238fa6ddcdbb1c5933b66768b22a89f28ec5928325157127264e489df066229524e4c32b0652272225ec4bd096619baa0bc93b282e259249dd48f1275273e4e7944eab4b27741988a529d7b3af412f82591b553af66d2825b1d7938fe35586ad154136f66de95a51b7638faad2c3491b7639d2ad1cfff1ab53a8ead18ea307e6367aad1c3f507d63672ad0c1590275567e07c90d6ab3b150c908559b880a369a239c51708e5566651085211459565e86c90fb2b2b00441d5548fa91e24a2ac9c5811ae95646194832b138d563e14182aaab1b05fca7641f9839607e2ac5c0ef220d510e1959442ab132864547832515f1561e54d8a21064a2c1aac2c4770959560e35386ad14e156060d39372aaff))) (q (ReplayFast.packedGroup 6 0x361c0dd85b11b1e0b7c6cb87c919620b6c01287f1067921ee012833c8fe30a1470d47c9803656da3c5c2df237a365a38bc0631b0e0084013802523de03d46cb915705be363a0ddc1bb087236840318d87082a07042168d9f0f0a03dc2dc84331b3a022487c84a521ae054c03086fb0db202dc00d8079196236542d886a51b1e139c4218237090236446c686d1094506ee00d87171b3e06ec8238cb0837706ec6c9823903a906ee38b8d9f005e0edc0108027004a06ec07a8e612bc51c5e01783b72bc21e1401783b7090e12940318d870b7203dc0e0841b21f202140058d891b1e04342de41bb80c6361c07b802f03760a0c14282811b1e365c6c883b7094a2214384c709108506ee0318d870b7203dc0108027004a032caea80cd01e232c46c581590366435c0428d89021a043c83a40a5850600b4afa40638036029405a80631b460a1c6c982911b1e08e438b4063837602940838d89010a042c08485b90f16364c14187c900c641d46cd40639b1e018c21391310f0a4bd46cf47c9820e3624052878b1b260a146cb82811b220c641418d8f040606ec06485b901ee00bc8758715049a06342e585cf09da0f9c6ce478bab5a363c084810b0b5e53f20ddc0a50192041c6c48021004e06c40dd8d8b1b2e05e447e828f1c3e32c2052c0a51b2e33246c795ad1b2a46fc6c9473da27a181a38bccb102de01e2052c0a50216042471f41e78042009c01280cd0f0a032c2188d9e814b041c6c481bb0b720084013802d004a368c38b80cd0f0a032c6cf842d085e10ac6cd8da11b3a1ae427880a50fe21e2ca7483cf0b9609446c840a58f0a367c2178da10856367427880a50f9214dc2ae81e710f6362a38bcda31992363c0318107005e00948eb86930d1a1a540a7873d0e2e10742138d9f208a366a38bc5cb1b4636240dd80850b721bec37c87cb0e2e1c9c30686b91b42549c0a981bb01ee008401380250196156c2ac84ed0aba07bc0c68d8b065207b239ec1071b1206ec6648d8f00c602142dc80f7005e00b41288d9104060c6439e824d1b2a173c0b68d9d1962420c37c8717047206346c984ed28c60f9a8ebcda3020e36240dd83231992363c0318085021604242dc80f7005e006c016866f0b0215e41288d9104060c6439e824d0b9e367484186f90e2e063411284ed1b1a1cbc10f8da10d9e1ae455c50838212041c0178429083a109c6d08d9f1b36420c822473d810a16e407b873d21d61c5c898818d084e108c2768d9b20fe3672664c797199116f62db85bd0cdd332601682328b73475c135802d0466475c2dc8da304fe3322934c3bd2b7232c22dcc5ab23ad16d62da85b8a3af363c13d8d9704ea36440169094a3931b1c33185de82d3070c0b482f11b2d46de8288cb0a09706dc8254eeb85823bac79c510384fa12a493445bb837e01843c281592206447437486ed0eea1c0c09a8009002216ea88ec78500ee0ef4afd5103837e01843c28001000a000c09a870d0e0e1dfc2ddc8151b3616ec6d1841d04fe1bda87acd97037e361c0da95a8a1cb109c1d642f98586042c17c4ea38f0a10fc6ce8ea3082e114a730c2872205238e11a91991b192126ad68d92905305ac87a454987724392220c1912a650ea687d83aa85d339848eb8d8c83ab16c46c74025835e0ba46c795c31b3e0ea46cd87851052238c65881791b1600946d081d503ae07446c38d971b124b2413d82df010a46dc86b841d0882105c6d1911d1b3a21241b5906d0c1e152439751b7804a36844718cb10752366c06380b302a601e400f91c8804b238c65882e91b1e02cc0128153236e363411a95f8804b238c65880b3004a523c6c34025ab86367c20d88e3196251f40e780251b2d51f64718cb105d2363ca3e826f2bad51f66c495c31b3e106c4718cb10f0a0ea46cd80c70166287425283b71b2a007c0bf807891c720a4ae18d9f0f0a0ea46cd82e91b1e031c1df8d99249e21ac2d484a5097e36846d18d872c1651f413e93cf143a365c0e78d889053570c6cf8829082e367420d8da10752263c6cd4829905232c4a8188292c1d212605980c5069257fa012c2e91b1e570c6cf878504f60ea46cd93cf094a0092414c8291b16570c6cf878505d2363c4718085000200246c481cd039e361c6cb8159109248cab02c7a508a5238e1d48d9b2c1a570c6cf87850752366c1748d8f00c606bc063947d04fa1bdc3768a3d00ee36640018363076e129486c84bf1b0d20a6ae18d9f0f0a0ba46c781af02f2071c0e281c91962361c6c492c91b2e021413d82df21ae08e4a3e8d9311c6368a3c2c0db01be1e121d4c2e91b1e20a46c381d31b2e09ec0d781cd1b120214ae18d9f038e362c06f81d51b42018cb028cb1077a412c31684190dee1de41d6823706b236346ca83a91b3158164148d8702de5812abcc3b923d120a6ae18d9f08320ba46c781af1052362c06f9579095236840eb81d11b2e3624964827b05be021486b815302b2583eb028cb0aaf3570c6cf88291b16106406f8a27196202ccabc8d949053570c6cf841905d2363c0bc81c5039607246588d891b42365c06d84a91051582e212960f1b35570e1748d8f2b8632c48cc8d8d018a08d4b05558dab1a3652b07c4292c1b16a46d15609818a4832ae1c2e91b1e031411c960a9cab39546ce516d81ba03643c2c7851b153326ad88d96804b) (q (ReplayFast.packedGroup 6 0x16ac6c7401390ca464a005c02f0376366c1028d89021a043c0058415084e109420f84191b4636846ce8d9f09fe0f9c2ec866f0d8215ac0fd400b80163684099809f002608146c481bb1b36018c6c385b901ee006c0108027004a079c6c991771b3e07fc6c581b3144e32c4aea80ed086a01e46ce8153011243620ffc1330016368401081e71b26009ca3192f283cf079c09ed5ad1b1d04ce00981e71b1e018c6c385b902664f3c1168d968267032400981e71b1e002c6d080631b0e03dc050878522da367c6c98717050204f43848d908027079c6c7800b1b42009425280130f0a45b404f8d9f1b2603242b58717050e0a042a98da31b22210c9d683ce802706ec6cd80631b0e12940f38d8f001636841028d8901ee00840138013036604cc6c581790ada32c40528d9d06ba07fc9268d9f047220546c9877b25e641dc83e95ef1b2907fe2b680b5194d004e0f38d8f03fe365c009822d850a2122009c01305b607fc43d8d968027129400941ff80c6361c25281e71b1e0b7c009c3350956368c19980631b0e16e407b90d702a6018437b872b0ef2079c6c781bb1b3608b400981ff075a363403a90fd196112ae19a81e71b1e002c6d082051b1206ec6cd80631b0e01842dc80f7004212ac37b90d70ef21cac0a995ad045a364c00981ff22ee0eb46c68d9f077a420465844ab8376079c2fe800b1b4208146c4802f0042009c0128087011236446ce843509fe0f9c06584ab27510cd60f3800b1b4208146c481bb005e00940648335010e02246c88d9d051a13fc1f3855b095717746664335866a364c05a81e71b1e018c6c385b901ee006c86b81530472577a19ac1e71b1e018c6c380610b720a046c88087219a210a0f3c00b1b42018c6c380610b7200940f380c905120a3c14182911b22365c6c98da3010e06fc8b686fd0f1e0f3c19a8d8b095612942b685528957018c6c381e70506364c8b6828f1b2e06fc1028d89021e0434969869329f90cd60f3800b1b420a246c882911b46021c2dc82831b2645b40318d8700c20a3c6cb81bf0dfa1e3c1e787d70e461bec3ae86f70e0e032407b801b004a0d2419a90d9103a054c03f8cb0866b06fc25285530ab6157435b81ed02620cd21e7c2051b1206ec6cd84ed09fe0f3c6ce41e7840a3624087802f00360084013802d04661694a1240a5886a54f204fc021004e00940668785019610bc6cf400b805a002c6c7809f051e57d40058d8f013e0a3c0318d87038206ec6cd84a90b7203dc8e0870d0efe22140f3409f8016363c6cb809f014a365c0dd8d9b01ee018c6c3809f23821c343bf81c1095216e40f3d5f721f102968b68d930506221204fc00b1b1e02946c9916d05b6018c6c381c10376366c254851f040a3624087802d0466164c969400b80c6361c00582df013e365a005d5ad1b2606ec6cd86d900c6361c0e084a90b7203dc442800b21f1027e04f8d8b2b5a364c0dd8d9b03ce1b6428f82051b12018c6c385b901ee006c01282db1b2a0ad41a28d911c4a021c25580cd01ae46da255c1c109524ce486c409fab5a364c0dd8d9b0db2018c6c381c1095216e401284ab013e002c9e782db0e6112aead68d930db2018c6c380250da612ac44246d98376366c0318d8701ee0a041428d911b2e0b7c38491c08da706ec6cd95ad1b26018c6c381c1095216e407b8025243a43620f3d5ad1b26018c6c381c10376366c25485b901ee009414381e7066643e4255c2db11f90cce0168087011239546c842058666363c42482051b460ccc6c780631b0e06e404281bb1b3616e407b8021004e009414381e70956032caea80f101ea32c46c58d9f02b21064a2890d71b420b6c3c544ab840a368c0318d87037202140dd8d9b00c216e420a8437087a10c437e8d9d1b42367c3bf835d095249a41d542058666363c4248205019206ec6cd83331b1e018c6c381b901ee009414082851b22365c10195e706320b7c88184a5104a12ac6d087290f0a1c546cf86d3031908161998d8f00c6361c01282050db2221447ec2df0e630cf46cb46d980c6361c1998d8f09560b7c6cb820510f512ae0dd8d9b084e018c6c381b90b72021403086fd0efe1bec36c83331b1e03dc86b822d2b5a004c0ff8d93075a363403a807d196108160dd8d9b084e0ccc6c780630306361c0dc808500c216e407b8c7718f20b6c161811108da221437d86fd21ae43e436c877f095656b4116801303fe08141d6873100ea090a442c1bb1b36018c6c380f70042009c01280cd0f0a032c6cf842f0856368448b8d9c8fe310bc3e4c56b0aa50cce0168333051e56c411943378d8a4ea2199c3330f0a45b46cf8d9305064832199cd970b4a16ac3e481bb1b36368c2138063030652446c381b9010a16e407b802f00360084013802d21ae43e40a984a50666364c88b82c3284a0c2480d91c28667018c6c38d970b56368c2d287c900c206ec6cd8427037216e404286fb0eba03dc87c84a5066e00b4199824f1b210cce0dd8d9b00c6361c04281b901ee16e487c84a91b42435c0a9806106320ccc8c08d8a866f06e414495e91b22367cae483368f9306ec6cd8da3084e018c6c381b9010a01842dc80f7005e00b401282db014a364c8b68233042244c437d86fd0192364438a87cb0efe0c640c684ed0bc20f9c6ce835d0b9e243c1d8860d1b42129490f41bb80c6) (ReplayFast.packedGroup 6 0x16c42d595b31b35000e0018d8f001e001605d80b5004a0ccc6ca4003801e004c6c380bb019a02dc0318cb100be08e411b8d931b1a365407a80f11b3e362c0ac81b300121f5c37b86e90ef228f40058d99000a000c86c84a5102a493c6cd40098026361c05d80f11b1606cc0318cb102b2021c04295af0011002e05d80cd016e02c405780631962002c51e80771b320ef42ce80591b3645ac352924f06c6134c18b942908e9003e0098d87017603340318cb100be365c0df81b11b2603c46c5815902d2363c16f8237001e36320b4c1b11b2605a46cb803980c632c48628d8d007202ec0098d8701e2362c0ac80f51b3e06fc066805f04223644ae686ed223906c60b48063196208ec11c81b11b1a08246c741e7816a08ca0d8c0bb016a018c65882390466363a0b4cd9702d206c46c740a58ada02920d8c1b1010a36240058025031d06c616d80131b0e06fc05d80cd00c632c402f86f70ef21c1c0f381b11b3216c41e78d9a83cf004c6c380bb00c632c4005802525ae362c86095ce8363018c65880bb016202bc00581b11b26365417582f72326075610492bc836302ec0318cb101e20a020b4c2db0026361c6cb81bf017603340318cb100be05a411b82391b1a364c007c0090dee003c86b4009817603d46cf80131b0e03340318cb1010e00246c881350da241dc6cc86ef147905a60098d870176018c65881591b1603c470d401382d2004c25f8d9a802706c43ba80bb002603d46cf8169094a018c65883bd08320eba0d8c01302d206c46c78693096a084c88b95c503631e6c0318cb1046e36346ca80bb002603c46c580f51b3e05a406680b7016202bc0318cb10016009425f84b5098212ec1028d9b041e36841de841903aa15842298d9907d23a8c1b9858107c1004e0318cb11b26571c005802500261e5c0a4401382d2050c6c980bb016a018c0098cb082d3002c01295cb029504f60b5814a817705a409e816922da018c658805f001601ac0d880bb04d60a44144828f1b4636446cb808703ce367c20e86310b62366c1de823b1b1a082429585af0c16181c35c85cf1b2a36846ce81d511b615246cc41e7abf606c41488da305123644043828f1b2e09ac06480bb00d605a42d785a5045e09346ce82871b320d640f3428785da51ec7f4424d9b463644043835d03cf109c8b680631962017c0058025047636346ca81d51b320eec1d68779040a1bdc0df8d8683ab0b1c95e41b180d605a48b680631962017c01281b11b3e437c6ce80890b62366c20f835d0476079c6c68d951b46434c43282f505d60bdc13985a51b2e361c33781bf0dee1de41d683b110460eec2528da11b32574c3528d78836305a40318cb1004a16c46cd84190b5616bc2d28da304e618c411d8d8d1b2a14ac869886505ea182c3038d9705d6361c2e586b90cde06fc6d088311b3a10d427d914882d3364c17481d50996367c6c982e900da00940b481b1083a105c6d18d9d050e024406541b19b2606c48fc8da28363364c0d88d9104ea132c6cf878500c632c402f843b010e1bdc395884305b605a46ca82e900da002c012824d1b3a024406582851b2e0b7c7178d86849b364c0d88d9104ea132c6cf878500c632c402f843b010e1bdc39588430df61cfc37e875f0406164c2e782850c1a09341988d96887736542558d9282d306c46c8827500c632c46ca84cb1b3e1e146c982e900be032420a8439086610ec6d08d9d1b46164c0b481c11b0d164e2e780870dfa1d7c39e41b18362364a265d2f51b250bb6201846685d34bd4a318d9b00c632c40128d9f0f0a0ef420c82e91b3a45343bc879f0996364404791571b1e0bb4316845525be1b4411b8d8c899709141748d9d1b36018c6588d9f077a518c01284cb1b1e16942d591570bce54346d144cb80c632c413a88311b2a12ae8f390f485db0094478915c85d3518c012809122ae363c0318cb11b2a08dc1688d8c85030cd46c541bb8f96182a0d8c281055505e613986f680c70ba46d181bb05d2368cabd8d9302f2054c87e8d8d046a018a0bcd58d1b3e05e46c595bd1b3a06c46c3800b05da12a46d084ab010a23cc6c444ab82f2362c0d88d872b1a367c3c2957b1b2656ec20c81b300c21bdc3bc950309550bb60bc8d8b0362361cac68d9f0f0a55ec6c995bb083206cc17695b92b2d0bb6abd8d932b7606c46c3958d1b3e10640bc8d8b03661e1400695b907510ba61748d9b2b1a164c6cf42e9aaf60ba46c941b18362367c077948e836316e40bc8d8b0016009417681b7036236846c484cb1b3656f49ed8d9c85db0bb4ad38d928b73002c012932d02950bb600580250b72366c6ca816d00ba052426382ed20e916e62dc8d99009a418c6ca45b986b20ee420c95bb0f0a3654032800b004a05b40a584a507561de437b80852b9d164ea818592879f10641e7459382f2362cade8d9d0832488c04093a300fe12ac6c980b71b32007c3be877904e618c41dc87cb0f3e49c4a6544ab88324e8c6cc83cf877246ba19acd9505b60bd41778d870b76365a199c2ef067908b62bd859e840b05c40a58149096a1304a1541e783ce364c2d58d8f0472238c65841ff81e618fc218918683cf0a1c9064133836e4bfa04fccb1013e04cc3218d92813f079c012809f050e45ba0f3c0911b3a107c0ddc5a91b3504ce03595c6813f32c46c9823900c7)))) (q (q (ReplayFast.packedGroup 6 0x1a9c6eb4a1380ce284a34ec6750d39468628791a08e77019439d51bd858650e2748c5eb1d21400633890009e7317d48ec42c185823ce28ddc3632c0146de5a98b6b0a522d82480c90128b546c683683c5081d46be0728ee2a34b41b48c9c4b320e90bae27f82eaa15f01548575187880e011a87dc1b92a110ec625483b1045643ea8bbc05306ca101c1ce42ed88560bb28b7c28d0bb6095a42ac66510a91ae60e186b9268d3fc68d28ff0a2db078c0f4895e99e31ab467851638a2a0dfc950515da896446688c9110a29b197c18e51498a2644f6871933a88e707a423951278bfa494a7c8c2a71f21446e3f6844d0fa24cac88d85648e27045438951258bf24cea889d113203d152e2a592109ea718c47a9511d8efe0f3a881c1e911ad1ca62f98728a1f308c410d50f585724292878c67524f543ae33f832922424f0c85350d38a22061c8e550cda5b61a6a732c5191cc911d633a8474a18b045498d50c18bea536285cc76b278d18be317834ca16717d440250b18862018a841c2b9239d1d5e3ab944aa0c7146c08a90338dc64ad246bd51311ad40b623e8eb923893f7e29e8e249e5f17d48594f278bd24752783c3991dcf0e7c029840e9dcb061c61e4e279c4e356275ec0cb0a963aee91385069d47025428e902d04d1398630e924892fb1a44183897d061539563398675169138be2fd95469c3f15c48784d4380ae350a63bcc771d7a36a270dc5791d91368e7988ec502b234ca6d0c2ad21611c660c381e1064a124438c94f29b3f07d49eb4d9d894208b26cdc18729e5366615d94549b2f144c33a86ad19e246d49a94d9586461b3a6c9c1e922c5201e35682b9100d36462a384832501363e2ba8651269a17826c6c2130cd2539a6c5c3290d7d36269878b4d06f62e4a6c3c5151e0d289e20c8a269af312ec6794d3588fa0f5c28084a2836315ec109822d26ee082c02881b09a171a342a18cc98c4e1b1a2a4c4350a9132c60c7819503a2140a63ccdb11dcd31de0498ebd1d7609847654c1f8126096c6f74bff86de0eda57dc28f23e12a4605a9218947b015c8f249d981ca026a4cec05323c924ee35687ec8763109425483b0922f1a34365490fa3621b2a484c1d325a1241e53381eb149123f6192833115b123c621583de91c7108496a48db83924afc0fb4885815e02e40fb487b900a195c2c74105820a34d242bc2bb28e24e5a424c04f0131210e62884df135520c62f6837b0aee4dd49bd48278916122482048258c221a3c364482393862762373d3ff1fbe2eb21a8c325202e1b9c1a84797a84631423c5c031049e095414681188f0b0f5c8fe475d9a923f3c1df8fca8d871d743618d0f046e3cba361c23b0d851d767948d0b04723c9a39fc1752b151cf6016801b04491cc69da85908e571ab499d4729889218d238bc6110d911bee19286d983c2333a369c69b054e449a011c37f00451b461c984a28983195c81943ef85760c4409082d8815b19f426080ad0d82288c1f7939288770aec188928887df1b0405683ef0bf2308c2e085f508750fbe36886c116122a741918671053e2f4c1f746d18d8219f45118b09153a0c8c33d8bfb0caa11ec7ee8581184a424c12394a90ec51b0605684c10cf6195433b91430d920c8c5488afb0b762ff42e0843b054e0d343b1875306360914a62824717fd190e0f091ba8bbb194c327851b24f502b62608679185619e40568c330b771944120c21f269d02b633c867b180a02b411384d713422dac03a85c1187a0a843509125048102b633c867d145a15e433d8c050cee16fc1d283b316d616ec2ee83750c1a268403a80ad0d41183615d8311217117762e0869927f516ee33c89090cfa28b448382bb208219e42bc867d145a19eca188c04898319e42608c2b0cf219ec60285bb187a183c61c84cf17b61a8440887db0b8230cc4858b6a8b7717f433c8b13054e1a8440b86e10bea18da2dcd2c10c6d130630e86150876130461285e90bfa19442dc86370ff21f9c2e98247153916e61528b088b27104c207854986ca0f9a260c67b09822ffc9018323161a135c4ce84cb83c21d62260c5e90982132c26786530c9e19c457684d712b211d628d84748997130433d8afa898319ec26084cb24062a42265c6c50646132c25585728a570a9493792630c6d132e2f485fd087e215c31a44c18bfa17a432886a110221f9c9c544ab83b21d6223ac11524f510ee1f88c2687a3024421a92f0866b3b7474581571ac10cce2908c1e85ef309c97d8c3c85d7074495442e9838a07ca163d2832a02177a0eac06b03a90a462fd8826851317f4a62428786620ae409882148503091ca8c426f901a0cc40c19287105d09361959092845f11bc1bf85190925084e1eb85e48363025c05a80e9211e09420bcc51b0a2e2f8a0b4c40b061a104205dc6751dc902ae3358663060d027e20d81c30fad018e14992f680730404812402581ba05e2009c93b282e0cac198893c801f037c905400b80a65172004c3d1249100162038ee28007000c0028d8f04de09f46c98da30c820ab2002c0091b16000c05580bb015e018c6588025000a365c13895f11b26367c19a8038801302ec0788d93000609c46cb826f1b1e56acaec40038006002c6cd80091b1e003c20e960c801f02ec0318cb11b3e03d470d400b80c6106421384251b3e368c04f8da08013) (q (ReplayFast.packedGroup 6 0x3f3a756c10f05b20afc333928f1e9e43a40c08e8b1dba055404d8e8303323c6c91c81cf11e63f9c3658012821f014404b80e501c63d3c7458d6101ce3f3c05980b500a20b2c08781991e35043e0c7802d021e08e47d2822521b608ca0d0d239034202fc90e942c9d4f021c13686f69d4b03d42344e9fa3de457ca6447318bf20a7c10f87309d07103c061840a9ce317e42fd8bc09c2f17e42f78c549c2b10fca524df58be620826ecc53d0d95361e1eb924899ff2ffc2df4cfd8fce550a654c5bd1819319e0c38750989719cc2f8893a987319cca954c3583a2064a3a8c3250ea22722617c9df0bee2752614c4490c79309ea218a708e3f147c48244918e3e12423fad0bf29d51f3e3fa87cf1209309607590e08b7b065408786970342064c0cb81d1281e073c2de4c1b889a3312607d119069d30363358669028a0442604c24528f530162888a509803144458846218c4249225fec51b030e11c484f94f297f701648bc4bbba57646ca5d5c5171bb12e7e194945328f12e6eaad851d0da22e6628b8a769457145c49d4a1b8a2e2aba4e4c32529e5269e28b8be48f6f151c41e868f0d96173c3db49a583d2512a421c51b2aad20c68cd93a329da104a2dec5bd061d173e2418547107a173c91d85b3252d1f4e67f8b168f731b2c3dbc1cf121d1e067418f4902aa3b5a38ad4ef298d09de13d82771f251b9e8b68b1703c22692372c9a703d225822f6cca91899173e2418547107a1a3c3658d77095b073c91c43fb9392513a1e1c4830a8e552441e868f24e648ec266861d1b4d0f063089548874b199c336937c868f0424af941a1821a065208ec2bd0239063623b853109590476269906d1f3219ac2ef811c824719f433c8a20823b048c0c6806d09a60edc05e811d09be13740a983b7017a19b403681a10da250b214ed3ab0d06291a0d0d06d076e10e493980bd208a0e94036829d03420f041a3850b24e619b41e18b5f174a128c22285ed07920dd480583fb10621e4c60a8813072e4074a1495988787142c33c852507862cd43728ba10b822e742f594d8878714941e4900b088a2b2c417832914c50f0628583a5068e2d6460d8b9f0a4a111474f43478cf611dc2908cfc83430d1c23b852103422f1c5c08c611b0e19fc3e94347a79a30845ae8ba328463ee20d0c52103422f2c5c4844507923f820d0c4770cfe06842568ae70f7220e4853832914fd0a7683683b7087249cc1d2829d189230343cb8843177219fc0d0429d874a0a746258c090a6219e423b8cfc853b0edc05e829d1736303c28785ed29b10a761d2867b08ee0a745dd853119f90a7633d866d091e0e9403681a10a62128c1ba955d285a0e5ca7141a188ee1edc905418d8246286c26983b720da10e493984df031a2dac5b4882f0576510c566418d943601b426983b7017a0474836843924e63e6426f84dd173206345fd8c29249249cc3368c25034217046778c268343308c769955c831b137426984df20da41147cc83b7017a10e4939806d023a286c5cc86e72a3628ac14e84d320da0edc21c927300da137426f90451f3202f408e8a1b1732054c373951b14564a1c20a80c7016e032433683a51756128c368837500660d1c12892c501ee0424756882f0d3609fc40b878107820f0c227818d1e1a3c8c75780870b9e435c1988aa0831b017c04291310e2a06340d083191ce106860cc81a108d52eae939951b023a09445d592c517fa026c0cf8c0097573a9c7388bab1d49300670a8e17175637d25fecf0d1e463c945d5c5cf088a2eaa515d273019219b461b8bfd14561b445d78445180a402a515cc37019202f4a14834704a22a9451583312006173c7e24bfd817a19b48068445175e1b44a148347154a28ac19890048dcf41b41db843924e63e6482292690dce30dc61d844d0bfe4032373d06d076e10e493980c91f32411433683a5250e1b9c84884a306ea2ff461a8c012aba30ba5fec44d18cd1b9e93986e7201640345fe8c058b9e09447e34bfd9eda1b9461a4b998cda0e946028c3f185619ec5cc8c3d089a49c25ccc66d2a3630e425183752aba17046194a1b80da134c1db80bd023a41b421c9273018e03247cc904509be137433383a514362ff43679269180646dc33692a117322ec42228c2a973345846018671236e44444088b99174e17b428e893b15392e66294844517314a8693892878cf619e460252719da6319a934c66b0bbd300ea118c3e97fb01b426983b7017a04747cc906d0cd6177c03684d320da0edc21c927309be13743368123068e128c1ba839717f90d1e06380c9017a50a41a34bfda2c249c49438c0518062ff433c8e9a8247134c1db84391f324e1208ec11d024600ca50dd27309be134c26e86670cda4244924926909461b441ba942914360cf43674a1ba2c249c49438c051436300c5fe86811d354a1e2948c332aba30fa938cc230f2e2fecaae8c24a4d3128420552638bea4552732c5f71cc942c607990b09b7314346dc525783d64572926c4252c05487e0d995a09cdb144c736521d87a6556290cc5e92a2148462f79486a417143c99a51fd810e548a8fcc41d299547be20f93f2a3b30facab351d7883255e2360c55d0d81242617f89089053071c414413d838e04f28eac0cf29f1473e14294048c5710dc31551c38d1e4be28e0c02b25b146fe15d92569baf) (ReplayFast.packedGroup 6 0x125c42a88a909ba128445c81e91e952156a05806900d6215400a93b11fba1a44458851b27c6234a24bc8bd281601a4035885510a2125c2508fdd09cd125e03480672b45030605f80b1092e22fc060835389ba07da060c49703b219846a8801510da19f434d88110f5222a425388b3018222c41a2c51b211103063308d51002a21b433e88890d36206c3b580c1017e01ac0339483068a234c1958d591f3a08e41a948bf98e6125e0348067117a125c45484a1024a356c7ff8850892f22f408986611aa20054436867d11121a6c40887a9018202fc0348067094e125c81a88b308de22e445884d7290621441a288d30656389a45ec06900ce06049eb885090eb00546ab8874906f0c9443a4661a7b217142e18de91112198400a88c5117a17c445f8d21106e1b848aa48bf80da01ac2fe85ff2b2622fa330cd550d0a02fc6e084e10cc1370605f80b100d2019c6e084db27a621440f893d69b831a1405f86618cc2147c487454180d201ac42a806d253215049e44db58a2224ea6d9c5810c3a33326d5c9230cd24a026bfcbbd1997177c2f2828d2a0d0e9614583a498f331e452f844914d931e6222844d14f92e863528f7691cb17cc9ac43a3a6520e8c9a4481f83ae4e1419f476f80fa4a3a299c5331b891b7636e819f0336391a36ec0030332374a305c08d199514ce6bf81a3033236d2220c4411c0e03846fc444181a603547e744278e8e484217dcc310a4a31120f3c2591bb501f62d885ab00f904d60c38acc80fb43f40ba813521d243f403e817f1c0901f6213813505f637b4025905121fa08240f385a50d2a054c16d80cd184a020c03e8e451eca03e420e90d7037206fc0e08eff1eae11047b1407d826a01f40d18e7b04b622447374427826a012c82890fd01de30948748e111ec205d40d18e9c826b012c10481e721fa0c44025905121d203bc6e081351c0e012c82890fd0412079c61280cd01de0b6c34a85a51bda370417d813502ea054c04185331c8e3da407c842721ae06e40e08f591e0211047b34533810643f461281530412012c0f382db20a203bc06690e90a66109c6fb45338366435c07c8e8a826b0bec6f6804b20a243f410481e702a60b6c066807d184a43a436e85330ede0ee41e7900b0ef61df483b87cb02ea054c16d82250006170c2e080f9103e04d46ea81bf0c62182c4178b848edf14cc87490fd02fe380a299c2090096079c87e8c2520a203346f682fb0832169434a815305b6020c299817502fe1dbc72180f921ae06e40df81c11dfa3d542208f5e8edf10640d990d701f23a12299c5330b1645ca36ec04b02ea054c16d82250b161b740018dc91bfa37fc40f46dd8832020c2998f431cf206ccacf42fba1fa01f461290e91c320bec7598dab02ea068c70e42fb809641441048e731c3203bc87482250b16167417d8ef31b663bb4299c3f5007e0ee41ac83cf0ede0e1217dc04b20a243f40bf8e1901de3b747398427009643f410481e71c3218c47dc806700964144057820903ce08942ce85c10b8637b47398e1900ca169434a80ef019a02dc87482fb2a663d4c7e0846d2036138c2ae841328b231e45e48b3f17262eb447286dd174219ec1dc84a70a664d8a739d0fd1c3205fc76d4e1982de43f26f6cded112243f40b78eca9bdb012c10490fd03ce01f4612812b1f7238648748dec9c33082484a4dffa23a1c326fbcf691c3205d40d18ea89bdb37dc13c82731e7637b40d181751cd537de6ff826d1bee3cfc0ba81a31ce537fe6ff8f4702ea068c7404ecb80fa3b2c766826d1da93b2e03e827f04f209cc76592cb1f7904ee792813aa0170704254960724990ea6acb800d07513d660d981bf1eb1401608093daa00713ec21a9458826715840994ffd830e443a7fdc29f165d182e20e82730c62182a7fbc5ff17953f1e339867517d5048e33d81229be7021c04180891be53f1680d84a29f8347b4a4b4fb98d2a3e1e15d91409edb11dc5764f538cde3bc62458489006536c67a98f409b5f290c596832515810dc61b8947098f336c463c8daf07ea3bc27a7c6c90ab5116620e863108b13c9621395fc9d4b48840648ea4985317cc6144f23893e419278dc6a70d5a2b12786cad503d22dc26e3cdc71ab13b4e448906b060d2ede28e8517176d3abe21b94b09d5b02148a74133882e037c09991a69c9f02cc0638468980f301c6234de58a4a14845af41e783ce4142384c51b1bc90cd620e95e485e7393c0014149a8520bca087ce8b066a48ec78d8149021e4a3a0a4c33524763c6c745814902120b64087c10f033e381a0a4c33524763c6c7458199033e3d3c70381c701ca07dc0a484d702a10cd63848fcf066a3ab48c590e91f0e08ec6b04709866a022c75690ed1f0e0b6494791890cce19ac00b80530b3e4bac7f38709043e0fea384c6c9294e1b2a19acead1d16381c19a82d9057e48a476943359d163ab476e80f91d5e3f3c97780f12b1e3f047d283351e1a3f9c16f870924653c360e48285239e0cf415d869106150cd60a9908106693abe7458e0701063b740698f0d041622448429095051a3e94062826b1fce3ff40df82df1d5e3b4e0cf8f1a9d5f3ab47458edd01f2064c75790d7084610a47694f0d9c0e096c7e04ed39ff613fc7fb4eaf82a643fc19a4ead9d163d3c75681a31c0d3ab68748d61021e3e1c75680e70476))) (q (ReplayFast.packedGroup 6 0xf0c405952b0e8a1b841ba82a5048e40641328c85087e024c1e3840c86ef395421384f71a2a11e45c285f10a1a2e0456b931113f21e0c1bb4479884e345428683c308f22dfc2f5944c88f3395421384791a2b14345bc8b770c470f0c2f4944d16f513de72a84f714d1109e72a84270c462d9c5b48cc78a36229a311c4270bf2395431148ab87865132453c3c31a7d11e61e184788fef005408c869126964e4c36383390676147c22d8855078e3c1c20543778d2211c41e183770d8d1e0e1e1850d10161b8412546238a1a11c4730861d078e372442a44f7878629945368a6f08f3143469f442796c629a45bc85f50786061c68a4249884e1f8a0c4c2490b8a0622124c1891caa09245998b3708e22cec52f83c3270e147c1b98b3d0bd6434a1b9c74f0c2a1a34154c58108f2546a124c1891caa0f0c1248b63168a2da481585f70a3220143d5822f16a60aa4a958b64855340ac1e18611228645245b042498552395428783730bee13dc1248b4b079215dc1238cc689ef0dcc2fb850f0552062472a83c30d6a1d6c9c3951b0e9e51ec28f83c70646091442a865f063511e62aa86232a650dce15481891caa2d24238837316ee40fc1c0c51f270d0dce5bd84710a1e18449c3951b0e9e147c1e3832309e64e5492e42a994d22994530824986fe17dc733418986e61e0c1248189166e297c5638b3f1caa0f0c599847105520dde28f90d285532ccc28683c310161b84712824b8bfa45520c5c11512cd06261b98e551b8206245a2902b1ba62d920c4cdc106e61e0c12484f71caa37141bb8b4d15920ddc45388ab0792143c1e18df5101635f4642909d0fca1b842fe86010496468471281890316147c2798f5b08f22d0c8a18b470fee30a41c082a90daa3a9a6e2c50f1b820dcc3c18b4b1cfe11c41e18e509b830dcc12484f71caa37145a444f794d629a45308a6506ef0dfc1e4919f24be0e8a124c3730f06092459b8b4106ee2cca225c2a72a890dde1e1850d289909261b987831caa0f0c6e08b4514c222ac5a58b4d114e2d243468ac90792143c6fa906f190a35f484e90f706ee0e0412582490bfa18042258dd51fe613dc32f851f1b2b365418e4dd58312062c867444b88960aa49554dd38a3254aa6e0ce5506e637046e287830a3239541e1880b100a1f7c409837f2652008c5c086510d35372628f93849b8b2ddc5b18471030e3fca6e0c51914d629a453284711d21345605d851f0d610dce1b986231cc133ae7328d148c471994a2c90030c450f7e0e9890e86e739842aa85c919d60f7c1b986850cde18746ba952f214535563fe8ac89aa30f0c99d4cab8b0218742f34c798be617dc5bc4883872e220c2514c73813a4dbc028822c920f2d3c9d38b7a8bb314f433486630a06176445f48d383d225ba466c015231d23160f794a4917f14f436348bd87b63af23b3c767248d22a6122828887871ab41e18a488d6318749c243fd848a09921e1c6ad115229bc3548a6b0d562994ac186b10cb2193c35783c314ce14f434d88110f221ea445e81d903c2529449f843f09ba298424a81a3249629b4725861114be0ff48e448bd8d621ab44548a6f0d5e560c3558a650786299c800876b0a7a1aa4535864f1a620d3c191917d11790f0e35681e9078626f435688a914de1aa453595830d62193c34d8d31199e206415383230faa29b4a60917c87870f0c18888be87871ab42ae88a90d5229ac3558a652b0613ac2748d91078522fe35682bb2b061a440f4855d115229bc3588c9103ea22fc1a783230d964a2428f911314c522fe35688a914de1ac435788b98ed64002454c6ad1172138453384df14c2170c45448bd854e29b245cc6ad127e22e448381f50d4a324245cc6ad0d562994ac1853d1fbe1aa4535861114da32b419185fd11670a94458c34d0ecf1d9c37092629153171435681e9091e1aa453586ab14ca29b445483d7243a22c421f8ee7211d22c6358856910024062454c6ad14d215742478a5f18f2118c1cc837f1955210601d80d71081222634689170d8e0c8c2fe831b0cba174a43ac511239521b6567853d15b12156355903c81eb03d48ab485181fe052a41bd5dd02951b8e1dd8fae8cc30d641c145958c9e196498d432f88de43c2115c5f11b9d04b609681c31c8102c615c822b065e0b8a00bc29f19b5005600b86a50162005444488cd0a831a8424bc81b0ed639221d8c76b212502c6058885086a710641d540c18cda128a05fc325290a405a058c0170622005c00a80b1062a2332058c01510da0054444867d0d36206c3b58837212502862f886b50cae1652036c0a100ed01ae2fb916280d31b8c1a24067864a0d3a010c2df1c4d005e330888900d601a403380151aa2030405888bd002e049442881e11b463ad424b886d05be333a00bc8bd0226354400a806d00d601a403388a9002e22e42899275004207a44828eb51e9a3cc468884970ad210940e0835910da036c1d8402182a613aa00bc8a9117a35440108017025222f4089801509ae22c428d9032816302fc058835303e1125e0358069060a0c8c3ac4353817e02c40fb806900d60d4c182832303b222243308d51002a150493688b086a707643308d51002a222443a886c8183222433080c1092e02fc05881f10cc203046a8835310aa22a21a9c8890cc2030424b80bf01620d4a24bcd51117a) (q (ReplayFast.packedGroup 6 0x2ec0c5853d0a8e147c72a83c30be220143d587ed0fa216344828b388b1b08bc4338b548a272ccc5648513168d062e72a80bb06ee01ac235818b078617c471285fd0fda1fe42c68ac70e522b3a2c6c06b1caa32b419183c31c71062e71285fd0be20f0c26a84e11aaa32b419185f10786208487b858d1ca20dfc0c58b348b1b11b432f938f29c9062e1e188050f5611bc117818b24f511ae0358e5516922b441e18b3b0a3231e45bc87ed0ff211ac5b68513854e30a2235cb3b18f20f0c26a84e116ae374c4b8406b86ee02ec72a862300d611ac5c285f1169e0f0c56b858d16e6144c3f687d10e3e17c41e18b4f16e6144c3f687630fe627e434886cb064607a493747f38786208487b82b91392405c0c18245107a14146c68b5d08da40e45c0458d95ae17c45a783c30a7a146c62588210b1a1d8c87b86770caa1b2c191831d0bba066493747cf8a7a0f5c2ec92810a0e084c33282b50d95163600a853d15ae17c446883c30fda2014410876321ee16344fc8691117e1b2c19182930676116c69d94a48b1b0f0c15c89c9202e060c12294e51b1a11b45c085770fe512ae33d846f26761a6c40887a9100e1634844446b8f9e2d3405d84ab0a3e14f42a38b5b0cf62dc42898f0d08d512ae1bb87cf169a02ec03586231caa0f0c2558b710a26229c4fb86911192195433d8b5b0906364441e850316fe060c1e385eb1afa20842fe90f71b2923263e78b4d1caa02ec1bb862300d612ac5b8851307864492453cad5064a3c3466744ab802a2b5446488a7095627da453c3f1203a20443a989c9202e060c12294e51b1a11b45bf8577100d1f3e45386230be202ec1e187cf0a8e331c5a38b430cf64d923e7c8a7017639541bb86230be21f3c5648b471b1227ac34886c70bfa145c2f883c30ff936261e1851722291f3e2f887cf0cee19ec36386cb0bfa0c8c6c4851316aa1ac4241932516dd36262f888aa8f9f17c43e748a78176188c2f8806b06ee39546c48ac9114e376c29e86770cf622fc3658b430bfa0c8c30e8483264a2d2a6edc015266e14f434d881110361d4c3b58dd513d612ae34888bf0d960c8c149833b08b612aca524dd593920c940ce834e9b13188c663c3c30a364efa035c6231caa01ac5a68b33169e1474453406b8c460f0c66390cb00d6375459f8b851b1231e489e4dd59caa0f0c2f88dd5168237a45b94dd59caa432c453406b958e2b5c0358ace998f0f0c6638b3f170a0fc463c85192675331e3118e55198e17c405d853d1caa0f0c5a089070a3220143ee86b126522e02311c0bb1bb62de45a48dd516da17d45bc851316f60f0c99d86230cf62ddc6c88b569bab02ec5a48e550a362de42fa8ad116f60f0c40586e11ba9376e72a80bb16922b4459d8b790a3231e41e1880b0dc2376c5b68de9889233126edc51918f22dec5bc8dd5878644544f98691049622fa1bbcdd50b8a0dda6eaca6914da0ddc5308e55149237542f883c314c2299c28987ed0fa21ff42fe871f1c4937562f883c309aa1384531893f1ba711bc23a437794d202ec72a83771492345453385f919e1372615d8bfe80d714641bf806b0ca2194cabe4d158a7a4e1a43ace6524ed0dde5248a6914da17c45378a61017639541e1837710ea26f468a8a670a2634fa68ac0150d2221dc29e88bf0d9617f41498323067614ac22d81d9294921d62f88a610cfa1f3e34d87cf10211fde289933a8f9f0f0c6e7437794d229bc5308ceb14bd02ee1bb85c506ee39541e180bb168a29845a485f90a87144441090f7030e4e1c3a7851f0646453443a41178786062205dc3770fee045c5e98e55078602ec5b18acd16c217e40f4818987024d4a05dc1890bf202ea0c4cad116da061c1c087ce81770f0c0c383810175045e3fb8377031239541e181170bf2150c5b486c127dd150e1e181871a2911c622f86110232450c32384710a860edc346852f8b02527a238c6110ae645f4363869125d5045e5b18b7b030e143423883e9078634542f78b770c22450c5ab867b0d3620443d487bd1d32129c27a84f9022e14bc9cf4d158a1a11c44108e51213a0dd427c83c72a391fde1bb8e5514d229bc52485f90fee299c678c1e919e11fde534818906ee2994286847108be1fdc532850d078617e423891151ca226f41ba840b270e0dc439747f794d217e45328377031239541e186110fee44544de4cf187860e04a6e44f7830e36e494294f2884f09142f0437786ee13dc5a68b490be22d1472a8511084e2b223c1c3c316c62b444f9850d064a38e227bc3770312395427b878316c62d9c56682a50be20f0c28d8c4b0ffa1f442fe90a31c4a0c8c28f8cf1120a07845b084e112d9092612494088f0714343c18d1515aa17e46e489f7064a4c445bf8bfd0a3e54a26e4c3130a1a11c41e190f102264a3c10e90d32522147c6e2d52916fd370615c83c30aee091c99383210bfa1d548a187f30d062b2a68ac5f10a1a11c41e1880b10421f7c84e90f7030e434c92a851f078e389465685fd06464cac18e843f0cba499c2c747838a1a0f0c5bc8ad10bea4aba27bca6914ca29b452485f10a1a109e1e192ae86ef0ddc5a28b4d159214445a48427169611e610f9290884f0f0c5a485f11caa202c3fe85fd043e1d143ef85f12022164412285750bc10dde0c48e55084e13dc1bb8b6316ce2b345b2851b0be2) (ReplayFast.packedGroup 6 0x19cc4538e79289a1f3c4558b650d4220443a985889a2f29a45688b6d13e60c940f48d9896cb145c56748ab8a2e27c23e7c51714cd162619289c9033a1d621a8c2a506a10b16455804509ba133c70c86fb0ce617e468b82c514922b5c809851110222b343f3853d0f9e49cc56983c7048e34ba162c4cf09ba345c6f48d790a7a151453289ef03260ae41928dd30bfa359c152951516ca091408c85e30bc20b1404886690b120b4c6fac1110da200ca5b2c325078654541a682470ec653445b24de9899e15cc21f8de908fa49cc20193029bd329944f782b9064a4b346b3cb8516b6359c4ba4dd39ce622cc5c249ef8a2227ba532c51114c9345e1e18805289a1d34537897716ba27e472390f48df729a45bd8ad112e21bec4f948ab808a22ac26d84d109be37a43398e072afe0f0c68b851f1bea374c737832514da297c7f58a669a2f0f0c7128cad0bfa0c8c7378d1715a939be1e187ed0ec60d3c82182a71e19374e6e989f69beb0f0c6fa4d17958e2b3c224932a91570114737831709a6381c68b86731cf253dc34d88ab1022206c3a9876b0a3a297c5638dd513d139e61e18ad716e6391c5d54e6587863992739c3c329ee1a6c40888170dc239949318a6d12ea1bec4fb4e6fa7960112732d4d11599345e1e18b7b1a2e2cea723ca6f15ae0c944fc4e418cde4a9424d840a9c670ddc2f48b769c4f0a848664e1d816a414a70cc0451c321722277c5ab0b4213ba114c6cd039208a270cc4df09b607d270ac68d0c3a1b3a0a7c1c7029d384605b80c703e1381e63c858d167537fe2788e9e9bfb3b3c75f823b19e933262a286ca8a9b1a3c2a68cc89ba724ac1e189f11ba627a26fbc339296d37d656a8ac71fd62b3a6f6c3251392425c87a4de994d22b445b689f316ae25c46edc32503d642a487a4dd383d64c12453c5f114da2e1445389f69b8b074c2664d9996f62b4466789f299ff19a43368cfe9b2f2b543ac8b849b2b2db45ab912d16c53626a6e91b5175535f6073809a8e6302543984015802a3f12305c0150c15355600a8f529a7700547784cc7802a3f02662c015215d052600a8148985300548584827802a209a1e8c01507a1041600a810488af005422b4b43802a4e6a59ac0152889215e00a8856930b005486f400b802a002a482c0152579232600a94cc80c700540314619802a186245ec015284922ee00a90dc916f0054a53486f802a5172433c015237d1fce00a8d988fd70054a16445b802a116a3e8c01528511ec600a91c08f0b00549794729802a4942390c01520cd1c7e00a9040819700540654033802a00ca331c015203518e61e191148c4707a492345d983c20d522c6c5f70be22cfa1e0d2472032076470a43778bd617c45bf41178a7a4a0205dc53d29ca4ff42834045808a17141bb8b490176011408b8279169617ac72a8ac91a2a33c45a343778176011423580bb008a045c13c8d150a360ddc72a83c30782163456b8b5d16e62e0423785eb198a394421f837508160f1c1238c848b1b146c1e185f90fda1f4423a858d15961c7c9c3458d878617e49d0447596aa2dbc33d8e62878302ec02281170a360f0c5bd8b570cf609e45bb82a38bde4cea13cc61107ae1e1449182190cc6062e1458716822f011405d8e5503162d2459985f71592147468a8b4703d2045a0ded06d0b7d062e02283770176395413c82a3031611ac0de851b07861fb43e888050f564e1c28f862307822414986418b9caa02ec1bb80450546146c990858d03150f061e188051ca21eac329933b08e9062e1e08611078617e40c588048b1b005406480b7018e22f20c5c7ab031611d65a0822f16b9062e3d58813203a062c3488dc90a5d0a8e28d8b7b16760a8c5ab846b8a8e4e1a151c67b0bf61caa13cc0451a2a02ea0dec5f70bd62cf20c5c9e9045e27b2035c6110a7a22fc2ec917d0cca1a44a6182b529c901160de8b4d169217c40c5806b06ee02ec2768e5507862b2413c8b470a2e20143ee829916964ca494880450be218e4123898519090a661eb8e6084f306f45a68ac9169217c403580bb0d0a14f47ef86cb0bfa1384191896903c214aa0dec18b07d201ac1bb8e55078611ac28d8279118e230c5bc8ad516e23c342fc954710421ad43b190f70e4221bc6cb935305460a6428f841b195a452c19181bd1c660c7a13cc51b031602ec72a83c304f22b442f886b510161d1c3ef85f1043e3cbc9488591048a2b4c2ba821284f3395405d806b03160fa41bb846b0bea09e40f482a71b2d09e628d83c30d6a1d1c3f68763116e22ec15286390ffa17f420e90a32a920c8c5aa926f08de07940ee927b08a6068c3cd826504f21f5a235c18b00d602ec29e8fdf0bfa1354270846b08ea2b544ba8b5b0a36078408a92b50f5a1ec43f587210356060c28383c707ae4d245bf447580d602ec2358e550a3617c4342853d0d960c8c27084d5078611d4565896b03c2459223ac6850a7a1b2c1918fdf0bfa11bc1e1932b087e52940ec916508ea2552235c4e109aa0f0c5bc8b5712e217d46e9418b80d602ec72a846b03162d3459f8c790a32163456a8b7107863c348d4458d967e14f426a8b5b08de14647488dc48317062c289c51b0a3a2cca0c5c46b0be202ec72a83c3031614f43f687f90a260f0c72a80bb031611ac2f88547100a1eac2c68623958e08bc565458d88d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc436690a4845327e456b851716e6150c0f082288ba30cc481090f70ba21ffa366c74b1df61d4c2e8c51f08ea53ca2a1c8d70ea2147c23ac1830a7111c60c3851108e10e060228373070219f42a1822b0d36204440d87530ed653cc0c184750ba220bc28f85390d9a061c5b346cd8ce217c47328639854e4f1a2e8c75329e62e1c56c8c4b033a333a23ac6fb09ba345a1c0c04513e60dcc4fb85f113f619e41e18475267614741c04543845601145348a6d0be229c44de83c306e64454404882f0a3a29942ff851f14be11f49408a6a8703336440485fd0a8508ae72a804507860e041158b89169e2dec5c289f914de17c434083310ba21d6c40695190306091428d90310bfa17fc5c085811b1a179c9d38b41078e0a422e8c3c310761ad435e92b10a3217f45c08d87168108ae1c08e550ba218e433c91111022203c3a990210e9a08ac4f58b4d066254642f892b1127609145a5851d0b02084c599422ba22220443a98679078621d4366880d2a32060c122822b167e373c6c683768457444440883c304551d363a983c316922de44f9880d2a32373c0c182451c0e363471946cd878608ac4fb4639808a0f0c5be89fb170e2d4433e85f127dd17460228a6914c229b453885f10a3653622a1c9f51b0e27a2238c82121ee20321c0c04506e6150c1c0804506e639541e1847110221d4c3f685d10be218e45368d9b16cd18e64fb89bd13de312a2e8ce5516922de43c18a688a8739541e18b4f16f62e144fc8a6f16d2146c2f8908288eb27ec4fb89ef0be25362238c69b222219f44fd43a38bf217d45bc43818a3614445a2437386e6274c1b988fd14910dce6138325288627ea0dec1bd24910626123818885c34c2c12a41178ce64c8a022c0450b8a045a13cc553121d06261e48477030e350427c4045808a06245bd85f90ce629bc5b9851712761d8c56b806b83d2448a022c189008a01ac114c4dd12ed06b621c8bfe831306b456885f9008a06240d68acf0a2e0f0c11484d327422b2a0d6c22903120b842fc8045022e06b428b85112afe134c5b0827908e906b60228117024a19c41e183732ada06b43488117008a0f0c5338543205a2d821b9c1170ce20f0c0d6863913e10b86114818914d22db408b804505c217ec2f78b3b16ee09e42698b63030e3652170c5170ce20f0c9d08bab16ae0c8c192843b13e508a60c4811700d625544b8896f0bf219c467841ada6be2eaa0c4c04509ba01ac02284cf12d619ec4b885f9127e0624288847112da25cc29e9273048e216a0c4c4cf12d619ec6a8406b80d606245b9851715ae2dec33983c30bf2485a0c4c15300d6062428b851116c21edc27441898ce201ac08b83c3035a08a456785f903c60622114c5f906e506b60358ad116da0a7c08b838105c101ae0d6851d0a2201140a981170ba22dec5b48b4100d611f429e8b8129ca49cc72583c7152248ac11484a30bfa0dd41d145d1835a14442ae81170d6e1744566886d270d17460d68511008a133c08b875503c2407c40d876b26be0d3a238c11700d611c412543738ce60f0c0f0935f22c906b63a687cf022e34540228a6f0ba22b5c0f084cf16ba054c08b8b6908ee0dcc5c086cd0f8227e45a0869108be56742c980930fca147c0d64373822e11c41b947e58d221b2c725833b21551f3e02284cf0e9a17e43e781168f831f0499847cf8ce60f0c3f68811203e298c2a187558d1a185445f8b528e9b011426783c316f62d5c33d933b022e17ec2f787ce8d9b37b433982b90aba1adc56985771b82091c9938477064217f4566875510da1d34366832321e90aa615487168f9f2cec2388b768c6715d412282128ba3060c0c38d6716d116363ec87e525d9159e30e93bc8a5711ec5a145238a224cea125c5110a3a2cda08bc0450786172426884df09b6045c5688ad51596255456786730be2078ca6e851f0a4238946568acd08fa14e42568e3e822f01142e481171c32092c33984db0786148c7868b710bf23622291c4db09be0f0c291896f03c23682291c1e90a2e148a293c2ad1e81148e2f8867324b246d48b2424b96f217d402285c909b62db40f48e19022e323c28b824b16f1132e092956c858b17f445f4117858a0c4c08b424b87861fb473787f90646092c8514117858a0c4408b84e9078614ac339863309962b5456b8acf0a2e34fa265c52b0ce6132c5c28b730be20a9c69244cb808a1a8440c881b0faa1dac26586b318f20ddc2c685f11b22231c4618f0d16e22d9c2b3875906aa15a42938523064e340a265c6a110221f9c33983c3289a5344abf851716c225bc6c8854724e6132c5b783c7064615dc89385d08c6719cc1e18a6d14de1f3c69f452b87862dec5bc8ad116da1a840f485171032206c319944c822f0b143488e19008a0f0c26e811715a22b5456b86730be234fc3508511102e2b3437094a5117e10fca984117808a133c34888ab16ca17e433984cf0d2234bc288851d0a5625dc4b3896d0d4214f423e8117117e204493989730bfa33f2295c1e10a560c8c36586c90a7a17f43b38b668a5707843ac8d9716d222fc2fe852a9acf11f4a724d2f878651343f6897716ba1d8c0f0834f06461b2c28f853d16d211dc8694b658ce60f0c5368a6f127e34fc2658a6506463762455cb7b16f22d5c4b8867b114f07841538d30858b1a9416283c31a2e) (q (ReplayFast.packedGroup 6 0x8e47e4495d92ba2722723c5172899165608a851b0b2a373a719c9f5267538661238a4c9c0f31e46e74d71a6ca256a6aec5ef2a8d15f694695690afa55826abcc75129525760cc8d568f7735c44ae8b1488b319b46ae40e181c2116214ec67b0539063633f818c8983193c2604435886a1eea513c0d7144d2d863338b609bdb117c2094de986ce3c8a5bec04516f90d1e3388fc685fb0bf41a3447f88fe4dfa148c51d0521378621e95da866b09cc19a48678cd2219a260c6af0981307e14a8c1e9bb30374ae8400f836e003a13dc27b279d1f4e37385eb1ae225743e94dd38cca33fa6e5d06d08152fce349866b17e61faa463c50107c2031c94588c6976b2ed4a264b618cda2d84a724dc1818e230a6dbc66f22a6127ca574da18bf20fea50ad25b14292fde1ba9328942b2fdc50a4d99a7de2bd26a0cdcf17d12a2e57a8a1517de2ccc54545838b0648c25f9c3b30b7d2cde28b8bde954f1444553490b8fb64ba459b8bf31a82242c50c4d418cfa1d4c9748d41166e4b8c5f94d978a225542206c4690819365628d85111419362628b8b149acf11f429e87b929c9357e40d876b102e1b84152935d24c5357615e86d90da21faa6aac2a5069a4f1ca204cc99a823ba46644bf39b9e2fca6a8cf6d15d5352e29e92c32949284628d8a10976b1ab432786590d522a24862894c90f7145c28e8bb484eb1a8440887db102619c4a26887b04e9177633885dd27dd351e28b8aa897db3ba45f64d458d1a35526a0cbf3151e31d457c4d3f85724b825fbcbef17ee0a045454d3b8a2228a25a8c51d16a133266648af89a5f146c28e8b8b8a222e2a5c8c51b0a3a2e42681c51b1a0528be28b8a2e9a2f14745014d158a36145c5f04d038a3a2e4a465cd5f1195334e2a791ac950f372c6db8cd31ded235e28d88d694232a1c5088be718ea2bc259bcb371475280628b851d140133f628d851d172d33c628d8de0925f146c4974cd18a36275a667c51b0a2e283a35cc4290d713326526828115e531e62fc85ef163d315e02a803293fb146c28e89fc984f14745704c078a2e146c5ee4b49812a2d225bfc4810e3d04d634c813496f317e42f78b7696cf14742888bac96c314f45b04b659dca2b0a5b0c4ad0d9527fe28e851113fd2d5658f824714a92d4e58f828114a92d462888ba8969304540014b478d5a1aa455d4b458bea17bc5bf4b3f8cb2124a0c4c2b90311222629e8888966f2c9462b8ab91667091c46e4acd81fe57024f4c2bb13d1299619d95b494c3501c0944a5f82160c224fbc231060d27d635686a914ad186e19c861b272526f61c789bc93e317ec57249b39a76140a2bfc5ef136515f62be857e93df0314157c0b3055d27ae18884850e3d27a611082230cc6436a4dec579072e1f9229fc53f0ae5269638f857d0fe515fe2bf86d8933b02dc06381f692d715e43f9496982960c224b3c69106763322495c46f1cf923f6018801f0449235e28e8b8e84eb1ab413a48cf88f61332465cc071845231e29c84350a01230e94f94f50a71140623e8500915702cc9354875893619ba436c47d0cdd216e36c84a28fcb198c45e416d860e05b418747cf82fa05ac18547b1803e1ec236cc1270db11e0e2ac81d10a111d56205899d081d177608a85dc87e30fc49f5474d83de018a395c5fb1d451b6608f803289570a7c890448585865252238c6290c4e032a1c0cd3b10ad0b8e35390ee84eb1aa4559422ba37a515a114c891126508566908ea1278d07962428b4283bb04d453789f916f601145c48ad703ba2dcc0f4867306620f0c5d591030ea217dc2f585290a4a060c5a08b8116ba2da424194e683bb04d45bd822b0bf201145c48ad714de19cc4fc88cb119e0f0c23881dd16d208a45a741dd8a36157433983310d0211c46eb90432062201481481d903ba079413984290f56147c9838e4b274e422209ac04506e6085413a82e3026a44443c18811101e206c3a985d10ed653cc0c38acd134a2d8209ac275008a0dcc8888811101e1d4c1c085d129e604d488888110ea653cc40785d11a8a07840c384dd12d90e0626e874c85c701143aa84dd0db109d602289fb137a274c8ae81e103d224ac26e89f0842b01141b9822b0e5619f41c0869b1022203c40d87530f521d243b584ab02a61d54417880908521e0c15c880d2a320854171808501f609d43e787e51a8a0d344d28199033a351c95a8b468fcb19f434d88110786210c50247839492352c533475595b233445ba44ab845613ac1c0c72b008a0dcc1e187550f06444441788110a3e1d4c1c0880d2a321f3c2558d45033a2812255c1830ce20f0c56481870a362b34255853b15951f3e888881b0ed620441e18b4915a2373c3e0c25d06990e061e18a6914c229246e78d450bee07641c047838ce201141e18a7116fa2d4428d84ab09ae2d7a3aac67d06e61b64888882f10122044407881b08521d4c3d487490ed61d3415c880d2a320b94171808501f609d43aa8d45224235744b48d47033a066495a475583064fe40c3853b15991d365248d5d127d1b6656c86d912f11cae022837313f627cc4de89d313d619e4417851b22ba147c39581d903d217dc4f88e4b13d11d2e1ee85de8df746dc292853116a90e067258a5e845701141e1822b07022e245bd8b8513f229bc33985f108e22da4114c5d104522082366c1310572) (ReplayFast.packedGroup 6 0x1a6c40887a90ea617d43858abb0a82305a10ac0b1030a15a40ce867d0afe1a6c40d876b101e408440887bd0f52019c095845f09ae08540d2909322460c940ec8a951c9611bc95a851f157e52940cc84f5154115a633e857f0d36204c033812b0ce215a45e2880529b21ab455f867d178a19c434d8813100a1ab440d876b102e1b8455d83c1878238b22bfc12b0cfa19c434d88130ad22c9c4fa90b28ad317040c24067830a04ac058806710f606740efc51b166d019e095867d00ce1a6c408881b0ea61dac2b4911503be2aac19287c1202d077e33e869b10361dac035419daad20672033c18500ce04ac33e80b111362c5c4fa819d15e61fdc2fa85c1164d0676092819c80cf04ac33e81df0d36206c3b58569222a29ec03390b68ad319f434d881b0ed61ab40358aaa83bf19f47f78e32830b04ac33e80b10ce2061434d881110361d4c3b5856903be15fc5598325202e1f0449d457f8a3613745f341df825615a40c280b10bf212bc26e851b03bd15a633e81850d36206c3b5812b0ad201ac62045698cfa1a6c40d876b10221d4c2fc84af1baa145c55544af8cfa1a6c4088497843e21c20efc67d0d36206c3b581a4830b04ac63c867d0162061426e8af30a3638ca0c2c12b162e31e433e86710d3620444fa954680cf07a4033412da1d234ca095c12b0a3604b40ef867d030a1a6c4088753151615a4664412d8b82125c7b7812d0a3606140ef84971ede4e3433e869b10221aa46a084af0ad31a346af4497892e077c33e81850d36206c3b5880f204220443f3875302561acc2b4845f042a284474d83752a3a04d41e3890b269217f432382951a6239e41a6456983be04ac33e8e6311ad15064ae92b4895f1aa45f68d40892f077c33e81850d3620443a9812b0b12556a095c67d02550a8e2bc8d4483bf02c426e80b1024a077c151857d2ad20e44110835584460052151c5ef05460612173c32521750a8e35491150cfa1a6c40d876b10221d4c3388e472abe375453b41df816204940c281df0bde1aa488a8b331a8d077e33e869b10221aa433885eb0aee3a6c88a8375253e128caa9846d100d061633e818505460a1c354869b102217bc6e785ef0d522bd499d94cf0542144457c90cd03be2bb2172c5ff11c90a8e2e0938d05462bc433e869b10221aa470342c5a78a3542151c185050f1374058426f8a7a4e120c2c6a90cfa06141378843054509be0588125035604ae2f7812a8357553c94e8ade833b0e442be847f16fe128a0c2c67d030a210c354819c830b19f405881250d5206140cecc7926750616aa7929f06ea3a6c6c4415d8d523572096c67d02571aa499d40b182ba02c44f08541126d02c60ae867d0d36206c3b580b112be424c192894c816319f434d881b0ed639240ae867d0d3620643ea8711101e1d2440887a90ea6204c4fa8a57016204ac579851b022a4d846dc849516022c34236812d0a76060c13794f3276e2caa096c1150a36226444b871b0ce21b9c58b81ab216638bc85e9475030a0672095c15d14ae0ae433e869b101e1d2434c8317025a133c9f88b0105ce0b94143822706462cac3a7868d02560ab459382a126cd04b6162867d0d36203c3a4815d14ae02c415c89f51022226444b88190faa1c4440986990ce21b9c58b85171c5e42f4859856915c604b420d8e6f0722044c67242c593ea057433e869b10221ea43ed8b1f18f2087c7238591162e196c16284cf15e6146c48142c582ba2c7c10f867d0d3620443ed8c790b22196c52b82b9101e1ecc3a493f116020b9425782870646147c48b8b2a83571b9c58b85170355076e6aa8aba834b424c1928a8882bb19c4354815d034a24a4350881110361d043b585ef053e448ca96944d126a24bcaaf81a7125a09a410e857c834b15040ae86a90bde54b44ef944d19a2147428889d516aa276a0cec41b1cdd05763548699062e19c433e869b1036204c3b58b5302ba0ab40ed82c50bd220141538355033a069c0d28f0f1bf239d4864928a858b15fc73941db8cfa1a6c40b86e110261aa433889610bde533c15090b31ae2259431b85110d1a17f445f895882bb05740ed867d114d076e0ae85e914562d4c33e869b10221f9c3a981db058a552c2ca85111992293470c888915d90b1633e88432a95076e15685e90cfa1a6c40b86e110221d0440986a90d320c5c33881db0af23ce4a6782a1216618dc2fe82c51b6223e42b68d49270a01d456c42c5834e06941348e75043a12842cf41df8d1a0b120edc2ad0bd219f434d88170dc2204c40886a90d3219c40fa85791e72533c1509547216610fc31b8f41163a224c4478895159e2b7caa785110c06180427481db03be1a3c2a38075072215f46b98fd908fa129498394071426358a0aec49702b934fe2bc957082bb2d4c33e869b10321c4440887530d5217bc7238b191b322b5403a84cf160604c40ae815f033234fc52c4e7983b20c94a5295549ce719f434d881b0ed620443a9894f1baa44526abc6990b912d562be839105ae4a7a24bc67d092e1a6a5a9c5c114550e3e1c787ea825704ac6bc900705c928ae33e938d0d36204440d87530ed628ac5a98e491aad2d4e52a8b5516a60ae418d8321164a0c8c0c181871616539429e86650d9528ae9c6867d0d36206c3b588110ce21eec8918c79162a28ac52a4e6f82c23cb406d914a9ccb))) (q (ReplayFast.packedGroup 6 0x18441544d55864a1b7a6a8c5f50bf22c826a7c6b32249292e617951914aa17dc52549c393865644ad24d2d848a060c6c64d1d8bf62f0a321cbc1135e316c5918d1d0d4e190a5dccd2d17962ee457386a717553536466886c9a8f2d544b149a98a2e26a2643c0671652279469c85ff0d02321a4e5cb8116820f245b4421b8af6086c4e54d458d4e17d415287ed224255526a0ca5d0572279a69ec5fd1b5524ae384892a9a73019c59489e50502296a0acd1eb1602056269bc6b520861d6c18f8a5a80d32f444118069139d34c62508c829a5b281c573832b179534ae7fb8bc69a53111c9664d1d964628e41958c5a99f731dc0ab8cb899f3160444885b50bc133de62c8e39164533ce25e84e6980b19a43328cff0b7e10e4708842d0ae52a9e2888c0516262a9c1928a2c980b339c19583311809339e89d89da99c32b0452189b717ea13dc61d4cdf935e2fac6188ab70e3a2c8a65dccbb137d335e76f8cf707763b82664cc21199226e2668c59511ba15fa664c131148d1c564db8e3912c50f8e1f187149907242c45a4c5f80ce31845628b3118ea291a1c7c397071d313e2c08621210a1792621c1e1128131062e88a4a937f26fc198832b149526fe4df832913a9302e1238ab687cb267468c43e387ca44cc6e083e295672acc53f4b379a222cdc7a54c039f863e2412f8e0a95672b9c5038c75178d293e5f8824715191e2e73b8cdf0472397a2c3c5870f162aca4e1cab1163a0c9451a4823ab0e208c19889c3149d2ff6353913897db17e45f64b3b8bf217ec59d4b8b97ea17fc5fc4abf957e2e2c5f54bed8bf62e3a5f3c51b17a12f6e28d851117b10a1e28d828697a356245dfd41306520cac4e0492b97e22f1c4958c18974f1a9c3568c83012a2a024afc5e512be177a5c5c37906fa2f0255fc37b06fa2e52224d00f08911e5e3cb85511e423a4c0cf8e0c87b311fc55f94c707b20f8a5bfd3ab21dd2626339867513112d560f181e116352d4e4d481e912c52d1e2d88332966f0eec7a64b3394fe281c5d7871915cd234e469895496031fac3c58b00965719cc6c04b27a85e177a55fc02f157d2c7e2d585e0961b3a3487843dd87ba140243dc87b17d52c063358ab30fd52bb635586ad153d2bae35586ad15452b8e624852918312afe1ee94c68e03146c3804abb8cce19b40eb8dc495670f542f24aa18ce619d45f44a958d5a2ae2545c5f50bf217ec5df4a898bea17e462c4797a8461e5c601852118412a1e2fa85f9135929ee6e38ed694ef310c1be8be094af47ac0ac440d8116024405780bd081929061dd8f8e945f1a4c22b85be92db25b44bc852512dd21ce2508872925302549ea45338a664f02403c059125105560aa880682b316040f2415582b2335c0aa8a2e945732f49e083bb1b7e000c515819b1c61079668681e5006505660ab8159145528c61df83bd1fad28be6708ce69457390c1dd8e4482b3056c0ac8e210776388a511c5812ae12856017839e88932e145a0844916e5284e2ad857286ab08842ce83549423183c29745338a6608dc5434a0b843e1caa4fac51d1409158e2b1947a935708442d594c4921b26ac699480799f2201c48649e1932a267c29889b8921b243467d45e7a0da3e642f349cb845a21bc8f049ab9f420ef47d24965a0da16a4941495f851a093a49bc5e10bc6024446648bf80ae298245ac057073d229645f9044910323044528877110222d249ac59d1251226e7e68fcb07763522371c6e3113524be5f88abd17fa30da494d355073d242e017801f0251240e2d68bfe918b0dbc8398bfe917f16b41b748a79a5634b41dc8d289137226c69e46fb8df646dc6f28b74913734dc1dc8d388dc71b8c1df83bd1f591b8e3718fb2913300dc01a8002912f35341dc8d4e9127035c0f64807877e0eec77743339fe2201c94d8d6085ef0ccc17b488f97a204c450b4889a9be33cc365487b956e28e45fe8c30888b11145e442f79816313c29882f686674bec19982f6900f4f7c1dc8d5a8fef032487947d588720edc90e85528f83146c35690f08e930df468e8ce88e5f19d440587df06fa163c32d8e508e3754741f3872f1c22392a360c6c12ac11b9e28e86b31c8e14445d346c1872251fc6b28051012e02dc07483e72121180eaaf8b8a8c0314445ed45958a3a144453a45898a221b022bfc51d0a222b722b4c51d14f115064b386910a7a22fc75d843707c202ec27ac02f031d0f0634888be850f1444576425d8a362be210ac51b15d5069628d851117a906164b38d0b1bee116c46280ca82574ae422b88bc81630b744d540678162019c09587bf14822784888881b0ed612ac4e5412b80ce02c44f08a3103d2395c35040b18162061426b812b034a019c668851b0d66282c4e0867b053e1a6c1238d311022069c43041a5850e06160d2812b030a019c058819d199d076e2888a22834b019c095952d145d06160338a0102571aa42f7944c8183030416c4067816204ac0c281db00ce085433e869b10361dac0ce851b03490856058818500ce06740ed812b0a362bca033c1db00ce04ac05884dd1721076e0c2812b0cfa02c42bf869b1022206c3a9876b0ad2067410a83c11aaa076c50a92e91b9e317c80b825d22410f06058812b030a019c2bf8569042a067433e869b10361dac40b86e1102619c426b84f5100a0f045a344f58cfa) (q (ReplayFast.packedGroup 6 0x187477a85810d1e38542618d77166a088c61b435187661874a6b42b9988a28e461881870ea22c8a0c5c51d0a222eba039c0730d1a0ae40c5947b0b82019c1a88e2302f20d1c0338e0d1c2e375439781dc86a31d3c9c3868d031651ec03385c10646147c29e887b06a211845ed81dd0dea087c14f940904921f8454c8a8d0f5e33a237ace9515ed0d4649787be857301cc1a886f51cfe38f47bd8dd502f2390c57682a10cea279452d8b0516521ad415c824708de1d1c3ad832104ca067c3e0476792ca172237ac68d00ce187411480670c4716040de4545a89a40043b5862286a301cc346854506a24cdc29e8d4b0f72245c48781cf29ca141c20185c90cd2209c2cf4351855a1514033868d1b8a36341f18bdb1c860d4433a85fd24820c8c22ccdd5054238e416a43e3958231745968c3b048e061c14f8f0886a3019c721867517b63dec6ea82ad05421ff416aca5b16523a3458840739d023a2c1a8874f1a4617049c381d720d618543468afb067a02d4064826b050a1d9c2a988db09da11f481684e9024a0f8c0ee929f08fe0fa422c86d10faa48d432382d9012e100c0b88df30d8654947398c771972087c0d9807305aa377c20f86f48ecf13741a8868d270e1d3c0eb833d050a032405a8afb1a46170430a831719fe02049d988fd0e7a083c6629341006518de10f8b2a86a318dc7408e8b0d1a0d443b38125253e172449cd32f0af20e3c4364767855a0c5c0fa8db912720a845aa8f4086a318dc7408e8b1ef63754799876706a219cc41090f71b3601146ea867310161cdc3ef82a1043e4d6ca2492aa8ecf3dec3b382ad1baa06747038b67054e3ccc459c463089232823b3cf33055a3dec6ea831703ea36e41508c9b1e8236c46a346378b921a3468585790c6e4e149208afb0b7e0edc5ff82cd28fd18de2fe84dd1d163a043468d67055a0c5c4448c89127218dc4f281e10ecd18de64489391ef63754552863718020c944594c8996ce366408986c08c6f0a8431b8c9b26312a9654c8ac114b62a940988c891b113a3612381871e113a2e0338e818d1a39fc0c5947a9cff18743468e7f0b91151635885450c3a490419e828b134539fe941906d0a5d364e1538d928ea307a43a84e7d83d2351a360d29d0d8137461b28dd09cf755341c7822c9cf32fb434d88110f524ad42fc85fb173939be10f8ab695db05e4721867515d92cce15680671baa3efc5998e0716ce0a9c6fc8c9b1cde143c6c44e73988a07a45914e6f812a2eba0c4cb51031138f65608a4317ea0ae433a8e3c9cbf05fc2994e579afa211c3234e21816a11943094dc1a10a37ac1274aed80ce37547bd8e210bda07a46e092dc95070a845964a759aa2553c99d40238d364cec40886ab0cae1ab457687db1506008c53a4e2ba332104a62cd47f11f92eee901853b039e2eea1a8cc59181631145918ab7147207a41a84185a66e0f040c2861d0a81354e2c0861d060633341b6848c96672ccc4c047b99a161a343dc4cf79c5633da27bc96313ca13dc52d47b98a7a1ee405d4a318bea1ff244bcd531462225a726c44d0aca200431d4e478d561ab44a34e458a362fc2447c88f1315390e5468a1715ee2fd4527909a9c7b2b046d78c4d288e3172552c511154929963488a649c47385c1a38dd502f22a3450b8af7149e388a715ce2b16451c6638c89ae9c671da42cf4d9b958236bc5218d9b187521ee5918e2b10f530de33587eb072a167a38ecb29157a30dc5f8871d1369062e6e2818b0e2d36267108d891c7113de27b8b109c6319d45784e2f8a3a2f2a483cabf120d33b633991a299b733b462d47178c22336c38b4e2b956e0c9451c4e0d9646315455b93111471302e6058c5498eb38348978c1918ea287a1f1c47d07c64a7a63acc75153106265e08c55156e28e461881891825231e0798ca68a03231c48e85009c5301344374e239c522082710d1651f2236ba5a4cb4912c538666bc890e9b7f36fc71580029c1b285c5f88c751519381e4f28ae7160a296c2bf8b1103122ca26edc56d25852d265738b4915ed1c665918a3918621c6455b4b6798ba2f245218c1d16ce30ec0c48ac098cf2c8c3dd8c669bab1ab43548abc9b8f26dc4b1898127ce25dc1528447012a31fc9554dc5a06e41ac3644c6798622adc6338a38927325444db893912c655ac4da4dc1955e0c945194db19b6238e26dccac1136e2cb45218c1d1bb63132367c24f212a031406486250d9d36c66c48f908d9f3d3c3674d99958226dc6cc8b2c9b1307846c44d9994861c6461d44c5890e131488086ca9b1b064c0e781d10d9536264a883251271343e2fd85f51791295e5f98a5699b747c43634b9199b638f468781571d65180e338933b0d362e4428d86031021119e23383329b030bcc7264769a2a61da26b8d33d08be1a4430d89672b3a479420580cb123a07bca5283e696770e645158b3a9ac70ca42bf4d1d8bf2347249bc02b073e52723a5c937011e23343a5803287bb0f7436c4ca9995250721c5c38b123a05a26a6d32f1a9935162ba895e95d72bac35049a78a36269a300c2872722351428d86009abf1a843388aeb95d60a1c6af939095d7204c40286ab0d5a2bac6af8a5089f328344e0818709f12a762fc8a9c9abb27246969016953b17d455a46238d5a1aac5758a510c462a726aac57f16ce16546aa89fe8553) (ReplayFast.packedGroup 6 0xc4434893930d8e24240c0856d076501e603c82d704e901e613a807305760a8c03c802900320f0486d822480f3172403982bb002e0c4472c8691060e12141518d5304ea0ce48428a650e3e0dbc68f862709c61b142fe81930e9a15cc21f845b1a5e2f1471682ad00f20b541f140798ce201e2151c073002e0c4415d82750d220a8c0148019015e02f48f582250b3a06745ff888120a2119a151c073002e09d462c869113d6172203cc0790c0509d603982bb002e0c441f7956d024a046c2e4869121b615e4719859f09f6484c0c28ed320d243e41514079a6560fc200bc0730552005c03c93b9057616949c184ea80f30aa403985cf00e60aa400b82f106962244499835500f20aa403982f106aa0d2c13a435580e6005c15482bb0b4a4e0a1a5c691057615e469f8a61117e088c2cf42f185e2005c15484eb0b56450a178c017055211ec1a585b4802f005c15480730d220d549dc93870c2a0bc43348579238a015402c820709d50d562e48073002e0aa42bc82bb05a2508472c434b80e61a4415d8d3f08f64714093835480f338b41a38bd31ede202c3ef854519be261c38e401780f20aa400b93b909d50bc67ee84c31add005e03982a900f2005c27582758d221edc6c691432406187481b83231ede116203cc07305520aec9c185850b0609d409386d9015e51cc03c82d3276509d603982a9099e0aec9c1858508f6288c00b85830d224a3c3db8ca90a9a36342518e2d152e18942d993a306ea0c8c17888cf0d8a17241a58df501162364207843f04ea385c48c891310d2227c3398e5a84eb09d43e9875918f10d2e0fa8e570a65005e1548073057634fc2bc86910b1a01cc15482bb1a7e13ac03982bb0552436c264833b064615e42cf93a30906121c0ca85832286187481b90f9002e0e541c5808b015e07c42994017855201cc15d90db0906450c30e8e2d0d224a3c2628d3f0bfa15e42cf93a306ea1704156846d178a4dbc3258b490696005c6e3464b978a1a446af45d58bf218da1c5c0330716331a264c69128361314187434b8e122d2438e84c90ec60a7c1a544c98f521f9c2498b9517b2293c2ea42d585aa344a1c5c691181a05140c9833b061d0d5636893568553139c03984c906aa0aec08f812705520b4c4be84e900e60aec348838b267a08c401942a986aa049c08f80730992186c34882bb055214049c3874f0c2a1ec419d864b04621b6483980af0aa60aac2b586468c9701cc15d869106aa047c16994568553049c08f8d4d0551132626484e688b30d1c1568aeb17b611622c6c8bf0b3d116622c83e28a83553438f822c899301cc15d8355093a436c2e443c1804e00ac24641ad8c2a4e1c0d68ccc86ab13a434783c106aa150427388fd0cd2163423e849b09921c6c2e445418d1e0d5439e88fd07821634039864b091a24cc2a0464b8d1e384c039896706aa1cf40c786910782342c15d849b21fa2ffc02285c9270e15b451543558b1a1bd432580730b1a1bd42a085c11a161a3c34882bb21fa16742738bff06aa02bc44082d108cd1bd630e94c48d1f13a403983c1251e139c039849b27f61d3c30a82ef180916d603982bb0b6a1a3a30cc6c10aa60aac05e86188d97027404d801b24fd0f061e084e68d8302cc811468f80e64a3c17793928c4b1a4418791370d950f06274862500e61a4415d84a3267e4a3c1e082ef0b6a4e4a1e0d3a30c4a01cc34882bb12ce38fc2e48df71a164e141e0856d0f92363432382ab01ce14ca325c6c109cd189603982bb0d2219bc2cc859b27ba139a2c6c58d00e61a446e244fb8d6213ec730458d80e61634334889100e61a4430e81bc8ba7126c273458d8d2253fca8386252725153e4958c548a8f0a7c54143c9978230c41e48c5484c7098c999909289ef046c090803288d717d471344618b1a50221d9c99d20c10b563f387ed0cea192c5f88a4f0ba50a2e2fa85fb172508a62fd85f514f901ce039868f0452151c365890f039e4aca114c2d5045201cc26b828b1c5a019c79993870b82147c269887b03ba388c70b872e851708a4039868f0e2e2094145947a85ab01cc11493b909d608a4039846b045201cc3478d8d099e4e1c3a785c10a9e0c8c18b833d051651ec71680671e66319c70b867306a20b5423c8c4886a3296c5d58aae85ab07d473e8ef91e7a323c0c3831917562c42114c5c906a20b5403987d50452290c5608b2d09ee36bc5dd84d719c108a603983510af21a3c033861d045253141d985be86a30b540398461165a019c1a885c888c3172416a807306a2019c5218ac108c213de62687510306061c41e8c3a88c30b54039835100ce1a3c8a18bbb1b1a0ab481b83e286a315e4347861d04524a0c1a885be85ab172437a807308c237543dc8b290bd20b543ea8ad715ee19d428d84f71636113415092aa89ef480c5dd84d7064613da16ac2d50dea118415087c085ab1bd43dc846100e61a3c5dd8d8d1b8a0ab415082d48f731bd42308073054e1efc3dc8aed0fab15e49468d73059e55c23dcc0732406133c5dd832317b63dec3dc47bf854e1bd423087bf054e1f061568ec72946375445947bfa94601cc90184cf06461c243dccdd5208619d472144618af201cc347861d0452531494184610b7d1bd6039868f00ce160430e82290b7e1724a62928308c30d441d9c3b30516334c19e43b38766)))) (q (q (ReplayFast.packedGroup 6 0x5de18b82d88097008c00d809d005e005c08f848105b2128c18b84dd073a012c2e082748097005c16c831709ba05f40bf83750246019c34d857b1022206c33789ab0ea61dac2d385c1250653141e38245031206b40d58a01176e0b9c1cb4023802e008c025821b0546048422b821902ed0b561cc89071fa905de4e7833f0732241c0bb8fe28433005c4e7833f1e361c242e08219055a151c6878c9f0d6a1d6c62f90431a710a8e00b814d0252015c1518e71068e0cfc18b89cf0c863f8c76b94f106fe223a151c0170b820a8a10dc04b0046005c09184e70242115c18f84e700ce005c08981210432217c033821b0d4e0dbca3d8245024639e416a436f9516048c99d42d585aa077210dccfd1a3a048c1b74219845a26ac8738db7043621bc2d3862104310dbe338869b10221ea43f686ad0cb21254547404b8046217c00b8125029a012c19f8317139e380476b809529e10a8e19f8317055a0e2a0c2cbcb19920d2c151404b8766008c025818506de11f4092831700ce0f7467c907523b607748e383330c8a4eca1d9c023009606141b785c8872f14745cc438b8a8e273c7e4436f824a17042d791db062e0d8615693b2854702546d240bf958a30fc664834b030e3aaa025c023032a012c0928113002e0cfc18b80bf139e1c64114c21f1f0102fe033831710be1724a3d824502464c5434d881110361d4c3b580bf267633444ff40bf867e368468e8a4b1e2638040cd834e80971704011812510be044c18b8d9d1665008e00b82d90096008c11482a3017d0d561cc89071f110d2e10f8c5a817f0d1c3848f1b1ce2208487b88050f561fb43b1834b139e0cfc1cc81dd120e3e2405f93ab20522dfc28f85fd0852395c70583551a7231d455943558bfa18b42e5858128f6091410881bd1f56199413e85050c0e060c0c7875f1a6e06bc48840bf948e2b1405f8b308697273c78d8347067e0ab467b8547043e3de2151c12300ce0374151860f28f6395c122833983ba0b5418fcbe719e21a6c178c3b110350b56091833f29b21a6c408875328224de41fd8ba726750a8e1cc93fa82e31ab40b88c94845f0fec4118bd100d21a741bf86a70d5a2a020b8c21f157103760338581067e368468e8a8b0c1e51ec1088399037a19940338a8b28f60914a8d862d17da1acc2e5831702a6077483686a1105e20240b8817f1022206c28f84292a4a335c3a987a90ed614140e094ad1496060c1a7834d063e09cc06e86070fde1d7c38386fd026e21fc11788788453005c19f85790b82167c156837526de01a45d382290e12151c6878c9f20862bdc81d8b048453005c2bc859f26de0cfc2e0837500d22e9c33881230d36204440d876b04521fb467e89fd1a0618e46784229802e170416c81230d3620443d487530af2167c1ba80690d660a2c11482a306c238fa151c06726de0cfc18b94c5048a0c7c0be8dcc8047012c00b833f262a065469782d5068e008c4e78e7105460bc47588e0685e3273c19f860f1cae0e644838e8f1c16067c78f402385b2012c16a8d2f032a005c091802300ce0c5c545860f2a36395c2aa817d02fe2cea16acd2f002e4c5419f85790b8238cc2cf90e70b4e0dd403481ef00ce3efc15141efa98a4a0c12780c92731012e16c8317002e012c26e929f08fa4dbca6381ef04ea17046e8947b238e16041ed8e21049d09d64e7833f055a151c6878c9f1bf602545dc41ef85b20c5c025847d298e0f1c1ec929f06ea05fc0be801709ba048c033869b19f2203c81081ef073a09d40d68a011d8217445cd4275a53e471c0338da11a3a2a2c85a947b0a3e093c06288c283df1a6c40d876b10221d4c033936f06ea17041cb821b048a06240d68a011d822b7c31c8bb6835b1a6c4088791267653643568e0f15010626156833f04521b0c0c4878b063e067c6ee8cc3047637ea0c4c9c30bea17ec0f48ae48097005c19f82d9062e4c540ca804b0316273c0d68e7104ea199415181ef0312381c154c6731d610a8e1568547193e410c5888b31160a5004573427589ba128c9b78796835b17049ee82ad0a8e4dbc6fd8f11033e39da025c2d9062e005c0918067009606b44ff85950afe3554a3d824511b907be50885552a3506b6091931509ba4cec6d08d1d0bf2232c417404b832a0b6418b8067135631cc0254185824e21b4466850080f33ef47b982351f29012e0be8e5e802f01cc00b8079009618349c385a509623f72025c01700e61a440c282a300f2005c9c380730c360aec1888a650d22186403c80170b82061447e80730c360aec1888a650e7a063c3488d0b09ba12348e280190242012c0288059019607bc83a8a2b0089061603c8615002e17040398691057655b41f78125023606b42a5818517fe3bac1c080af28e624dca2f41ad80f2005c2e0807305761a4418881ad2ada04941f78a650c364e1c30c8d71177a38b40898275120e2f6c2a78b0d18722faa13acbbd1c5a180c2c4944c835b160450885b1035901e62e480730576005c03c860d112224cc0a184d70622134c86d827508da120c03e88671c5a2f4c98f88850302044c87888f7111a23d447788ad0ce2306a13ac5790c1a08c415d858309a61a44ab683ef09ee16ac2cf914320d2484a03cc0730d22005c13a807905470a8c0c284e2854704948168939253d01e613a807900fa01cc00b85ab05ae) (q (ReplayFast.packedGroup 6 0xd561508a0a853b129414e43518cd210d21a0c4e1002d0ce64368e40863f11fc6fa431d8d2a13ba18dc05f108102863f180a085cf09fc35c42d581be412a0d0c08d03410b2627a8dac85731a6400b42b79a4e0eec7c241718bf205c2151d32f08fa22f20f7c51906f207ba145c86f136509d6472927d0bfa52ca12ac5fb1759094e0a993a283df19c40f788110d36193c87141ef8f5207ba11bc0c9211908be34a906b06820954129903705c2085c0648eeb2926131c67f42298c22531210dc51d07fd08660f48ac683df2cfc3f6417f8a3a383a0bbc5a90aaa4a0a05fc699002e05dc15d86950af202fc188956d0b3e436c8a9814109ee558c0acc1651f71050611890f91cb2506c0a09278817f1a642e093fb02ee1a6400b85c10d42206c3b588110f5205fc05f83750af20aec33890db08da05640de860082b32ed4249870a817f0dd40bb85c10d32005c2bc869502fe0aec33890db08da1a84408881b0f521dac27393810c0207bc249839502b208c48c9942129260c8c81380be83df1a8440d876b10221ea433893150c025134249828a837b4e04273417fa7ee05dc15d817e830b15fc0c29092835b310c89141859ac616520bfc6950af221d20becae903c2260a0bbc6990096008c033822d06ea15f400b817702fa444440d876b02fe203c81088110f52019c2bd84a7030a20242fe892313b612ac4e24185894e019c5f3849308da4a4c673417f93ae12ac4e0417d8d32012c011857d00ce08b41ba8177002e019c2bd817d2222206c3b5880f204220443d48753094e05fc40485fd0bc2248c1229519212629420bfc4a700ce2f9c198832b09262944236929282fb444440d876b10221d4c0338bd1101217f42f082452a32093452641778d32012c011857d00ce08b41ba8177002e05f44f38a190d42204440d87a90ed6129c8918a2d03d24a8c51a417d8d32012c011857d00ce08b41ba81770b0e30dc2bd867d0d36204440d87a90ed6005c2be817d0a36124c2368ec882fb2f4405f417780ce15ec34c8017024601a434d881110361d4c3d487bd0ed605dc404882f0bfa17844919283048a0f1c0be831b2a32197c6ca849309f105f6849940c82ef1a6400b8069017e146c0d640bfa1262be2025d54d00cd008e011804b017d05c6888880f0cf21a9c0bf933b15162ef40b8817d0bf6280a06ec0dd0d5a4cec328863681bb12bc4e840bf802e05dc06e9111017e203c40d876b02fe06148498cf0830b005c05f833f09a60c5c114417f96a215a446b85d11a2d05de06e94d91b4219e43538d4f2222206c3b58a8b00ce05c40bb817da22220443a98c092a3105de8498c2e82e317ec53c40dd81ba3b042678cfc81bb03743568d1d2676194433e8a0913ce1cc451d40dd9a3a2ae452e89d115021cc433e86572675012e025802301ba019c05f8809105e17f428f94c5045a37ac6e081ef210e0314241821881bb019c4d5822d002e0cfc01184d3062e4e8c0c480bf937e17ec65d404b802e012c67e867100ce31cc1168375135602fc35680dd1412279c04a829f052217ec1e386b523c21d1c1fe40dd8d5a19f434d933b10361dac0b8909301b905c619280dd8bf62ba205fca5d13a22a0414f85fb012a445463d8c7d190208dc91b8c6480f3063c6dd404b8046134c0338e7b045a21cc0bb4023809602fc06e802300f21c2400b89cf1ce23c6c1a393ab21de17f4814851f067e1c241a38e71002e3c6c35a875b056e0e6448383551fda0b247478e6f063a067c0cc8e0b13b23d5206ec0bf00f2012c01182b7002e05c476384dd01b905c600b89cf1ce24eac78d80dd09ba05c43398a39156e2c8c15c8e730a8505c635a902906a21d6c28f942308ea0c7206ec9cf067e39c418b8ca51f02087c32140bf809602fc03c80dd002e1c242e089cf067e3c6c156854702fe327c8218c73190e2cb206ec5c11a1d02fe011866b071e167a03cc0170096008c15f8bcb012a01e462d834b017e2fe41bf833f139e37749b78f88817f005c62d8673179617ec78d80bf139e2cc426e8bab18a102fe0a6818510be1b2c9b7929f017d01e6025801700f22fe433a8bcb0bf638bc78d89cf16624b742e08c6280f3012c01182bd0cda005c73d838f04aa128c42f812529c205f2025c017004619ac03c804b0cda199c06e81712222536440d8be7076233c20b8ccfd067e048c1178171267503760de8066809701e40258017004619ac333866d00ce13740ee81bd02460374353869b2676203c50083970ba21b9a0deca8b013a35fa06ecd1d1d821a6c99d88110cae1ab43ed8ab926f62a0203cc02301ba005c33586670cda0cfc0338c73045a0dd44d58ccb0b8206f4156862b00d2248403c4219831e14120d6c499068a2a6c583895d14410626a448f8081bb39ec033404b80ce008c02582bd0cd62c9c333809da0da2842025c5c90046019c73d84e68047005c011802d0036027402580dd03120e844e7833f120e0d546018907042251bc7d5823505a9062600b80230036027406e804b0e123c6c19f89cf0b8205fe15685471a1e327c8218dfb012a2b9a0becbcb199250cc04a8da881bb012c011801b013a005c091817d0236019c16c817f074216049fd947b0c1e09140c480dd067106ae0e08900831300bc0168b270bc223c4309824e82ff008c033804b210e08b20bec04b09cd) (ReplayFast.packedGroup 6 0x4e8c6cf46258d4a005a2d9c6851af216cc656462186264a3a30dc1d310a11866545947b1779185633c933a8c2317d4233c4671eea40ba301c65d06f2363a300c2451e5d177612389508b9f0fd482683ce8b6b02d4059833c8b67074c70c45af882e0fac41645978e5a4a2a2cac76d06bd1096381877509521094aca883e8b1f00ec03b953501ae3cda2c6c1c9039632b22c4c2a1053e2bd22c1c2a1053e2582157d2c7050a0aba2bfc51724b115a66a585928acb0a7c1508b0284c70a7c1314563995641b46d9454fa1462bec712454d923a36b22a5d15b018a413a2a2c01b142914ce72787f1121d149683e8d188a4702d48fa451983c6078456744afa78212bc1de8cbc8a03381466083bb1c0513ee7438cdd07763a1215bc2b71f0513e6a348def06324d421ffc66507fd13d621e917089df3e842128fa689934d1448f44c596822b5c261c29f0e55130662d8cdb1ffa2ada1e4cab718620f2460581871e1512c66df8cbd077212be36e8f010dba370c71a42c38d2e0b0a24cca5f0cdd125e1c884e4891b17d44f844879b96225a242cca3194112062bd892288cf17d498c920088b316044488b1e88972df42928b628783221c00b8925113e558c19483c084bb1a5412e417189b64cbc26882bb017a02e4013868b02e2515c2a985ab1c49112610f8748888b394432d811685e717c460d400380060bcc1308e6a85870b0ca4d44358d160ffe334866d04550ff622392b687e317c439743dd8be211342b288010c6906b60d6858e87b30f1c7f043d5a0da46c420841ad8cb206b43f043b39f163e341de88a687431124626844517090e565718c60871704a494742f187ae423c9bb895f003a0c3212ece5901fe515a04ec09d2a35076e8748e2a835b1ebc73641718576009c05c956312d102aeab185a5015504d6064829319c503761ea803280e719e491640698d3201cc0348171026a0f6406e41718d3201cc03483f10ce64c540b881ad0cfa1a6c408881b0ea61dac0ed85f1086a1fb20edcac316ca27220d6c0690d3201cc1f88a45145a17c4288838a82e30fc434c807313ce19f41ff413580d2019c2c0869900e60fc40b8892304264a8c2fe824502461a6c40888170ea61b8409a81ad1aba112c56141ad8ea62cbc52e8d4118960c8412e81832a4104d6522844b13cd037634c80730d3620443a987db02e2019c2c08213048a01a41d983a12822146c06e4069826a01a4888881b0ed619e435383f10b16076a09ac0692222206c3b588110cf2019c2c0869900e60fc4339858b026a06b454e94d90c022a9c41784cf281a144436f8aa2826b01a4888881b0ed620441f8839507fa0f7485d8d3a80d3019c2c0869900e605c42c5892305e217f423e848310122efc034837d026910d655390ba87ff2cbc58985f10a450f7634c807307e20ca41ee43fd8ce6276c4f189bb0be236d20edca75049a076c1ca43f187e21a64039806702e251ec10883fd07fe1a64039843507b2365c34d88110bf2125a21ad1111022206c3b5824d0d4e076c50243ffaa9e1a6403983ff16260f64355912487ff553c1ca43fda8f6546c2c0860f23d6117c3098647049e4264155801d005a0af42b991a5145e4ea21f8c06702e20f8e1eb951a85733574491875b0bfa0ae21eed315139a27444e285f10cf2148a1edc58103590f66328864f0cfa28d42fc85170c6d0ece3578d4e874311f41eb8d35298e0dd40168d450b1d076e28b81da871f11f4178c923250217f4a0f41ada22220443a993431eea54620c2c47d2a8105c62c5817082fb0bc488841719aae05c4011821d0982019c34c80170bf205f4504911519fa14445d88eb90ac505f6011821d22225364408881b0fb61dac2cb82d706ea0e8494f818482e3008c10e85f70a3a4c5a011c699017e05c40be8ae100462ecc0f480171786457453c4023817e05c40be8ae10d32005c5e180232222206c3b581ad11ae132c4bf81e1289615a20d6c0bf02e205f434c8017178653645de817d017e05c434c80171786008c570911110361dac0d68b8f099639244bf41ad82fa02fc0b88699002e2f0c011911110221ea40d68b9d256a418c089956d12fd06b6011817d017e05c434c8017178619e426b838f12fe1a7c5d4417d8a3a02fc0b88699002e17ec0be94d9182a19ec0d6933a82fb05f40b880bf0bf60f641d984cf1d850f660b880bf11ae0ece34c801729b222e41d9829f09ae17644d840238d32005c19f80bf02e20fec01183c1a8e637c21d9d4d9117201ac623438f857616049c042b9907634820d6c6a7152905f605f81710d32005c59286790d4e309c2fd933a82e30ecc0b884cb0d32005c1c781ad15d205f412091230ca234020d6c5f9076605c426582bb071e444440d876b10221d043ed94d9057206b4ac0915c857315fc10f82b90b210ece1d98de70bf20e2a1d9c38f0bf21a6400b83a1172e33f454086ad0d3a17745d284d713050e8688894d9103633c428d876b095629ca1cbc09526e50ae62ba869510d905c61c782b902e20e8433e869b10361dac34c8073049a0e5a1d0c69900e6282450089fd2222137440d89bf297e24b20b8c699002e0e3c0b8839791ce1a640114171a9b202fc0b842b9871e275415c8ae922220e544078cf1188215fa1cac5f929b10e3e28e85f70717087c98b4379848a50621b7cbf7253d))) (q (ReplayFast.packedGroup 6 0x1c79880eb2bd634cc7cb805f0e363ab404f8f0522b23e7238dc07b01d23e943cd871781c21b1e2d48fa8867b3e5c05a825b0d8e4eca003c08301d23e947d3841b016a0cf425287170eda003c02f80071a6603b47cb906d1f460fb41e6826104b6172c7b582571f251c5e03d80e91f4a03343cd845307da1b9e8368fa2867b3e9c0db808301d23e9420d807b019a1b9c3eb93070f3613b422983e907da0cf2373c07b097e22ba303ce5d0dbe3e8a19ec5551f4501ee37385a90dce02dc057807b0e363e7c1b1924f0b46464c2d684bf09663b1438b833d1f2e039c0788de31e62068c72e805717e50cf60308fa71f5203a47d280cd016602d405786310c0e378c02980e50fa23cc419e8f9d24a62284173460781d23e947d4863104e60a547d38061083a033405b8083227e0b9c3e58f9d0c0e172c1d2936b2602083c9d9471b81d23e941df8d330e2f03b407180eb0e2d01ee0748fa50dce02dc43584b71f3e0edc1df801f1a6601ec38cc0ed01c61c5e7988f970dea378a373c0e91f4a24347d083b90dce3e7a385c16f1d8909661b28eaf073a3e4c2ce82591ed51bd613081a31ed639740ba90fc8dcf038c6f180eb1e624e8c0ba869c8dcb16a47d046df8336401478246dd8b160112074c0f31e6203a436dcde303463974368c0b303364a2c78246cf83363c12365c0571af51b260a98da302b612ec5668e5c875f34cc79891d502a6368c0ad8e5d10a2129425f83af1f411b1e8428f928d7f456476246b990a2397234fc4bb1d891a760d18e5c8bc73cc46998da302b646ac72e42f18d0a38948f886c885730f5c198869d0bfa36ac2f1851f048a1ffc88f951884930c948868d5c83bf1a2c15d83131da63eea0bcc2490572301c034817903be171468a41df8d3e17f417889a71bce2f4c2ff8d8703bd1a7e42182f1134e09246678d2110761dac17889a704920934667469d8d020cc435e88330ea65464696880c8c671c7c05f42b985e2269c1248ccf1bce2f4c42185c302f2019c2bd82b92ab50bc600b82f10b86301a178cbd31bce005c10f82f11a2a0a841248ccf0d66210caad923f0fd254542c8863303bd0bc617885c1180d0bc612480690b8a05e2124c8431bce2f4c14f955b243a1a742e28313055a170c603821f1eee092473481df0b020bc234ec179002e269c348d119095504467088a910c1645d408843e187c21b92158c10b05610d56353867306a91a3e19482628ac71a9c75b41d78d0a1b1c36481d725a216046d9856309ea2ffc10b90948ccb16741cc465f89fe535232dc49b073d000e67d80031b011966a6292830aaa543a325c5f524010ec61d88b8515aa005c5c3911110361dac32c43b195aa18dc5c383b1065229b21d8c64b12ea136456a8637170e192c4ba84e116e200c435f83b1107519662558a6c8c972b540a986a50c6e2e1c156829f14da192c5b881eb1e823df4a014651855a3d72327d4b51b15192e32584db1699192e31b8b8709c225d456a84d500624d840f087568c8741441f780808c730cfc7ce462385a202fa2f5c3130bcd0dde1568f96806317ac5ab85f9008a2d7c01885fd1596087c1bb8b5d0b8a2d6c90088030ed612ac53143778bd62d5c01886991c6e0ddc3078b5a8bd700c42fe85c316ba005c5af8fb10b822d6a2f3c31523210dde5ac858b0aee17ac0228cb516bd00c6565803113da0a7c2f3862306ed18de2e180448c4700c4565829f0bce27b42c085c316ae01142fc821f16be0cac21382628bcf2b2c4f68b5d002e2d7c0d4d119278d00c656586950c7200c45ae80170c6e2d7c05f86790c4608742e082270da62d6a018c639062617145ad8565055a17d42e18b57043e3ddc018822519362b2c02a822300a239d40228df914c62d7c0d49572806316040188eeb0416179a31ccacb16b218e42e285c316b62d5c0228b5f0bfe1b6a31ccb5d002e2d7c33c94cf1cc62d6c2e08b5686ef2d6456585c30b8a2d5c0228b5b06ee2d7c15385ff218645ea31bcb5d16ae01145af911110221f6c40b8737130e087c5ac86950c462b2c113943c8c6b0a7c1508b208c572e2456b832914dd189644c80768ad314a4875420f8cde083c08688c88a930194044841f0ded0f860f181e11631053625f814c8163005c35282d90cd619b400b854f0b8a0ab49d983e10162428c6668e25103e12b421c898f096e55921f0c0170b8a0ab42a793b311f20b6415e86250b861a1426d834109aa2d84a7685488163189c30e801711f243a416c82bd057e19b431285c50fea15a426f816f0162531c1f08e2908250f8687482d907c2007c82880b3247236ea2b4c6270c3a005c47c82d9057e19b431285c50b6601fc9d18831003e03041f094c70161153e2d5854e8a9318ac6858d8d008a0ab42b98569233618dc31a83330a923a0c05a8233276518d683f924f081515a668580450c6a18dc2b483d508b236ca31bc2ad0732160c3ae46358c6a0112058c6851b1a170c02280b1211636ea315c6cf126502c65e982ad0d6e2a1c72389890162446c37289ad0b06087c7944625802e170c0a9862b0f6e18dc31284d50b66367a31bc6851b1a01140a9919b29da02049d185b501d6428c2d484b08c57005c31585c3008a054c342919105b216cc27282bf1bb62d840ca93d7233653b431ad3a300ba12c2315c153002e464406084db0b66) (q (ReplayFast.packedGroup 6 0x396252800701d23e9407284b709763e8476281bf01da34cc6349077032d03b60df8fa1000e01ec06680b501da03ac7cb8f3103660ea41368f9303f7085c12741bf82a64e8c0a980071a66055c72e81030d95065e87d84ad1e0904ce1678e5c81cb3e7405780b7016a04cc79887851f2e09c40728de301d634cc02f8083094a001c03d80cd096e12ec7d08ec5037e0ea437e81570efe4ecc72e94c9041a040c4648fa282673e74252807b019a06d40998d3301da3e5c13884b709763e847628253075104ce074804d1f4903960748fa501c603946998f31009b12dc12c8fa08073038c6f180eb1e62068c72e80b3065e066c27680391e09001e0cb8de3000e03ac79880ed0dea3e5a01ac6dd0709003636f8e5c800f065c6f1800d1f42001c03d80b7016602d40578d33001e3cc42b68785009a4ecc01a8f9f026616747d1804511f6155c25284ed1d3d00d679880e91f4a106428f807b019a32641ac803523aa054c8c04035806a1bac37887710f4a0e1422a857f08a504ce1b2856d00b216747348d43008a196c1ce88fb03f612ec25c831e809b02bc05b8007016a00347d08197001e3cc43c28de301d23e941f483ed07ea01347d1400f9bc634cc0748fa5083201ec0668c9903b204cc12c800f0f121e7c13b8f9f067a114c0cd83e907da3c14a828fa2867b03a47d2855d0d8213b419783ed1f4613fc367432f8166068c8f7860684ef475437587710dd21dd401a841907ea475c0d184550cc2069c2fa832e832f0034003807b019a038c07380e51a66003c0538f9f00a6065c9d98077006e39742508934832f001c0068fa101c6039400780a71f3e065c3744259894a12ec5138ec4832f039c071807b04ae3e8c0cb917684af1dd4a7d41978b3a4eca053c0e31a6603a47d28fa1083203347cd400f9e621b24699400d816e001c25b8902800f02dc003800d1f42464c2d48dd320e9003605980b5016e03a47d28fa70ac23cc43948de301d603c40068fa3001e0fa41fa804d9f3e0d9463693b2801f00347d180b3016a02dc0748fa50ac23cc43948de3010603ac699805f01e23e5c20d807b04c2096c7b58f9322de095c7d485cb04e618c419a89150a5a18243d1400d81d23e942b08f3101e23e5c05980b5016e1ca46f1841b06ba03a47d283ed00f6033405a826104b63dac7c982570b960f343b6879b05421152003cfa7000e3e840068de3001e3cc407580f10679003e053808300ca03a47d2841b00f603340db8197001e1bdc3cd813308a634cc1f483ed07ea03b47d18f9f1f2e013412c4197814e03a47d2841b00f609dc69980ed1f2e09b47c983530f3e1e743bc8787075e3e8c1ae83ed2992238c1e584a91e0a13b40cb8ec4875f02d42ed826104ae3daa1a9c07b01d23e94066845307d20fb42d38fa284ef06dc05385fd01d23e9420d807b019a02dc64b8c9902661e7c3e3845307d20fb41fb83f907ea3e8c7cf836527323abc27682770a6e14d433f90ee826701bc0ec807b01d23e9405980af0ef21bb48ea81531b46056c2f18e5d01fe21442528697096a475c1a98f9f06ae015c2508cc50715029e0748fa5083601ec0668fa9014e3e5c07880ed1e6234cc0998fa307da0ebc22941339f52029c7cb80ed1a6603c4798806500f603a47d2813308c220ac1d7c3af0f3d11860538f9701e23cc40db80ed1a6603a47d2841b00f6033405b86050b9e3e7c1d7879f0f8e114c29b83e909da4e621d7c07b01661de437688ff249a47542528ec502a6056c35c41339e6206dc04180e91f4a106c03d80cd0166003c37b86e90ef20eba053c08300ca03a47d2841b00f6033413980e10f361f5c04f8ead03823e7435f8f04801b001c7d080651f4e01ec0748fa501ce03947cb8f31001a3e8c04480a71f5209cc31882d4814f3e8c1ae80e51e62039c7cb80e31a6601940748fa51f4e106c03d80cd0bfa029c7cf936f07d2114c099879d04e21e1c7ce949924ca3c12053c03b0b5e0fac3cf879d026608ec3b9878704da0e1423091d8801b039479881b701ce3e5c03280e91f4a106c03d80cd001a114c07083e91f52169c7c98ea70e2e1de405345a79d5e169c48e471781ce3e5c1ac8f9f00a60962053c0e91f4a038c40a8d32801b039479880e31a6601940748fa5083601ec066879f0f361de438d800f00023ab400681531b463c141d584a528d5001e7d380070e2e3e8c0538de30e37038c0738f9704e609b47d48f9322de4eca053cfa7000e1c5c7d1836b015e029c69980ed01d63e5c798827304da3ea47c985db20fe09840d18f6b1cba547c1058c56814f0a5c7cb80f11e621a7438b8fa3014e03a47d2841b00f6033405b871d0dd21bc43e287a508a60fa41fa85550e363e7a38ec06f00f602cc39891d48e2f03a47d2841b00f602cc38e879f0dda1c5c7cb80e701e203b46f18f311a66068c8ea8e5d0e63054c6d184bf10a11c7603d80e91f4a033422983ed1bc6039c7cb871784e61b1a003c0e91f4a3e9c03d80071bc6038c07380e51f2e1c5c699805f1e6203a47d2841b00f603343cd80011d5a054c6d18f05097e51aa000c05f0f3e1e6c376800f000201da003c0e91f4a3e9c20d807b019a02dc04180071d8a01840e087d70dfa1e6c3e6845307d20fd41f68f9f1f46155438dc4ed0a6a12949274007810603a47d28fa70836033405b80b5015e) (ReplayFast.packedGroup 6 0x56e204815b1bc5058e02b84d90251056e02b819b126a3c142cb93b282af12940978fa100160ef40ab8f31009a289c7d38ec50ac205944b74157801604bc7d084a518d241dc02b803f0016001c6538f0521f6416476241519dc6378a0a6c0ff1d8a04047828151094a00fc8438545025e3e840a684eb20b605d47988d33144e3e94204819b1bc50536344814c82a300fc2a284e30d4605362cc9406825f015c01f916b01da040c2bc8d0d280e1a1c27140ed81da015c8b583630c66170c2e0854706ed03b602b836322d6023c05e939d2a9a3e4c1db85c30c1a019c264403f807e3e9409783e901d904be01f8fa509423e7c078848f001604bc26981751a6600eca9a86eb0ee219841c181379f420d6c373412f807e3e942508f9f01e2123c005800712de441c699803b2a6a1ba437587030ee219841c183891f4200441ad858b1f460114836898f12f2129425f8fa70a5a04dc76240f1800e0efc8fd8d3281db12847cf800701c70fd44248de2807f002c003803f0942038c8e9846308ca509c7d084311f4e49cc39f936d01da00c437d84a91c4a3b140b284e881db134c8e1896c81d326444c640e3807e001c2158464814f002c2a889971f4d00fe1f4848f094204940fa803e80e347548828de2807f3e7c39f8d33000e3cc401f936d085a11a40388087859a464a038c5c509d100fe06b803b001601dc37486eb0e061dc433083831f420d5c008842d076e129425f881d1d89002e0058f3102a600fc8c18fa4807f002c7988153000e07c401f81532336002c79881c71d8a00fc6998157220a397201fc03f1f3e038c76280e90172031c0388d3302ae397402b84a1010e0d8c92788b520f612cc2bc8b34810f00fc7cf80e300e234cc76281571cba12840058f3101d2071478281c91f3a072c7d380870172029c0638de301aa10fc7d0890d095203b47d18365116a00c42cc93010b961cec7c985db1add01c601f8f9f02a6001c03840ed87da37fa074c00b1e62054c00381f081cb2fec9d940e380163cc40a980072319021e0038153007e3e7c0388d3300163cc49d9859d1a6239740ab918d1d8900fe0a98007007e0efc0408d32807f00fc0a9800b242a3cc201fcde31f2e038c3b980871f2e378c01f80e387ea1e243cf826123f2096c7b58fa91f26082c8b7828d04a23e8c2e59566807f3e5c69983f5007e020c0058f310ef24ecc0718e5d00aa03940748fa101da12fc0b140ed80be3b1407683350d8d03b60e0812f1f4e12dc01840e99cba054c330848f0251039672e805f01fe04047628f0503720cd47d485a91f420d6420c83ac81c7002c79881571d8a038c7d0800d097e04f4085907481c70d648eb8385094a162c39e813c819b04f476240a7883a106c7d488b71f4d002e0058d33010f054c012407ba336378a012c0070101002e0ec815300de056c6d18e5d01fe002c01284bf04ba0532012c15b1cba0094062806f009f001c16b82ab276500960ad8e5d02a607640378da3004a1b3c6f1804f01fe052c09484a1099e4db428c402580de07640ad8e5d1b46073407f818e80170aec0058de300de07646d1815328c21b3a005c66b0cce01bc0ec815b1cba368c07f8153000e013c15d94e1029a02641678a61251a1284268936d03b9001e0598007004a029c6f180e301ca029c6f180e31a66039c7cb800b1f4e009479880e91f4a01ec066808701da3e4a043c05f036e158420d808704da47f416a8727113903b600380b503f503960a982bb0bc5029e0538e5d004a1b4479840a7804a00e60d18f30804b001c05b80b3016a1ca40788de3032e3e5a006c109097e04f2005c00b1f3e01ec07480e502a206fc699858f0de21e943778727000e00e479880251f4a03340068de301ce3e5c05386c10aba03840f68fa906920cdc7ce40a7801a378c0728f3101da3c140cc8e5d009e001c0058f9f02a206fc053807b01d234cc2c786e90eda3e9405784ed06be3e8c1b587ea81db002c7cf807b01d203940a881bf1a66163c374876d000e3e94059810d204a23cc076400d80163e7c03d80e901ca05440df8d330b1e1ba43b68f31000e3e94059819b001a3c147d1810d204a13b41af415181ca1c62099c17523b5002e0728f31001634cc07186da804b06d40d98f9d05fa3b12006c1a30019003e0cc8f048017039479881511d8a06cc03781bf00be001c0748fa5019a21ac7d08419001e039c7cb81330dda3a9c7c98217004a02240428fa31e0a04340054025800e01bc0728f3110d63e8400780e71f2e017c0a88ec5036603a47d28419019a06fc09986ed1d4e3e4c01c866d041a3e740128fa9074a12b46f0413380de001c03d80cd00ee4ecc01b8132841b01bc0728f3110d63e8400780e71f2e03a47d2841902a23b140d981bf00be00e403d83491bb21c8c9d988930b3a157402288aa82a3001c01c80b302120aec0a841bf81ca00e4003866b0cce02cc0a988371b45065e130825b1ed63e4c106824e81cb02cc05a80b70e52378c057878501ca3e5a076c4ed04a5039600386670cda02d4076403981d23e9425280e51f3e065c01c8d332a6a1ba43ba91d7037d094e1af8fa2832f065c01cc039037f12dc7d0403981ca3e7c0718de301d23e941fa84a523ae1ddc3c38038832f12ec0a991811b4503960748fa501ca107420c86e51f5103b612d95071f25))))) (q (q (q (ReplayFast.packedGroup 6 0x397401e80770de21e9420c86e90eea0eac00881a11d8a073425d8fa7096a01940418091000e05aca3080e1086e032c031826b013e3e72070cfa10832002c01d8e5d007a035403b86e900ca020c7d480e11f3a09fc04f40e1801600ec72e803d01aa01dc37887a50dda486c1818f970b32038448d80450a5a25e20d0c00b18d241dc20c8091007639740038a2721f654dc41f8f311e0a3e747d383d10cbe1c8414283e91f5245a47cb4195a54e378c01d8e5d0073465c01c4151887e00ec72e890d230e465c01c8de281c7263c7d38195086641b400380e30aaa13b40a88fa505da11942e084cf07310546252803b1cba002c003841b097e3b140d5844f032e0542071d06d094a10cc0038403080e3e946f180d50836065c762923501c5065e041803b1cba002c00380f903824364135860b007106564c7803b1cba3c140ca8407033e378a0cad06d256615520c8ce3b1f41058e00391d3284e52020adce971d89055e01d8e5d0346211c6f1414d8076003c72e41378346378a097c03b0d39040e215836b1b4e566c98083d48203129425480fd28d63b1207ec4a90e150136003804d246a3e94026836320da3e8c1db84391f4e02247cc8fa9019234cc06d805f000e2fec07e82e71f3a4ecc0808de300a64fb41594101807639740d191f71e6103f60268fa506c63e647d483b70192001c316863101f901c61f483ed0736014c6f1404d9f3e15747d28007009a01c49848d32809b3e7c2ae8fa500163cc407d804d1a6503ee01d8e5d01e3068c076d0e91bc501c6005804d8dce00fea9a91450b5d00ee01d8071007e3e7c02b84a106c603b48b594af02060f542bc8d0c807f001c01f91fb1a6601c46f180cf0106017c01d804d1f4a15c42b5842d1e623e9c0db80fb1f4610841ad83f303363c1404681010f1e03c437e410182023e8c1e584ed032903c61358297019658247cb404f8b5215ac00580f1208a0db4a389385009d03c60059193228603c207dc03f0076002c83684d509ae005c8d280f18576013e0098638809b00ec00391fb1a66013c20d84171f4e263c7d1403b800e00fc8fd8d330aba002c7d0803b1f4a243420c80db009e3e7c25080f107d2114c3cf86ed009903c60278f9f01b600fc2ae800b000e3b8ca578de306ca47547d186f107da581201dc007007e47ec2b8856b1e6200ec7cf8057233a12846f1815b295e421c873802b05160654367403b807e15c4798856b1f4e06dc00391fb1a66035c2778fa100ca157400583bb007601dc37486ef0dda1dd4212872723d23b1444984a501fe0594a70814b0c36214c4b38f9d0dee0cb44bc404f807e1574005804e81c712fc48640879f5209cc7cb4085a33a378a038c00721a900060db80df00161e7c3d080010dda1c9c8ea950b1126378c14d8f6b21da3e5a027d5350de21e94416800707d2038a026d1d521aa378a01fc03f0016001c0278f9f23f634cc0268f3102e6139425280711f4a54d437487750e06475c7d084bf1d8a43ec1748f0480e3021401f804d1e6205cc27284a5009e3e7c00391fb1a66021c7d080710dd21dd48f481f909dd01c60058070810f13948fd842d08d219148c982cf2765021601f804d1e6205cc272800723f6013c043936c809b001c8fd804d01e202142e2812e81e3013c7cf800707d221246f183f501e23e92042c00b11a60594762804d09b200c431b808504322ce2042c04f1f3e12940428359026d021601f84a509ca0484005800723f634cc0278f9f0076035c03b86eb0ee21ba43b6817902260e0c23784950f4e1ecc0428fa120da3e8c07d8f050342053437d8421195d05367d08fa7032241d207dc76d0e06434447186832955021601f84e50016001c8fd8d33009e3e7c01d80d700ee1ba43b6804d084a3e9cabb84ed23de45fc7d182eb07a63c1427b808501f607f418d40fd85663e5a078c00707d20fcc9308523130a3e8a026c04f1f3e00fc00584e309d6416c252817502ca3cc46998ec501ae00ec07e862d01e201dc0a686e90de21c0c3d2921f21f6013416d811300d22b5c6598b7281e303f401f905b1e6213ac0b28ec502ea34cc06b84e3094a013c7cf800b000e03c49b68fa5096e18fc32291d323263e9c7d48f97085209cc50e8f05024206820a6c03b01ae1294005800700ee1ba437586f10eea1c0c3b887a5103a00441c283e9009a3e948e994271f4213bc8f4404d809a20ac7d340fd809e3e7c01f84eb02ea34cc01d905b1e62035c0b28ec509c612940bc8113001604bc03b86e90dd61c0c3b8921f103a004407e85c90b164f941c383e9092a118c3d78fa5103240741d0412f809e3e7c00380f126da41247d2404f809e00fc00384e3025e058c0a685c720a905360ab8163071a04bc201803f009e001c271814d00ae171c351859908d2393c83982bd0ed24a2c2834163807e013c27188b50d460b348a9412f807e013c27281731e62059476281331a66138c0978fa11f4a243451384a91f4e058c45a804506ce0da41b295770a1207442ac843d1ae9058e2e184e282af04cc699803f009e13940b98f3101ae138c0978fa1001652bc1cc835702ae3e9448686651ed6542c37487751029055e2e38462809f04bc7d084a5026634cc0ab816302e605947988ec5144e3e94291804e82c704cc4398157829a00fc69981571f4a058c0ad905b1e61) (q (ReplayFast.packedGroup 6 0x3c79881cb000e15b40fb403580023e8c7d08ec5008e0d7420f80110076397407c80650112002c0038139107e43eca9b82db1f4e3c147ce90e11ed6010401a83cd0f121b5410082b51f2500d6003808d0e42000415a936a80233b147d080011f4600ec72e800b1a6600dc01a801100da5322008c035002200ec72e8d331d8a03e40008fa31f420d7420f800f1e62002c486857100863e9c9fa883e8087003c798800b000e021482b8409010e378c0678a1d023900d60088d33008e3b140008fa31f42107c0078f31094a12a47d381cb0ada00d448690570de651dc31684ed0d6e07fc04391ef1f5206ec3c640358076397401b80011f463e8400580351f4a036c03b82570dd100d67d0800f1e6200047d1800b0de60184276840923de378c3c486ed23a9004601d8e5d1a6600dc0238ec501f200047d18fa106ba107c0078f3100163e7c9b6801100863e9c25281cb0ada018c7d286f328ee13b48f787890ee600d2031c0011f46107c00580db1f3501860078f31000e0212023c03b1cba3b1407c80011f463e8420f800f1e62002c00383e900c23e940318f9f07e6378c023936d002202147d34043808647a4036c77b0efe41dc378806d28b5018e76280611f4a0fa47d0806300f6378a042c56f284d01ee0078f3100f6465c699407b819e00ec72e80f900023e8c20f800f1e62022400580070ae2118ca1381631f4e070404390d880c7018c030c3e900023e8c0078f3107da0fac6f191af1f3d003e0978de3001e3e7c027c053000e025a007c04f025e378c0078fa50ac200047d1800b007e04b2027c03b1cba04dc0a6804f010a003c0db80011f4600ec72e80611f4202942a4807b0e0e03449b64061829a013c0008fa3001e10840db808901a612fc01c8ec520ee018405186f880f7013c01d8e5d010a3e7c021800f036e00047d1800b014a15243bc86ed00ee532403d8d3281a74114017836d1961034636b810102b5028e06b812c809f001c06884a5009e34cc0c8807b80f6003a027c08500de0344252826b00763e7c00781d9000e028c7d0842d208a00ac06581510302013c232847f09c9028e00580a300023e8c2108f9a81a3028c01d8e5d010a3e7c02180011f46002c0688ec501a634cc06a8fa126da038a06ac26b000e10b425f9045005648147ce85a904fe3ea2069c0d11d8a034cadf8f9681a7001c138826d04e63e747c98fa9011e4652068c03b1cba3a5c06880fb1a65034683b86ef0e0e1c94051826b007639740428f9f0086003c0db800b000e01bc03b936d085a021c234855d03da0a6c06840878c8a18fc04340d1a41a3e5a042c03b1cba068c0424063a33a3e92007cfa7001e018c068812f01da2432068c0631f4e003c01d8e5d01a203c49b640d19f4e10bc2b5800708ca00ec72e8409026d018e7d3800f1f4200047d1841f06ba002c01d8e5d00c634cc01b80d72489018e0708062814b034406b812d1bc5018e0008fa3001e3e8420f835d1f3e0eb403180011f46003c7d0835d083e1ddc3bc879f014a15742b58fa501be0fac22940a58ee21e1c01d8e5d008600047d18007019a3e94217846507d202941e540cd8ee21e1c1f5835f014b0e14276858b008a1542031c00f1f4200047d1803b1cba129425d94c9019a3b12007c1d9000e00ec00784b710d610e41db836d00c6128c0264063896e10e41db836d003e001c01d800f1f4a21ac7cf800100c602642e1804520a20efc69940998f061542031c063096e10e41db801f000e00ec43584e3253e154c04c81d11b75018e003803b001e21ac000840a801f12dc21c856b08d20edc8dd80058b8a138a000c0631e6200040978de2800306542028fa5000a3e7c0058001014a1ba4a9a812c800303540318f31007639740078157032a10147d280051f3e0ee420c80631e62037c1f4803b1cba3e9c2b0845303321e7c0008f050ef234cc08091d6819b41e474b407b81fa0092031c0631bc601ec21584051c3d01ee7d2807b01aa002c0028f9f010634cca9a86e90eea0f3a054c03b1cba03dc07c80cc80f700147cf800b014a1ba4a9a8d3302f601ea052c4a5000a3e7c3ba870323ae3e8425b80391f4d01ee03d806380c6020e003930880c7018c2528093010600ec72e800b000e34cc067819f1e0a029421984b7097e182c7d38ec504d603e40e090d908521b1a052cd33094a00147cf803b1cba002c7d0936d0c4a1ba43ba870323d202a4277945b0d3d018e01d8e5d007a020c01d8e5d0016041c76280f9014a3e9c0e08063117609ac8368fa109de12a486c80cf01a634cc7cb817b2445018e0838ec5014a3e9c01d8e5d01f200147cf800b1f4a018c06ad06d1f41018e1dc8419002320fc254870d0efe47a2002c03b1cba002c0028de3002241b47d080631f4a03540d1819f1e623c148cb8d33121a189437481071d8a10940528fa6820f041c09e4195800e026a0abc4ff1869054601d8e5d038e07340078f30823b329c78240e3a2ce01da070c0072469027e1b184e309d2126c08e866e807300ec72e800b094a12fca9f8ec4800b001c0024011894a00ec72e800b0022038c4c784bf1f4e3b140e0945b20ee1bbc8ea80391a6500460088fa500c710ac20181571c3e3cc2008c0111a66065426993a2802300ec72e812f1e62004401ec19f1e09004625283651f42054406a800b0076) (ReplayFast.packedGroup 6 0x1b603680838b8601c203bc6a51a9101c60418aa900ee01c4557801715621a5488888110d4e0214265902d2aa62812042cab1222220443538084810701b4038c071155101de554808900e3020c03b80708113299c4a4807514a62aa455786a110321c44044837519ca044c0f0816081132abc35088110fb64d6a042c1791409020e5298a670626020c26f894903ea078403a80871a21020e1898a67155200341be8083129201d40428d5b010f43f48ed8620810b0c4c34582bb147a238416c408394ce2aa4006837d02f21364549807ba1121eb43ef935a80ef01a42e28aae80e3170c55489c7155a294c1538071155e005c33e869b156242e440d4071955a294c15380710bce137c4a489c709a22a4c533813100ea01dc2d98cf524463b3a03bc9c3067e3f249118d5880e3294c4e38aad054e17c433981790ac62ac491f85d70be219cc32b85772086159c555406d802e271c5578ab12222206c3b5824d14a5019663183291659013e00b826f0c5214f448b8d0b0d1a4cdc26d84e109aa0194065804f185203ac5b08bff00da170c022807119060c4c19940718d1a09bc685853d09b64cdc31480650196245c0278c2916c201b42e1804509aa2ffc07583130c422384199406d8a7a09bc99b804f0d1a245c6148d4a809f4cdc685826f0c52019429e86b1294a116c02780ba80cb14f448b938712ce0abc2c6853f09c253b429e89170d6209bc0e785070b1a14fc08193872a7602cc176806505ae0b4c2d593b280cb170c02281cf0b1a28aa031c0950a3a17cc223837b18de100432b87930fba4dea030c57719d9017e1539572809f0b24913404d811628ac4684047848e1a3a021c51d0bf62012020c095130100fe7328d58807b2cc40f48c5080770afc38f8c368073160421340378bd217fc4744035802e318a012d11110361dac317880880234394a5c877c801f0a9c2f888710e661d8c11e94d321750036577800d141e2a1419281790d5a00445ee8673001e3ac2008c00d141e2a1414f80112a2a0914123893317bd00460068a0f150a0c945f286811f6e54542fe8245048e53145ef400f8bf217d45ee8be1001e171c5f1400f8bea2f842fd8b8d0bde2f7c2fc8bdd001a283c33e829f141e2a141929515069a09241228761045253148108be50bfa1aea006ca85001a23ac47681790d5a003c5f085f5054a00445f1867111725364ab78a312556491c193841d2976545a008c00f17c20a942fa86ad02f20c4c1568c9b1c721fb419183290ff22f947bf9392801f17145f180170d222f92006c1790d5217bc00785c5150a05e45f08011001a2f8a008c2a5048e17bc354867110421ad499d88b921ee1d1c32a924704ca066c190400f97c6185400b8be4801b2f8415282470b960ab40ef400b865217fc33f8fb6800f0a7c1958fb6800b17e4408881b0e821dac13481a7224500060128d330022003c79880011f46022401d8e5d0016001c0068f9f000a12940208fa7084200d41df8fa5097e10b42b88ec508d203e40e080870c8a436406c8f96806b01047d38005001a3e7c01d8e5d004a34cc008800f1e62002c003803920ee1bbca9a943f1f4a0364216857123e63e5a002c0371f4a004401a83b706da00340078f310076001c2b884690946001201bc0011f4600347cf835b007639740128d33006e002c06d83bf2a6a00fc1f593e50dd21bac2ae858b0eda0334022835f1bca3e9a01ac00d1f3e0094699801100023e8c005842d08723e947d383bf2a6a00fc01886e90a421652006c01106c600d425283b71f32003c79880a9007a00340b5814f07fe41d201ec01108723e9c0128d33094a0f147d280db1f52105402f80011f4602240058ec5038200f47cb863104e60b9c92190d71f3a1adc16d87f6807b3ea400884391f4e009469980db00be003c79880011f4602248fb8f9d05ce18b48044035807639740128d33002200047d1800b000e16a47d480351f4a00f443584bf1f4e3b1407c81c1202a09ac13982ab1f2d00f601e80110b520d8c01283b70b5a168c21c809f1c4a1714021900901c9010e00084df24e6029a01ec03d006a0004027840e807b15740128d33006a3e9406d80011f46004401e84391f4e011c316804d0086417caf68038809b00d47d280011f4600442d4800b007a10e41b183ed00e2378c26e84cf24e6014c16380e8808f00f401a8fa50022002c1da804d0062010c26e84471325010e008800b009a13744bd403d806a3e9400885a91f520d8c0008fa3076e48bc26784d5228601c45fd8399017e05dc2e08d2b179100d6008803524123b1201ac007002254e46f1842d00023e8c2d48fa908460094699800f1e6200d47d3856f008500d60128d33019e00ec72e81970079009600780831e61004601a80111f42003c79880011f4600ec72e800b00c23e94012905d1a66243401b80db01c500960078f310022157402381670049011e0308fa500023e8c7d0841f1a6624340234061801e3cc42b8800f1e6200440e3800702d607ca023c00f1e6200047d1803b1cba002c01b80db007e01dc7cf86f10f4a114c1f483ed235e378a01ac4a5001e3cc4008803b000e04f40b580270216042408840119f42003c79880071d8a004401a84a9230a3e9a01ac04700023e8c7d080350e0a1e1c8f784ed00823e9c2788f05001e3cc40e281928083))) (q (ReplayFast.packedGroup 6 0x7543f8833281af43f48ed928e804303c400b80d7020200841898b19162a256c0228075055a0a8410f8d4901db43f47bb4021802e1a9406b810105ba040c4ee80f101da00040228075021202c48ed93b319ea152c15780208213035c00b82dd0202011403a810313ba00040768b15112a1a1487e8cf502620b7c57e8d5909a200341be8d5b17f6016447085b517e62aec23841038a9e005a080c5c3002d035e00b85c3002e1a9407880170d0a0b74022807502020424006810309ca0aec075928f01ae476c9f087ba8213040400b84d102120aec0b8810ba51e1ec412e82310db104260808107802e03c4081c54f0162476c1b04101802e43f416e804500ea03c414f82ad00ed03f615083e081f703c415640f98d0a09e207bc6731c6103c62e28016810f0aec185816f010d03b62d9801681d70aec51e88e10c4103a616b93b281cb226c00082391ab5038e08781330665037e0fa8d10814717ac5d0875d09aa226c82285c311f9018e2fc87412b0221c201bc0370d46003e49e80a3129617e433980df00da018c4a98037053e003c49391510ac614a40bc84d11289003e14f80a31296087c06f806d006e0c4c2e282bb129e0ab40078f7702f2142c816894681c317e439740df8146252c01b821f0bf2001403189530d4e136c4a1837d0a3641c2051c5c3006d018e01b806300da028c33a80e08147037c051894e81c3136c4a140df8bea0014031806d009e251c72380df1286143440287ab00c601b402789470a1a00dc26a894519d2170c4a540df80c601b426d803680c7028c4a78063129a17a406f406381c22504051894f006e018c4a58005089a15740718e47128e039411680e909a225141ec92ac81d3028c4a78517006e1a144a186750bea446a072c55d00c6252c070894101c6251c051894f06ea0e444a185f51ccd038e6c8849703610386051894f0be6037e002844d1b2624f2031c0a3129e17c43398517006e1a1400280631282446c14c8e4680c70014051894f0ce6018a051c5c5006d00ee1e3853101a100de01b80a30b9100de01d88170dc2028c4a78037129a005c4a985ff0c9500de002803b102e1b8440887bd0146253c01b8945002e254c06f894111ca17f494183c701c2251c298850f1eb503864a880bf0146253c01d88170dc2250447285fd298a082c01b894510221ea48978943002e254c2bd880f20421e444278e891d721f94070851f002642d2070c94111ca17f43a585f32a3e4a7c28e837504e9037e01d88170dc2028c4a780df128e12042fe864a81bf254401b89450076203c81088110f7a005c4a985311f6a17f494183c70a223d6a051c5c1129600ec40887db0146261c4a640a39296028c01b86950139028e0348950806f03844a58951006e02fc4a0801712a6213c01d88170dc20014051894f05ca23944a685fd0af61a4c06f87f30cb1037e4a8801712a600dc4a0803b000a028c4a788170dc20b944a680e1129623942fe928301be01b4349857b017e120c7448e1b0a76083c086854081bf17cc28a94d8814703842e0894a8077005c4a9911112a100de01d894d01c2252c4a8801712a6037c2e0894f0bd2028c4a184a50d4e19c4426884b000a444401b8cef19b23c9c40884510886070c13893070a1a1fb201dc0e1129615ec4a8884f017e08842c38223006600ec68640a381c2252c4a8801712a6213c1c884cf08f601b488880df101e2534810857b252608b444189471ad217f4a6281190416028a070c01712a6254488888110d4e03844a1851b140903864a8801712a619e435385f926ca133c03640df996e19c40ae40dba6d2192a06cc5f106f60ff2002c00501c20092038c5c1076100164aa80d9076200142e28976800b162c038858b008a25e488883c30009036606c8977002e25544bc82a72222206c3b580da81b3036431b897881b3255449f85f501b225cc25583290ec61d843ed87532042180c2e1802500e2164206cc0d901be0ec42ff80e1008a25e206cc0df0762036432587f90fb6261c2e1802481c3170c06c40478bde011a06fc5c501b325dc00b895512f2444440d876b01b2036e890893e81b30a7c4aa4073844616241568ac915ea22340668073087e111c56d8b0103b6102c8d2889680e72bd42fa85890b86005c57b807315f1035e8ed8a3d23262cdc0428332800f1a0400340d586ce196a069c5fb02fd0346286920e8013187c00440cf8cda0502050c6730141033602c893481970ab47e440bb8ea60de2054cb73171229bc56b81e90c9d00965348b7d15a20ca4012817d16f500962e28ad107622df4534832901522dec4178025181e53642af80cc815302ec53483a3015102ee0658a6916fa0ca41d8804516da02ec189864f00620a9c26c81f51e923d044f7912a819729a44f983a3019603360548b6c81972df419483c322062eac0f4844b0a86395205dc1e916d902a61d88b7d06520a9489085b90eca17fc4098b77222216045bd8687055a02a418982bb09c2135422c822a81532df41948045067e179c7e440a78c923eda052c69b1022205c3a086e1202222a493140a38722198c42d409f84720002044c3d7189d02162b885248107424c430876280e3087c4b8400590220a7c0028a0480db020c5578071155a01b40bc801721822ac2038c5c100e101b60368083155e01c443e89e9017d) (q (ReplayFast.packedGroup 6 0x2c22084c95903d22662076c37d0cae1abc0d6403796d603b46198037187e1a8440d876b10222c4c10f806281db042410e8037187e03b433e82db1626019c05285c11879042601b80bf187d03b601b8c3f0d42205c39b8109134201d405f821d01d904262e08c3d145a00dc61f86a1102e1cdc58982a7017e0c4410e859d055a090c7e583bf1e7100de2e2803681db090c14f8b12806f003c589829f055a30f40768c2b02120c5464e8c9b0bea07a4aa380368213003c58982ad187a03b461585f5053e26840f58d9703ea322c646921681db0a7c27085eb001e26842e18b6b186601d410f80ed00ed03ce6f78c1f04be3dda06ec0f323a1020e01189068083464c45240378ec6491a00ac037001e26e44b1832909561d8c3a987e7010626bc00a89b50bba51b432e92190b8226da00ac083135e00544c5867512c600dc00789b906521a9c02085c10e290106007804112c60a7c0858015131626a428692a3133d020e00a898b0082258c01b800f137212ac3b183290d4e281410f85f90a1a020a00ac04112c600dc00789b909561d8c1948015135e19cc10f85f91b6a020e0238263133e26d41228581042500560208963006e003c4dc88690afa0e4410e8223044200540238169023e03744da404192c600dc00789b909561d8c14f8329130217ec08489af0082147449d80830c9209142ee8fb7051226d2087c67523c504361508466821726e44ca867f12c600dc19490eb1f6e147c69e89e08213087c00789b9130219cc4b181078d4e130a081d0e10c85040634a940706e200ca078c00f15f103ae1d38c70815b087c2c580ad0bf24c5c28b800f02f2008c075881110361f6c3b594090b2215d4031954f163a0e3c58b40eb8b761a6a056c5f900d24c5c28b851102f223f4075869b0cee40b405640eb82f217e4408881b0fb61dac2c8857500c603acaa7406380c6448a075ceb9054503a61d988a7077e290206ec09101b9035e5aa8b52817b3f347f283491e9902c69d5829d1841021e2ce88e0808b304c2608c30804351ec2e44017939629bc78c8b68801f005c007834100420c4c8c84021801e0d0400b802101ae0aec26a84db0d0a040402280eb1a163724199856b1c4a16ac21a8e3e804300840438055001e0d0400b91db09aa1a1426d890b14c204a42cd8545008a03a42d094bd0665021e0078341020d00860588017001e1a146ed834109aa222426d80f1043a43f49eb8005055a160c06680a2801f005c342800f062a02f40ba80870162005c00783150d0a02f40ba808721d200840ec84df21c2466406680b501660bc42d48101008a1cf4072c18f0961021e3b78086817b00840ec8017001e0c5426c868509be02f415d8101008a03ac072830b2476059494788fd01d20ccc07cd1cd1b7503a62d491df1c49039600b8685001e0c5426f80bd020203ac02280f10576299401081d909b208c42d885ab0b4a0ccc8518e252a66118c3f88909081a122427b8180817b005c2e180e90a3e005c00783150206042426c868509be05e407880450216044c090811b01f202f4087843f1d4a4ecc16791c517fe11b46e985fd01ca3934086410f855a0ccc9d982cf17fd02f605e845709e903e608580f1002e003c18a80e90206136434284df147a0e6445a866b059e13d490e93b313de03e2085c017001e0c54074802103b2042c058410d82f2003424a87ad0dc20a8431d40e9801e043400b8315195a040c07882af01d1043600b8cad0042076400783150d0a0f7c0c04021802e008431b40e582f218d41ee80e50019042e0c0873d18d5008600b800f0d0a137c085810d004216340b581731c3a044408c810f121d046600b800f0d0a137c3628f87019a02c2088c017001e1a1426f82f1021f170c075410d8b5221ac71240218216042400b800f062a136434284df01e2043407583990042040c1b485bf0c4e487429980f91c1202cc91a410d862a1674795810d1c1248dc1508f40821b3a9485f8f4104763442085c017001e0c54078810d021605ec1f28e1d066616a4178410b802e170c00b800f062a03c40858017001e0c546478f4b1922042434284df02f2043a086c017001e0c542e181090d0a137c0bc80f1057604346488f4b191e042c087c5f106fa446c006410b855a18d47a04109802e003c18a868509be03c41d8810b0576170c0758109021a3d2c087837d0ca22c82087c5890a4d04360bd87cf07ca2d1a084c017001e0c542e1810b01e2042434284df01d60ec4156829f1f9607a453b4109802e003c2e180f10762136426f81790211042e00b85c3002e003c07883b109b2137c0bc8aa10212042c087810d17d211e45f7410f982211e460b410d9ede0a7c086844918a504362378e95146e360c55a410b802e136430e81d682132bd45818d5108922c8207dc2a10761003e0849191001d00867348d430161003e0868109002e042c2e18045004203c4342800f0d5a07d407d83e10f7617c43398517223503ee08180011a2208e407d8f40821b042400b810b0b860114010807501bf078c06f40e586fa0392085d0fd23b602c2008c27d0021042600b85c3002e0c4c15d80f10d0a011406b810901d613948c983330a4a3a9459b80fd1135042600b82bb062613440b8810b002e0aec1898685063a428c19d81711c4a134406b804511fa1cf481691df12fa) (ReplayFast.packedGroup 6 0x3c3c6fc819f1ce900a634582bb060e224418480030b86009491d821f1e063ddc7b88f81053e0c645244019801e0234014808f0032022cab1887728e6089427c402f815a0092016d1111022206c3b580628057000c012867316f208741e1802b262e1312015c0030a26092c34a902c804f087c00fcad717122e040238a6e8007009c169802705a21a54017802706260c4402b8847004600b4001801f05764fec31f8645142208bc2a6802b0cd216fc17a80528057000c016802f004e0c4c1888057108e016c011802b0ae215ac00f82bb0946140c2738d090b7a01345a14057805600bc013831300062112017c02706260c44016802b0006007c15d800f27f61a54508802f0826102c02b864728ca485442e80e7061e15cc04b801b226d015e2d08e3f254a0ce424184e6805f03a4011802f052a191c2d582350dc500be00a8897242a1cb46be84af09fa0552016c0270622000c00f90e9020603bc03f823f23b602cc00d80e48057009c1898311000613a4275847b2605009e01382d7005a000c00f802b0666009c27d91cd0a02460c0d18b36805b000c00f802b0666009c017802d09f64734280819f0346015c4638b3680af3c5c78a83bb1a0900be001801f00560ccc0138571005a060491d80f8805b0b5c013402b801e040c01390fd00fa50d40b78304804f4a3c0998003003e0ccc013802b005a00bc02b845f0b91015e016802b004e000c15d928f004600541e080751ab6241c093811f093a04aa017c1f5005e2cda016c5c50056009c001801f056e0ccc156808511362cdc31a80fd09b608ec9f085888057000c9fb4027800600ac01385c127f500ae001801f05760ccc1f7830d0a024a3c0b2800f0d163e1c185943523ce224407940278006007c15d833307de0c34947816509960adc00785c90c8a3ee472c889b2ac608c42d28101082208ec0118abf1ab5000e0018027005600b402c822501aa0b02016c003004e1674015c1652ad9009e0138003005615e417c82bb21b60c4c10281470ba500ae2bc86950576436c015859d05b100ae24f88be804f1a54001801f0576003c0168027251e015c07f8a3d093e19bc055812a804f007c001802d27460c4c17a85c90186168401380c71c22518c323845d29de0e6408e814a804f007c00183130b920aec34a80c30b4216049d180cf012245dc7f480270c8e48ec01540cf8626172415d869522a6033c1cc8f0708be13aa067c01f000600b406185810aea19a434a82f5062617249d18375001e033c32280dd25d248ec28482e1023a13a422f861900460f240c58116823b133c01786c2819f0aec00f8003005a030c2d085810b0a15d433483130b920dd40078647019e051426792e924763fd4a63947302560e4c30c802307923b1c08b40cfa8d6003c323922509d214243968a1281870aec34a801f00060bd48a983130b9219bc2df863f0186126c78340c38626172400f800305ea1a542df860f0c2e0aec337915307ce11f40de402d85a2016434a82bb010e0c7477582248057485425740278b0a0da436c8a3c800700ac169869500560c4c013801f0576003c001946528c651cc39682ad292603d42e08641142222442d2802d0cdd00be06780d6805b454c24d854507321d54273818f06a24c02001c02f005a1a540158313004e4e8c00f800f01860bbca1a9147023a00545c88547142208bc001411d801e50d48a39563017e008c2e48113019e1b0a089ce4b0e42442a067c0ad0f75030e017802d05761a540158313004e4e8ca4988910b56169433780c30c8e014c011845f093613aa061c02d112200bc0158313004e4e8c2e480bf00a7000c00a402f85761a548a9802b0626009c007808b00a6030ca1a9493046216943f28cc709cd00b6168802b804e0aec00786951cb20c241189563005a07540158086805b454c16c80570db2298401985790a8900ae4de873c804f1a547c3831105760c2c147800f2ac650d4a0281030302049402b8a3d0236454c2bc871f0066033c337401f8576003c00f83630d2a00bc015802d004e0c447c3830b2ac60a3c27b948a804f00b4015801f06c60aec01380b7876a0472013c02706c61a5415d924f23be4114462805900ae1884708857309d1009e1b186950576003c013801b016e493c11b830f061216dc18987e509cd02de2d1941c805b00ac00f8695057600b405b94370252131c7ee40b78d2a0aec05b402d8056007c34a82bb005a02de0a1813f118a01641f7402d803e0d8c25f924f20da411409480b70af23a0ca77402b803e16140168695057600ac0898129098e19ba094d24f018e052a089c6950576003c1888143249e08dc4fb402f8d2a0aec00793a3020616c4a1a816c805700b4014801d06c61a5415d802b02a621d41cf871f07160c4c679402b805200741b18695057600bc118830b061e00ac0a4402f8d2a0aec007823704620c3a015c02d005200741b1869505760edc118852b0c1a0c2c1cf8313002a219c05f401f8226007c15d802b005e0db40954113801e044c11b82bb023b464c1db4113823a0edc063811306260c4434a84e7025220dc428820682531a5415d85b1061d047615d84bf097a16dca49411983ca15e411240ef81de040a089c6950576003c83a85a30b62506c72c81d3098e04d41a14111801e0cfa085c00f1469042608481e303c2)))) (q (q (ReplayFast.packedGroup 6 0x19e40018043144a276c05f821d0149010e02a82a1017e08742bd8027001e00dc33c86710d4e1a6c40b881b10261cdc3b58243278e01d44ac80430c220674143405b8006170402cc00f006e2c3c14f81a91451010e33886a70086093456e4057822a2faa02acd5700aa0b6c03480670cfa003c592947b048a1a6c40887532a32295202ac67d05b601a434d881b0ed60a7c00783fb0699014e10889a280a32e2c5f8404d9fca009c3328fe307720eec7f391991ab100c60ba817b21d236ea013c02700621714001800f067e0dcc07d80ca8067087c08340318bd6009a017c6730bf23ac2015c6a5193500a60018066804f000c0138067005600a2016c64b11523cba015c027000602fc10e802b13a619f42e083b108d640742fe8811298a1d04300402b804e01c401580bf043a003c00189fb0cfa0292015c0bf043a19e4052402980060772013c00f00062e2456b89f9053e001c12685fd0ec61d4c53781dd2a2a0a0412294c5170100961be80ed0889008e0688f5b179d0086005851b058a124a00fcdef01e6079c6fc40198d56534200bc00f0695002e001801715ee002c0348af08017005c57b800b00ce01cc05f40179592002c57a8017001a11340bc85c315e217c407b800f15f21a9c2c492aa802f03c42e18af1002e2bcc2c0800b15ea1a9c56485f101ee0ab42c4821f01b22b6c08680190bfa248c1434019843e002c2c48af51592192c37f87fb06ea1cd4121806f0145005e0058af50bfe036c4c34011800601a2005c5c115e2171457b800f15f219e47318af3002e01a2002c2a11ff5000e00180050062002c33d801700220c4c15d800f0d2a00641d885c901f62d1486680bf0af217f41118221009a16fc5ff88c520ea08dc15840198006170401280170016000c007952d043e2e0c0168ad2801700441898003002e2e040078b8915ae0014018829f004e29bc012800b00e1001600280030032009400b80110626003c56c8ad715a619e4731400580220c4c00c85c90006009400b8311000a003c00f8b83170229ac92b832916de457441781d90a3e133c7258b4b19d62cf200fc021053e007a010c003003200942bb80110626003c1208b88803f000c0088311000a17640088313000600640128017001e1d944099111004d006600b80110626000c00785c10762006405f8ad7171218ac5c082a70bd217fc2dc40198af2005c001800f043a1fcc43b888b11aa011c460401780220b4400b800300220c4c0078695013a0ec42e480fb0ece02fc2978ad70c5617f445840178006004418983c30576003c2c08a232702005c1d885c901f602fc56b862b169e2da42fa867525c9005e15d931d0d2e02dc508401180521164010801f00060aec00c802f00522244947801700620044007802b023605940ba80331bfa0c041478237286a52345ff80970b4a08c40958381020237a465f84110952008c4e58ff88057007c0018019005e4a3c00b80110056139a019c01902b24a3a010c01f00060064017928f004200ae24e811f10ad008600c928f002e00442738165001e51947dc401f80324a3c00b801107de049c273401980520044001800f043a008402c80510446172434a85b1142200ac00f8ded0031008600180290b56082401780170062004415d800f0d2a16940108033093245cc45194c5009b08741139173003e170433d83b101f61b4c8948ad880431a5415d8029123a000c2d5821d002e00c41138011001e45cc2e0928301f608f400f87390cf64c4a00bc0210052000c15d802f002e01541048118802f00a400b828f05fe000c01780210d2e004415d800f286a5014a468103009a04848c9929904620412026c005232613344678669117e13ac9fd859f2b46392c0414017800600bc01086970052004415d92950876051c0a2800523b6063c4488057009a0ab4a3192070b4a03d432093810bc2164c54b8023002d013601488910006013452490a100a608ec7b88f8106323c0a02bc055134a45ca026c02911220a7c0088003001e3f24029862b14e244642ec402f801e0234047956310ee222ca39829f00a50086001800f0042558c21d802e80430aec16c896b0e7a0082017c00f011a022c05780b92ac6222ca3981f11b79008615d802911220b641048697002207544d288fd215a00842d2802b27023592014c01100060aec00780290d2e183416183072ac600bc16c89a511465194a1a80250b9200848a3802b004e044c056402f857600a434b83070c1a476c00782d728ca4eca014c2bb002200a472c8695060e074c0079465046e50d493c834302060a4c9d98dd321b61724010910b005500a600180310022003c054867b0d36206c3b5802915b201ac5ba4029800619ec34d881b0ed600a456784ab00d900a615d883506461a541834019800600ba008c0110b8a0ab2008c0030022171407d40118006170c012821f001e00a4a1a81030d160aec16d8f771a9200441858ecf051e45cc2d585b106865014a4680551fa63f340d793d11fa212a409d40118b86000c012821f1eee1cf40078029286a08dc00c868b05760bfc0e99205000249e41498fbb040600448dc8bfe80233f4c16d8fcd1dd6004448283591f9500a62e1868b00060aec1848307112200a48b985ab00a2015491d804d00a603ec32388291b75014e7878fbb06323f22026ca49053e) (q (ReplayFast.packedGroup 6 0x3460028a1e819f001452d40cb800a2c6a063c0051659030e0028b948183001450340bf800a2e8a05ec005178d02e60028ae6816f00145e440af800a2ca2056c00517e102ae0028c5c8153001451f40a5800a3122051c0051831027600289e4812f001450b4091800a3132047c005146502360028b30811700146314089800a2f2a042c0051841020e0028c5080fb00145fc4077800a2af2039c00514fd01c60028ac080df0014546406d800a290a035c00518c101a60028bf480af11f40084055830a0042029c5030021013629c8010809706340758f5a808b2c8c0078c5b008a31140258ab6808b014c007804d0022144426b804480a7003c0268011002a078402a8ab719b6014c02b849080ab003c0268c5b188a0bec881805480a7003c02680110a22133c022404d98b62adc66d8053182619fc35384ab0ec60a7c8758fb70a3e17f4026847d17d6373c7388dab1c2d013625587630ea614140c1804c80a72adc62d804b188a14ec0c184ab0ec61d4c026c80d00a9012e59183290aba0a7c84985690ec61d8460987532042012c5e0804d1a4a2c8c194909300962f043b090210ec61d4c14f85691826385c0298011294201560018a3880a7120ca7392810306147c5cf404d96460ca4324864d068e429ca0c847b0a3e0bec9408c0a80971d8481087630ea61dac59183290d4e15742fd8515021e1fb45f586490c9a429ca3c851f08ea0bea01dca3f157a0cc4630402d893e22d2014c2a7259e42ea012c025160617140144025805a2bfc2f8862d004e00ec57e844d0096002c0bc8024809700a42f5802709be255c03a80591ac23a942b28d48807700a40138aff0076136c005403b801e2c1c353848f042a0fc2016c5c3005300145824021809e0042002c00300aa170402a80050052009c010803b001e01b434d88170dc220443a080bf043a00b201dc02700aa00a40028021001e02fc10e80a500d619e433e8123099e042a010c04b017e088c11089ab00760ab434c800f27d21a6c40b873700420a7c2ce821d048601bc44d8897062e067426e84628043003c59789e307b62962002c0550052014c0028c7300d201dc156802100e202fc11082230096003c013859d007601cc823889b0ae20cfc59b8349009901ce02a8029009602fc111822100a600ec2ce800518e601a403b82ad004201c400780270666309482890fd218e02f402684d702461a6c40887a901c60ee45e88345104501a602a8077055a00140108071017e0884111804b0052003c34c802708c611044d5859d000200ec1998c2520a243f486380bd009a138c071816f094a10641dc827b1db100ee4b285a914ad001602a85c100aa00a40258071017e088c5808021001e0884034869b10221ea43de80050d36206c3b58bd10b120d32002c029017e088c58082ad0442003c01381190112004400284a6804301c402a80bf009600a4007806d0d3620443d487bd00e601dc15682231602002c110800f004e04640448021002200161ba896503b6226c95680050076159203bc5c100a901ce007806d00aa002c34d88170dc220443a085c1017e08740148027091a07bc0168ae480e3188c02a40698232048a02ac06900a901b633c867d13cd01ae2fa82a510b10156007805513be28ec888881b0ed60fec84940538b56014a033c333004d018e1bd802680b7000c8c840378bfa268a017c447004d00ae1be8026802300ac008800f004e000c02d8c311e8a2c44017801500ea07841a787650e6a087ca33402f8022016c0158c311622003c0018f45005e2f6401b84dd1e6500de007806b006d00be00780370d4e146c017405b80ce016c013802b001e00dc353806317aa002c33985c509c22f5c179800c80c7146c0138063001e00dc35380e080c7019c02d802b1616069403181e909c2308a031c00f006e2c2c0018a250cea375c9b887630ec21d4c8108d21153e018ca8c406780b6000c013802b001e00dc033805b0006003c01b86a700da1c044ac8931065600ba036c05b004e01b4005837d29b61eb43ef93a480db009c02d8075000601b46ca8a0d03c20df4389406d83c2003c01b832b069e1d94387802700b601d40b0815f022a04c45e6806d09aa05e2036c00f006e0cac035c6a7005d019e5128b0b13362f5419581e1022a01d4729834e80b717ac26f84d100b2136c013800f03ea15440848f512776265a02cd0fd23b64e8c060402b802200ac02c85c3031501660158003004e1704008800f00b2170c7a28b111a522eba02cc2ad001e00dc3538a29161e0a7c12a832b1d620cfc64f4043908e31fa015c5c1055a00440158059161e0a1c58882a10085016600885c100560ab40018027001e170c61d85471e8a3ccc5ed92cd033a0e44267843f1062121a015c0110056170c5884043804e137c2be90fd12b201d403b402b8b820ab40018011001e00dc35380590056151c0218bd91936067418b402b855a000c02d800f006e00ac5148bd722a2134426d82f680570a7c00780370d4e00ac71c405b8006003c02d803680b3003c01b800300b2016e195913a80b3003c01b86a70b82000c33a8eb1212638e47ed876314521d4c00385fd298a0914a8c8aa2808730ec7a28e388023000c034801100aa2892008c0110c5a016a008c0110052000c021805880c709142fe85cd134630b2021c00f006e) (ReplayFast.packedGroup 6 0x1e540168025017219fc6b580952052147c0318053078e086a016c6a701da00141548044802300240768045002219cc00286a710161d1401680b7072e031a016c6a7000a19cc71c802386aa02e2008c00f011a022404582a5069a1d8c3a0801712510026002800f008a008c004801100320394013c5770ba9004607c800f008a19cc008808d01160a94966834d004e1dac00b80a08023002c02c86a70022009471c80d4802319fc6b580552051002601180090032003c01680450aee00142ea4009801e00b400280450bf2003c339800b00b2546c00483c70022020c50288551066194c23b90a70109002622f800b00b2183ca8d85810012184c88580110e5a426403b8572805b1aac06880e48047003c00640218012016402b801101320044029400b8042008c002800b00d2031c33a829f001e00d435380652085002e0168005004200cc005800f00fa0a9c037803900be44842fe864d068e1d8c05d94c48067001401080510cea003c04680cf000603ac019809c80a3003c01080f500e500b60078019012602340288675004217fc00280cf206200b2049c02100a2006435480738cea001400692dc80a3008c00c807d01fe00e60058005004201bc07482a7014e017a019c6810d5a208417190f70bfa17fca8c80390031008e2e08347004600840078003000a03d40758eb08047008c2e080448047003c0118021043e033c02880190066091c04980050032321403083c725f9014600580230042033c007808d0d4e546c1e38011030e02b2019c21f00160084067824704ce1d0c3ee802b11bd008e010800500461a9c2e08045068e00cc02880b906fe01c610f800f0522028c03040518042001401185c1068e0114023c6a70d6a1d1c3f68763095601cc9b94033818600cc005402d80060272011c00f011201f433a808d053e03d42e080170e55008601080ed0b820402010c0210bf20112010c5c1004217d4016802301c500b60388187006a031c03884ab0ec61d4c4068046804715ec00891e112be085c016402180a217d4359857b0b8201a406a846f09c6008406c859f001e02ac29880230bfa218c41987bd09e60f1c95640238bea170403480d509c6008400780ab0a6215ec35985df078e008c2fa85c100d203542718021001e02ac298867f0f8620e485385f500c903662fa85c100d2035427180210d660dd484487a7213a03641e38d6d0069036635985f50b8203541ba806921121e9c81084e300424a0c2fe886300690086359802100220364055928306ea19fc2fe90890f4e408435e806580ca01c206cc011250615ec2f2828d210a167a06bc6a9190231cc00c40af8e5602bc7098c92805b00b470d40d18022546a030c01901ca0182065c0971fc9016600784d1000603ac19f84d3002a0c5c02c80bd80ea3562056c675015902be04a82ad01e6320439540a981520342056c50d1a3502ae2fa808a80e7025403940a9810a3c7401240a5812a0222041c0e10106148404240a3878e546a029c05700a5009e1dc8026812f0eec0134091877a009a047c3bf004d01d603a802680ef13b42ad404b89da064a008c3d7002100f62458010805b120c008402986ce00b2006c00301d5001603b804b0a3a02fc0068107000a00f426e8003002a0304366802880ef001400684dd001e000c027c0eb067e009c00a8831232201d46ac404b800a133c0064047800601b201ec00d020e013c28e8088805314740394005807a01142e080ef000a00a428d80030016001c04b403d808e006410f803c808f162c2e480ef07c603ea01ec0290a3601bc023800a8053003407d804f0a3601f2002c00d01f6013c2fe84810a360012006c03d001a00a201ec5c100ed003603b817901b603740258391036200642ff80770096000c00680fd1b0a00f203bc0450096036c0bc80dd0206000c07e803d0a860ae42e880d700321f64092836e8097003c28b8082807b145c04740298a2e0242006c00d0b8203c2006c00f007a1a9c06b8003004e17d4025808f01960cac85d80290ec603646e7819d0019012e31682ad01e6009c22681e9001e18f43fc862d007a1a9c06b80fd1b9e1214005819d08c500ee00780831756023200cc0ad0096029426e80af003202ac152800f00060ab418b803b00d70cfc7e4404b804e02bc00c80ab054a11342394019803202a405280af001e01ac88180e7020a042200cc0af015a003c07285c109ba133c02280150146078400c80bd13ea48f200cc5c1008a19cc01380f70c5a02bc056800f00d603941f48019002201dc2a180a8803319fc28880190a6220846b587b517fa4274196804a815b01440564105801e01ac05791030a3e4acc03b81830ea102b60568675020a01dc00780e5015e1fb43b184ab00d502a600180a880a303dc2e080e2800b00140284045800a011201dc0050075005e0028016802b001400a40b1800a02c2032c00500c9035e00280d6806b001401a403d800a00f2084c0050729041e002818a820b00147224103800a286a080c0051a1d03fe0028b8a81fb001476840fb800a2f6a07cc005151103de0028e1681eb001478d40f3800a151a078c0050bd903be002870881db001473840eb800a273a074c0052875039e0028d0681cb001489a40e3800a3dea070c0051e6903760028f3281b7001476340d9800a403a06ac0051839))) (q (ReplayFast.packedGroup 5 0x3f8c00980151fce02440078fe4802b00140048059001604440088fe3002600042e29221002a170c02c8806802b002c7e482351f01004e00282330b8655d2008c1110016001c6ac8009012e023c7f28fe7241a16c404f8fc8801f2fec0c440098222001406480b5001600240038d59001e00042e285b108d23f940488fe6801f001c005803f055a1714002400d81223f92005c003000a170c002800f0016137c0098075000e002406f89c28017003c1fd8bd10056002c411800902f201ea005c005001e002c03a84d90025002e002800f07f601645e8802b0012001c6ad84d90026270c69881f503c6045466a4009800a00340018009001e001c005801300ea136c5e8801107f600ac0668d5a8023170c002400d800a1384001800f067e00140018009001a420426d82cb000a1a8c6ac80871fc6025c0478fe500823f9a006c0050012135400882d7001a47fc0a79414802300147e485c50b05003653d92e70f010026002800f0006001c00585c30012004c1fd8075043e349a004c0050006001c007833f0b86136c00285c5031200242d88283222e4884aba80668017138400240099ab23e0411d8fc8800f001c2f58004800f43a400391db00fe020411f801b016601e2003d0e9000e4384828801d00920b640189239018a1cb4127801e800f001405986a302ea001c16c80310096063c01e91dd0e79001e91c8030800b00242e0800f0016002400180f3055a00140ce8317001a01aa002c01702020ab4079800f000a002c0018059002202e405f80c1016e45449d7832b000e158c28f85310032327c0269109006d004604a8011002e040415680f3001e001400180c700da0cac2b18c9f18fe431c04d40118022040415680f3000a00bc00a40178022040415680f3000a003c044808b005e025400ac48500864aaa008c2ad01e6003c00486a7014a035a004c009002e003c07a800d004a005c00780450ce600ec2fb80888013002c004800f00b2000c006833f0022005402d8fe500ba02f200bc003008a17e4007800b00b202c400b802101061aac0028009008a19cc3f680a90f6a5612010c045000a003c07a8021004e0062010c00f0016008400bc00f0006013c008c4dd00150026004800f008a004400b808d0046031a00bc00f01da0014022867301e60ab40168089002e02ba016c673008d00460168011001200cc05c832b00060302019c04500c600b4353800901da0014022867300e100b600480ed000a003c0198044802300240768005001e0114008802d0067022400b8063001e011403080952a3651ec1e382450f32034a016c009004b1a9c0768005008a19cc00580591016) (q (ReplayFast.packedGroup 1 0xaf416c80291fc616c40654001800a003c2e281110016001c6ac8009000200447f1803f244240247f3924f0019003e088800b000e356400480590022) (ReplayFast.packedGroup 0 0x285eb00060014004800b000e04446ac86870002219411993890b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40999 : (runProg 6 (evenMask 217) (s40999,get4 s40999 0) p40999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h52 h64 h84 h90 h94 h100 h108 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have good : Claims4 f s40999 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,Z7773,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5457,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1950,Z5793,Z1950,Z1950⟩,⟨Z2828,(R Z6992 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4408 u93 93),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5541 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6059,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z7127,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R Z5621 u96 96),Z1385,Z1385⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩,⟨⟨Z593,Z4857,Z593,Z593⟩,⟨Z1731,(R Z5703 u100 100),Z1731,Z1731⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6869,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3656,(R Z7522 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z899 90),Z5480,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),Z5816,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u115 Z2864 115),Z7045,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4467 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5562 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u108 Z2177 108),Z6513,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7157,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z480 90),Z4722,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1472 u30 30),(R Z5640 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,Z6793,Z2402,Z2402⟩,⟨Z3458,Z7367,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z659 14),Z4882,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1763,Z5722,Z1763,Z1763⟩,⟨(R u116 (R u115 Z2640 115) 116),Z6898,(R u116 (R u115 Z2640 115) 116),(R u116 (R u115 Z2640 115) 116)⟩,⟨Z3692,(R Z7590 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3927 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5505,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2035,Z5839,Z2035,Z2035⟩,⟨(R u116 Z2911 116),Z7073,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4500 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5584 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2225 108),(R Z6721 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3254,Z7210,Z3254,Z3254⟩⟩,⟨⟨Z525,(R Z4815 u93 93),Z525,Z525⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5661 u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2433,Z6817,Z2433,Z2433⟩,⟨Z3528,(R Z7434 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R Z5421 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5741,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 (R u115 Z2693 115) 116),Z6925,(R u116 (R u115 Z2693 115) 116),(R u116 (R u115 Z2693 115) 116)⟩,⟨Z3738,(R Z7647 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1088 22),(R (R Z5522 u93 93) u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2071,Z5871,Z2071,Z2071⟩,⟨(R u57 Z2948 57),Z7099,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4530,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z5602 u96 96),Z1361,Z1361⟩,⟨(R u108 Z2287 108),Z6740,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3335,Z7258,Z3335,Z3335⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4835 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),(R Z5680 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,(R Z6843 u28 28),Z2463,Z2463⟩,⟨Z3614,Z7469,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z770 14),(R Z5439 u96 96),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1920,Z5771,Z1920,Z1920⟩,⟨(R (R Z2767 u118 118) u125 125),Z6960,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3782,Z7718,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7809,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5463,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨Z2849,(R Z6998 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4422 u96 96) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5547 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z6193 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),(R Z7131 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5625 u96 96),Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z6772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩,⟨⟨Z615,Z4862,Z615,Z615⟩,⟨Z1738,(R Z5707 u100 100),Z1738,Z1738⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7531,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z919 20),Z5485,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u115 Z2869 115),Z7054,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4474 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z5566 u93 93),Z1202,Z1202⟩,⟨Z2207,(R Z6539 u28 28),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7166,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4800 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1557,(R Z5648 u96 96),Z1557,Z1557⟩,⟨Z2407,Z6798,Z2407,Z2407⟩,⟨Z3500,Z7400,Z3500,Z3500⟩⟩,⟨⟨(R u14 Z670 14),Z4887,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1770,Z5726,Z1770,Z1770⟩,⟨(R u116 (R u115 Z2645 115) 116),Z6905,(R u116 (R u115 Z2645 115) 116),(R u116 (R u115 Z2645 115) 116)⟩,⟨Z3708,(R Z7596 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1038,Z1038⟩,⟨Z2044,Z5848,Z2044,Z2044⟩,⟨(R u57 Z2933 57),Z7079,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4504 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1317 90),(R (R Z5588 u96 96) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2232,Z6725,Z2232,Z2232⟩,⟨(R (R Z3259 u125 125) u128 128),Z7222,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z540,(R Z4819 u93 93),Z540,Z540⟩,⟨Z1614,(R Z5666 u100 100),Z1614,Z1614⟩,⟨Z2440,(R Z6829 u28 28),Z2440,Z2440⟩,⟨Z3572,(R Z7444 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),(R Z5425 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6935,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3754,(R Z7688 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5526 u93 93) u100 100),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R Z2081 u100 100),Z5959,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),Z7106,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4554,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z5607 u96 96),Z1368,Z1368⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6745,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩,⟨⟨Z578,(R Z4839 u100 100),Z578,Z578⟩,⟨(R u65 Z1695 65),(R Z5685 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6849,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3618,Z7482,Z3618,Z3618⟩⟩,⟨⟨(R u14 Z774 14),(R Z5443 u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1924,Z5776,Z1924,Z1924⟩,⟨(R u62 Z2774 62),Z6968,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3805,(R Z7741 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5467,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5804,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2853,Z7017,Z2853,Z2853⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4442 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5551 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,(R Z6311 u28 28),Z2145,Z2145⟩,⟨(R u121 Z3057 121),Z7140,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R u90 Z1423 90),(R Z5630 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6783 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3437,Z7344,Z3437,Z3437⟩⟩,⟨⟨(R Z647 u78 78),Z4872,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1755,Z5713,Z1755,Z1755⟩,⟨(R Z2582 u52 52),Z6889,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3672,Z7558,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z958 115),Z5490,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u71 Z2013 71),Z5826,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7060,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),(R Z4478 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5571 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2216 108),Z6713,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u62 Z3182 62),Z7189,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z503,Z4805,Z503,Z503⟩,⟨Z1566,(R Z5652 u96 96),Z1566,Z1566⟩,⟨Z2413,Z6807,Z2413,Z2413⟩,⟨Z3508,(R Z7413 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z707 7),Z4893,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u51 51),Z5731,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u116 (R u115 Z2649 115) 116),Z6912,(R u116 (R u115 Z2649 115) 116),(R u116 (R u115 Z2649 115) 116)⟩,⟨Z3715,Z7609,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z5513 u93 93) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2049,Z5852,Z2049,Z2049⟩,⟨(R u57 Z2939 57),(R Z7085 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4508 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5592 u96 96) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2271 108),Z6731,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z545,(R Z4824 u93 93),Z545,Z545⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5671 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2448,Z6833,Z2448,Z2448⟩,⟨Z3589,(R Z7450 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R Z5430 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,Z5759,Z1900,Z1900⟩,⟨Z2740,Z6939,Z2740,Z2740⟩,⟨Z3759,(R Z7694 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,Z4354,Z159,Z159⟩,⟨(R u7 Z1137 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5987,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7115,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4566,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R Z5611 u96 96),Z1373,Z1373⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z582 108),(R Z4843 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1703 65),(R Z5690 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),Z6855,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5447 u100 100),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1930,Z5784,Z1930,Z1930⟩,⟨(R u62 Z2783 62),Z6973,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3822,(R Z7749 u28 28),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5472,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z5812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2859,Z7030,Z2859,Z2859⟩⟩,⟨⟨(R Z295 u78 78),(R Z4455 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u22 Z1184 22),(R Z5557 u93 93),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2162 u44 44),(R Z6411 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z7149,Z3071,Z3071⟩⟩,⟨⟨(R Z464 u26 26),Z4688,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1461,(R Z5635 u96 96),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6787,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z7356 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z653 14),Z4876,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1759 u100 100),Z5717,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2589 116),Z6893,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3679,Z7581,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z976 20),Z5497,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),Z5834,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2902 u64 64),Z7068,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4486 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5576 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),Z6717,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3231,Z7202,Z3231,Z3231⟩⟩,⟨⟨Z517,Z4811,Z517,Z517⟩,⟨Z1597,(R Z5656 u100 100),Z1597,Z1597⟩,⟨Z2426,Z6811,Z2426,Z2426⟩,⟨Z3515,Z7420,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),Z4903,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5736,Z1819,Z1819⟩,⟨(R u115 Z2657 115),Z6920,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3722,Z7624,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1077 22),(R (R Z5518 u93 93) u96 96),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2055,Z5860,Z2055,Z2055⟩,⟨(R u57 Z2943 57),Z7095,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4516,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5597 u96 96) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2278 108),Z6735,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3326,(R Z7249 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4830 u96 96),Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z5676 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2452,(R Z6839 u28 28),Z2452,Z2452⟩,⟨Z3595,Z7456,Z3595,Z3595⟩⟩,⟨⟨Z758,(R Z5434 u96 96),Z758,Z758⟩,⟨Z1908,Z5766,Z1908,Z1908⟩,⟨Z2757,Z6948,Z2757,Z2757⟩,⟨Z3775,Z7707,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4379 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5536 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z6031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z7120,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4590,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5616 u96 96),Z1377,Z1377⟩,⟨Z2320,Z6756,Z2320,Z2320⟩,⟨Z3386,(R Z7297 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z589,(R Z4848 u100 100),Z589,Z589⟩,⟨Z1723,(R Z5695 u100 100),Z1723,Z1723⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6862,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3645,Z7513,Z3645,Z3645⟩⟩,⟨⟨(R Z809 u96 96),(R Z5452 u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1940,Z5788,Z1940,Z1940⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6982 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,⟨Z3827,(R Z7756 u28 28),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7784,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5458,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z5794,Z1951,Z1951⟩,⟨Z2829,(R Z6993 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4410 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5543 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6067,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),(R Z7128 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4624,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5622 u96 96),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z6766,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3422,(R Z7310 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z599,Z4858,Z599,Z599⟩,⟨Z1734,(R Z5704 u100 100),Z1734,Z1734⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6873,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3658,(R Z7523 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),Z5481,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,Z7046,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z305 7),(R Z4470 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u22 Z1196 22),(R Z5563 u93 93),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6515,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7158,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z481,Z4726,Z481,Z481⟩,⟨Z1553,(R Z5641 u96 96),Z1553,Z1553⟩,⟨Z2403,Z6794,Z2403,Z2403⟩,⟨Z3469,Z7385,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z663 14),Z4883,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1764 u100 100),Z5723,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u115 Z2642 115) 116),Z6900,(R u116 (R u115 Z2642 115) 116),(R u116 (R u115 Z2642 115) 116)⟩,⟨Z3694,(R Z7591 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5506,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2036,Z5840,Z2036,Z2036⟩,⟨Z2914,Z7074,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),(R Z4501 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5585 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6722,Z2226,Z2226⟩,⟨Z3256,Z7216,Z3256,Z3256⟩⟩,⟨⟨Z529,(R Z4816 u93 93),Z529,Z529⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5663 u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2435,Z6818,Z2435,Z2435⟩,⟨Z3530,Z7436,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R Z5422 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5742,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R u115 Z2694 115) 116),Z6927,(R u116 (R u115 Z2694 115) 116),(R u116 (R u115 Z2694 115) 116)⟩,⟨Z3739,Z7652,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R Z5523 u93 93) u100 100),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R Z2077 u100 100),Z5872,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z7100,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4542,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5604 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6741,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨Z573,(R Z4836 u96 96),Z573,Z573⟩,⟨(R u65 Z1689 65),(R Z5681 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,(R Z6845 u28 28),Z2469,Z2469⟩,⟨Z3615,Z7471,Z3615,Z3615⟩⟩,⟨⟨(R u14 Z771 14),(R Z5440 u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1921,Z5772,Z1921,Z1921⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3783,(R Z7733 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7834,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5464,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5799,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2850 u51 51),Z7001,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4424 u96 96) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5548 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6305,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z7132 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5626 u96 96),Z1391,Z1391⟩,⟨(R u62 Z2351 62),Z6779,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨Z1743,Z5709,Z1743,Z1743⟩,⟨Z2560,Z6886,Z2560,Z2560⟩,⟨Z3666,Z7539,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),Z5486,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2007 71),Z5822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2875,Z7055,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z316 7),(R Z4475 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5568 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2209,Z6611,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7174,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,(R Z4801 u100 100),Z493,Z493⟩,⟨Z1560,(R Z5649 u96 96),Z1560,Z1560⟩,⟨Z2408,Z6799,Z2408,Z2408⟩,⟨Z3501,(R Z7401 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4888,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1787,Z5728,Z1787,Z1787⟩,⟨(R u116 (R u115 Z2646 115) 116),Z6906,(R u116 (R u115 Z2646 115) 116),(R u116 (R u115 Z2646 115) 116)⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3993 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R (R Z5510 u93 93) u96 96),Z1041,Z1041⟩,⟨Z2046,Z5849,Z2046,Z2046⟩,⟨(R u57 Z2935 57),Z7082,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4505 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5589 u96 96) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2233,Z6726,Z2233,Z2233⟩,⟨(R (R Z3260 u125 125) u128 128),Z7227,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z541,(R Z4820 u93 93),Z541,Z541⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5668 u100 100),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2441,Z6830,Z2441,Z2441⟩,⟨Z3574,(R Z7445 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z740 71),(R Z5427 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,Z5752,Z1893,Z1893⟩,⟨Z2719,(R Z6936 u28 28),Z2719,Z2719⟩,⟨Z3756,(R Z7689 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5528 u93 93) u100 100),Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z5969,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2962 121),Z7107,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4561,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R Z5608 u96 96),Z1369,Z1369⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6747,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3352,Z7269,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z579 108),(R Z4840 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u65 Z1698 65),(R Z5686 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z6850,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R Z7491 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z777,(R Z5444 u100 100),Z777,Z777⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6970,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z7743 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5469,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5805,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2855,Z7019,Z2855,Z2855⟩⟩,⟨⟨Z247,(R Z4443 u96 96),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5552 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u44 44),Z6359,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7142,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R u90 Z1424 90),(R Z5631 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),Z6784,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,(R Z7353 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4873,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1756,Z5714,Z1756,Z1756⟩,⟨(R Z2584 u52 52),Z6890,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3674,(R Z7568 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5492,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z5827,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2894,Z7061,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z320 71),(R Z4482 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5573 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2217 108),Z6714,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 Z3191 62),Z7191,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z512,Z4806,Z512,Z512⟩,⟨Z1574,(R Z5653 u100 100),Z1574,Z1574⟩,⟨Z2414,(R Z6808 u28 28),Z2414,Z2414⟩,⟨Z3509,Z7415,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),Z4898,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u115 Z1805 115),Z5732,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2651 115),Z6916,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3716,Z7613,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4003 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5514 u93 93) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2052,Z5857,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z7088,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4510 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5594 u96 96) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2272 108),Z6732,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4825 u93 93),Z546,Z546⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5672 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,Z6834,Z2449,Z2449⟩,⟨Z3591,(R Z7452 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5431 u96 96) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z5761,Z1902,Z1902⟩,⟨Z2741,Z6941,Z2741,Z2741⟩,⟨Z3760,(R Z7696 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4356,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1139 7),(R Z5532 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z5989 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7117,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4578,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,(R Z5613 u96 96),Z1374,Z1374⟩,⟨Z2316,Z6753,Z2316,Z2316⟩,⟨Z3382,Z7286,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z585 108),(R Z4845 u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1704 65),(R Z5691 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6857,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3635,Z7503,Z3635,Z3635⟩⟩,⟨⟨(R Z806 u78 78),(R Z5448 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1931,Z5785,Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z6976,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3823,(R Z7751 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5473,Z859,Z859⟩,⟨(R u7 Z1986 7),Z5813,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2860,Z7040,Z2860,Z2860⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4456 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u20 Z1187 20),(R Z5558 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2164 108),(R Z6493 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7152,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z469 90),Z4710,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1469 u30 30),(R Z5636 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6788,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3452,(R Z7357 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z654 14),Z4877,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1760 u100 100),Z5718,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2590 116),Z6894,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7583,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),Z5498,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),Z5835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7069,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4487 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5581 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2222 108),Z6718,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3232 u64 64),Z7203,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z518,Z4812,Z518,Z518⟩,⟨Z1598,(R Z5657 u100 100),Z1598,Z1598⟩,⟨Z2428,Z6812,Z2428,Z2428⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5418 u93 93) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z5737,Z1822,Z1822⟩,⟨(R u115 Z2658 115),(R Z6922 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3733,(R Z7633 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,⟨(R u22 Z1079 22),(R (R Z5519 u93 93) u96 96),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z7096,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4518,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5598 u96 96),Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z6737,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3327,(R Z7250 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z557,(R Z4831 u96 96),Z557,Z557⟩,⟨(R u1 Z1666 1),(R Z5677 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2453,(R Z6840 u28 28),Z2453,Z2453⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩,⟨⟨(R u14 Z759 14),(R Z5435 u96 96),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1911,Z5767,Z1911,Z1911⟩,⟨Z2761,(R Z6949 u28 28),Z2761,Z2761⟩,⟨Z3776,Z7709,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4394 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1146 7),(R Z5538 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6047,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z7121,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z5617 u96 96),Z1378,Z1378⟩,⟨Z2332,Z6757,Z2332,Z2332⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨(R u108 Z590 108),Z4850,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1724,(R Z5696 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z6863,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7515,Z3647,Z3647⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5453 u100 100),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1945,Z5789,Z1945,Z1945⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6983,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,⟨Z3828,(R Z7760 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7795,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z5460,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,Z5795,Z1954,Z1954⟩,⟨Z2834,(R Z6994 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5544 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6149,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3045 121),(R Z7129 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4638,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5623 u96 96),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3424,(R Z7322 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z602 14),Z4860,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1735,(R Z5705 u100 100),Z1735,Z1735⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6875,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3661,(R Z7524 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z5482,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1995 7),Z5819,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z7048,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z306 7),(R Z4472 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u22 Z1197 22),(R Z5564 u93 93),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2189,(R Z6533 u28 28),Z2189,Z2189⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7160,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u90 Z482 90),Z4732,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1554,(R Z5642 u96 96),Z1554,Z1554⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨Z3471,Z7389,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z665 14),Z4885,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨(R u116 (R u115 Z2643 115) 116),Z6903,(R u116 (R u115 Z2643 115) 116),(R u116 (R u115 Z2643 115) 116)⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5507,Z1023,Z1023⟩,⟨Z2041,Z5841,Z2041,Z2041⟩,⟨(R u116 Z2923 116),Z7075,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4502 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5586 u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2228,Z6723,Z2228,Z2228⟩,⟨Z3257,(R Z7217 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z535,(R Z4817 u93 93),Z535,Z535⟩,⟨(R Z1604 u96 96),(R Z5664 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2437,(R Z6819 u28 28),Z2437,Z2437⟩,⟨Z3531,Z7441,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R Z5423 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5747,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R u115 Z2697 115) 116),Z6932,(R u116 (R u115 Z2697 115) 116),(R u116 (R u115 Z2697 115) 116)⟩,⟨Z3750,Z7657,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5524 u93 93) u100 100),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R Z2078 u100 100),Z5955,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z7102,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4543,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R Z5605 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6742,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z576 108),(R Z4837 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1692 65),(R Z5683 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6847 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3616,Z7473,Z3616,Z3616⟩⟩,⟨⟨(R u14 Z772 14),(R Z5441 u96 96),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1922,Z5773,Z1922,Z1922⟩,⟨(R (R Z2770 u118 118) u125 125),Z6963,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3801,(R Z7734 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7847,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5465,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1973 u118 118),Z5800,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2851 u51 51),Z7006,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4432 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5549 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,Z6307,Z2131,Z2131⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7136 u28 28),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4658,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5628 u96 96),Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z6780,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,Z7340,Z3430,Z3430⟩⟩,⟨⟨Z625,Z4868,Z625,Z625⟩,⟨Z1744,Z5710,Z1744,Z1744⟩,⟨Z2566,Z6887,Z2566,Z2566⟩,⟨Z3668,Z7541,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u51 51),Z5487,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2010 71),Z5824,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R Z7058 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R Z4476 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5569 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2210 u44 44),Z6617,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7179,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨Z1562,(R Z5650 u96 96),Z1562,Z1562⟩,⟨Z2411,Z6801,Z2411,Z2411⟩,⟨Z3503,Z7406,Z3503,Z3503⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4891,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1788 u51 51),Z5729,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u116 (R u115 Z2647 115) 116),Z6909,(R u116 (R u115 Z2647 115) 116),(R u116 (R u115 Z2647 115) 116)⟩,⟨Z3712,Z7605,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3995 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5511 u93 93) u96 96),Z1049,Z1049⟩,⟨Z2047,Z5850,Z2047,Z2047⟩,⟨(R u57 Z2937 57),Z7083,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z334,(R Z4506 u100 100),Z334,Z334⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5590 u96 96) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2241,Z6728,Z2241,Z2241⟩,⟨(R (R Z3261 u125 125) u128 128),Z7237,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z543,(R Z4822 u93 93),Z543,Z543⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5669 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2444,Z6831,Z2444,Z2444⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R Z5428 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z5753,Z1894,Z1894⟩,⟨Z2723,Z6937,Z2723,Z2723⟩,⟨Z3757,(R Z7690 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5971,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7108 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4563,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z5609 u96 96),Z1370,Z1370⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3353,Z7271,Z3353,Z3353⟩⟩,⟨⟨Z580,(R Z4841 u100 100),Z580,Z580⟩,⟨(R u65 Z1700 65),(R Z5687 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2487 108),Z6851,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3620,Z7494,Z3620,Z3620⟩⟩,⟨⟨Z783,(R Z5445 u100 100),Z783,Z783⟩,⟨Z1928,Z5778,Z1928,Z1928⟩,⟨(R u62 Z2780 62),Z6971,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3818,(R Z7745 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5470,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,⟨(R u115 Z2856 115),Z7024,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4444 u96 96),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1182,(R Z5555 u93 93),Z1182,Z1182⟩,⟨(R Z2159 u44 44),Z6367,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7145,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4670,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u90 Z1436 90),(R Z5632 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 Z2362 62),Z6785,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7354 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4874,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨Z2585,(R Z6891 u28 28),Z2585,Z2585⟩,⟨Z3675,Z7569,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),Z5493,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z5832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7063,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4484 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5574 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2219 108),Z6715,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7192 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z514,Z4807,Z514,Z514⟩,⟨Z1578,(R Z5654 u100 100),Z1578,Z1578⟩,⟨Z2423,Z6809,Z2423,Z2423⟩,⟨Z3510,Z7416,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z713 7),Z4899,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u115 Z1808 115),Z5734,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2652 115),Z6918,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3718,Z7615,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5515 u93 93) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2053,Z5858,Z2053,Z2053⟩,⟨(R u57 Z2941 57),Z7090,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4512 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1328 90),(R (R Z5595 u96 96) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2274 108),Z6733,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3321,Z7247,Z3321,Z3321⟩⟩,⟨⟨Z547,(R (R Z4826 u96 96) u100 100),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5673 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2450,Z6836,Z2450,Z2450⟩,⟨Z3593,Z7453,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),(R Z5432 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,Z5762,Z1903,Z1903⟩,⟨Z2743,Z6945,Z2743,Z2743⟩,⟨Z3762,Z7697,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4374 u93 93) u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1141 7),(R Z5534 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5991 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4580,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R Z5614 u96 96),Z1375,Z1375⟩,⟨Z2318,(R Z6754 u28 28),Z2318,Z2318⟩,⟨Z3384,Z7293,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z587 108),(R Z4846 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1712,(R Z5692 u100 100),Z1712,Z1712⟩,⟨Z2507,Z6858,Z2507,Z2507⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5450 u100 100),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1937,Z5786,Z1937,Z1937⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6979,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5477,Z864,Z864⟩,⟨(R u7 Z1987 7),Z5814,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u115 Z2862 115),Z7042,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4458 u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1191,(R Z5559 u93 93),Z1191,Z1191⟩,⟨(R u108 Z2166 108),(R Z6495 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7153,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z470,Z4712,Z470,Z470⟩,⟨(R Z1470 u30 30),(R Z5637 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6790,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3454,(R Z7359 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z656 14),Z4879,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1761 u100 100),Z5719,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2602 116),Z6895,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3895,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5503,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5836,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7071,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4490 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5582 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2223 108),Z6719,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3233 u64 64),Z7204,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4813 u93 93) u96 96),Z519,Z519⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5659 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2430,Z6813,Z2430,Z2430⟩,⟨Z3522,(R Z7424 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5419 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨(R u115 Z2659 115),Z6923,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3735,Z7634,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,⟨(R u22 Z1080 22),(R (R Z5520 u93 93) u96 96),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2059,Z5869,Z2059,Z2059⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4524,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,(R Z5600 u96 96),Z1355,Z1355⟩,⟨(R u108 Z2281 108),(R Z6738 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4832 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),(R Z5678 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3611,Z7463,Z3611,Z3611⟩⟩,⟨⟨(R u14 Z761 14),(R Z5436 u96 96),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1914,Z5768,Z1914,Z1914⟩,⟨Z2764,Z6950,Z2764,Z2764⟩,⟨Z3778,Z7713,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4396 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5539 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6051,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7122,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4610,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z5618 u96 96),Z1379,Z1379⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨(R u108 Z591 108),Z4852,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1726,(R Z5697 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7516,Z3649,Z3649⟩⟩,⟨⟨Z811,Z5454,Z811,Z811⟩,⟨Z1948,Z5790,Z1948,Z1948⟩,⟨Z2825,Z6984,Z2825,Z2825⟩,⟨Z3829,(R Z7762 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,Z7800,(R u1 Z11 1)⟩,⟨(R u1 Z827 1),Z5462,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1957,Z5796,Z1957,Z1957⟩,⟨(R Z2848 u51 51),(R Z6996 u28 28),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5545 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6151,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7130 u28 28),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5624 u96 96),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),Z6771,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,Z7325,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z609 14),Z4861,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1736,(R Z5706 u100 100),Z1736,Z1736⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7526 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5484,Z917,Z917⟩,⟨(R u7 Z1996 7),Z5820,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u115 Z2868 115),Z7050,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4473 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1200 20),(R Z5565 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2204,(R Z6537 u28 28),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7164,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4799 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1555,(R Z5647 u96 96),Z1555,Z1555⟩,⟨Z2405,(R Z6796 u28 28),Z2405,Z2405⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z667 14),Z4886,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1767,Z5725,Z1767,Z1767⟩,⟨(R u116 (R u115 Z2644 115) 116),Z6904,(R u116 (R u115 Z2644 115) 116),(R u116 (R u115 Z2644 115) 116)⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1032 22),Z5508,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2042,Z5842,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),Z7077,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4503 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1316 90),(R (R Z5587 u96 96) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2230,Z6724,Z2230,Z2230⟩,⟨(R (R Z3258 u125 125) u128 128),Z7219,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z538,(R Z4818 u93 93),Z538,Z538⟩,⟨(R Z1605 u93 93),(R Z5665 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,Z6821,Z2439,Z2439⟩,⟨Z3534,Z7443,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),(R Z5424 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z6933,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3753,Z7679,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z5525 u93 93) u100 100),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2079 u100 100),Z5957,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),Z7104,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4552,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z5606 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6743,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3341,Z7266,Z3341,Z3341⟩⟩,⟨⟨Z577,(R Z4838 u100 100),Z577,Z577⟩,⟨(R u65 Z1694 65),(R Z5684 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6848,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3617,Z7480,Z3617,Z3617⟩⟩,⟨⟨(R u14 Z773 14),(R Z5442 u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1923,Z5775,Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z6965,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3803,(R Z7736 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5466,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5801,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u115 Z2852 115),Z7011,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4441 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5550 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6309 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3056 121),Z7137,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4662,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5629 u96 96),Z1393,Z1393⟩,⟨(R u62 Z2356 62),Z6782,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3434,(R Z7343 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4869,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1746,Z5711,Z1746,Z1746⟩,⟨(R Z2581 u52 52),Z6888,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3670,Z7547,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z956 115),Z5488,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u71 Z2012 71),Z5825,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2882,Z7059,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z318 71),(R Z4477 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5570 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2212 u44 44),Z6619,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3181 62),Z7185,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z500,Z4803,Z500,Z500⟩,⟨Z1564,(R Z5651 u96 96),Z1564,Z1564⟩,⟨Z2412,Z6806,Z2412,Z2412⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩,⟨⟨Z705,Z4892,Z705,Z705⟩,⟨(R Z1790 u51 51),Z5730,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u116 (R u115 Z2648 115) 116),Z6911,(R u116 (R u115 Z2648 115) 116),(R u116 (R u115 Z2648 115) 116)⟩,⟨Z3713,Z7607,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5512 u93 93) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2048,Z5851,Z2048,Z2048⟩,⟨(R u57 Z2938 57),Z7084,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4507 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),(R (R Z5591 u96 96) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2269 108),Z6730,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3263 u125 125),(R Z7238 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z544,(R Z4823 u93 93),Z544,Z544⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5670 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2446,Z6832,Z2446,Z2446⟩,⟨Z3579,(R Z7448 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R Z5429 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z5758,Z1897,Z1897⟩,⟨Z2735,Z6938,Z2735,Z2735⟩,⟨Z3758,(R Z7692 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5975,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7111,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4564,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R Z5610 u96 96),Z1372,Z1372⟩,⟨Z2304,Z6750,Z2304,Z2304⟩,⟨Z3355,Z7273,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z581 108),(R Z4842 u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1701 65),(R Z5689 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z6853,Z2489,Z2489⟩,⟨Z3632,Z7496,Z3632,Z3632⟩⟩,⟨⟨Z802,(R Z5446 u100 100),Z802,Z802⟩,⟨Z1929,Z5783,Z1929,Z1929⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z6972 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,⟨Z3821,(R Z7747 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5471,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5811,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u115 Z2857 115),Z7028,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4453 u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R Z5556 u93 93),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R Z2160 u44 44),(R Z6409 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z3060 121),Z7147,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4686,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5634 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6786,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3446,(R Z7355 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),Z4875,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,Z5716,Z1758,Z1758⟩,⟨(R Z2586 u52 52),Z6892,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3677,(R Z7578 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z973 20),Z5496,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),Z5833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7065,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4485 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5575 u93 93),Z1235,Z1235⟩,⟨(R u108 Z2220 108),Z6716,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3211,Z7195,Z3211,Z3211⟩⟩,⟨⟨Z515,Z4809,Z515,Z515⟩,⟨Z1579,(R Z5655 u100 100),Z1579,Z1579⟩,⟨Z2425,Z6810,Z2425,Z2425⟩,⟨Z3512,Z7418,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),Z4901,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u100 100),Z5735,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u115 Z2655 115),Z6919,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3719,Z7622,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R (R Z5517 u93 93) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2054,Z5859,Z2054,Z2054⟩,⟨(R u57 Z2942 57),Z7092,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4514,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5596 u96 96) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2275 108),Z6734,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3323,(R Z7248 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4829 u96 96),Z548,Z548⟩,⟨Z1659,(R Z5674 u100 100),Z1659,Z1659⟩,⟨Z2451,Z6838,Z2451,Z2451⟩,⟨Z3594,Z7454,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z751 71),(R Z5433 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,Z5765,Z1905,Z1905⟩,⟨Z2744,Z6946,Z2744,Z2744⟩,⟨Z3763,Z7705,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4376 u93 93) u100 100),Z163,Z163⟩,⟨(R u7 Z1143 7),(R Z5535 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6029,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7119,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4584,Z387,Z387⟩,⟨Z1376,(R Z5615 u96 96),Z1376,Z1376⟩,⟨Z2319,Z6755,Z2319,Z2319⟩,⟨Z3385,Z7294,Z3385,Z3385⟩⟩,⟨⟨(R u108 Z588 108),(R Z4847 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1718,(R Z5694 u100 100),Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5451 u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1939,Z5787,Z1939,Z1939⟩,⟨(R u62 Z2789 62),Z6981,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 (R u20 Z877 20) 22),Z5479,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u7 Z1990 7),Z5815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u115 Z2863 115),(R Z7043 u28 28),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4464 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R Z5560 u93 93),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2171,Z6497,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7155,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4716,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1471 u30 30),(R Z5639 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6792,Z2401,Z2401⟩,⟨Z3456,Z7362,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z657 14),Z4881,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1762 u100 100),Z5721,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6896,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5504,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u116 Z2910 116),(R Z7072 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4498 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5583 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2224 108),Z6720,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3234 u64 64),(R Z7205 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z522,(R (R Z4814 u93 93) u100 100),Z522,Z522⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5660 u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2431,Z6815,Z2431,Z2431⟩,⟨Z3524,Z7433,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z5420 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z5740,Z1831,Z1831⟩,⟨(R u115 Z2665 115),Z6924,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3737,(R Z7645 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1082 22),(R (R Z5521 u93 93) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2070,Z5870,Z2070,Z2070⟩,⟨(R u57 Z2947 57),Z7098,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4526,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5601 u96 96),Z1358,Z1358⟩,⟨(R u108 Z2284 108),Z6739,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3333,Z7257,Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4834 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1674 1),(R Z5679 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,(R Z6842 u28 28),Z2458,Z2458⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩,⟨⟨(R u14 Z769 14),(R Z5437 u96 96),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1919,Z5770,Z1919,Z1919⟩,⟨(R (R Z2766 u118 118) u125 125),Z6953,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3780,Z7715,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4399 u93 93),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R Z5540 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z7123,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5619 u96 96),Z1384,Z1384⟩,⟨Z2336,Z6761,Z2336,Z2336⟩,⟨Z3412,Z7300,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z592 108),Z4853,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1729,(R Z5702 u100 100),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),Z5456,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1949,Z5792,Z1949,Z1949⟩,⟨Z2827,Z6991,Z2827,Z2827⟩,⟨Z3830,Z7769,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40999 ok40999)
