import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s40267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828752501724708890) (lf 57349)) (node (lf 35736342732825) (lf 119854821228555) (lf 35736342732825) (lf 35736342732825)) (node (lf 11946770586) (lf 8043600170231632674868) (lf 11946770586) (lf 11946770586)) (node (lf 56631493189671) (lf 6125039683181291503624) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 8191246169420499304480) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 100060390408216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1876165) (lf 1035927976699035702) (lf 1876165) (lf 1876165)) (node (lf 69826572574823) (lf 8191246156226359771144) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 1053928081825431559) (lf 7305793452179133595690) (lf 9731940489)) (node (lf 130303739125925) (lf 8043591149838238384156) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1080969472141819968) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1044931879968833548) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 100063611633675) (lf 1044946177512521798) (lf 10330320810210796666888)) (node (lf 3691405331) (lf 8412526040109193527340) (lf 3691405331) (lf 3691405331)) (node (lf 122060489244874) (lf 1035953266674679908) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 8191246162823429537812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335429) (lf 3244369) (lf 855785094605422618) (lf 1335429)) (node (lf 1335331) (lf 126451891093515) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 98961818452020) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 7674584199774221926408) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 1044931881579446308) (lf 9887580933094851559428)) (node (lf 12416589991) (lf 105561572507672) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 8486529194683838267446) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090831) (lf 6272559594774731063308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 7453376415266868084784) (lf 1812127763)) (node (lf 4228243499) (lf 819740902544556060) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1053967664244621384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2097388) (lf 1044949472155140108) (lf 2097388) (lf 2097388))) (node (node (lf 14698143899) (lf 1035933474257109003) (lf 14698143899) (lf 14698143899)) (node (lf 169328347742228) (lf 864785691287486508) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610177917086) (lf 5460866824533992112136) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211553) (lf 7674566193072293806102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 7305649331493499338784) (lf 2483101701)) (node (lf 29140078338083) (lf 8456699915) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197630113) (lf 8486484157588052852788) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076604459) (lf 7453250292487068925960) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 98959536357387) (lf 828755801064947750) (lf 385035)) (node (lf 828759099600830600) (lf 119855223881752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 981890277923422272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723467824) (lf 7674521151578461880332) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29138736029715) (lf 981883684142137396) (lf 127556503666756) (lf 29138736029715)) (node (lf 35737416622125) (lf 85770363273244) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 119854821228630) (lf 5839151123) (lf 5839151123)) (node (lf 3326211) (lf 6493974571253223391252) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 125351037042699) (lf 88521223348365) (lf 88521223348365)) (node (lf 11437512784544503578646) (lf 94566456295468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 855785095008075808) (lf 13221666949)) (node (lf 125905692565667) (lf 1053936877918584856) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1053941277307781172) (lf 14161584323) (lf 14161584323)) (node (lf 1071985919098699946) (lf 936849886690279432) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 131948911722507) (lf 7674728331454972461094) (lf 1695879)) (node (lf 15772016811) (lf 6641602571436743295004) (lf 15772016811) (lf 15772016811)) (node (lf 13624713357) (lf 8855419045659984740416) (lf 13624713357) (lf 13624713357)) (node (lf 9445818463007429755056) (lf 7305649320498383061004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47830836387863) (lf 864791188308672523) (lf 7674737351848366751806) (lf 47830836387863)) (node (lf 12953460909) (lf 1026906485001322524) (lf 12953460909) (lf 12953460909)) (node (lf 65427317907479) (lf 8456699990) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260685) (lf 7674593213570546450452) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 126453166162006) (lf 6375858207) (lf 6375858207)) (node (lf 9076653869361651925142) (lf 8855464070661142249516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542244) (lf 7305586267904576503816) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359031) (lf 1044942875756363798) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7231871359099246788634) (lf 548869)) (node (lf 10625612834976808796184) (lf 1053967664244621323) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738356211743) (lf 8855256909476329340980) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 7305631303900850290696) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79174032212100) (lf 3473785) (lf 1044946174962384928) (lf 79174032212100)) (node (lf 10847144912193109417990) (lf 1035927976698888216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 100064014434358) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 1044946173351772168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715081) (lf 85769960259595) (lf 7674755355251759988778) (lf 10805715081)) (node (lf 130303739076749) (lf 8855247889082935050268) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 126450683002952) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 1261025489527668744) (lf 100064887291958) (lf 8781650087062056714310) (lf 1261025489527668744)) (node (lf 12148170899) (lf 810742498980167724) (lf 12148170899) (lf 12148170899)) (node (lf 745501) (lf 1053967665586847844) (lf 745501) (lf 745501)) (node (lf 3375385) (lf 1044949472692011028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3359063) (lf 7305793443383040573466) (lf 1335431)) (node (lf 3422871587) (lf 1080992560946429963) (lf 3422871587) (lf 3422871587)) (node (lf 35738356162593) (lf 1053941275965325364) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 6494001586253917896712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86321394720901) (lf 9060286475) (lf 909828290805055524) (lf 86321394720901)) (node (lf 15637880999) (lf 131948912115736) (lf 15637880999) (lf 15637880999)) (node (lf 1035941177349128326) (lf 1026920779055136822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317913796814) (lf 7231790286609372577804) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 1035922479140667403) (lf 8781541988576371720240) (lf 10134659219)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252492816) (lf 1053968763756265544) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563509310) (lf 6124994653782087483412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236565) (lf 1080969471201902603) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 8486367059599694495788) (lf 101716973625493) (lf 101716973625493)) (node (lf 17248805025) (lf 6124949611188743929864) (lf 17248805025) (lf 17248805025)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7231871362397781671968) (lf 4630618117)) (node (lf 55528894341157) (lf 1026906483658555416) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231053472) (lf 981883683269722164) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1630361895557480490) (lf 828759097586614280) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 4832034823) (lf 8191147093527231856678) (lf 647215)) (node (lf 1044936280432230536) (lf 125352379449368) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698537163) (lf 1080969471201968192) (lf 14698537163) (lf 14698537163)) (node (lf 132507192074449) (lf 828747003226963980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182728842672787832836) (lf 1053941275965161479) (lf 999907981276201030) (lf 10182728842672787832836)) (node (lf 62126769446957) (lf 1053928081825906716) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1080989262411497558) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 128649974579211) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015777091735) (lf 1053936877918928940) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772459235) (lf 7231790284410349322248) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3408241) (lf 936849888300892192) (lf 73735)) (node (lf 15369347237) (lf 819754091852234776) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 864791188845625398) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 7231979435594699227144) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581133446) (lf 9329115160) (lf 7674737338654227218470) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 774704903586414620) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513037) (lf 8634103152771341254720) (lf 15906513037) (lf 15906513037)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 100060390408203) (lf 1044957172092092478) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 1035913684256079900) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104419007622332438) (lf 1026940569861783642) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 9060679766) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 8855473077860397006892) (lf 106115288719541) (lf 106115288719541)) (node (lf 128108474425541) (lf 1044917586049024008) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 6494019610548032061466) (lf 548875)) (node (lf 106113677910173) (lf 125353386246244) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216672815) (lf 864790090273521716) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608643239) (lf 1044923083607244808) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 3219847) (lf 828753601907441700) (lf 352267)) (node (lf 12282355879) (lf 100064014286872) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 1080963973643943990) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 8781587002582412951560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027071633) (lf 819749693805658119) (lf 909828291610361904) (lf 14027071633)) (node (lf 1062944631225090188) (lf 819740898920677404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 8456421448) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7305766414088694906892) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 105562176667712) (lf 1044957173300052048) (lf 10404368998033136959498)) (node (lf 1466531) (lf 819749695953223724) (lf 1466531) (lf 1466531)) (node (lf 69825364451407) (lf 8855491124144743727206) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7305604289999667413014) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1044943975536443418) (lf 1597579)) (node (lf 12013838499) (lf 128651317035019) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047604256) (lf 981883680853770292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611021453) (lf 128651921014795) (lf 7305793448880598712356) (lf 11611021453)) (node (lf 15637815461) (lf 126450683002904) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 1035927978309894198) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 8191020978444014092300) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 94567329103916) (lf 8781650074967428808752) (lf 10403111059)) (node (lf 16040468655) (lf 864776898415689756) (lf 16040468655) (lf 16040468655)) (node (lf 1712335) (lf 1080992560946430024) (lf 1712335) (lf 1712335)) (node (lf 2105537) (lf 7305586274501646270484) (lf 2105537) (lf 2105537))) (node (node (lf 18143888187405) (lf 105561572507655) (lf 18143888187405) (lf 18143888187405)) (node (lf 99517749035156) (lf 864785694911365164) (lf 99517749035156) (lf 99517749035156)) (node (lf 17248690337) (lf 7231754255613330292744) (lf 17248690337) (lf 17248690337)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 7305676353091263610912) (lf 9463472261)) (node (lf 10773348927599370608674) (lf 85769960259608) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6644342851) (lf 1026919679140855860) (lf 6644342851) (lf 6644342851)) (node (lf 131407411962059) (lf 7674638242969750470664) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 119852807421959) (lf 891813892429758502) (lf 1302673)) (node (lf 10994466657705893576714) (lf 126451891093528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15772377291) (lf 1035933474257289280) (lf 15772377291) (lf 15772377291)) (node (lf 132507057660081) (lf 6272613637970259607564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537312389) (lf 1080962874132037639) (lf 999913478834339920) (lf 10537312389)) (node (lf 11216124826914795126800) (lf 8486484144393913319452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728661) (lf 1080990361923141718) (lf 1728661) (lf 1728661)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 131950724382792) (lf 2214846487) (lf 2214846487)) (node (lf 135802102669463) (lf 8412697176895033917484) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007363) (lf 8191020976244990836744) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3539313) (lf 7305793446681575456800) (lf 1122439)) (node (lf 99517413499013) (lf 981883680853491736) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 7305793433487435923464) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 810733704162213916) (lf 8781559997477323096102) (lf 3288473613)) (node (lf 1351106279510458404) (lf 8633850931400998748188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332376204) (lf 8634112159970596012096) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 86871553228934) (lf 1026920777309929479) (lf 1044943978355015748) (lf 86871553228934)) (node (lf 16174686353) (lf 1053928083168247836) (lf 16174686353) (lf 16174686353)) (node (lf 6376087627) (lf 8855491117547673960538) (lf 6376087627) (lf 6376087627)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1026940568519524359) (lf 12819095703) (lf 12819095703)) (node (lf 105565532897460) (lf 1053936878858616876) (lf 105565532897460) (lf 105565532897460)) (node (lf 1062977070778040516) (lf 6493947543058389352456) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3350935) (lf 1071984264730230806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 7305703371390492999706) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 125352782102539) (lf 10805813393) (lf 10805813393)) (node (lf 12953575607) (lf 8633941016587685855284) (lf 12953575607) (lf 12953575607)) (node (lf 135805324288199) (lf 6493992579054663139336) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 3408255) (lf 7305676355290286866468) (lf 1400971)) (node (lf 8486322024707295297670) (lf 1035933474257109016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 8634058111277509328950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 94567060275244) (lf 7305793455477668479024) (lf 1543675923)) (node (lf 3288719399) (lf 8486322014807327686684) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1080983764853276744) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7674737324360576057356) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537361555) (lf 1026926274868150279) (lf 10537361555) (lf 10537361555)) (node (lf 1387137825643986964) (lf 8633895976193365557292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913148743045081579550) (lf 1080992561483350122) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293467) (lf 6125039690877872898070) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3195229) (lf 8781650062872800903194) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 131950724448368) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744825) (lf 1080962874132316212) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175145191) (lf 6494019600652427411464) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611119757) (lf 85770966892568) (lf 1044943976207532068) (lf 11611119757)) (node (lf 12416589961) (lf 1035947767908483096) (lf 12416589961) (lf 12416589961)) (node (lf 1477224663142137864) (lf 1080963974181027894) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 202317723713616) (lf 6272568601973985820684) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 98960878764039) (lf 909831590682116158) (lf 14161240211)) (node (lf 12819226791) (lf 1035913683047874588) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 131949851967560) (lf 16174948497) (lf 16174948497)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 119852807815175) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638307581975) (lf 1035922479140896812) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 8190984947447971807240) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 1044926383081701398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7305703374689027883040) (lf 10000375941)) (node (lf 11611185315) (lf 94562832187416) (lf 11611185315) (lf 11611185315)) (node (lf 5570650179) (lf 1035926878395613236) (lf 5570650179) (lf 5570650179)) (node (lf 1071986469458690250) (lf 855785093397463048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 126452897726488) (lf 127555698212902) (lf 1433739)) (node (lf 11611234467) (lf 128651317035032) (lf 11611234467) (lf 11611234467)) (node (lf 14027415749) (lf 105561572687936) (lf 14027415749) (lf 14027415749)) (node (lf 9445818464107210014896) (lf 8191075021639542636556) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 98964099989515) (lf 130857454469230) (lf 1237015)) (node (lf 132503030849709) (lf 981870489130188828) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 128650914381910) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326217) (lf 1044925283435839508) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 9329115208) (lf 4228112411) (lf 4228112411)) (node (lf 135802505322647) (lf 981879284820557868) (lf 135802505322647) (lf 135802505322647)) (node (lf 8634112179769926238370) (lf 6124994647185017716744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3473779) (lf 1044942876427452448) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1080962874132037656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 864791192469504054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856929895) (lf 1044942874816839688) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 85770967367708) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 97318390292645) (lf 6715425576528734748700) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 8855491103254022799424) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7674611223571009454092) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 1053942375476805643) (lf 1044957172494745668) (lf 18143619768341)) (node (lf 3691421747) (lf 6715425585324827770924) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1080983765792981082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7305793440084505690132) (lf 3227925) (lf 3227925))) (node (node (lf 18144022470681) (lf 1053962166686400523) (lf 18144022470681) (lf 18144022470681)) (node (lf 12013887643) (lf 94566456688684) (lf 12013887643) (lf 12013887643)) (node (lf 1062977070777794724) (lf 8191047997842755108872) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473729) (lf 828750302701420570) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 7453223280784909303834) (lf 90117)) (node (lf 35736342732817) (lf 119856096542810) (lf 35736342732817) (lf 35736342732817)) (node (lf 104465551409306) (lf 8412535051706494795828) (lf 104465551409306) (lf 104465551409306)) (node (lf 61029808136231) (lf 6493974564656153624584) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205138888510980100) (lf 3408249) (lf 1044943975939096608) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 100061329932312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613957) (lf 1053942375476953142) (lf 1613957) (lf 1613957)) (node (lf 62129856897103) (lf 1044943974328483848) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 1053928081825431563) (lf 7453376411968333201450) (lf 10805715085)) (node (lf 130303739125901) (lf 8412526031313100505116) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 105561572966464) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685140) (lf 100064014286855) (lf 8191291226307494019142) (lf 1261025489527685140)) (node (lf 12282405043) (lf 8486313016404165951532) (lf 12282405043) (lf 12282405043)) (node (lf 122060489244826) (lf 1035953267077333092) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 1044943975133790228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3260753) (lf 891813891624452122) (lf 1597573)) (node (lf 2617548835) (lf 126453166309478) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 981883680853655604) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 1044925282630533128) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 9059893259) (lf 8781442902787499622436) (lf 9887652990688889487364)) (node (lf 11879637129) (lf 125351037042712) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 8634103147273783115830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090799) (lf 6493920523659648335884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 981879286095626284) (lf 7674737344151785357360) (lf 3422740499)) (node (lf 7449468971) (lf 864776895194464284) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1080989262411497544) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 1071984264059142156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698111123) (lf 1053947873035026439) (lf 14698111123) (lf 14698111123)) (node (lf 101716973740197) (lf 864785692227010604) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827025) (lf 5534653800828964536328) (lf 1827025) (lf 1827025)) (node (lf 3244321) (lf 8191075027137100775446) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 7674584212968361459744) (lf 4630585349)) (node (lf 55528357404707) (lf 9329164408) (lf 55528357404707) (lf 55528357404707)) (node (lf 869299194036617376) (lf 8634058110177997701172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1630363545429098570) (lf 7674611221371986198536) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385031) (lf 98965375057944) (lf 1044928583178731558) (lf 385031)) (node (lf 1044936280432230564) (lf 1035953265466703896) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175328519692063694858) (lf 1026926274868215872) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192107241) (lf 6051225687487578062860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004465171) (lf 1026919677798285319) (lf 1071964475802632260) (lf 29139004465171)) (node (lf 62125695688749) (lf 981870486714236956) (lf 62125695688749) (lf 62125695688749)) (node (lf 12470404365078690807826) (lf 119855223881814) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 125353654517832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11437512780695877238806) (lf 981879282807259180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181459523) (lf 6124985639985762959368) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 7674638250666331865110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 882806692772347936) (lf 13221798021)) (node (lf 125906229436579) (lf 1080958476085461016) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 1080962874669400116) (lf 15235326147) (lf 15235326147)) (node (lf 16175177963) (lf 999900281473581064) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 8053260295) (lf 8191237165519779430438) (lf 1433759)) (node (lf 15771984035) (lf 6715389547731715719196) (lf 15771984035) (lf 15771984035)) (node (lf 15906463885) (lf 981890279936835648) (lf 15906463885) (lf 15906463885)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 864791193341919286) (lf 1044943977952362558) (lf 47832447000599)) (node (lf 11879686289) (lf 1026906485403975708) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 8486529214475047567450) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 128649974693899) (lf 10805829787) (lf 10805829787)) (node (lf 9076626847213796245654) (lf 1026915281094344748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603336999258325028) (lf 7453160220494521352200) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 8781532967083465801750) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7305658335394219212826) (lf 548871)) (node (lf 10625612834976808796176) (lf 1080989262411497479) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956087) (lf 819754096281436212) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 7453205256490795139080) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1138699) (lf 3506553) (lf 1044949473497317408) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 1053942375476805656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324327) (lf 8781559980984648679432) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 85771236081692) (lf 1071984266072408106) (lf 11879456905)) (node (lf 792728653582860428) (lf 810733702887145500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 128649974693960) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 999900281742016524) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 105557948628999) (lf 1071984267951456326) (lf 1269787)) (node (lf 1499315) (lf 810742499382820908) (lf 1499315) (lf 1499315)) (node (lf 23354621980) (lf 1080989262948466788) (lf 23354621980) (lf 23354621980)) (node (lf 3408153) (lf 1071984264596013076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7453376403172240179226) (lf 1597575)) (node (lf 6644097059) (lf 128651921129578) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028272) (lf 1080962874132201524) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 828753600028393480) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940485) (lf 9060401163) (lf 999900283352629284) (lf 9731940485)) (node (lf 15637733513) (lf 8053653528) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 8634112154473037873206) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796782) (lf 7305577262904345001996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 1053936877918584843) (lf 1044946176036126768) (lf 10403094675)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540187664) (lf 1080990361923141704) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884026638398) (lf 6493929535256949604372) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888236557) (lf 105561169854471) (lf 18143888236557) (lf 18143888236557)) (node (lf 101167217918116) (lf 8633941012189639344172) (lf 101167217918116) (lf 101167217918116)) (node (lf 2105553) (lf 6272523563778688778248) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 7305658338692754096160) (lf 2483200005)) (node (lf 55528357404677) (lf 1035913683047514136) (lf 55528357404677) (lf 55528357404677)) (node (lf 1153027619828400288) (lf 8486529193584326639668) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407546245347) (lf 7231916385199915925512) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81605370723245044590002182) (lf 9060286488) (lf 1044931881713664038) (lf 81605370723245044590002182)) (node (lf 1044936280432214152) (lf 125352782102552) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772278987) (lf 105561169920064) (lf 15772278987) (lf 15772278987)) (node (lf 132507192074417) (lf 7305604284502109274124) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 1053941277911760948) (lf 127556637884486) (lf 10537312403)) (node (lf 62125695672337) (lf 1080949679992782876) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 125352379449430) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 8191075026037589147668) (lf 3547567) (lf 3547567))) (node (node (lf 87971467526284) (lf 131948912115719) (lf 87971467526284) (lf 87971467526284)) (node (lf 135802505339063) (lf 1080958476085805100) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789635) (lf 7305577260705321746440) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 882806692101259286) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3441009) (lf 127555698163744) (lf 188423)) (node (lf 12148056197) (lf 864790088797028376) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 864791189785149494) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 7305766411889671651336) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 9060728856) (lf 8191246172719034187814) (lf 1187857)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906414733) (lf 8855464081656258527296) (lf 15906414733) (lf 15906414733)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 100064886849590) (lf 1071984267414585406) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 1035913684658733084) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248573974) (lf 1026940570264436826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 8053768203) (lf 10671579287) (lf 10671579287)) (node (lf 12416639157) (lf 1035922480349102124) (lf 12416639157) (lf 12416639157)) (node (lf 128108474425509) (lf 8781325793804024987656) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 1044943975268007958) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 828755800259641370) (lf 286739)) (node (lf 10805829789) (lf 125352379449355) (lf 10805829789) (lf 10805829789)) (node (lf 69823216672799) (lf 8043645206227906461748) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805726957799) (lf 8781370829800298774536) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 614411) (lf 3416479) (lf 7305658340891777351716) (lf 614411)) (node (lf 15503581351) (lf 105557948629016) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 100063611895862) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324271) (lf 1044957168468213768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 819749693805658123) (lf 127555698294832) (lf 14027202705)) (node (lf 1062946280693858444) (lf 819740899860201500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 1026940568519524424) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421711769747) (lf 105558888153099) (lf 1071984268622544976) (lf 87421711769747)) (node (lf 1466515) (lf 8043600165833586163756) (lf 1466515) (lf 1466515)) (node (lf 69825364451359) (lf 1053968764695822438) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 7453178242589612261398) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8781541976481743814682) (lf 1335443)) (node (lf 15235063971) (lf 131949449314311) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 1026919677798563892) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 131950455947275) (lf 7674728330355460833316) (lf 95118293049477)) (node (lf 12416491657) (lf 128649974693912) (lf 12416491657) (lf 12416491657)) (node (lf 1477224663142154308) (lf 8855491097756464660534) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1076488969238724782) (lf 1044916486805815308) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 94567060717612) (lf 1071984266475061296) (lf 12013723795)) (node (lf 11745452199) (lf 864776898818342940) (lf 11745452199) (lf 11745452199)) (node (lf 1974481) (lf 128650914381896) (lf 1974481) (lf 1974481)) (node (lf 3162371) (lf 7674521155976508391444) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 105562176995392) (lf 2214830101) (lf 2214830101)) (node (lf 101167217803412) (lf 94563771940908) (lf 101167217803412) (lf 101167217803412)) (node (lf 140752388227232) (lf 7305541231908302716936) (lf 140752388227232) (lf 140752388227232)) (node (lf 3260711) (lf 7231871356900223533078) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7453250305681208459296) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 810742494416699416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1026919679543509044) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 8191147077034557440008) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 119855827861528) (lf 909828290939273254) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 126452293746712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 1053947873035206720) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419314385) (lf 828750301761896460) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147990677) (lf 1080962874132037643) (lf 127557308973136) (lf 12147990677)) (node (lf 11216124835161333678096) (lf 8634058096983858167836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1613973) (lf 126451891093590) (lf 1613973) (lf 1613973)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 8053653511) (lf 4228128799) (lf 4228128799)) (node (lf 105015642841239) (lf 8486484153190006341676) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007331) (lf 1044916486537379848) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 127555698081814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3359091) (lf 7453367399271520305184) (lf 1237127)) (node (lf 125906229502117) (lf 1026919677798285336) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715075) (lf 8633941017687197483062) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 7453367386077380771848) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 819740903416971292) (lf 8191291208715307974694) (lf 5435957261)) (node (lf 1351106279510458380) (lf 8855211860285916020764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129755929673868) (lf 8855473088855513284672) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 7010528436916257636364) (lf 2023603) (lf 2023603))) (node (node (lf 100065692762246) (lf 1026920777309929483) (lf 8191291225207982391364) (lf 100065692762246)) (node (lf 132504104607889) (lf 1080949680529866780) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 1053962167626055770) (lf 6376087579) (lf 6376087579)) (node (lf 3522835) (lf 127555698065428) (lf 3522835) (lf 3522835))) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 14966579351) (lf 14966579351)) (node (lf 12819259563) (lf 1053936879261270060) (lf 12819259563) (lf 12819259563)) (node (lf 1062977070778040484) (lf 828747002958528520) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375425) (lf 6051252716781923729434) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 7453277323980437848090) (lf 1106053)) (node (lf 12953329821) (lf 125353654730852) (lf 12953329821) (lf 12953329821)) (node (lf 12953575599) (lf 8855301945472603127860) (lf 12953575599) (lf 12953575599)) (node (lf 135805324288167) (lf 828752500516749320) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3441023) (lf 7453250307880231714852) (lf 1663115)) (node (lf 11879637157) (lf 1053947873035026456) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 8855419040162426601526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567638062) (lf 5903624713299868942348) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 94563771711495) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 4228259887) (lf 8633895967397272535068) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 119854821228616) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 1044943974596919308) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407060603027) (lf 1026926274868150283) (lf 120407060603027) (lf 120407060603027)) (node (lf 169328347856932) (lf 8855256905078282829868) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913288357382577569822) (lf 1080992561886003306) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 828750302432985110) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3244383) (lf 6272631663363885400096) (lf 1089541)) (node (lf 15235113123) (lf 131950456062064) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 98964100268084) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175145189) (lf 828755799051681800) (lf 16175145189) (lf 16175145189))) (node (node (lf 6346382602072256233604) (lf 94567060045848) (lf 8781541981979301953572) (lf 6346382602072256233604)) (node (lf 15637881009) (lf 1053962166686400536) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 1080963974583681078) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 828744804203675660) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 98965106786356) (lf 891820490707484740) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1053928081825792028) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8456699976) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8191048004439824875540) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 119855827861576) (lf 88521223397525) (lf 88521223397525)) (node (lf 65424633159703) (lf 1053936877918814252) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778806339) (lf 1044912088490803208) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7674638256163890004000) (lf 11074117765)) (node (lf 12148056227) (lf 981879282806915096) (lf 12148056227) (lf 12148056227)) (node (lf 97322144410151951708749891) (lf 1035926878798266420) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1071986469458690218) (lf 882806691161735176) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 126450682494987) (lf 1071957877524906022) (lf 1695883)) (node (lf 129204227498147) (lf 131949449314328) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513099) (lf 8412697187890150195264) (lf 15906513099) (lf 15906513099)) (node (lf 8892402629997261095088) (lf 6272631652368769122316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 30238247673875) (lf 98965107228724) (lf 7305793463174249873470) (lf 30238247673875)) (node (lf 12953460911) (lf 8486529180390187106332) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 128651317035094) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 6494001592850987663380) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 9060728904) (lf 6375596059) (lf 6375596059)) (node (lf 135801968320663) (lf 981879285223211052) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7453367393773962166294) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 8781532972581023940640) (lf 40133852209157)) (node (lf 1368103) (lf 98964099989528) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 100061330079798) (lf 1614019) (lf 1614019)) (node (lf 69826572574827) (lf 8781532959386884407304) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 1026906483658555399) (lf 1044931881982099498) (lf 3288604689)) (node (lf 97318390292621) (lf 7084360458003596869660) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1053947873974894656) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 1044928581433901068) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 13745439023113) (lf 1053942377691824182) (lf 1071984267817238596) (lf 13745439023113)) (node (lf 3557187619) (lf 810742495758942252) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287405265141786) (lf 119855224127578) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 8191237155624174780436) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749213) (lf 1080983764853276683) (lf 35736342749213) (lf 35736342749213)) (node (lf 12752142506) (lf 7084369478396991160372) (lf 12752142506) (lf 12752142506)) (node (lf 1892455) (lf 1044919785072312328) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7305631313796454940698) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 6272640667264605274138) (lf 155653)) (node (lf 35736342700049) (lf 119856096591962) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564735) (lf 8486322028001467220020) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 828750301493461000) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9740205143287027277830) (lf 3424633) (lf 8781541979780278698016) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 981884780365135896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 1080963973643829302) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897071) (lf 8781541966586139164680) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 85769960259591) (lf 7674737340853250474026) (lf 11879456909)) (node (lf 97318390243469) (lf 8486313007608072929308) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 119852807929928) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261021641035644936) (lf 100064618856502) (lf 1044949476047454278) (lf 1261021641035644936)) (node (lf 1482931) (lf 8633886968994110799916) (lf 1482931) (lf 1482931)) (node (lf 122060489179290) (lf 8855491123045232099428) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3342673) (lf 909828290133966874) (lf 1138823)) (node (lf 2885984291) (lf 126452897923174) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 1026919677798449204) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 8781388844198808289288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997286160605194) (lf 100064618266635) (lf 855785095276511268) (lf 9887652997286160605194)) (node (lf 15637815463) (lf 126450682888216) (lf 15637815463) (lf 15637815463)) (node (lf 126457193447558) (lf 8855464076158700388406) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411994831) (lf 828743704692031500) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 8191246178216592326704) (lf 5570224147)) (node (lf 4228243495) (lf 864776896133988380) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 125352379449416) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884563640414) (lf 5903633724897170210836) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8043492070650799079562) (lf 1053947873035026443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101716973740181) (lf 8043645201829859950636) (lf 101716973740181) (lf 101716973740181)) (node (lf 2105567) (lf 5903588682303826657288) (lf 2105567) (lf 2105567)) (node (lf 3277089) (lf 1044923084546768918) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1044925284241145888) (lf 1409392645)) (node (lf 55528894275619) (lf 85766739034136) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231119024) (lf 8855419039062914973748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1630363545429098538) (lf 8191120055436793167880) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 100064618266648) (lf 828759099599880230) (lf 385055)) (node (lf 1044931881714614408) (lf 1053967664244621336) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99740291233317385788735498) (lf 1035933474257174592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107185) (lf 6125012663782550487052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 1026919680415924276) (lf 909835988728627270) (lf 29139004497941)) (node (lf 62126769446959) (lf 1026906483659030556) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794259) (lf 1035953265466703958) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 7231844334202947633172) (lf 3449251) (lf 3449251))) (node (node (lf 87971467575444) (lf 126452897726536) (lf 87971467575444) (lf 87971467575444)) (node (lf 11437512784544503480342) (lf 1026915279752052780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7181459491) (lf 6493920521460625080328) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 1044931880639922198) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 891813892027105312) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 94566053412888) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 1080962875072053300) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 127555697967112) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 9060679704) (lf 8781532975879558823974) (lf 1695903)) (node (lf 8633859947400709554314) (lf 7084324429206577840156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513093) (lf 981890280339488832) (lf 15906513093) (lf 15906513093)) (node (lf 974899) (lf 1044925282898968588) (lf 974899) (lf 974899))) (node (node (lf 47832446984211) (lf 100060390408199) (lf 1044946176975650878) (lf 47832446984211)) (node (lf 16174686381) (lf 8634112140179386712092) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672326) (lf 8634103167064992415834) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326221) (lf 1044928581970771988) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 131950455947350) (lf 10805829783) (lf 10805829783)) (node (lf 9076653869361651826838) (lf 1026915281496997932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 7674521149379438624776) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 7453376400973216923670) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 7674593216869081333786) (lf 155659)) (node (lf 10625612834976808763408) (lf 1080989262411497483) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956079) (lf 819754096684089396) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407277777123) (lf 7674566185375712411656) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3539321) (lf 1044957170078826528) (lf 106507)) (node (lf 12282290339) (lf 1080963973643681816) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 1035927976699150390) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833871) (lf 8191291192222633558024) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940553) (lf 85770967695388) (lf 882806693846089776) (lf 14026940553)) (node (lf 1062946280693907620) (lf 810733703289798684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 131948912230472) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 127555697999884) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 105562176553024) (lf 8191291228506517274698) (lf 10404098780955983101962)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1080989263351119972) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 6125012669280108625942) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7674737332057157451802) (lf 1204363)) (node (lf 11208532131) (lf 128650914381835) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028256) (lf 98964100153396) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 7231871349203642138632) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 125353386082315) (lf 1071957877390688292) (lf 95118293082253)) (node (lf 12416589989) (lf 8456306712) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 8855473083357955145782) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 7453151215494289850380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 94567060668460) (lf 8191291214212866113584) (lf 12013707411)) (node (lf 11879702695) (lf 8633941003393546321948) (lf 11879702695) (lf 11879702695)) (node (lf 1513271052884099088) (lf 126451891093576) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2105585) (lf 828744804740546580) (lf 2105585) (lf 2105585))) (node (node (lf 2214830107) (lf 105562176946240) (lf 2214830107) (lf 2214830107)) (node (lf 101167217918100) (lf 8855301941074556616748) (lf 101167217918100) (lf 101167217918100)) (node (lf 1712289) (lf 6493884492663606050824) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 7674584207470803320854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 7674593220167616217120) (lf 4630683653)) (node (lf 55528894275589) (lf 1053928081825431576) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294659) (lf 8634103146174271488052) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245291) (lf 7305703361494888349704) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 4832034827) (lf 855785095410728998) (lf 1187979)) (node (lf 1400875) (lf 1053968763756265496) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 105561572573248) (lf 14698504387) (lf 14698504387)) (node (lf 132507191877809) (lf 7453178237092054122508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 1053941275965161483) (lf 1071965575314260038) (lf 12147925139)) (node (lf 62126769446929) (lf 85769960734748) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 125352782102614) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 1044923084412551188) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 131950455947336) (lf 1302559) (lf 1302559)) (node (lf 101717107859607) (lf 94566053756972) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 7453151213295266594824) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3457393) (lf 7305766425083811184672) (lf 319495)) (node (lf 15369412773) (lf 98960878764056) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 7674701293364533772296) (lf 1974509) (lf 1974509))) (node (node (lf 1140957193) (lf 8455913483) (lf 1044943976341749798) (lf 1140957193)) (node (lf 24741897609229) (lf 8412490002516081475612) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332376260) (lf 1026926276210622528) (lf 129756332376260) (lf 129756332376260)) (node (lf 1666396739890462770) (lf 1044926382410612748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 100064618528822) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 8855491083462813499420) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 8855473103149164445786) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 1044931880505704468) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 9060728918) (lf 12819095707) (lf 12819095707)) (node (lf 12953526455) (lf 1035922480751755308) (lf 12953526455) (lf 12953526455)) (node (lf 130307766132933) (lf 6125012661583527231496) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 1044946174291296278) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 7453250302382673575962) (lf 548883)) (node (lf 12953329823) (lf 125353654681700) (lf 12953329823) (lf 12953329823)) (node (lf 11732417495893667069982) (lf 8412580087702768582708) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777095) (lf 6125057697579801018376) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155211) (lf 3359103) (lf 8781397866791225835556) (lf 1155211)) (node (lf 15503646887) (lf 981890277923356696) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 100064014549046) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291535) (lf 1071984263790706696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252833928) (lf 864785690750451723) (lf 1071957878195994672) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1035947767908483144) (lf 13893198023) (lf 13893198023)) (node (lf 16577773750) (lf 1044942875085275148) (lf 16577773750) (lf 16577773750))) (node (node (lf 10671595675) (lf 105562445103168) (lf 10671595675) (lf 10671595675)) (node (lf 1482805) (lf 8412535047308448284716) (lf 1482805) (lf 1482805)) (node (lf 69825364418639) (lf 1080990362460094566) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1044946174559731738) (lf 1597587)) (node (lf 11476983971) (lf 131950456012912) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 1035926877187522612) (lf 106115691389105) (lf 106115691389105)) (node (lf 132506789404901) (lf 1044926382142177288) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10537246853) (lf 9060679691) (lf 8781532974780047196196) (lf 10537246853)) (node (lf 15637880997) (lf 8053768216) (lf 15637880997) (lf 15637880997)) (node (lf 1477220814650114056) (lf 1053942376416755766) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 819754091852234763) (lf 882809992917844030) (lf 14161207443)) (node (lf 12819226795) (lf 85767678918684) (lf 12819226795) (lf 12819226795)) (node (lf 1712273) (lf 128651317035080) (lf 1712273) (lf 1712273)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 105561572507659) (lf 2214830093) (lf 2214830093)) (node (lf 1499191) (lf 981879282807144492) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 1044928582776078368) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 819749693805658136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5570617411) (lf 8634112153373526245428) (lf 5570617411) (lf 5570617411)) (node (lf 131407411765419) (lf 1044931879700398088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 119852807421963) (lf 936849888703545382) (lf 1695889)) (node (lf 10994736874783047434250) (lf 1080992560946429976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314768067) (lf 1080969471202082880) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419117745) (lf 7305631306099873546252) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925125) (lf 1080962875944468532) (lf 1071971072872398928) (lf 12147925125)) (node (lf 11879702701) (lf 8855419025868775440412) (lf 11879702701) (lf 11879702701)) (node (lf 14094467220) (lf 126452293746774) (lf 14094467220) (lf 14094467220)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 9060679752) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 8634058105779951190060) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442819) (lf 5903633718300100444168) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7305766419586253045782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3391859) (lf 7674728328156437577760) (lf 1368199)) (node (lf 125905692565637) (lf 1035926877187244056) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530236715013) (lf 8855301946572114755638) (lf 55530236715013) (lf 55530236715013)) (node (lf 1941677) (lf 7674728314962298044424) (lf 1941677) (lf 1941677))) (node (node (lf 2214731785) (lf 85770967253020) (lf 1044957170481479718) (lf 2214731785)) (node (lf 1351104630041640972) (lf 774704905868115996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756332327052) (lf 1035933475465379904) (lf 129756332327052) (lf 129756332327052)) (node (lf 1859795) (lf 7305676342096147333132) (lf 1859795) (lf 1859795))) (node (node (lf 100066162565254) (lf 1026920779927552054) (lf 1044949475913236548) (lf 100066162565254)) (node (lf 8855301943827497320592) (lf 1080949680932519964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107521051) (lf 1053962168028708954) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 7305766418486741418004) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 1026940571136852058) (lf 14966841503) (lf 14966841503)) (node (lf 12819259547) (lf 1080958476622889004) (lf 12819259547) (lf 12819259547)) (node (lf 1044961022799544484) (lf 7305604282303086018568) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408193) (lf 6125039693076896153626) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 8191147086930162090010) (lf 1138821)) (node (lf 12953329809) (lf 1053968763756265483) (lf 12953329809) (lf 12953329809)) (node (lf 12953575583) (lf 864790092555223092) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 7231862342004387381256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3473791) (lf 1044928583044513828) (lf 1155085)) (node (lf 12416508069) (lf 1080969471201902616) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 981884782378696758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361578709332299202606) (lf 6051198665889813790732) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422724115) (lf 94567060389932) (lf 8191237171017337569328) (lf 3422724115)) (node (lf 7449485359) (lf 8855256896282189807644) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 119855223881800) (lf 16040714439) (lf 16040714439)) (node (lf 3080313) (lf 8781541968785162420236) (lf 3080313) (lf 3080313))) (node (node (lf 14698127515) (lf 1026926277485690944) (lf 14698127515) (lf 14698127515)) (node (lf 169328347856916) (lf 819749698234925100) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967070927) (lf 128651317149802) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 7231844335302459260950) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3277151) (lf 828752502127362080) (lf 872488965)) (node (lf 8338730055520019054755) (lf 131949851967499) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744817) (lf 98964502921268) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957033582820) (lf 7231889363602151653384) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253969) (lf 98959536357383) (lf 8191291207615796346916) (lf 253969)) (node (lf 15637815433) (lf 1080983764853276696) (lf 15637815433) (lf 15637815433)) (node (lf 58829174300739) (lf 100064014827574) (lf 58829174300739) (lf 58829174300739)) (node (lf 1657386792661942320) (lf 7231799293808627335180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 98965106901044) (lf 936856486981271620) (lf 1220629)) (node (lf 16040583343) (lf 1080949679992668188) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1035947767908483158) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 125351037042695) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437260579116744491030) (lf 1080958476085690412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6778806307) (lf 5534689829625983565832) (lf 6778806307) (lf 6778806307)) (node (lf 3244331) (lf 1044928582104989718) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 8191147090228696973344) (lf 13221601413)) (node (lf 15369281699) (lf 1026915279751708696) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 8855491096656953032756) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458493610) (lf 891813890416492552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 128649974185995) (lf 7305766428382346068006) (lf 1302663)) (node (lf 15772000427) (lf 131949851967512) (lf 15772000427) (lf 15772000427)) (node (lf 14027415693) (lf 8486484164185122619456) (lf 14027415693) (lf 14027415693)) (node (lf 9445818464107209818288) (lf 828752500785184780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47830433718291) (lf 98964502642699) (lf 7674728344649111994430) (lf 47830433718291)) (node (lf 16174686383) (lf 8634103132980131954716) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907527) (lf 131949449314390) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 125351037157387) (lf 4228112407) (lf 4228112407)) (node (lf 7010591510958326464662) (lf 8486529189186280128556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 55531981545509) (lf 828744803935240200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506485) (lf 7674728322658879438870) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 7453376406470775062560) (lf 40133852274697)) (node (lf 30239724199971) (lf 98964502642712) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369543875) (lf 981884780365283382) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 7453376393276635529224) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 1026906483658555403) (lf 891813892698193962) (lf 5436088337)) (node (lf 130304007577771) (lf 810733699665920028) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1053947874377547840) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7231916387398939181068) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 1080963973643681803) (lf 7674755370644922777670) (lf 18143619768329)) (node (lf 3557187603) (lf 810742496698466348) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 8634112179761805312100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7453376399873705295892) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749209) (lf 1080983766665396314) (lf 35736342749209) (lf 35736342749209)) (node (lf 12752142490) (lf 819754093060210740) (lf 12752142490) (lf 12752142490)) (node (lf 61029808365639) (lf 8781343808202534502408) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 7453205266386399789082) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 828753601236353050) (lf 286725)) (node (lf 10625473221738958618640) (lf 1035953265466703883) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 35738356211759) (lf 8633895980591412068404) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 7231844327605877866504) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731907717) (lf 3449251) (lf 7674755349754201849888) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 1026920777309929496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543813) (lf 100063611781174) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574799) (lf 8191264170624869285896) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940557) (lf 85770967646236) (lf 1044943976610185258) (lf 14026940557)) (node (lf 130304007577741) (lf 8633886960198017777692) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 125351037157448) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 909828289194442764) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261025489527685128) (lf 100064014286859) (lf 1044957172628963398) (lf 1261025489527685128)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 120410617757850) (lf 1053967665184194660) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 8191291198819703324692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3277139) (lf 127555698114586) (lf 1204359)) (node (lf 2886000675) (lf 126452293746699) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1035926877187407924) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 6272640657369000624136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652997285959254020) (lf 105562176487435) (lf 882806693040783396) (lf 9887652997285959254020)) (node (lf 12416508041) (lf 128649974579224) (lf 12416508041) (lf 12416508041)) (node (lf 126457663250566) (lf 1026920778652483638) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411994799) (lf 7010429357724455305228) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 82814444134824463330082835) (lf 1026915282369413164) (lf 1044943977012838448) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 8043645193033766928412) (lf 7449468967) (lf 7449468967)) (node (lf 62127843385361) (lf 125352782102600) (lf 62127843385361) (lf 62127843385361)) (node (lf 1720444884563640382) (lf 6051207677487115059220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 1080969471201902599) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 8412580083304722071596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826977) (lf 6051162634893771505672) (lf 1826977) (lf 1826977)) (node (lf 3326241) (lf 828752501456273430) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 828753601639006240) (lf 2483134469)) (node (lf 29140078338053) (lf 981870486713761816) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231119008) (lf 981883682867068980) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1630363545428901930) (lf 1044928581165465608) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 105562176487448) (lf 7305703377987562766374) (lf 647199)) (node (lf 1044936279761125512) (lf 1080989262411497496) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893198019) (lf 1053947873035092032) (lf 13893198019) (lf 13893198019)) (node (lf 141303419363561) (lf 6272586616372495335436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29138736029701) (lf 1035926877187244043) (lf 936857586492899398) (lf 29138736029701)) (node (lf 35737416605713) (lf 1035913683047989276) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 1053967664244621398) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 7305631310497920057364) (lf 3482023) (lf 3482023))) (node (node (lf 87971467575436) (lf 128651921014856) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015777091751) (lf 1035922479141011500) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8781442895090918227990) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3375473) (lf 909828290536620064) (lf 1105927)) (node (lf 11611185285) (lf 94566456066072) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 98964503199796) (lf 14161600707) (lf 14161600707)) (node (lf 1941739) (lf 1071957875511640072) (lf 1941739) (lf 1941739))) (node (node (lf 1695919) (lf 8053260299) (lf 7453376409769309945894) (lf 1695919)) (node (lf 1417261) (lf 774704902646890524) (lf 1417261) (lf 1417261)) (node (lf 14027366541) (lf 8486529200181396406336) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 8781388846397831544844) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 100064618414134) (lf 1044949475510583358) (lf 84022336846697872777953286)) (node (lf 106114751766673) (lf 8855473069064303984668) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 8855464095949909688410) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 131948912230411) (lf 12819112095) (lf 12819112095)) (node (lf 9076653868811560468630) (lf 8634112148975479734316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848296484) (lf 8191029983444245594120) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211583) (lf 7674737329858134196246) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 8191102050933888303130) (lf 286731)) (node (lf 10625612834976674545680) (lf 1080989264223535204) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 69823350956063) (lf 864790089333997620) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643271) (lf 8191075019440519381000) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 3187075) (lf 1071984265401319456) (lf 221195)) (node (lf 15503515811) (lf 100063611633688) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 1053942375477067830) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076833839) (lf 1044949471886704648) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879587985) (lf 810742494416699403) (lf 891813893100847152) (lf 11879587985)) (node (lf 1062946280693907596) (lf 7084369465202851627036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 8053768264) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 1071957875780075532) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 105557948629003) (lf 1044949476315889738) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 819749695013699628) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 125352782266468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522841) (lf 6272586621870053474326) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3490135) (lf 8191246166121964421146) (lf 1335435)) (node (lf 11476967587) (lf 128652189565034) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 98964502806580) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 7305658325498614562824) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10537279629) (lf 126452897726475) (lf 7305766427282834440228) (lf 10537279629)) (node (lf 11879620745) (lf 125351037157400) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 1035927977907241014) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913600174) (lf 7674512144379207122956) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161191059) (lf 94566053412875) (lf 1044957171152568368) (lf 14161191059)) (node (lf 12819243183) (lf 8855301932278463594524) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540187664) (lf 126452293746760) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17248952513) (lf 7231799298206673846292) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 105561169854475) (lf 15944730714125) (lf 15944730714125)) (node (lf 828761849185206420) (lf 864785694508711980) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2105505) (lf 828739306377019400) (lf 2105505) (lf 2105505)) (node (lf 3211559) (lf 1044925283570057238) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 8191102054232423186464) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 1080949679992307736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 8855464075059188760628) (lf 5033730115) (lf 5033730115)) (node (lf 130307900137643) (lf 7453277314084833198088) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 9060401176) (lf 882806693175001126) (lf 1187975)) (node (lf 58826892337187) (lf 1080990361923141656) (lf 58826892337187) (lf 58826892337187)) (node (lf 15772246211) (lf 1026926274868330560) (lf 15772246211) (lf 15772246211)) (node (lf 132507057856721) (lf 8781343810401557757964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626117) (lf 1053941278180196404) (lf 1071967774337515594) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 8412697168098940895260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728709) (lf 1053968763756265558) (lf 1728709) (lf 1728709)) (node (lf 3178761) (lf 8781370836397368541204) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 131948912115723) (lf 2214846491) (lf 2214846491)) (node (lf 135802102669479) (lf 94566456410156) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772475619) (lf 7674512142180183867400) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 936849887629803542) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3482023) (lf 1044939577892519968) (lf 581639)) (node (lf 15369281669) (lf 98961818288152) (lf 15369281669) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 8412580088802280210486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 1044939576281907208) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 774704900767711243) (lf 8781541983078813581350) (lf 2214731789)) (node (lf 26941055082509) (lf 8486276978811053899804) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766885004) (lf 1026926276613275712) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023651) (lf 6494019602851450667020) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 100061329932299) (lf 8191246189211708604484) (lf 819742003734659206)) (node (lf 16174817457) (lf 1053928082765594652) (lf 16174817457) (lf 16174817457)) (node (lf 6376087635) (lf 1035947769116541018) (lf 6376087635) (lf 6376087635)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8456421387) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 8855491092258906521644) (lf 12953526453) (lf 12953526453)) (node (lf 128108474179749) (lf 6272586614173472079880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326271) (lf 1044949472826228758) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 828759098794573850) (lf 548899)) (node (lf 106113677893777) (lf 125352782102535) (lf 106113677893777) (lf 106113677893777)) (node (lf 11732696719070564040734) (lf 8486367063997741006900) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407277777063) (lf 6272631650169745866760) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 3383707) (lf 828755800930730020) (lf 1269899)) (node (lf 127005875298467) (lf 1026926274868150296) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 8412697182392592056374) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438291503) (lf 5534689831825006821388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 94562832187399) (lf 7305766433879904206896) (lf 1204243)) (node (lf 3288719403) (lf 8412535038512355262492) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1053962166686400584) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7453376395475658784780) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407194837147) (lf 981890281211904064) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 8486322023603420708908) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418591) (lf 126452293894246) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 8781343815899115896854) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3178845) (lf 8781587012478017601562) (lf 1597603)) (node (lf 12013854883) (lf 131949449314315) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 1053941275965440052) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257893) (lf 8781397851398063046664) (lf 15638257893) (lf 15638257893))) (node (node (lf 11610988677) (lf 9060728843) (lf 7674737337554715590692) (lf 11610988677)) (node (lf 15637717129) (lf 1026940568519524376) (lf 15637717129) (lf 15637717129)) (node (lf 1477224663142154248) (lf 1053942376819408950) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856716849) (lf 5903633720499123699724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 891817192172601406) (lf 12013756563)) (node (lf 16040452267) (lf 1026906483658915868) (lf 16040452267) (lf 16040452267)) (node (lf 16174948497) (lf 131949449314376) (lf 16174948497) (lf 16174948497)) (node (lf 3195139) (lf 1044917586854330388) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 9060401224) (lf 1946329101) (lf 1946329101)) (node (lf 30239992635415) (lf 1026915279751938092) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 7674476113383164837896) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 7674593214670058078230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 7231916398394055458848) (lf 13221568645)) (node (lf 10773348927599370608644) (lf 864785690750451736) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 6644359235) (lf 8855473082258443518004) (lf 6644359235) (lf 6644359235)) (node (lf 129207851638955) (lf 8781442887394336833544) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 125353386082328) (lf 999900283486847014) (lf 1302667)) (node (lf 11745468587) (lf 128650914381848) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 105561170034752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445818464107210014928) (lf 7674566187574735667212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 810733704834072708) (lf 98965107179572) (lf 127558248497246) (lf 810733704834072708)) (node (lf 106114751783085) (lf 981870488727535644) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 1080992560946430038) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 8053653515) (lf 2080595991) (lf 2080595991)) (node (lf 135802505322663) (lf 8855419034664868462636) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442787) (lf 6051207670890045292552) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 1044939577221431318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3424627) (lf 8191237162221244547104) (lf 1630343)) (node (lf 125906229436549) (lf 1053941275965161496) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459205866317692932) (lf 864791192066850870) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 85766739034123) (lf 1071984265803972646) (lf 3288473609)) (node (lf 1351106279510409228) (lf 774704906270769180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 1035933475868033088) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1035927979182309430) (lf 8781587035567761784900) (lf 819742003734659206)) (node (lf 1466419) (lf 85770363666460) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 1080983765390327898) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 1044939577087213588) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1035947767908483083) (lf 1318945) (lf 1318945)) (node (lf 12819194011) (lf 1080958477025542188) (lf 12819194011) (lf 12819194011)) (node (lf 1062975421309026468) (lf 7453178234893030866952) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440961) (lf 6272613645666841002010) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1044931880908357658) (lf 1204357)) (node (lf 864779649745649808) (lf 1080990361923141643) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691372703) (lf 864790092957876276) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526599) (lf 7305649318299359805448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 828759099465662500) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 105561169854488) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 981884782781349942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 6124985642184786214924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570207763) (lf 981879282806915079) (lf 8781532981377116962864) (lf 5570207763)) (node (lf 3154468903) (lf 819740902141902876) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1035953265466703944) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 1044946173620207628) (lf 2105581) (lf 2105581))) (node (node (lf 10671579283) (lf 1035933474257108999) (lf 10671579283) (lf 10671579283)) (node (lf 1387137825643986964) (lf 819749698637578284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967070879) (lf 131949852033136) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 7305631311597431685142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7010501426313609642016) (lf 1409359877)) (node (lf 1351717) (lf 9060728952) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8412697181293080428596) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925227) (lf 7305676339897124077576) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 98965106622488) (lf 1071984265669754916) (lf 253963)) (node (lf 15637880969) (lf 119854821228568) (lf 15637880969) (lf 15637880969)) (node (lf 12175256455500754599946) (lf 105558888218688) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792661942320) (lf 7305586270103599759372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15944596496403) (lf 98961818288139) (lf 999906881764573252) (lf 15944596496403)) (node (lf 1450033) (lf 85769960620060) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1053962166686400598) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503578662) (lf 94566053642284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 7231916392896497319958) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 1044931881311010848) (lf 11074183301)) (node (lf 99517413499043) (lf 1035922479140667416) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1053941276905127988) (lf 13624713411) (lf 13624713411)) (node (lf 1062978719843958954) (lf 909828288926007304) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 131950455947288) (lf 7305793449980110340134) (lf 1433735)) (node (lf 11745452195) (lf 8456699928) (lf 11745452195) (lf 11745452195)) (node (lf 15906463941) (lf 8634058116775067467840) (lf 15906463941) (lf 15906463941)) (node (lf 9445818464106941382832) (lf 7010501415318493364236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 30238650343447) (lf 98965375664180) (lf 7453376422963449479230) (lf 30238650343447)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 131949851967574) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 126450683002891) (lf 6375596055) (lf 6375596055)) (node (lf 9076653869361651925158) (lf 8634103141776224976940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542276) (lf 7231799291609604079624) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522869) (lf 8191237156723686408214) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 7674737335355692335136) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 864791188308672536) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543875) (lf 1026920777310076982) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929839) (lf 7674737322161552801800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 1035913683047514123) (lf 127555698245674) (lf 5436219409)) (node (lf 95119232770189) (lf 810733700605444124) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1080969471739166784) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 7305703363693911605260) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 100064618807350) (lf 8191264204709729747014) (lf 18143619751945)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7674737328758622568468) (lf 3211543) (lf 3211543))) (node (node (lf 18143888220177) (lf 119855828107354) (lf 18143888220177) (lf 18143888220177)) (node (lf 12752076954) (lf 819754093999734836) (lf 12752076954) (lf 12752076954)) (node (lf 61029808365607) (lf 6051252706886319079432) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457347) (lf 1044923084815204378) (lf 3457347) (lf 3457347)))))))
set_option maxRecDepth 524288 in
private def p40267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d20bac07302e94bf6081809501764bee979821e82df01cc0f2816ea5f319d418652f78852082a97ac4292111496609984028f7749643dd52f38e6246ba953c67509d91d4e3a9887f0f46081a94bd2a7082d12a603b84a88fd31e043f447ed907e1fb23d8c7b110fe1fa240dc7f110351e4644787908f6b006494b87b4a5e304640bc8166a5df025c0f792ea8edb0794074428580da0a12065c76d019549ae077926aa5db044c28780e8a5d7044c974c51101d1493692680a2a5cf0d6c07452e586ba03a23bdc8610ef54b8e0489280a5c320143a7474380d2024c3a192c2900f1e4c40352d180ea1874253476981964b443b452df812a026c27852b988a64ae2928d2510195488e18f9222a5bb201c40bc891102d4b6e04c832b01d11d9e03480cb0ece223c3a78083000e4ac21b5c36b01d14b464488817097d494e065925302d1202604a84f08ed7032c3b3876b111e21fc3a7880925a2126226bc09b09ad4b6640e8528a5af01d419680e8a5ab12c429452cb83b2023c96552d38d6e14aa968c00901054b3e2148b22a59b14442d05235877248d2965c12107724a02960d2c109ad4b2601e80a2a58f4a0c3de52c389f201a422992c2a58b01a4961c4af09354b0601580e8a45b48b406547718ee2032a95fc723082d4af60658767111e1d3c04152bb80d205f40b452b98c82131295bd28310414ad63b380caa56712bc29452b1a44a0a12953d2a701954abe0a9855490eb224c43a86eca5374a6c3da52ab80d24aaa3e8d2830fa14ab607a808580d20212955c04100fd4aa60be80f5063248d292ec069248948d6034925d107e1ed41418013000e48d292ec0690eae1e1492e5251a4a20a22953c76d0fd721843f55239819648e4106523d8032032c91e87368f8320fc3e052a582524a8e03981f302e1200e43f8802901f1fc4407524da49a032a950c769019548fe065923f031946f6065852f237a1d9a168c09105a14a7e41287f10ec94a763e0929b907e1d8a938c095020a0c149385299910a1fda39fc73f10494a5e41f873c9067224c4194885910e22123b7c76f0195227e4178843113d4a560bc839ca51f08fc9475293a41e0e6a948c5330db94a3e1cd928d8fbe1ff444691a0a517112c924c10324914a265ec858f17992fa60808be8a43b034406b921ca50f01cc0f883c902dd1ee644787b8a50b21fc3d8528390fe1d4a93ac06d24e94a0603580cb24a605b293fc45f09e949f604682ef014549ee1cd9279a41e1c6293bc053237d49d601f807e8ebb22443ae47cd8f9a0d42939d1a7108949c602d80baa4df22443dd5251a4a21ec2936c21b089549860369260a4d7073c0d580cb014249363b3888f0eb52fa604a805101751eb633d8be88e87203c39fc0cb0e861dc239ac7ad0f6a1cd439f874f101a4932934c76b019549369268082a4cf21fc40452658f6a20fc40652638a2e1682930c2270509497e229855f093d497603f800502cd496e04f834f0eba496644887cea4af026c92ac50d01d1493e92780ca8f0321fc3c052538f02494643f876aa49f1db48e881668fa71cfc3e9524d8012126a925c47d0be1492604a81c124391df6447877ca48f01ac02080f502fa491603f921f8196487c3a7479790c21e5a918d2310f59490e0eb8166a483223c3d6479391221e4a402c88f100948fe3c9923d91221da291dc79f040d48b6916876ea473487c3cf5237825205ba3c1c78310c21eca91ac16700fe48ce3be9231911e1d3a917c8910eed471604d91c4a45b0a0c915c73f0f6948a610d85b2a44f226442cc89310b148963da80cb0e7e1dba911c227050548861a787cd81961f3490fc88f0ecd487602c80ba90db227435d87478e8e21b290dc4810be1486629184eca353146c2d047e58dfe46a23a5c74b0fc90e6609e823f0731225637f92130e9b1d3444a5217815e13d290ac7010e2d484e37f8728a4231c6c1ce920f91061f5e44987d68e8b22143a287f708551d363a688810e35483619f842aa4171c342498564a4130e0c1d65207827a0e72902c6ff0e35480e3858728a4031fcc3f0c8970fc11f663ec842d0e8a1fda8ffc895112e1f528fec379073921de0b183c08f1b21dc37647498e921e32418c897106147ee3a287e3078120a644b8828a3f30ff41ff839105c90dce44387d886bf0dcc1af80e8a3ef1b0c39051f5806600d42ec51f3815e08640e34217842e02bc0e351f182c6159a8f7c34d040a10ca8f6c33305c947ae338848109d947a633384d109d9479e39286b923cb225444b8866a3c71c2c20583bea3c308c41178400a3bf0ff420091dd813208bc19a82e4a3b70e9c0968156a3b3026c28a846509ad475e1f783aaa3ab1eb444787cc894301dc25051d3901647464308782a39f183c30c86faa39b0e141d551cb81b6038401c51c9846208cc37d51c780ee145425051c58a2e135a8e1c51f01d1470627c852ca37f0424044c071011146f6447881ca37716c439051b98e621c82251c07708ba128a8dbc071021a02228dac50f094146ce38c85e12363220c423c893108d46be33a8720a35b02d438f8535043213d403081caa35704bc09c81c4a3531c643938881234f225c44a51a58e061c6a8d1c13903494686382871aa33f151c2a48038a33b1c6c372839aa3370d243605199846a0ccc14c519786920bc28cac4930965) (ReplayFast.packedGroup 6 0x17da46dc08d027a023c3ce81b90e62268410088daa7a34e8c50e494782a6251c9ed89f70a8a04f404980912792220c3eb8859073a1ba40ce864927a2161a9edc13d144e023c049858911fe054c4a393c911061f5c419839d0dd64f662bd858f13bd4f5e16e8400a7ab2874323c67b0c8d4f4e2e48658a7a3134450e53cf8436111a9e6c4d10b014f2e0ce8582a793481451353c78b9202e438f82dd0cbe0c4476384cf04ea09840cc8038a77f4efc1ce53c588e2177a9e1c1510aa94f062e685cb00714efe372871aa77b15142c0436b81260244323435986b20daa9ddc71b27734a6421653b78432084c07453b582a60ec29d9c34905e54ec629e857aa75f1f2c17a53ad85ba196a9d5c4d113ed4ea616e83faa74f08bc17253a58cce19c450e8a072747024c0489396a7431c5c9cfc88510b54e761b08444a737221438d5399812602443358663140e28749cbc5b90c914e56036880d24ce48ac9c9d269001e0a129c8c095020603a29c7c45d094149fe93f84d6a71b126c9708082a71707a408892e8a3a701ac2af886f23a605b29c4c5cf0cb14e1e18d84290ede1fb420a5385808612b424d9383a5c202020b7c13102dd4e0633a84f2a6ff035406992ed0b9e1aba9bec6fb239200e42e58278a6f707741dc8166a6f3117499553358cca4cd29bbc75d01454dd63da8284a45b023c036832503b248b29b9c1f102e14c1605c81c6a31b175c982517da31a13f4283917ca31b463427d917e8c3f187c31186faa6e315142c346c58d8a0dd29b7c32f06e94db60f3821e88d311a423386faa47f0244190923ea46348c4142444188821c829b5c50f095110f621e8720a6d3088c9559367a4620a0a9b2c38307554d8e98082f0a6c31d3c9afc4fd10294d7603981f101d1496e01e84b124b602029adc6670cbd4d66900842aa6af17242f8476d80e61db29aac05301111b56071821e8da31b543688720a6a703b401e807e831b04840c6535183b206329a7c3b508494d36212934b871610029a4c41d01d14bae19781f525d54d1e3368720a68b07d48e153438d621abc9a0c5cf0cbd4cfe22684988d431a84074533d82e24cee01a84a0a673081c99bc0a10eba1e823ffc51f25d9116e22d87fea3870cf48e153358b92197a999c6630cbd4cc695b8528a65f07c4996c12902e14cae28d84a080a304040285329a4b601fa993c39b0fae1fd421546d38da61b3c39053258b0e1682184c3090e414c4618b92ff26221d3a991c55f02d948ee40a923aa64313a498fc5ab0e414c760fa925ea553081c95487a28ef705243bd873aa637197c2e485d704f14c661da83f0a623089c9885317884e109298ac3c9262707c40ba53118f720b52987d1c904f14c369418082a5fb17bc16452f18b5e1c82976c33d0d614b56226849a80a3014404452cb8cd20c32964c1f1246d225e3338720905f225c40f4827905e209a962d28301094aee941807ea57305f43a9c75300fd4ad63d28206a56319a418752a98ef20522937d23300fd118e3fd842c88c3118c23086faa4cb076c40a525f867a1092449c0f1008e0bbc449525b8ea21d74050525182524c32926c05903824bf21f2d28505050f761ee86f307c9491e14492650935225e93782d49127023492d4891811a4932447c06d2561221e03692508e8714043a1473580de1cd243fc1d1248d21f607c92d490f713f4297487981264ae2439c325259521be281925e90cb0744978486380ee4bb2430c1d1257521760e892a890af13ec9624853811a4b22041c069010501fe034807e810301a4040418d811e0632141c06d0505028e04680a2814f023405342d381220b4a0c7c08f031d06460478190893701bc24d409f811a027a260c093098112660378498893f01bc24f449d80de1272143c06d050d0a2e036828a851301b4144416d80d605b20b4c06b02d105ae035816a82cf01ac0b344bf812612fa261c0930985028604680a0814b023405242d581220b52262c09309891e36443878c9093221c429482d910e20b23f1c8870fc5210e44388488f8b224c3e2479d91261e7239cc87f0e711eae43f87aa8ef321fc3bc4815911e4ad2399c88f0e651ff64478814824f1ff409347fb8ffa1fea3efc7fd0fbd1f2e3fe87ca8f1f1ff43c7482f908620ba409c8431025116e437845a90ab21bc42e484f90de2152408c86f1021212e437884a8ee7225c3b94841912e215a41fc897109d1fc63f88864907b1fc442048258fe2209241cc83f10c5150e4308542906f218441e47a590c21e923a0c8910e811cde44887369003224440047a991221ea2376c87d0dd9209e43d86ec8fff21e4376477390e61bb22c5c8370b151d0641c858a8a87209c2a1445b8ffe116a093c773024d00663a080188e7b1cf400c473b8e76006239cc73900311cde39b80188e671ccc00c522380da488a921c12100d6490a986c3a900be055a983c1cf260d4b4628792d0a3db02648f651db80be476a8dac07723690a6603a829885cb0264172417780e605da05dc095017505c60398170a347025c8d141a5812e0692252c0770949129e03b84a6a38f11948e3530b80ae46fa8ccc07523314c263388720a46f01cc91b5307811e046c0d4818ca60b175401c5275825205ce03981728eef00fc07b92750ea222443bb8148a6070bd4980c7db0f9321bc3e452ff81ee)) (q (ReplayFast.packedGroup 6 0x1dbca6b8737245618143008123024a0a0c3b9815b11021c5c472526b811e49aaaa9c4bf102e1ebaaa8c3252469553e3978720aa9b1f9447546318fae0e82316c6310dde18b27abc2b51ead552e0e88ff4aa933f2c0be9062aa8f451caa2c4ad2279550eaa18ffb035e3b52aa1c1b103523b2aaa0c6eb0dca1592a9fc17d20e154f603b80731f3e05ec7a3553ba95e1c72a9cc6ff0e4954de2688658aa6b19d405c84f4aa6718f415d82b50bf6392c70e95318446535aa97c453097d51760eb945caa5b0aec36e552b8fae0e6aa94c5b70bbd549e12485e6aa4b1cbc9a35523aa1e3972a90c0711cc9547e0388dd2a71b005c003938caa3b01cc0388de8aa3701c4708551989623f62a8bc0711cb5545603b9515095e12c47bc551580ee01c4a89cdcb09563722a7fc07300e253faa88c3850759056e0af815b2479543e25784b1227554363a788050931542e2578e92aa1319cc3904281a5561d3c1408814a64f0de49935385889a4e12a83d4790bbd541647f93d8aa0710141f354ffa9fa53fc6e3807300e254060bc8ddca9ff01cca7e80711c0953f6a7e817d02fe3cb2a7ecf4302f63e6aa7dc28b0f0605b2a7cc17b1f9d53de03980711bce383c0bc8dd0a9eb102c90194f3885653c63fd88a0a9df06740e254ed8fae0e72a75c17d02fe3cdaa74c17d02fe3ccaa73c38b07cd53964db816312cd538e03b807300e23f3472e817d20c9538646c88cb0926233aa6fc07500e60e0c1f154dd8ce617e2a6dc755101612bc24c8009010105ae919816aa9b30c649ca54d78632223a39ac7350509535637a86f90479534e1c583fca9a307ac0b854cf844653361938284a61b14a49868820a99713e4a64c4bf08ee200c40c54c78a3a12a2a62c0d501a61acaa61c57903214afe0f08329257d4a7618b929ca983075c090816ca97f01ac0ef876ea97b040c0de80baa97711b437d46df863e0a2a36dc6db0e3e1b7a9dcd3b90e3952e61f68446a96f05c41f354b5843a14d42d954b38976190aa58c07302e200b407454af9106211c2ef439f8dd20e7aa56c5b90bbd52ae0f39420a953134427954a786e6210c4fbc9f70739529638f84cb09e1528e38f85ab09e9289e33d85b9144e190aa50c389029a0ec2a4fc5b9108a2104321549d8cf216fc321549b8cea02e41875499881610b29a0c09b01324d02a4bc33f0d7552568a18e67095a4532a49ce2b219e12b48684641a182434c32090daa923210c435548f8b72178447fc8ff1099523604a80990ce609cc1885231a462020aa45c8290acd522604d80970b09521e229923c9fa3058c7e85485a34e1c9aa41c65f0cc2198c35854818cee1c9aa3fc69f0db151f613685f2a8e319b4a38547b8bc251e642587daa8ef0de40a2839ca8eb0fbc0ab528d86f24a341cf5473812a025c0e4469d8a0a1a7441c876ea8e3026c04a853309e151be2dc85e090ef1c4443b53718136025c9b8546d8c1a1beaa35c70528d547ee8fd889aa8d70f0438d874b111951a637186e70ac9519e11c823b0df5519637d823b0801518e04883170edd518603682230e65517e28284530c06127aa2ec12124a5516e04985031029516619281e124d1515e07880fb1b495156111824ea8a71c1c3935451821e513e0f380e8a89b137c390544b821e07a407454498a3a129aa23c43f086e445aa22c42d0fea1fdc3eb919d910a4672a21c055011151063408d36a87f16e48d9543d8bce50ee8d88718a87316e42f25437a84203a404b8400a86b1aeca19c747111150c69dc91a0a85f19c431e542d8b6e16fc6515383a70612621e2c11102063aba1dec3bd0dca0f12a15c2e905a1509e21b81e7284d50a62bc84bea53b0bac94e542781a6109294ec09f253a0b42a12c45d09dd06360eb818ca84719c42f8542181320cd4074541fa3b25076333865aa83704640908e98a8331cdc3a8541780fe1d443ae8852a4a701ac92952c7a58e0b42a0ac2eb2827089c168541180c600e2a07c5d1281b1c4c37d540b81aa034c357436786ce19d4058830e8f770c5c1a787bb05a10b4e18b822505d20b4aa04c6b706a5501e0f5813102ed501628d84a6a73314549cc54038c8a500620293ff859a0fea9fec3f526994fee20c93f987160fea9fbc5910d221c929fac0b903954f662db85e0a7ab18249e8c83f10894f261b0844aa78f09941d553ab8cf61c9a510c3350849236e46d8a20a74b198c390539988ca12a2513c5df1086216a503c85f0f96465a47fc7df0735236e51388db1106481246dc8ff140e21649e888db0e5a21649cc8720943b06742c349f78dd2177a4efc3850801236e47f8a0710b220cc42388db144e023c04993a5143a155423885df13be16d437389a113ee287e268865f0cb2160419b859d0d612876513808f012614ec2a293d913ed26862c7857a91ff4f2444187c510b24f5447f8720925315142aa48ff944e024c04887310e5a268450f8647143a4fcc49488af0116023c0468091278e0b7447f93350b124eaa9f9c08d01224eca9f8c5af03894f565138093012219ac33293d5143d4fbe1c283b0a7db02e40ce81c8a7cb1bfc2e484d10b024f9432c53eb8a8a4fa62408554a7cf1cb439053e58cee4f8e2c68724a7c30de420583c0a7bf0e0c1d753dd833a251e268858691b7289c37f89470e3623fc4418859274a236c39053db8902) (q (ReplayFast.packedGroup 6 0x1e3a39fc73f0a591e3e7aa84af1e5a01c46e98a11024601cc6de855f03be01d46e185070f1e1ad4293863d0bf60ad49ca8dc1093e088c008888e8f1f01c46e98a1100e636f40ef80670f1e36fc07e852d103a516c40a8dcd011a13846d0478f83ee233c4f481890f1e223438e4f559e5a048c03b8dc50aa63dfc03b80711b963e0c7b380731e62077c27e80f900ea3d7c0338f7124d21dc43d59285104a3dd429686b50c7a17ec15a828504463d527bac5db0bde3d54020822304aa21fc14183951e8e0ed41dc83f1086e3dd2840c87f1ea93e0611182829ecf01d403b8f5f06320aec7b34f7180ee02340498eab09c23df27b7c6810c0d3d26340840b28a53cb67a4812300ee01cc2a98f6f1e5a157c7b885ad1e853dc60398f2d00e2371c0be88ce9e9301dc03885531b8e3dbc2578f709d0f037c06e87310849391607b8319102a494c3a7800500fd390e33a83749c7b089c4474e27863e498270bc0f700ee01d48498eeb00820bbca0b4a3b912222ec0b0891c944b0c640e88067077210a414188a7244926ce3d487ce930b19bc390497f8632088c1778891014612443af92850509256e03a807106320c5c713490d8e0a1af693c91fc8bff0bac1778e16845727944c883491239048e11580710d7a048c2d185ad0b56398c7078e9300e217fc15d8e528bff01cc0388de703a203ec03885531cee1c8403880751c660c6403b8e8101be019c01484db0cea199c2748e8705ca36e42808e4500920bac44841238d7a08ac03881230bfe3a3425585531ced17fe11586bd0246169c2d285ff095601c4aac955b00e601c439085531cf2377c70381d101fa241e27d8071120e38f404886710cda54ca483c0df00e200a448382e50cc619943279533012639ca483c6730cde0c0ca99808d1b6117fe2d2872102461af4038822b1cc23a3c2a98e75089a01cc6f285a71c1a074403a8e3101be00a433a866705ca0aec15a8e431ca23884048822705d203ec027815b091e2472092c19d29a5048e35e807700e239fc09186bd00e201dc74080e101ba1682091c6bd00e201dc74085a71c1203f40398de103a201d471780672102241c4f489ed0dfe48144418881234e1ca43928325077213fc94092690026048c092928510ea17fc145490780e21af403b80731bc201d47178e5d1d02169c70481d101fa3a0c7a4856d02ba058c486897f12b626b4100890705760ad47268e1f0632088c14187af033a1e4c0c88df492b701c403b83ed1cb9243603886bd00ee01cc6f080751c5e08ac74085a71c12074407e8f490aa639c438187171106222444087d7109e469c41494692a82159429f807100ee3a0c03a8e2f1cba243418c82bb1c992436038807700e637840b18e5d045628943948985121a4a544ad490d82a60fa4486820113652896038807700e637840b1815d1d02420407e81d10456019c7c0929700ee01c474184ff0a4a181c51d863914493e0603880771d02420407e872509fe3e02840c07700e2024c0478e7d0afe37d27c0c07100ee01cc6f081d100ea38bc72e806724d2032c3cb8f810752387c02782230e713e062b6807100ee01cc6f081d1004e006c0ab81a7031e06746fa4f4980ce228c47288cf11d61c0c9028881234e20a439487250aca0c941dc84ff0a82493a35ec22b00ee01d403986bd096212b42a88f49230643a47f385a720fe03d40be81d111ca233c38187171102469c47595510e513d2603b80730b4616b42d58fe9210205f447288cf0e061c5c44088290aca14f4469858109b61c8235ec22b1f02168c2d385a5227e3d242a988cf0e42239438188a301ea01dc03a80732a3e45b47ee90e10926123c2ad91750e2e222444087470c0a5574193831922ee1af436188deaa3f1c0c257871711062204423882928d2177c33888d6a27f01dc2a98f86a0eb41a425790649f0f41c425790749f033e047c384af0aa644768b985ad20ed3e1e03b8f869f0301dc7c08f878aa645ba7c0c0f51e9201d40398553119e228c47291791fbe44fc8718493091e1c0c2ad871711021814aae83191ef70aec88e4f498aa601dc0398f49095e45bc7ec85a72a7d3d267a491731fba169c0be90749e93168c2d68fdf02fa41da6e8d13d0b4644fa115c22b00ee01c46e58dd11efe12c407c951500e201dc6e580731e623e042d38f4702fa01d47af88e51146019c24088cf11ae1c0c38b88831102211c41494690aca178c29f85410082088ca0c92aa9ba301dc11585a31f0108ae11584ad095e01cc6e885a30b4e3d2407a94e900ea3d840398f33119e228c47284930ab6158c247871711021814aae8327064a55326e8cf871ef637162d584e50e41115e2a78580845701c46e8807100ea370c0398dbd1b8e169c6df81d10b46373ca8a951f09f612ac07e84570926156c2b1822b1422557404680931b4213846e64a1180e201d46e1831905763712115c07100ea370c111822b0c0a370442288810bde178c38b8a10aabb07444474605845608a43b9445780e201d46e180731b7a019c45589e908aa557419283b924d24a0493380150246049424f86050c02557a22ac603064e49a4933849f002a115c22a928107760edcaafc7170ee62202aaec7e513d95366a6c849eaab7154c72d555980ea01c42a98e2caaaf0bbc44855558e3a12e4409c8131115056e18c80672542) (ReplayFast.packedGroup 6 0x1c40ad8dba9e6f048c2c681f702d6059422a871f0b660c040ea80df00e200a415a82bb0cea199c27482e50aba056c2af8dad1b56369c174891c9e670c6479b4455824605ac0b287210b5637c42af84549be301cc0388ddf13db12ac6f2445582d6059409183010e4216ac6df872d0e62141c0ea89ed13d2115427a4dbf80e254546e74455932222ac06f80cf00e2019c4678201040a23e422a9535037e1f941ba822b10e637c20adc0ef011a05ac0b28301024607542ae850700e236fc73c82b5057638747258223008e535c246815a9b7f03bc046812302d6059418081d50aba157c283807100ce11340248f33055a0ad472a83190ee2056c4078dbe9e67012425580ef0a0e075406f807100ce00a47998e8f1c4616ac39086750cce0b94723831f05da2242799c4ab01de02340ea855d0abe141c0fb858d01be01c401482bb1e66394470c85ab04461c846e686750cce17ec172888f1e6f0c7c71c4f33889a12ac077808d0a0e07540fb858d01c2037c038806706321dc4407849f0bf6180c6e68313123a0bbc7108e251e5b1b243584dcd8e3e16cc369942e8abb01cc03880671bbe368c02480ef1bd20ad415d8dd712fe376a180c16502d6048c03b807500e601c47178e2b1bb238b428381df095638c471a85ad0b563804038807501be019c0148721056a0aec33a866709d2385471482e51b52013c07d895b2aad059603b807500e615746e684b102ca43447da90e921da16b42d5904b02fa1c8415a82bb09d2385c863416582ca4c7c1804f2b804e006c0ab430182ca3734258855d0246163403b8073228e3f9c8c281df05760c0489148b187722172180c31901ee01cc03b8fe701be0374978907f0b6605f442e8731246a0ed4212916082cb3734258855d024622c47958165044e088c79680df00ee006c014910721720c041d482e50cca09e2796c0df00ee00a415a86750cce0b9484c4f2b80ee01cc7988f7f1f06136c2d68f671efa3d1c0498503056a4202458cdcd008612c42ae816b0246037c03b807300ce00a4aa38fcd09b616b40ef914529c6419433a86670126140c07a82e521fa0c7c92246cf8e9e01fa0b2cdcd008612c42ae812300ee01cc033802700361b3c7f5918503be16b484180f502fa228c03f87510eaa1ea43d28207034e055c1ca83a907d6233c85c88c502ca095423987368d9f3734021855d0246037c03b807300520ad415d88b11e561b3c26d86750ce2199c27482e50c7a22b42fd8f2d1f82416487c912103be03d418f8503111d3cb603b807301ee0c6414287af248248ac3ae874f00fe3cb47d5927d1d7d3cb6a5f817d0a0641f2795c71f0b1a16ca458cdcd0962157403b85ad216e448c6e684b100e6157403b85ad1fce010c091858d01ee0c64336942f0bf618dc14287af24561d7445694bf0a0645f4271927d1e3122b645a88ad0e3a220c3338859274622c26e6c55d02d6048c03b807500e644ec7bc8fd921be077c6e6916d01f213f48b88f2b20e216bc3908f2d1e6e0aec336911906323ccc1418285077217ec8ad863d086e19cc1154f3780ee01d479b90de9e5b048c0b5855d00ee44ec7bc8dcd22da3cac83885af0e4245c427e80f900e63f640ef807521be3cb40b182bb22320c6479982831e6f088c15a90b09e6701dc03a90df0632019c942922b24d2518c04691011e260c0c9244f2d82d6157403b80731fb2048c2ac8561227637348b68f2b20e216bc39084fd03be01d486f88e50e2e2204302866d114601dc8b880f900ea437c15d911929ae19c42fd863c9e5701dc89d917122da01cc7ec858d03ee05f447285b30e621cb415d88c711d6237c88c8f298d6e10a43f24dcd82d6157403b80731fb216b4838817d0a4612cc6e0c81111ca36f6444871c8abb05ac03b8073095a12bc2ae8dbd2a8e37347e54dbd8aba01f425784ad0246141c0b5807500e637047ee90e122ea077c2af88ab056a0aec6de4dc18b5616b42ae807d00f612b40b581231e521c84256816b0b5a15740be907900ea4124091855f03be141c26d90730126114c15d8dc120ad3ca603a807300ce3ecc7f08f9d03aa1c842748ebd056a0aec7d4897f1f7d1576091816b095a12bc2ae8f278abe233a792c2bb22351576283807500e63f747d988a311ca14cc46f871d0b5a22244408f9d0e8e03d40ea94e10bf6233c2ae85570c0a535c3604dbda166446c1118dbc9b9b05f46e1c5ad20c536f66e0848d29ad22be18c8603115e223a0b5c55302d51e3e039807103aa077c6ea416b8f1e05ac6e28f8882d7048c7aa8f2d0f1e36f42af847102d612e4408888914231c744f4416b9e5a048c7aa878f1b7a157c0ef850700ea0aec0b58a1109ce13847b08f6b1f0a024c2298dc0942301d40338eaf1d3e3a8c26c85ad1d5a3a6c049817d1c8905ae2838dbd03be0aec2af807500ce02340768a1109b216b415a8dcd1eb63d047a98dc302fa4aac140816a9b9b03b401e808d00ea019c6e6817d1c8a01fc7a8875105de4dda6e6c07500ce3cfc4bf8f3c9b87019c7a08f691ea605f443792e1255528465088f6a9b7b01cc79984e70b5a3cdc74b8f2503aa36f415d8f2a9b7b01cc0388dbd01da00f479b80751e52019c4bf82b51e4d370618c80f700ce3914934807b24ce056c6dfc49f002609fc9404a1181da00f403a8f6100ce25fc7ab478f8902)))) (q (q (ReplayFast.packedGroup 6 0xeec22b80c503a2074c7da8fc125fe1d3c3a89241245e0524009811d050651ac472445788a2048c0bf80f5007e1d4a1ddc3b708a203d4091803f00ee01cc1dd88131f990eee22883b7024603d401f881300ee01cc15d8fea876f12dc228812302fe03d4067807700ea01cc00d81a7036206a41db90e91fce3c6481681d101760b9c1dd927105f642dc88292ab04460c7c96343bb80e601dc7f3807521d2448c6e592ff246a1d3c8b087b907ee504c88243b7824606c40d3845102fe03d403b80cf00ea01cc033801b096222b41db8fcd1f6a3afc7ec8feb0176138417382bb1fca3f046e5809309f24bfc3a78757102a1f4c0fd834e876f069c0918451096222b40d88077019e01d400d83b721a23bac86f90ed01760aec27084eb218e439c04984f90776193c1fb909321ba0c6c43f43bb85760ad418643b783a2048c08c81a708a212c445681b102fe03d401f807700ce115c7828f1b05763bfc6e592ff10ba48d43a7875107760edc788877d07ee218477a80912622158440a853f097a170c22d445781ba009c0d2845100ee048c067801b017619d46d9927105f622aca8787210b4a138422b48ab896201dc7038e0909c20aec6e690b9220e024c4554e09896201dc15d91709c0f01dc27e84f91b9a13842bf916e9b9b01dc15d91809b6736cc6e580cf003602ec33a81d1096205fc07a807709c24464390885d246a0ed4743915a9b67372c067801b017619d40e8817f01ea01dc3908dcd1b6613f427c85a522fd3736048809322060fdc91a915e9b9701dc18c8325063e445c1fb90f89b6707440bf80f5007e019c92248ad835205fc07a807700ea01cc03395432016408c7c8902920620744270902b0576024c27c901925fe0c6490f48ab863e21fa409c1d125711b160e880f5257112de25b81d100e601dc0ea85a31fd112de228812302fe03d401f84b725761e8a25bc451024605fc07a820700ee048c2289321036201cc75f811900ea3bac782817f01ea00fc98f84e51e263c6c2d18dcd09b60ad431b8f1700fe3b84456844f28c21d3a228c07700e2048c0398e5d1bc2046422884b71c1205e40e881690f021e8c3628e7f115603bc40948ab80e201dc0398de103a205e410381b110274c846d946c580e201dc0398de103a204640bc81690f021e8c3c3883d01ba033c013801b01fa081c0d381b1035236cc6fa80bb034a19d42b687210b4a3a0427e85988ab306c42ac464f819e006c17f80ba8ac3024411387368ab303bc05044b780e201dc0398de1023212dc10d85ad0b4e39fc74088ab0ab2393415d8e828ab301c403b80731bc2077c27e80751c5e037c06e831901fe4a041da83b9084a39aa25bc07500ee01c471780731bc2037406785a7043e3a0421f84370b5a077c7268e6b1cfe0c6407f83b909fa22ac940445180e201dc25b8e7f024601cc6f081191cba11440b1817902c238242d785a71d021c8433a84fd00ea01dc0388e2f01be033c2ac856106320c941938e4d288e1b1474245618ac201d403b80711c5e037c0338029019649a43cb87eb250a488c71f82e50c9e193473e8e8529864afc6fa83f71cd5158606f807700e200a404880931c7e39f432782e48ab3037c067807700e203fc726866d087e0dd2228c07100ee12dc73f80731bc2372c2d38e8103be15842ac84fd11ca228c409807100ee39fc09180731bc2046403a8e2f1cba019c238804d02d61c5c15d88811c9a181418c80ff24d2493c39c83b708a21dca6f9c4711251372e03880771c1223943818123102606cc091804d00e201dc25b8e7f01fa01cc6f08dc983a204649544dbf83624ce225bc07100ee16b4704812300e201dc0398de102f2148c6e084b69b6312042f889078dea1552409c717102612d2361c07700e20c067038e0d095638220b5c07700e23a0c73c84ab1d1d05962558e3082b7392c2558e50824705940b5812301be037403b807300e2019c014830102b637cc3618e711c1237846e585ad25e2077c73f924d09fa36cc741808d009203cc15d8e4d06321cfc44886b705ce0bac7428e3f0c9a0b92361c0dd00e601c43618dc91bbe381c0ef85ad25e239d49268e791b6203cc48346c380e21b0c2d68e111b7e0aec7014dbf80e21b0c2d68e110b5636de390831900e201cc6ea878f0a0e163403384e91b9a136ca2b85fb1c164e5443746c3889a12ac28380e101be037403880671b7e37c47068e8f03be157c978924d1b6e0aec7288f2b101e127c2fd86031d221b0c3584f2b811a0c6407887709be7056c0b2816b00ee01c472e8e5b1c0a063625585ad1cc1056e180816502d6048c03b807103aa056c72e8e5b0a0e3994255844d1cc206346f993211b5d37ce3b2807100ce023407780490ee20c9418f8e591c7602840d5845587ee37ca0c6c07100ee39740398ddd0abe141c07080df101e127c2fd86031e5a399a0adc30102ca05ac091807700e2056c6e58e8300ee01c4738818d1b66012407781d503ee163479585ab08aa1c82795c5b3144b1c7c27a418d80e201dc0398de103ee163499085b31cfe1cc427e80fd056a0aec70f8e4d04460c645128e6b1d0e0ed41f582831e561ebc0d38793037e06346fa445581be01dc0388067005219d433384db05ca39f471f8503063e224417582ed1c9a0ab470f415b824611542c681f70e3e16cc2748f3702ca) (q (ReplayFast.packedGroup 6 0x74408c83bb0f021e8c10381b11e2a0aec77e443181ea139c93783bb88a23dec8bc43b783a203d408c92ff06321d3c941877d24822184249848f27250636046818c84fb12b4257803f023201dc03a80671f0e4134845827d1dae023407682b520860636111818d2556122ca0c427d84fa0ad4821427d80ea413401f80670446138415d908720b6024c229941925fd0636111808d01da4aac3a7877d248251840b4848d018a0a12026c123027a09f4a7f807104aa01cc0268ddd095e16b4a7c404d824604f413e94ff04aa01c40bd818d009a157c21f418d80e2048c09e827d29fe09540c69516809b01c413e812302f604f4a7f80750b5a398402683b70b5e1c841dd82c0876f01c413e812302f604f4a7f85ad1cc2013410d813d076623e40a2893c809b01c413e812302f60edc6d7808d009a01d4715813d29fe07dc12a80dd019e019c27d80f308aa087c2d381a71cc626444f480a103be1c743ad888d102a1fec18c83250861115613e812302f6548403883b71b5e03cc12a84fb009a01d4715811901be00a421384550cea199c26f82e51cbe0ac471d8f3308a6116c72482eb0f9e0d3a22ac27d024604f497894fe876f09f4091813d0b8253fa026c07104fa048c0bd813d29fe01140268daf0b82396a13ec071076e01cc6ee82551e4e09f41db8071087f169c731427d876e01c421f8e612a42095427d812300e6377408c80751c56037c06e80671c0a228c0e880fd08aa1e049bd886502d239641da848b04fa032c3d29317041909f6451807100e6377408c80751c56019c18c827d1c921ce402582b11c35115603880731bba074403a8e2b00ce1e8c9348207064a0c7c0d48e5908aa38ea22dc08d00ea01c471580df00ce00a440b875d0e6e158426082231c7618fc70d82e505ce0be405180f11c9110fe0388073076e377412a88cf0abe168c73143b7876e03d40768255095a10fc22d84e71b85116e2d68ed2887f01dc12a84af2a8e0edc0768f0901ea170483a43b7824600fc03f874f0efa0954257812300e60edc21f845b1f9e04642d3845122a1116e1db85ad087f3714091807311461d3c3be875104aa12bc01f807500ce41a47e790d510ca074408c81690916123c21f873688a3077c2af8168887f09f440a43b78e9e1df412a84af095a048c039913d1f9604642d68dd120c6157c4304255824601cc03b82551f9a11440bd83b7007e16b48a380f90d9e0954228812300e601dc7e6817b02320edc2d6914701f2169c8a481df09fa10fc2d7845b221e10ec1dd872088b701dc03a90d100ce0c6440a8091011e43f41fb9022887f01cc03b8fcd00ea434403383dd226e0c941dc88a5249d095622d812308a20edc21f803f00ee04f403985ad0c9e0ad412a817b00fa3f9c7e08fab0ea63f542598ebf11561ddc0de811b1f2112ce039807700ea05ec7da803f00ce023417784b3028a169ca2a8fe90f5613f4a2c44b385de088c18c88930966109c3af87ab250a5154141839526311dde039807700ea3ed418c85ad1fce019c45581bd0eee3e443cb808f03b2032c27c84e11fc922ae06e80cf043e204e27591b88eef01cc03b81a7037a4d447c8475380e601dc03a8fb5056a3eac111831901ba033c21b8777043e0ed40d382830f5e1d742598ebf0b8313ac97844b385de027a12ac45102460edc21f807708b616b432782b5007e04f403984b301f201fc3a7877d0b8209547e0811926f6445c3bb85a7076a44940ef81668b8301dc2d6864f056a10fc01f813d00ea01cc7da90c7023201cc03b80751f6a03e4451806700fe1d3c3be85c121ba0c6c0ee881509f2385c27090e68b8301cc03b80751f6a1ddc1da85a702ce077c875425581f2239445181f7007e04f403b807306324bfc3a787510eae1df492087a90fa60ad43a983b50e0a1c5c444888d109e1fec3bb881304460a1412a8fd5023251842e08607085a502212ad2410632088c14288a300ee01cc03383b91156181c2e085b728c2094c12a811b05de050c7c88ebf037a22e2455d40909fe102440a481380ee01cc7d590af02324dea3bbc43727de0fc23a9c07700e623149b4828307da0fac7d58013118e22fc9bd94448967048c22883b700ee116c2d6864f11ca11c421f807521d2448c259831901ee204444482b50e2e42dc38293688c9f10fc327817b1146169c0bd807700ea019c8769185224e461c18c80f925fe077c9b0464f80ee01cc7f5445b876e114403b845b0b5a115a22dc45102460edc2d6845b02f604f4327821b117215542a2858911a5193e1db8451024616b422d817b11ca046401f813d01ba033c10f81a70e3a220441481490aaa1dd429d86f9119e1df4381856503be059c1da84bd87e20ad41d844b7869210ca22dc07700e654647f3443fa5e210fc1dd4457a2e212c48c243bb81be033c3368e42876f01dc1db90650776416403b82bb21050eee091807700e60edc7cf811900ea412c09e84512a7a4bfc18c874f0f721df49bd906d0776115c76a954307ee50548284457824611441db807720ca0eec0d380731f3e046409e953d00ea412c97f874f0efa4dec83687570fa60c6407b80cf003602ec173834f084e420c03a8077209654f422b82b52081115e06f80dd269e4da21ddc07700e63e7c08c813d2a7a01d43bb904a876f048c228803f00ee01d4039817f076e) (ReplayFast.packedGroup 6 0x181637d84610c03174c01c44558dfe11522ffc45d236917b622784be8ac71854a634235846a47b22aec6670baa133c32c44b98e5a2612116c22d053112ce35480e70d5510fe16e830c88631a04393889b0fc621241df86e90c110f962db93d90d024f521ddc7a90f5d09f617d825580ba02ea115c057011106368dc821e82d71c042db94af0e31056e30194cc8247074c44a404d82b60954091816b009a12b401f85a30b5616b40398721264213947ce8fdf1d7a03d40bf81d51b7d01360b5815b009a095498f85ad0b4601cc0388de70f1e375403a8dd909ca13a42ae416b80e601c40ad804d04aa048c03a806702d606346f28dd909f6547415d8ddb01fe09f426f8de3012613ac33a82b51b46375c02282ef044608aa13ec07302b601c40c68de5009a0954a8e82bb1bb601d46ec82b51bae088c13e8720845724b445d822b12390ede3af87ab04a509f607f84fb00e201cc03a8dd90b5e1cb439885a51baa379c3c7827d0bf6535c45a88a711663ca445b427d80e201cc03a8dd901c2037c35888af1bd508ae18c849309161c0ca6b82850e2e1ebc440888b0e6e20a43a4811f030e07542b3418d84aa056c0b58073009a048c09e803f095e3fbc0c68fa129d203d40ad825500e612bc7f7804d11ca08ac15d8fc28457228c0ad807304aa12bc03a8fb71fde048c01f804d00ce0c6497f874f056a49047d6822326d20a14382848d0c021c5c3998883023e047443a418d80e601d47db82b50b5e3eb411182bb1f8603dc18c87210cda17b431e84eb0bf63b04142929b24f905ae0398df1095a12bc7ee415b84aa01dc0c6815b095a12bc0b5827d1f0e169c115911c84fb013412a815b095a12bc0c6816b22ea01d4870812302f6019c1db8f2482d716b4091815b02f6228c12a84ad007e063408c804d00ea019c2d1816b01ea08ac87183b708620eea115c12302b605ec793825482d701d40339077209241e40ef85070abe0aec722905682cb12ac746415b82460954026818d045604f40bc80e100e200ac2aa854504fa1b0c2d38165095613ec73b81df0abe4bc40ad866708a6135c73941658b4e01c47468e7503be141c2af844d02b705940b5807125e219b415d86710cea27940ad863d123a17ec1a594d884fb01d403885230b5a16ac2d18e0f087e38047018db70e9908ae472818d04aa048c09e807700ea233ca70855f0ac6155438b86f10dea220431991a70cee12ca0c6c12308e208ac0c6817911ca55540c680f5024600fc2ff817911ca228c238811904aa019c46794e10916158c38b8883108e01fc31b874f11ae1ccc2de85de831b01342ff812304aa08ac30283e508e206346e084b8831b048c12a804d045617fc30283e500ea09f427382bb119e168c2af904f20ba3b6407b818c8c0b01342ff822b04aa048c2d682b50c0a05ec451803f023201d42d388cf0916157c87990bd28c21d3c97f82bb225918162d6822b08e2095403884b9102222242d38e8d0abe28421f2c07500e2019c0bd8e011c1a139c15d8da51c060114a2b83e48bff08ac09186050bfe05ec3a647538b06135a3a6c0711d1e16b47084605824605e42ffc8e504aa01dc03a88cf29c2157c2b1862d0cee1c5c44091a709671c9447544558e9a1c92115c123045605e445180fd03a20954257804d00ea01c42e084b31b7638d42708e8908aa39542ff804b055a388a22ac179063211522ffc25508a601c425780751c6a048c0bc81d101fa228c08c804d1caa0ab471194610f3e22b22e0c0451b7d12ce091822b02f2013447288a301fa074412a84fb095e046403388cf0926122c2af85630ab61c5c440888d0ff60ad4259804b0b8217fca3088a50f3e0c94215820c8bff01d403888b88b83074403a80712a6236a471984eb0b4a1c82259c07500e2385415d86051c320c64aae422b84560954257804d024601c425985af0b4e17fc2e08dba8bff13ec03a8071056a1c8433684eb09be17b415d863d1b5236e46d38dad1b6a17ec0ef822301fe0c64049888e896712bc038951b0966012c3a944b380e212bc6d284e11c16114c275951b0a4604648f584b28ac31ebc14144b3812601c403a8e010576380c18c93e700e201d470080670c7a17ec15a88651bfd08ae12a84fb095e148c0918119009a037c0388029013a0114079822b0966546c27886750cce0b9415d8e03056a17fa259c5a701e6027404684fb095e148c06f807500e2019c01484f10cea199c17284b31c6a3a24723950b08a60c7c2b081df254112ce046807500e2019c15a82bb0bfe38a47298e4f1c723ccc0ef8453096517fe038806712b617fc51d43e587ca1d4a115c255095e08ac45f951a845722fc12a804d095e027426f822b0e410f96111831924fa25fc3af815f07c908ae03887310b4a1cb415d8e0f056a0c4c701855f045522fe2d7944c91730aec714445581fa074408c806708aa22b60d9820691571d1438e48a581fa074427d8455249e08341dc842a90cb088c9ba47c1a4560a123bbc57f03491d4e15a8dfe8d9f074407d92528c9f0fdc22444b38ac24a8222dc2d10f82518a22ac7a30f3e1e0440a848f02d1059603a807102ca38b221fc071057638420c6d2ff0ea21d7401f80a302324bfc3a7877d26f61d443ae803f00ce063405082eb035e10fc15a8fff20de0fdc82a443fa07e40ec1fb8ff28777))) (q (ReplayFast.packedGroup 6 0x49841fd5317805208f416f80e8a53b4a7493c5311894218b2986c097005e439a97fc111242d4b9637f87050e0232c2970c5cd04ba17da963c19923bd4aee0a58554a57316fc33c8644a55318bc31482930d5d4a7606f82e4a537111c1568448a527079c0e2528f87fa0ffc04c9260a4fb025c04c83fea4f3498401c926f8332439a8a2c349228949861c883930071496e382870318d53d567aa84f2a49b0d24215523f86560b927bac66b1ee948d633d9538a44b16fc345940328a5487e38982950b8e18dc31551498a761bac8a4520f86f24a3a8f6d4f30e4d474e9cd886aa38719ec441888110b2469c32385712a71460e33d86b8a2ff163ca9c5177a86a48128b9c6810d7145c6317862b22db1474250515f81c607d48fc45c58cf61c2c90287e5110622244408411082621643a391a70c8e190c35d86b927ee171407f845aa2a3163c3925149a40e15528a2c7c70fee10ac219840503ee0fec0e582cd013a0bca89fc67b0c861b8c393442f86921f1c3fb919705ee0b3404e83fb039610140fb842ea27b124c6dc513b84921bfc88e5137873644b63eb882aa24f1bfc3828cb6a24b0d241249326a2433d5c1d0511da40a46cc44186e92a55445e02c80ba9d1b45cc8c184ad1d19441e5cc947714c144166519477158944061248bd28fb3051410087d8a1fb3274671840b1af543e638985d30df543ce02c90ed820a02ea86ec6f50de24372875c0b5090613d2873c40107fa0cd417250e382c609247d350dd852e18ca863c471208142f611f91b2a1731bdc1fd50af8cda4f9a84cc4710aa9424e33593e68c6b19ac2e386350be1421e2df9022a103220c38e507d9fc250e283cc71320ef0a541f350758dca3b02839c28f0ba608f2838c47120db04f42aa5069a8f60e82832c38b08420fea831c0fb2a6141763898604a0b31514031905780be1552828c68b1f0a489ca2947458e8a1c62827c42507f5412e33b833f0db941261c58402a087102c9935041a87652b27e0c33f1f8140fe1248b98a0771a2c3838724a0630de4aaf4f7f852a3dfa816cb9f179e058c533502b85ca0fea814c10301753da60d28f6907fd408e24990230e3520fe41f8880a04722244278606a01716dc38091b28e1f0de438787729fff16fc3458e3e9fe710149064fe985ee06d42194fe1a8f20e827efd4f31e213f561c58fd18e260f8a7e7c2491ebf3d7c8d04fc38a6616ca7e0c1f708653efe633868b18b13ede29986d69f6b0dc49724f7d9efa307a7d9c6770db93eb61248fab86f20e6a7d4c46b29751b6e5fc8f8517d517ce31a85f30c5a0a6c36d4fa184920e827c2c5bf0d16190a7bfc713116d3df63458c168fb3102c3ec4f7b867e0c3a7bcc70319b13dd631d85f08be7171c31a85f29ee315340d185829edf07dc0c14f6b8716503a769ced318c1118e23188a09ce3319c62c8e7118593da60d2934c9ecf0e2c21183fa9ec30fec0f681a49ebf0de4949413988d604e48e584d69cbb397438d4f5b8332072273acd731b3235646ce8d331cea364a7abd20f0e393d5626b850d09e93d4e07284249ea308047954f4189064f0a79ec3ed07b93cde42d884329593cce09581569e5b01344ea498d809a2632795c40b28613ca602689c69e4f039c26b4e758d0239d2792c68b1ac53c66a9a833f0a4622ca78bc33f08653c4e1b283129e231c2c20587269e1306540e3446d88da135a77fc5bf0e02557a77ec46d08be17c2775c70127425272770c6810fc93b5e0f5813103493b4e2058c069d834a4c38e47d98fb247f275ec5190d5d3a4642d88850e393a1e42c8e7f90d21ae26f2c3611bc939d62c78e749cfb1c1c34087249ceb124c8c44e738d025252738c68b2929398e33d868b1a55397e33d868b18ad397631888829ca71fec2154e4f88664a6438c4e438b1e3f4271fc4930c0d38ee33d84549c73481438b870318791d363a68d309c53469c7034e198c6e17ca70bc67b0fc9385603184f49c1f191c33d8e0b90aa22743934e09890a09d42fb4e078d02514a701c1e301d1380631d85f29bff226c3924df18d0211526f5c04d1275379e37f91b29bcb09a41894ddd809a23d26edd39f0c8d37666e6862c9baf0d8c1894dd198ae1a2c6324dcd866e1aba6e5c6ff0e0a30326e1d205234230326e0c0f9261936fe33393e49b77076491f45c181de17026dcc7071edd36de07c94da9b6b113ca654db381e24a726d7c06d28b136b60ef91d28e8703e43a144578a46115a361c0950d8536a6334843e9b4f011c93e4da583b6530a6d1c0f3014128ee1979450934314f44d04a1181e6496a43dc0fd10f521e6280887890df01bc43745ed89f217b24f4c1ef0eed09f6082827c8ab301142ac49e583ca05c24c8c13129a125fe205920290a703b4429495b870a0fea49ec66527a524760468091120623bc45c88fc91f3016c13c48d78c061cd2469c19d0b09233e0ce85830df21002463c33701d1231619f8448917f092417a48bb833a1aa245cd3a304924ebc42f48b787160f7a45ac5c90cca17ca459c6c128661c72457c0f70e69229e9198080914b0e141fe48a38a320cdc32a86ac8e6b4e3439a46df844e1b7a432c70d0e061c246cb47ab8e26129222bc4af08ad1e3e3a68d2f0cf234d23a6c6810cf634a217cc40105f2477a361c0710202470a355c223064a0a0a354c5450b05) (q (ReplayFast.packedGroup 6 0x37e421086db03960144ac480b5015e16342d091a923960dd428f90dd0c7a20b414683e2905b101441683c70d7e0b1411f940d28de547c42295571ab91b6e01586f10dea151c2a285510aea06546fc842124de05c42a7840503ee16b42d381bd09de476475e8f3b07c60a5473a85450a9e13bc25d855100561afc37883e31f2a425c21687f510b2429414a86db04923efa7cac295288e503279dc4211d7a476425d8405105a0f1c35f8633288e2fe46338249281937e61f8842501a6039c197833d06721284319863d1f4d15d6937840521ce10048f981c50392008416f82cd046a0dd404481f70426169c04e842502e20ed41f1882d0d7e427c8539097085a1fd442c93970aea15c480e8df9201e3cec7ca831d01ee05ec9b450a7a8de21343fd87cb085a0bd45d7482d97e235cc62f8cfb1b3a356456b82490b1e20b284fd4cd10b6217c42187fb28de10b484bcc1d04922eba76ec45d094936ce848909f1dba425c8538227009236ca871cbf118be32d46ac90e315ad42962dc86428b8b1be4a3985c4a07b154c0e084ee9f4f0b24a2182c29c37386c7d39091213e4294458903c80570e140a983ad07de00aaaabc7092ad5547e33d946f24e61caaa23d05117d6354ca908d94a81b2fe46cf94471a051afe35f8d7a80570e140a983b123be06541d6926f261a547caab802b2819555e12d9556ab3f31745f78fcf196547c62c791f0ab3356647e78c45118a3122acec731043652e620c94b8ab372f5c4628bdaab33326c64f88c59c2e505c20288c4ab2f30645d58fcf18e5565660d8e3b183d55c6ab88c42ab275004a6655919d821ba46de558b97e6562c6ad87030e890eaeaa383aaab1f102c215556199ca337c670867b0fca481420288832ac20fea8f8c53d23e15636ac481c6ab17366c1a48cfcab131c8427485b2ab0f338c5ec8c9d1aee43f48925585833a138c2c354cb8b1e532aac1c5230d8138fe33c8e3eab034a7c2964e7f97ea092463146ed908e39fa2b7c2490e163eb4a6883790fbe15bc37653d3869219ec9e986baaacb06548af54af8e1255943924a07a95e0bda35fcce317b235046bb83490e1219ecac08c4704921afc393840507f60b3450394ccab0335043848bd919c649bcac0840521fa0ff41fd8195046a05c41f583dcab0319ec1a491ecaaff1c243858c92a4ff145c93f53d58e16163c29e81632aca4f0a9e9c67b27aa15c49e955218cf61c242c7872527aa2264a6d86bb10b25482a23d44728dd55f620584631e2155ee40b881eaaf310842119572a9e716e4124837929e555de06a85a0aaeb06741fe841b083a55ce986819d21ce47cc01480e90992167446954698a6a14c407445c5a8d215522bbc5b9206238ec2bb85c4aae332647e78bd4aadf0db40744bcf979e14f4aa146018ba21802a5bc40529b61ca2a2ad26f07f60ff411a8195296d20b6384853d080a0f1c1e587292ad6226c3ea87f3105a5152ab6c5472a9955ae41491a70a7a163c2b387292a070564a815569833a0ff2ab3c70902c625fcab2c89f0acd558e41287a6aac30b3442c94cc9b7b36f42f05075849241d48d9555f8b721c0c8d9555da81e43e493c548ba916220288ec249223923fe47f94388bcb210c1b983a1073604f437485e50aa9556e1bc9302aab3058c7cd540d84b609ac1f5940caaaf551caaad19f2a9b11ec2aa554784b609ac01c5543971640c45cf553f847e475aa9ec425067a0ce4316478d86f21c2c3c65363859a0fdc224833f26c60e6aa9cc66d09e9489e33d93c3244e1912a99d29f0a5154ae3fe875a9b7b212c6de552185d25332a8fc14f04d60ec279bcf37299946c68d8871c88b70c5c22d551d81fe1adca6bc31d0f990ef6a6b83bca0631c1481851b1a36251baa8dc375020a043c0e35519885a4a648d2551789764e5aa47c379291d545609e81caa90b52144334fdf881619ec7ef4837819620dc2cc5455885a0e840bc8566a4df00cc93746bf8b72226444e88470f8a21643a3943905ee190ca2a86bea263163c8984fc782c619ec7e354f9895615a2a79c773108a51baa74c0b503954b0604d92c0a9c3501c0b980330726439aa6dd27328dd536625d84ee8bcb11c42f25455813a11c425d9454a9a325fc8ff8faaa607092498151318cf60d248984e0b9c1653362dc8644a9970d24a7a47ad8d161eb2a61c67918b55196a3290e6a9770924a9382f5295f1f2c426547b899a4982271c4e3038d51a67a0847b24c1518e1bc94618492523aa2cc3492336515ea1a842aa8ab148c27754518fae1e2aa23c843085d51161ba82c4a877135c277483d8a323ea426b4019907a0062a1ac7470ff150ce09a8172a85f1014166895aa43312ec90c54178cf645daa0ac4bb08e213b2a09c883110221648d39224a81b0e149868039253a037c212895aa81319ec7884a21880228841fe54038e0e34229fbc3490d754f960ea9062a7ab21a44338859234e1c9439586e328054f4e434886710b2469c3239401227d4f0e33d870b0e494ebe8b9943324290b4611287390f7a0b422fac5c70be94e861bc83c0a727171ca06538d86921d129bbc47d0bed4c0e981839aa6eb19c401180b5090a3d529b0c5bf0d1619123d8c7b1082910c63858430a6a30de438283bea69f180ca6b515f81ae457a465c04d1195009604b8025251d4c9e03a82352633) (ReplayFast.packedGroup 6 0x5154202882d085a37ac0fb81cb038a02d41fb892da33e0a34a6a482d98265654608858f183d04e611d802b0d7e372c38b8885027215d662e8c19228a2e1209cc23b0056372c38b888310b2211c01486bf261a51bca56823f08e2155437a882d0e3e16ac2d784ed21d615d425d8139032a4e5c49693fe905b372c38b8883108e52b423885550a8e00a44168195135a02d46d981cb07f616b42128f2709dd26b641681950a8e1bd46e587171106211ca56847128de08fc2dc88591bd60fc4986919f125a0fec99382cd05be1924a3484bb09de02bc0288a34925b1484212833901ce4c5a35fc55102a208ec35f8a3f125a3ca44ff863d0aa2054479489ff096604f4890823f049226b45f98bef17ce1a048ac492d8b7228fc11d86bf1b7a08fc124892d1233013448c492d8aa205444ff84b30c7a26b48ac87ad125928fe11d86bf005215440a8802b1c7222048d38a3f1e5231746218c3718c227fc2c78e7d18a928fe11d802b0d7e38e4441884728de08fc2a881511bd627fc259863d135a456472f94c318c926b6014855102a24c3451f8195135a425c29a853128d202242108291058a4b6c1fd4a3f87fa0f2ca3246bf8052154c09e823b0056538435f957114563d5c1ce83a106f240fa515c3f118ba301c61b8c2914ee30645c28dcb0e2e14f40b1834911023f2c459882929f11afe11d802b07e200a40a8930d0b7228fc7218195135a425c29a80891c3637e4a348dbd047e28ac1fd82350d7d386e51f8e43047600ac1f88dcb1bd650fc11f8e1a9c8700a4416871f0b5615d270dc02902a24c340ca89ad212e14d42989469011228ac1fd823525b60b026fcc04d12ce3f3c48c4bed859a15ca014c19d11760ff4873840123e655942ce8029284128fe10981bb14411cfe35b873e925b2fdc33c8bec847742bc11d48ff8e0e354a272c3fb059a28fa11dc4e504763cb42e2423b89ca51cc11d83fd07f6067411a8db311fe515437887130aaa18f423d929d045e0b7c49681cb00a202bca22492d843246fca2248ff89ca08ec1fd83fd033a36cc01588ff125936ce0108023090602d417281cb01ce16b4a1d492d996a33ec6ce840b203923fe11d83fd033a00ac47f958707f60b3427285b9125a072c04e8a3f179a2fe45fa8b9d0b1e489a51fd30306f232f46499521197124b6015823b07fa06741f8892d07f608d42729473043246fc6d9855508f628fc94e4db387e208d48cf8a3f845e0b7c51ac375058123fe60e8c63171230ec6058c472996319a272c02b02a213941c88279071653841f8823b11fe06540ce89ad0e42425c2d184db146a561c6d98249215615c48544a359876302c53d8c471c86319a47fc38b07e205441c8827907fe47cc11a82e501121afe19582c08ae712ec32444e584760ff40ce892d029606540b883fb046a06ec986855102a200ac4d690970a6a14c42d1946901124b6c16f827909ca27fc31e82c489cb0fec11a83fd033a0fc48718e1b11fe1afc1248db2847708ec79684e50b89148606980d108491396015823b0722054413c8553080a0e2c80e83f129c23cb41fa83f323e6022421784e5038e1484ac4871f0b5613b451a80e32a363af451f95871b6609248008573215536ce5e68bf9173a390c5324a3f983a318c5c48c3b188e44c46334a3587e24ff4515c32f06720b0236dcbeb04923162290c3f32aca168407393fc89cb154c202901d07e21bdc37981a7042616b40e0903d27fa12ec8ec832f067a0ce43198db30db64144738824917d510be37c937128f6161a11dc02b09ca1c7c2d585a50b5e10bc11d89ad039601442108423117624b487580af286e28ac4ff8555096611ec27084a50a4128ae8758421117624b498684050de21bd42a7919f09da12ec8ec8ebd1e76437473a86db288e1afa4ffd30d2ab908ee45d840521ce10040e281c7006e08ec16685510aa6014437d90f90dfa0f2c3d584b31f2a39d2217c4e50b4a22ec2d785ab0e3e1014015901d0aea065421280d301ce0cbc19c89ff085d23fe60e8c631712311c9e98c66885f1c7c2d585af0b4a22ec2ba819500560fc4496926f261a43ac04489ad0aaa11c423d927914561bbc98b823f2872210c51a88ff06f231dc5ce842f197128d660e8c63085e2e22515d37d058127fe37886f50a8e37e24d6c553037e528a2bad0e71442071401b80e50aa6135c27644e5a4de4c3439085751e82139421184212ae639cc200892d28d2425c2aa847b289a13ac82e81cb096612942d38521276d24b651f8a3513fe28ac4d693d31259425e2a981bb037e16cc93184ee9ce710847a08405059a0fdc17291f328ca00dc87c80890dfa0f2c3d58e730aa613ac0e44e7389663e546cc8d9d1b2639cc6994f958db6382c33d868b1b291b6e6cf8d3b1b2e19e4a4a44e58e4215d47a0930d080a00ac79683f10db61bbc37e882d032a067421280d301ce0cbc19c80890b42407435f8f950aaa11ec27292790b664c5c0fb823f28de211442688290ff610b463b8a9f19ae47c46814f95827a06ec2d985231f2940765f88c5f196a36648928cfa9f2b3e547dfc23f05813e56a37884d108e1f7c43483a1183a318c8cd8b88905b28848af82132b191b6e01583f11e5a15d47a0926f261a51949be8195084a034c197833901120b022bad26f00561bc437a85470a8a15442ba819502e2))))) (q (q (q (ReplayFast.packedGroup 6 0x48829c1c5b9109621549c185e09d0f3a1c321547b80c61fbaa2ec073251e04c401c52558c06452a457c319115d47ee38591fb240504460f1809702224952a2ac0ff25a54af603492bca89718742515123831e448c04052e9821a01c40fa92e8a88f14042298498a88b04c44f4532383be4c8a6e6c6551b9950ee2e4865a9f7f0cfc7df543981ee020a9bec13d12513e8e202937c9e97173c98b4f3580e653dc7d18f4b02fa3cd27d1c17b02fe3e8aa1bc19d0df20ff2a0cc1190a82159aa06c72f274945d62569174a7ff163444a53fda3a61aea9f0c17b02f238429edc4191e794f5602193aca7a713ec6e053ada832020a9c3c55f10c14e0ea66823f059a0c329c0c6fb0aa20ec29bec07700ea01cc9b5c71321c61bdc1f353638e26537a9a4c33f08894c9e33989070bed4c5e33493ac8f6b088c3da86aa87cb1c1c1f2526f82f249ba83ac58d20e94c3605c9380a4531cc49144e098cea3822981c67127b51b0e0fa86c29b4f03c46d3529d8cce52a293fc12913c90a0603682808d3b024c34e524f80d6493a93cc1d3270d49be0e8908c9b6f12c4021808090c305f46db84af23a2218400a8005270538063358e00a4c70514908524b8662512a913c5c728f9481e07180e50d5d464604a809b09e545f604b809b0b0d45a69cc936b09d9457e1e586faa28b1bc4379813a804b025c04c80d701b24d3401251378b8e44c6389829522e144be2e5924aa25b1bdc37783e0a24f0a3411e51238f261d4247fc6ff11fd446e10d81caa1c71c4c3174f27890e3c9a5e7c03903324a3a432c865179d38161e886fa9b8f53f470295011b8d43762498d60a157120427a50a988fe151c2aa50a7812e026420047ef81361fba84fc1f507f9425e8e3862c9927066c6494da386560cc432d47f18092368a3f7c45f00711a6e34d87f10fdd423608c8168a0eb140c8be506987c64dcc1ef505d81a255da47fc86511fd414619e86b28327064c0e281e5027540fe38593e0a07b157ca2e501d899a13b2800c17107b93946728911b095a448a0cbc1970b053f763898f3b0df53f6601f80809f2b0f8c7bec1350df53d5e8c3950b23210e261c3838900713c9e23f8f269e770e341c780389e5337a42af8e829c8b01b47224f2782a639d6a5083b1070e00e2739cf7d183139c629e858f2415390e89791690852423271cc58d08a9386e05c84f09bf329c42c78a6e9bbf088c9164dc38fc6226a6dec12d025e1bea6d9c6ff2afd35561c783de8e57469c3954c938a9a160a5e7c7011aa928fe33482dd017209a41884a3588364d22515c6692371255eac993aa923709248344577a4fe13c22bac40b0fc908ee44c8847295904e69d3895a805300a4398821b297200a410d87310e421394a92823b005604e42ba9571224e1c5c44088290aee44745cc8bc923e229822bbcbf31f9e32da2bac5b912ae1bfc8d982492b3615d42dc90310a7a2f2c48d857692af255c83a8bce92af327c7e78bda827354946e58717110220a409c8dcb180e55c46308a7723e230da09cc7310436255cacd8b8b170e04e45be49579b96410438b888b0e922204414888310b21cc410d959912ae28ac61c8a7923e23022515c67b1c7615c48524957987a303453e8c2f0a7a058c2b385690b1a12b4ac49515030913962a29584847700a4272823a905b09242f287c705e117167ee8ddf095e3f62272c731043652e4a928f2d09ca0ddc21785c5027a20b46b98cb51b3a356456b870b23e244b41ce482d905a255ca308a2b17991396aba84e517e235cc65a8d9d1ab22b5c124870b06f244dc8f844e589ca20b24abc95717f11396a9284e5179a2fe4515cbf5173a4f5453244e5aa4a1cc410d824912ae55fc27285e5113628aca478c92945709242c795210e5232e4202837907fa4d8c1fd44e592ae55fc124855103960274ac484e50b1a52da4abd463197920b65ec9463193908ee014802b2a4a20b462f8b891876318c1c5823a905b549462f8957187629ec60585b90e2220b41bb842f188e14f443a882b23e2319a416cc631712317c11dd575188e54846334029a15e08ec014838b105a1c7444187d71bf20ddc90385c4905b00a411d802b0716370c44091a7110637aca7083770b8a154c2178a2b1b9616e443a882d146a14f461c8c3d28122ffa51acc4518925024600442f8df23d040ce842e945728acab849ff98e62a6c0b18cd2805342bc01449ad8e2624ce14a9556925b1bfc3818d5e8d7f1bfc3828cba8aeb2e445cd81398b1e38ea014c6bf047600a409c89ad0aea1c74440888d234e20a43fd892d2b2209245f98bef17aa2f245dd89ff0a7a163c202920b28aa1c4c5f3492d99a62eac67e8703223915d62dc8029261a15d438e8dbd110622044468249108e469c3fd94ad08e215543789455080a10b40fb81cb038a02d41fb892d0dfe385c3948bd70b1e2f2a496c249047e24cc49645758b72558438e8dbd110209248d38bb1175a15d45d149ad80521afc11d802b135a55c438e95972b3e22044468885234e1fec4ff914517e6102c5cc49ffab1610ac90983490b1e2f224d6c139047600a435f802b0b721c746de88831102092442391a7295a11c42aa853b2062550c5cd8b93172215d62c7923482731afc11d802b027238e444285751c7222343fd8883108e00a4986946f295a08fc23885550de2) (ReplayFast.packedGroup 6 0x1302a7dceb3054a3a8aa60c2a71d490a2e15d8ea48027077403583b9298249a4940928500260a2aa60c00d001e53ea8eac6b701fe0c5419c83351d3e3a84b108e9d1c4e4754b1b478385161e0ca605649ac8a08327bec1331ef9591e21a931cac8b05f4974542b862e50aab14c55f25d1185e30b8eb2a37b13f48de532583ea195499243518d6e0d42b0acea5053a3a72a22d4451d39517ea2f96152c523ab2365c5fb0d621b2c759564380e2042c07456418b463abab0cc1d306362052b04c091064249a2ae6c3c52b8713ec27c84ff1d563ab475a882f2731516e23291b4a8231184a0851b7ac2e3aca0b7c223063213ec03780ff01aa147c28c8eb11d5a024c0b78e9b03aa205440e95cd095608ac754416f812613ec0379639236e2034933922b24d20a0c0ef81db076a3a5c0b78e98a36f46dc75952d3ac7201bc75180ff0082020c3a7924125a63a7c18c82232c560a0c75a83b50a3e14647588ead28b6077c0ed96191d2d4b4eb1c8ea301fe01040418759104a1d3c40284f725a617eca2a8eb50a3e14647588ead0126511c2af8e972b8626441ea8e991d4e0764b0452d389ee03fc9618ead0a324b4c75a54b182120f146d09639008258fa974c1771d2d48b628392e91d6146de2298501288e126c8db8eb50c060aac74f51b7ac8248b474b81e5236d48b62af85a71d6146de0848171132205d4a58801f1d320ed4198833d066e0cec8db8ea31d4e3a8474f8eaf01fe089c916564181ca147c758855f1d2e05c48dfc01f237d58fe07c8082ac7b3a8cb1dc2b91d4958e625784ab1b424c2c754563785d20d42b1ac3cd1d4911ae28b846aac670f1c7525631a38e3aaa71ec0911c7958be2d18eb0ac4358acb10562d802e056ab15c0ff064e12bc46b52e98a0213ec7568eaf01364ba2b14c4d91d51589e048808f1d4258961fb8e98ac470c64036888f0ede1f34110822710720b9c750869907ee18fc1f990e6ac433684a22c2b31d4948c6001800f246120be30a8eb2843320bc75381d903ba3a6474b8219288920be28b80bd018a1ffc82886b50c7e1954295882f1d415156751831d01fe12bc46b8e9f28aa587e14e8ea4a8ab3a8c25784fb01fe3a7402080830eb22094a2a561d85523a929bfc4fb0a123abc75a93450a6e4dfab0dc1cd02e95866a038e98ac2f0afc75256158c061134284849ea8db184ca36561396c616246b55611a42a20fcb06422d845a0b2ab07d1a1195158362db860aaa93552472d560b88ce1552b04c31b25794ad60eb92b4a9871a7ca614015802a1262b03c40103da0feab02c6f70ca61002b01c23f1b5158060869354abff0804abe54038e12500a73cc4af095639e2afec65509e157ee04d8099012e100c37c8586a44f19c491355f98ce212048c855f7847e38626f2c6731bc957d607f87baabe7054ca395593ab2625fa9a1c09501321c7c1885061a68619727e4d06102fa3f22af8c5012579521e2809486a697026404b934aaa9f19acaa755ef81360254277548381b6036404d80992905277e0d5820690df026404b89de900f21bc4038da48aef1204483930286af0bec197840103da03a2187c0b90cea1cc410d81c7061e06541ab94690aee48a2af6c4f509e211c425d8a26abd7579c16c9318abd311ec2d5901cabcf00e40d1928e8c9f13242ce8580861f193c18755e58132026c99a55e38b9a098498155df890254d4986850d2bbe11b4af0c2692605577e2409535017206742d681c6abbb0994186414386fa050c1ce52ed8a324bb2aedc4bb214957660849442abaf09ec16055d58b1a4f32114c22304520e6aae9c6e90735574616e93faab9f0c6414255cd89f614a2ae5c4fd1b8157260ee908cab8f03e46db55c594f6092456455c382ee00cc14c47b1864a0ee43d88288ab831c4c1f354dba9b64eaaadfc6692707173c32d457d867e4e0a235c46b0afa135aadecdbd007156ee23891489f2b0f7c1f181f11f2a05c2adcc2492b2156de31b85c7243719c490d524b8a3e492a84fc1ef213d26ce03489b29c1b03dc70655b586f60e72706c0fb01fe38324d9c06b00de37821a7c0f7062e089402082e9069e26cc127505b81f203d482d55b380d203dc18b80ca912710a418d8892ab6315144a355af8cf61912ad6c51f0d5d56ae27f9454ab531ebc3ae8da6ab4f19c42fc412f825604bc2c1536587d64d92ad2c53309d9568e34f9388ab4349cc56f48d78a12235aacfc0ed0105566e28784a6ab3318ec45a559787da0a5416155958dd615a2ac9d4f12931474e8e986c0876f011c17783b71b4d56361d4844a8d5f0cf4357558b8066055a0b4c12102d156266de81569f133e242578f828f4f1e9c41285288fa31f441a75239863648e2ac3c12902ad561601e8080aaff12ec2c0557783e605d2abac091011e3b1a3ddc22505d21eeaab8c1791d494886048831705d24882ab5c1f30b4155860ba817301a2557600f8088aa870044a90c017111d547e5658ad928771994a1d4e198b8e3862a8dc06b00da0f0aa8ac0510581542e337830caa0328d44ad92db088953f60318278a9f316349de54f782a64822a70c7010d161c92a48c6b92922177a9a4c7e5269245daa6fd3ab269310149a454cb852a1c4ca61c5cf0c5552de427889ca95313542c0548f87de09948e652739c0e49cc9ec43e987d24d92a3ec0ff09fa)) (q (ReplayFast.packedGroup 6 0x13dc250524383b23a5c013802d0ece4bac0898ea725ae0ee474f505187ee3a826ddc0350949369601a84a52676146c75881d91d2e13dc0ef850f1d5e4acc06085151d5a024c035876f245617ec759861d05123a7a42bd44b1d65131626280828f9f50e4262c00705050be61dc828283b30be40ec8eb5066e0cf4098925883b30be40ec8ea302620cbc195925883b3131475581d91d3e0be40738035052612a2262c1d91d3e46dc6d0806902623a6417c83391d4e0ccc750966101a6045c3b385091b76069c26284270852087c74d44c5acc21eecb0a4359acc2180ca98944483b300d4921966103b204c474c808f01820be407380350ece12847558603110e0ed40ba41d985f2039c06981311d3204d409980c1006a009c01680bd03b6073c0ec8eb11d363a9c9a291b714760ce475a8da11d463a7c2628eab11ae58ac2568eaf1d5213642c3956a85f304d4099803506b20be475584c58952473c759435f9d5a17ec9cc42f985f23ad401680270ece0d6407480eb256a3a9c2628e9f02623a6406086030a120d7c74d81cf10ad0d7e07591b7078a0d4eb1c88d71b410be609881350266414417c96050df50be61ac93130d621ad43b3813102664ad4753905126d23ab4016802701d203ac74c80c1022e0f642008425084e0d7c75183530f9e1e4c6d282f8a62704c4099813520a24da475685fb0c3e4c4c75553698caa1002828c359256a3a9c09a813320a251b47595313805a009c3b3835901d203ac95a8ea7098a3a7c0988e990182140442b81cf1d3646dc1e296390e6a368242bc08f110e0ed4989435986b24acc75791b71b4203d49b44359a56a3a9c1ac8ea50792586a1acc4f7098a3a7c03681311d32023c060801f01961dbc93487972456499c1ac8eb528aa14542868eab1d5e180cb1680d510ae5092a2ac1311d32023c06084f7098a3a7c03680cb0f2e0d6475a926924ce035408b801f1d5a3694758851b0a223aac7578603258650960448da086b3045c28f851906b14dee013802d0ece03ac95980e90a263aba992d521093d4ad6098840502660ff2921c4ff0a123abc8da8eaa898b58d426246218c42189c37d4617aca65152262c76702e9030618a84c51d6a00cc06092430c2e0a62921c0c12ca63a8c18d9632898b595406044c38cce4e221acceb1063f369475640c3895e597a060c315004e00b401987671d3e0c9c18c831f1d6a3a8c75080c101d2030c17283592815030e74f831f1d420c9475383f701820c9c75a876701860be675880c9a64a15342d040c39d3e0c7c75083271d6a1954756863f064a3a9c1fb8e990192045c2bc8da50f36206c26140c19d3e0c9c75a85191d5a147475584530a3e3ac4013831f1d420c6475183251d4e032406180c1022e00d400f802d24c20fdc74c85791b4a1e543cd881b098a18fc17c8e9d04461ce4020963aa37b1d64412887c9c8b07548de4e05808637023c1c3270abe180c3c1486389fe14242828eaf1d563ab404d8862871f0e3c09a8e0490e70afc75946dfa4561b7a3b3d65f0ece391475788731d56039425888a7a71e3aa23b3ce451d5e1d9c27c8ead10e658c23b3c7671b42391475792b32486229cb0e8e9f039a0344a218e9d2a6258f2453c8731d5603940498ead08ca12823b3d4251d36391475792b32c3a3a7c3b3808f0006003474c81eb03da3a5c753817d114e4dea3b3d4251d36391475792b32486587474f81cd0ece0c9475381f103da598c74b8e99010a1d540d692b4a84b391475792b32486587474f81cd236e078c0f38da11d323a9c04783250ecd4ace07c965ea48717ec4398eab1c8a03942549399284921ce7228eaf10e63a5c0f28e9b01fa13ec0f58e99011e0734b0e8e9f00da07c47538325102a207492192b31b41490eb0e8e9f00da391475788731d2e079474d80fd09f607ac74c808f039a07c4753832524d24a1492183b52ac1506e255933e90e7391475784fb2c3a3a7c03681cd10e63a6c07e965d0abe3ac40fa81ef1d4e3a64a0d83250772023c934924f250a05f46d09243ac3a3a7c06894432485599675982bf2ae159767228eaf10e63a6c27d80fd10c2597a439ce451d5e13ecb0e8e9f236e078c0f481e71b423a647588ea701f2157c439563bac763682722ce451d65596628396591d55490e3558e9c9c8b3914b0b8da09c8b587474f806d039a3acc9218ea703ce07b40fa96631d363a6475880f5011e391475596591d4a0aec2ff8ea31d520c640219244acb3142c2818eb52cb23ab2722d2431d4e07b474c808f03ce3a6c07a81f51d6207c474b941b2cc63accb0e8e9f039a141c2af84511c8a47447518755255659a2b2cc4650ac5490e9218e9703ca3a6c07a81eb1d32023c0f98eb12c3a3a7c1928eb300da07340728ea52cb23aac28380cb0f4a0aec75184292cb9490e921817d26d316b474d5243ac3a3a7c1dc83251d66599c9218e9b01ea22c49b49664acd30ac474e56678f0a48acb0e8e9f07723acc0e695510d5603dcb32ce9d05623a8ab31c1e703e23a6c0be8e96acc303dcb2fd1b71b41490e0f281e31d2e490c74c5633ac663a9ab2ec1ad0415596e1548e9eacb34e3cb0584a0acaf14242828eab238e3ab224ec55f09395876b0e8eb2acab0c74a7d565385423a92b28d64d24b9593e07c92bc82ef07c40bb564d80825852b25c4f9089e) (q (ReplayFast.packedGroup 6 0x3a9c19783351d463a848ea8e271d5e1edc407945e8657039c144832d1d3e0c7c7588da51d56076474b8117017a4accb308eaf1d46490c198832b02da3ad475087850c061b7a1acc289065a3a7c0ec8e970182045c19e83371d4e3a840ee83b925c50a2618f8eb106b2076474b831f1d6214441968e9f1b4a3aac4038ea705120cbc19a833d1d463a8475a8091044e4d3a144c50d03b23a5c1448163100e3a9c6d28eab00d6030493492830c2e0cb474f80c91d32030471e90508c2f124c042965e8513201c75381d91d2e0c7c75880c1022e009c01682890c2e3ad424f851f0b46169c9a2924f0fd23a6c365957110e60452403cda51d56076474b832d1d3e01ac06083b90c2e3ad424f926925064a143f484931d661aac26287711d391fa6060832d110e3a7a3b8c2b71b41185e144832d1d3e369475580c10c06221c286c31f1d62032474c8027005a1d9c0498ead0a2e15fc82e80e885130c7c75880c91d321d9c073828901263ab4199c57f0b410a261968e9f03b23a5c03580c124d24a141448eb5066e488c75042899b4a3aac060860305110cb618f8eb10a1a0ccc750833b1d6a0244060832d1d4659840ec8e9700d60ce475381dd0ee2206c30b80e70ece168230bc0c91d323694755856d0afe21e4756450d863e3ac40648e99004e00b43b3850d1d6a147c07481a320b9143628694c11b42369430b8eaa8a2307446dd450d863e143225ec027005a1d9c07592b301d21444757431f863e10d6b0e8e9e863f10d474d831f1d46369475588071d6a180c0ec8e9701823a943f480f509791fa60ef855f02b510d64038eb5063e3a8c0648e991b4a3aac0ec8e97022e066421a832f1d4e0ee495f87e9264510d618f8ea3021e369475588071d6a180c0ec8e970ece40f46d683b91d4e3a9421a821ea07b369475588071d6a180c0ec8e9703be157c060815a900f0c7c75181d91d2e077c6d28eab0abe032474c80c1022e1d9c198937b093e4a0440383b91d363a9c21d810f0332087a24fc0c91d3200d424f4807863e3a8c198937b03b23a5c0ef8da51d56157c060811724a605f4ab884bd8572368218fd65f2cc2076474b81df1b4a3aac2af80c91d32030401a815b0c063ad4759831f093f02440498ea11d5a146432a81a309ad0c7e0ec8e970182077c7528da51d56157c0648e99026e045c929928102fa0ed41dc8e9b1d4e10dc25e415ba72a550c24f40c99b4a3aac0ec8e9700d6030404781d72c3a3a7c81e8ea3019259842fd815b1d62157c2838771101e4c920add22d1d4e00b481e8ea3004e598418f80c902b63ad4b0e81d9031645146d28eab006a007c403850109f63ab4757937f0c5e1b246e692b4900f00b481e8ea3100e009c3b39661063e03a40ec8e9703ae023c03580c1022e4a843c981910ada4172916d03d1d46587474f81d91d2e0ee492c503d82b63ad4b0e8e9f03b23a5c0eb808f1b4a3aac0608117004e00b43b3833126f60c7c0749643021e044c6d08e9b1d5e05f427d8ea5207a493c75883b50772591c753431f82b63ad40ec8e9703ae023c6d28eab00d6030427b85190a3e144c3b88ead1d623abc407831e8193056c75a81d91d2e075c0478da51d5601ac0608ea32cc24b5c3b8880f0192146428f85131d5a3ac4757831f88a6157c06184988193062c01a801f004e00b495a81d91d2e1d9c0c5815b1d6a3a8c403922d2c3a3a7c1dc8ea701923ac4016802701d259840eb80c1011e01ac96b92a10f26045ca628655063d0326016802701d200d400f94c524c2032420052d79d46201c0ad8eb5031636947558035003e009c016876709ee14040748ead298a195495ad261080148b675188072c3a3a7c6d28eab03b23a5c013802d0ece496475392b509ee13ec91680e9078a368442e8e9aa56b3a8c92c8ea72cc2056c75a81d91d2e075c0478da51d56030408b8027005a4a042af8eb1268a1ffca6285a30cc6169c08a85a52c2e1b8292cc8072cc2587474f92591b4a3aac0ec8e97004e00b43b384f709f603a4757810d078a36844588e9a900f59840ad8eb52c3a3a7c0ec8e971b4a3aac19e8ea7077249643c1c50709f61436b208eb082b7587474f81d91d2e075c6d28eab0182180c284815b0a1a3a8cb3092d707724ad4753450d82b63694755961d1d3e076474b832b065e3a84753822707721e0c96b8eb106b34accb20415b9b4a3aacb0e8e9f0c06076474b8117004e00b43b3815b01d64acc0748eaf0a22143475888071d59056e6d28eab0a12587474f860303b23a5c0eb808f00d603043b787712456203c96b92eb1d460d640ad8da1002e001c24f816324894bae0ec8e972c3a3a7c7528da51d5614240eb80c1011e01ac3b7922b0c060ab4a678e9ca5af3694755850903b23a5c0eb80c1011e587474f8603110d36b66d28eab03b23a5c08b8027005a1d9c07592b301d23abc288850d1d6236b475652599b4a3aac0ec8e97011e075c08b80c12502157c758806b24f236ee2d38e9a9b4b36ec6d28e9f0c3a3aca6d2c1d91d2e00d46d281df26563ac26d2c1d91d2e36941dc8ea7018236ec2fd9259256a0ed43b38ea525ae3a8c21a8424a5af4b5c28e933aa5af0304b3092591b7617ec71e8ea103b23a5c6d283b91d4e3ad496b9623011e589296bceb5006a1adc8da8eaea56b0cbc19a8ea31d42598471e5259806a) (ReplayFast.packedGroup 6 0x4cae68013236e01fc0618115010a3ab43c19630810b140cb17407f810a004c063815b1d2e030c07580d3236e36843b38113021e218c7578e9b1d6a13f403f817d1d623a7c75296472aa23a9a042c013076a021474f95c302b63a5c06191b71b423abc1e281131d36217475140858f063aac03f8eaf25a23aca03fc7831d5613f427f8eb11d6a1894a02401380fe3a7c009815b1d2e030c8db8da1010a05f47528e9b078e509a042c0c1010a1d3c3dc815b1d2e075c74c801300fe3a7cb1380c91d460fdc7509615044a50aa060c01300fe3a7cb1380c301d646dcb288da080ff46dc6d082891d3a088c06180eb002601fc3a79241050603043dc82271d4650ac750828502b63a5cb1383f70502075c74c40c185123a74111807f0e9e49041418013018603ac8db8da100d2057cb13881480ff0a2474e91b71b4201040ad8e97018603ac06a807f02fa3a6c1e2849f06a6030475442899d4a0ad475940858186056c74b81d11d360f140ef8eb101d646dc6d08db7010a3aa4b1c93791d55089e00996270193056c74b80c3021e3a6c0e881131d5e03ac06a91b71b4201a440a92450e9e010c0428ea9095e03069c78eaa8027056c74b80c301d646dc6d08ea703ba004c751810f1d3605f406494fb0027030c07591b71b4201a40ad8e971d4e07740609269250a20543a7822701aa0cb475480131d3e0ee4aa888870f9e0cac2fd807b06a6128c7554013a36e3684b26822702b63a5c75381dd236e368403480c301d6030440a874f065a3aa40098767248a591474d8ea5053a0a2474e432da36e3684021832c8183089c753815b1d2e030c06780130122024c001800f1d423ab40608e9d045e51ec754832d0e9e490417c961f1d3d0cb606180eb236e36840098767093e01fc1e2832c8183024c756822702b63a5c75380c301823a6cb0e8e9f07721aac920874f296258c2060d1b71b42056c74b81dd018603ac009876702fa10a495580c10ea9089e11384348513030c06a828886bf059c91992aa8657030c07591b71b4201a475783c502263a6c93c8ea2851352c442b8eaa844f056c74b8ea703ba030c07591b71b4255441da815b1d2e3a9c0ee80c301d603548db8da102fa3a6c1e2810f1d46089c754938f1d5612bc25e8003001e4d9ca1c42278086127c25892bd0e9e003c0ecd2410505030e0618eab044e076428d832b1d6107660618eab03b2587474f822702b63a5c0ee8ea70ece075c74c809700ee077c75893451d6a3acc1448eaf0d6e508475083192cc20d7c3ab87d32c6e3a9415a8e9c86bf0a2475780c31d5646dc6d0849f114d0d664108528844f0a24757822701863aac0ec961d1d3e0c648db8da12cc20d64754804309624af4918809306bd0d660618eab08ba030c75584a105123abc11380c31d560764b0e8e9f2cc2147428a8eb51d5a1adc04984a50bf60d64b118ea6893f010c258963e86b3089c0ec961d1d3e0c64b3080130ece127c4434227acae3ad40618eab105e51220afc3b500261d9c0af92e88187030c1448eae818712240ec961d1d3e0c648db8da12cc21d9cb1580c3095e13ec75a87350bf63acc1138ea101320cdc07480731d2e0d6445484bd80d2205493492bd0ed61d3c9428007010a058c141435983ba12f47534227ac3a3a7c8db8da103b20c6427d9661095e1cd475985fb2c563ad424480c300260d64753833d044e12f474b935d012e3a640ed92a31d6112f60ef8eb10ffe0a2e36391f6844f587474f8227012213ec8db8da1095e076418c966100d2004c3b3881524d21dac3a79285010a0a0c0b1828a86b3587474f8227012213ec8db8da103b20c64b30806900261d9c1ac9269250a0a0c24fc3b905150d66009876703ba0a2a0ecc1d91d450d4e257963e865b591474d416f89f612ac96a40c39d563a7c0618e9d02de3ad4b15965e81870c6403792b309ee004c3b396211d6a146428f8ead1d62024c22980c306561dbc40a926924561d3c9338eb3093258a41da84c50ee10cae0ef815b1d2d05be18c833f0a323ab428f8eb10186024c95984f701ce1d9c0b78da100824b4c95e81d51d350c7e2e485f6851705c474b42899d4a3accb2d8eb303b23a8c75282bf056a368474e83190b5a3a6c2d18eb12cb2056c74b88b110fe589c753421988ba158a0ecc28b1d65056e009876702e10326aa88e9e81831e94b2440139b4a3aac3c180c91d32076474b80c1022e009c0168767063e3ac4144801302b63ad424f851f01d2086475783c525de043474d8ea31b4205f4367421980260c7c758815b1d6a127c25e82891b4a3aac0ec8e970182045c10c8e9b03a2218492996651b410866009815b1d6a127c18f8eb1097a0a241968e9f1b4a3aac0ec8e9700d60304013802d236e492cb1c8da11d461dac10c880d101e48ac3ac87cf02be021210ccda51d560cb474f9639005a009c0ad8eb5063e3ac49258ea3236e368445785fb03b23a5c060806b0512004c25e849f0ed61d9c28f80e9288e126475680170431056e009831f1d62009c0648e9906563a8c9778eaf1b4a3aac1968e9f0c0612f414481d91d2e03040ad81d11d3646dc1a9432b9b4a3aac1968e9f0c060c7c7588013097a0a240ec8e970182009c016815b03a23a6c8db938b1b4258ac757401385120cb474f8da51d56076474b80c106560d6475a86030026)))) (q (q (ReplayFast.packedGroup 6 0x3bc4ef416983ae05a2621c57f238930a619b8655274d142619385089833548c8a34c078dde1bdc70d4b8582a2052c3004b07868a1a1435d4a778cee487a4a7c33f2b051f8e3f183be9297058c439442f852e08f2187d4f10e51093e2da85de807700ec62f4181a9161c5a01dcc61240a00ec2c68455112a093c44687fb061e2c1c2c48c43080a060460c8433040229da0c0c03b0b3e16744a5894f03020d6cab7430f8076163422a8895215e31743408c55080a252c4a7842f248e3b4c60c8731061e4c240148c4c929b0e2c1f3899107f910be4a5819d085e0ff24a4d1c7254d22ce2e39302849f42bc62e868118aa493c60c833f080a0606398803b0b4e112201dc03b18c2317c37f8731183242bc62e8949129a43d46148181189a29dc90293af1166220c4448881111a0cfc1a48345069a211c3a387e10ff61ae4343927b25421ea45c2824f23c6223ca9885bd2365093e374837f2366177c23a824e970b317c6309205111a1fec93d8c55180e0a545c2873118321c7c4a4894d2542221c3ae92792462080458380a501720c4c15a8eeca4631c7c918527b8e62306463081fd081e10b293cc71f24b34c7c86a5231a63e16bc82650f5830231348578c5d1852149c292803b18be31843988c19240a2224446884f0ff648c492c86890d6e10ac62a8c61129a10142078ed308161c8c7bf8887052a43d415d90c8a4b342bc62e8c5f18c24814444884f246231543988c190fca493e2028ed3248f0a541c583fd248b2644ae052318dfe1a040b58c37895648c20c0d0af0076317c630871f18ba252c4a78181051209a462a868122ee1f9419f8405062602e405b8b070b12310caf495ea830342bc01d8c5f18c21cc460c8c5d170a0d249029177111a19dc34087fb18aa563c0c0403b807642bc62e8c6118be481444487470d820cfc9228c191296253ca5a8c372452086c2988a35089130de61b9245183252d401d90af18ba318462f920511121d1c360833f275e315453b8b070b12310c9de86a90a8a193c4c89247249e301c0b1944d089215540fb813d10e5493e14a8f3ca48f252c4a78a34a48b00ec39090af18ba318462f86ff0e3622243a3867523362e120c0d21f180d00ee29190af18ba31842d981f718be481444687fb0076086c0c0403b8a46318462f90af18ba481444687fb0b6607dc01d8181983212dc8d78b8480772c1c2c48c430a8a4ef401d813d289a155201dd0af18ba148c61494b50b6608544a5894f160e317c6308c370e12162462185450c9e03a418a93bd238e1aa44c8818b240a222c3a488811052220c3ce88470a4e14940fb8a77129225340dc944d013a155427a9277025e19d43388157170a313401d92450bbe178425884730486490c0c052458a461b9c2dd85bd248615a425585c4a48705840ae923ca467151c3e7954c9f871cb47e152318b6e181a916c33923320fea900d2011b2a1a2c6cc52018cf61a046c94fc99b2e367c33c8d9c9cb33f2472c45098a12180c92351ff8b7e1a2c304412383aa048a8fbc5b71cfa52dc6dc46ed8cf61bb4a5651f58cbe196419b86b0a3ab521435c47838d021e0a8dbc1631c4d4516171823c9fc33f849ec50fba08e3ec40be8e2a86730ce414c50c7867242860f68424a13b16245da5051a4020efa18fc665063d40f627d852a873f09241cf4f258492211c3eb95d30bc11b8e2da86e32902196a789c50d0dea251a772c06b00d2061a75ac4bb27793ace8c693329d630db42254eaf83ea071c28f819d0b413ab60268f2d0fca276a430c4fb10c13aae0e882068bb31f3c2ec91f50042055a262c5c90a1a19c418f929d045e016c17f84c49d531c0493d48078a2e201a753c46909411b5606986d49d4b19eca664ea38a0650a2750c35309f6543274fc1c700b2071274ec05f00b6072274dc093290d3a669e082730e6939d61398e749d2f04ac0d24e3d8256078c0d24e27828a060ca2891fc9c3711a42524dbb87de54426dbc72d274936b632f84e1062136962cf81969b43199ca9b4a07940e17826a1c66905ba0c421cfc8470fae0e7c2f047e99ad63c946b2414f829e1fa2458c66f04ce3c4a457c54722611a8e7d591ff1e211a8635186a0914f120c2aa487984024ee2439c71d03061d24445486386ca19bc42bc5330dc120be37f87031a85206ea2b86ba901b09949b2480788be135a3f4c27127dd1f3e01a802302ad057e0af8f011dca0ba477d47b796e60514631479b8e624f3a3c2c5cf0b9218f23c1c5b729211dc62a286ff218e15523b5c37924c51d9e980839a8eaf19e435c43998dd216d424093030732155239ac6730bed1b7e33b943a8d9f03ec3e646cd88e212ec98646cb8cd256fc1868677292d1b1e33482dd0cbd10e61e584390849189694e847b0c2f00e42eb82e30a1914460aa905927dd1436268935a898b02ec069810723d20b92251d555007110d638f83c589da13cc198c10701750cb605a848309e50cae33a8e1a85db1bdc37783de851319cc1348e18850313f40f08814844f0cf4a27400989fa03cc2bc818f0f361e5c40d8761097e0024050415f82be43ec17690a082bf0bbc175909c82b70cc43668374819303f49af40c780ba1fba061c4b30d62146432f4085812a0212060c0f5270d021605a8bce80ff132c2614013886a3a9400983191d460aec75940138186) (q (ReplayFast.packedGroup 6 0x36ec03b48d99e5a04f403b873111b248a42d988e503ee111446f804d1196539443948df883201da46cc8d9047e01dc39880270036237c0ab85a72b19239603b8027003651d246fc04d027a01dc0a985091bd60fb4946896691b301dc398807500e2009c00d82c107de01340ab821b0b66112420293ff13b51426398926c897b239446f88eb1dc223621d8c4bd0761083e0a985088413083c05e820893ab12b483f49cd80ee07dc10d8e2711e9271e33c93f6937f49043a79438824304844df449989f612624e2c03d1b8126fe2b6818e9377024c0478f92931b136c2c04077a15e01344e389c500ee3e6c02683eb12ce26344ea91a11102469c4e68f4913b5159e33889be8a134ed425ec6f90aa901de4e38f9b009a27144658deb13aa0fc4380871b1102469c03b814511ea12f437889db136e142485789cc8a13013473e858d0b1e4f2c4dd44bd809a2754380871b111a1fec44089b707163e8a03bcf9b009a271c4e283f113aa2634380871b11061f5c6f589db073a0df41bb86eb11161d244658e892b6a397444687fb110220a41da88a900ea01c403389b71f461bbc25e80771376163c8ff84550ace125c24a85090d2e058491e80411c6512f611f8701009a22a4033858d0b4a37c422a85670aca273434a869702c21254700898524d21ce44df824b123101de4c6804d138e27144ea87010e36276c445874911963a2445480dd019e01dc03a8027003622ec10f8ddd02ae3cd410085970b2a4ee40c18f471e7e062420684bc9f4701344ed898d119601d403983e72aae10144dd842d112a08042c688bb11e9271e4e38f2c9d5b09949da49c7809a26dc02689c71f46276a4e3c9c7009a263403a807313b63ab42ba9454938f013431c89cd234a22048d3867713b619eca2b89c70b1e173c6d089baa8af01344c6807500e622544bf9455880a259c1c595c09f4701d403b862d0cee01344c685750fca3e8c4b354518e0219e49fe544fa08256ec3b9544b86f21c149089445827a15daa15c0b90cea0c4aa13c0bd01013efe11f93ee9f3f169ca774f9b931a01d40398071009a3cb47cf84711f7e50aca148ddd1196080487d8f9b284e259c1dc9430a85737ac7df8f2d1b8f232c6e3813d009a01d4039807121f6538c4db870324220de44b383dd1faa10144e289db0c061f927dfcf9f08e23cb4026898d01ba033c0fb821f284e259ca148fbf1bd550a60a991358aaa1be41d64f9f931a3e7c89a81f71e5a509e039807507ba10140269519136d44d66e388cb0aa63f2e03980712a91371e03980711b8d3e7e02689671e5a263403980711f3e154c7e581f71b8f371c4654fcb9f7e54446f54fbf8e0a1c6c44187d700ea01c41bc839b1f7e393a7cfc04d12ce037c06e807500e6433c7e583b9084a44d26eacdd5095a3e7aa12c52323a5506e38293fca79f368437a93cca77f1be49c393af85c610028c2c2dd27ae0ffc37b838b03ea497c98b518196223f3c57e51758a8a468a844c3f90df525b6381870512d93fb684c85e69d07115c7479175230939e67e4916a88af115c73c8e829d13081472780f7031136c63388db08cfb19f429286b8818341d4744918f230242240608fec9c07025c701539f9e1a06c48354ecd811a024c766501f96ee2d5c2c78b4c9e03417c78081ab203d4e5666b8d030b1e338a64ac70319294a7e27c8529253e028a9c5d19f0aa93f5e7d28fd708523f129c3c54d0a9600e27fbc6f51fed4dfe38c888310b24ff417486448f771c0433c921526ba402c9fe88890f761d1c07f86b8a6f71b1c28c9316a6d30cfcb0151278b92449a29cc5390db94d9e72a86b71d1d3ca67948e929f334d9c0e781d71f314d9eaa58f8ca5630b74958535f89d6072a932c08f24c9235e07688d6a6bb48549cf92b89f7301ac0368fb8a6af01c402995bca36f2ecc52c8b8f16f646dc57344d389a64cea9a7d2611441457e79d915ea67716742c2520181220c5c9344fc9a4023f22999c091011a3bd296ed0f925ba511a370c72d0a661b84278810526254cae16e943aa64b0fac90453238df2151c2a495472769118e2318e068c571bcc37b862aa62713c412a84eca60302e433a8f54a24f09a439a42db85b6175c89352ef89a2130a975cea70c654ba642c95daa5c7175c11e5051a0a210b296bc589188949e693c8afaa5ab18e4a3f52d38866393c3fa86e529d94b46600858915f14ad604a830aa53310b494c9204a5672afc955c58914a1493e9278b0ca4f709641338038a4f31624609524f8b123122808c42d0fea1fdc3eb8885277d4016285831d03aa080c3e64ff7827618027c7c7012c211ede3db8ada9e9b3d349f08fa49bdf40447fb90051f1e21746f75231864a0c848604177826605da8ffc53d0b1e159264ac7050dfe32528fccdb30e2232f28f8d27d23f1277e0e789dea38b1c1c8ff42f9864a0be224ec507093946ce380960ca28f0244ad940298bb600a287cc5012a5d43d627d941a82b7044c0ad505b8cda5692769c0f720b538f6076958486d30da4a854dcd807a567a018c5191b9900960188024837706ec71e4e1b8cca4d5a630c6632b45317e046957498bb13fca8e4c558e06408a626c70923e1009600e802490cb1bfc43248c7871a43e22f9c66b0be5197e22e960a8bff471c2ff84f08a3b196432f851d118d08b611682c893bf) (ReplayFast.packedGroup 6 0x21640f38cc9181e44ec5d08cc5080a23ac1ff84bb059a0b749cb8cc6998b481444091a70fca381c9d58677198a3d2c66341e79102469c44188590fae0674012897f0b1a4f2c46788d30df20b3425d956914424e5c0f392931d3e04f400d91fd00753726902888108161f8444187d70e0a56443a291fd207e4a64126834d02f23722a34cc271e9600ea9ffc385276a08fc0a993b7004a25ac3829486829f0e140a793d7033238ca9dbd36312d6330c20593b71a264ffc45d53b792d64d8ca348d231986309420589c10e0a4edc90287e5112a1d1494c88810d0e1a042c990630fc24d42a34d36312d6330c20586df1a2622542c78d06a6c725ac3828d27199a5154441888d0fae1feca348c2f2b723d7c8fe936317813e7e7cf88baa8d30094a45496b9912321463f896b292251a45fe9205227622241388b8f290a19d4a4b857d003e02dc3128c82a8d331a4902888904e21d1c2889497171e4fdc33b86810cf651a2a4bc96b290a19d48d787e52bd21014930549198fe3214a488c888dbf1b7c45d5491a9222ff490295912276222411f8b8f0e8e50aca429496a9231bfc4b5948b870a054c9da823f290f50f423892970aa9521633b86810cf632047a58c8290af19b442b5481966e330c7a88aa2a8ff57cc94b547d83ee3f0a8fdc1630b1e47eaa3dc705168230bc908814515594f963a2868727c951d6398821b0891515e33b9456a8d3320c9778c80a8bf19ec2be5457998a4bbc66354558e3248143828c88a86f0d24ac753898d4a1a9c07446c580821b126eecddd271150d676b83e6a843545c9de54118976161a9eec33f1b514f6e10084b6a7ab0804aac4c7d8276229c01c42719622162463e425f8aaa0ec42a4854704e2097c01c4f0186923c029e0c35506c603a29dfcb3f2773162468d483d8df620f42a784eca76f34946128f5f18fd4e4606a80e5043d4e2e26d93bc929f253ca9a53879f5647f49b1c23f027a3f029afc47120634524818534f8ff63f02756c3851d593f069fa8fc128554d1614794d4a36346c401d42c3858e4d141614057858e0b0c02b934582160222992c153264922be37a88aea6470b0cb2182c6a5d71bd437c92eaa63315c46da529383da4a4a8cfc36d233d006e00d93bea5cf006c9c54e038036380a96dc01b270d3fde00d8ff6a52f006c991527b803649ea8afc01b22bd4a3e00d934e8a3b006c28e4b8580362e127dac01b1f6939d600d8e749d33006c74c460180361802350c01b0d41021600d8084a4af006c92b40c78036031a946c01b282149b600d947a844f006c11344a38036128a1abc01b06ad498600d95ea9fbb006c7ee524b8036579a8dbc01b2781467e00d92e6a31b006c98c411180360442870c01b2a0142e600d924a979f006c5e747ef80361fba51ac01b14690e2600d83889e4f006c793507f803651a279dc01b1e753f3e00d95469f97006c9304fa380364a3a302c01b0c093e6e00d94aa9f27006c96d4f7d8036508251dc01b14753cfe00d93909e7b006c9db4f3580364d12074c01b01d100e600d80389e5b006c8cf4eb385621b7271fc4b91b6e00a21f0c99107c138ce1af93169bd746bc44b80289bbb471c3194dc7803602e49fa9535261a04440e44bb5859a0cfca4d49dbab722ed24dbc7c91096465c2f082cd0b6a196a4b6c09d29b1259e33a80b9062115f63a3857d0d7524ee23d848307d114de00d894703464f34268866307ee3acc32e93450a6e02ac278491985ba42e436348f589021312312c01b0c4a120c94e48eba86e287246cc6f91439235e6d1810506e9232e46583f7128d232e33384d10a1a19742e787fe897b4f3437a84bc915315149ee46df82a63e7a30bc13d27dd159e43493f6897b134428683f70b0911de00d9387295200e2220ca6d04922a8a21dcba114b246dc1008ae687d3006c4a381a30c2d0eae1af86fa87030e4c1c2815686bf006c8c640e180360eaa06fc4b7286a4fda06ec0ad2561033e16686de80ef19a4390407583a64ff48e9832909fe03f494b40738ce213d2038c0f706bd019e7be8170809b12b487040278b7e38fa00dc07700361cc410d8721004e01340a9935f2851013601380770036086c796804d1b8e24ea013c07707de37ac02683ed12ce3cb446c836112321cc43908fcf0acd006e038807711b2006c013806702ae232ca7f843b01ba01cc37c917507f901ce033807100ee236400d802702ae232ca7f843b0882169c1b080df01ba155426f8581034a199c8f8407191963cb403b83ed12da01340338967009a23d43b58dea80cf01dc1f7951100ee0fbc46c836f01c2037c03383e926c60ac4358915900ce01dc03a80731e7a0fbc46c83e9056210ec20293630036033c46c807706c202ec1b784bd00e211dc02694e31e1a0e04732447780ea01cc03890fa87030c9c46b406780ce3cb21bfc44d08ed019e4b6804d0e36220444587e10e92259c465804d027a01dc1f7837f00ce23d21bfc04d03ee060c0b189b680cf01dc398804d027a019ca7184470aa6101445489b71f9621dc0b1844d07020dfc0c1818503fe4f5246cc8d911d63cb246cc8d900ee0fbc39885ad0895273633391b891bf51f435c48d991b23cb446f88eb80ee01d4039804d119637ac4db88eb27b6259a475d1a511021f8402680770e620de40b18877139a2396202844891bf))) (q (ReplayFast.packedGroup 6 0x1fec4458749110220a444188592ade4104a1f85b9274611d4239823f27de04f41798aa1176226c466c8b3304864dfc0b1894b0cfe06140ff81f9095a48f42a0856885e73254a1f823f27de04f482084710e2e22343fd88890e8e220c42c87c505e62bdc8168a67040221ca179d19b0692148c215840512b60b349cb896d05e555be5658be519de4f6c5b1556b8b12327aab0d54b2335556683f85b2aaab2c5c2c48c96870f0e1c6e488a70711554633d93fcaa9b1c1438b88890e8e220c42c943f0b72273e33d9417139e56baa6fc67b10d22264a6f86baaa97563c35b8574aa93058caca887681c30fbc37c85490a8e0382963d2c729153e4e7c983faaa5f0a3ca975547828214fa2e1cac5152e5024565453f8fc2058c43b83c304460c9414287af0e6e170c29f8772aa8719ec2ba42778076305ca048c5a84c71c7c186420f82a6083c2aa827704c554fe6c28d7f1b1a1a2c2ba553794524e8c5064dd19ba200eaa97c2d904794d169a28f2caa3319ec6c152a98de21bd4954534585b24d128f0d1e124bf07b492f4c4398865462a91c199007154860cc927a916302cc458551d806a007c8c68fa305ae067c0745519a13e288295dc6f5257646daa34c21528d142861c291cd2a2e42848ef5517870a47349d383faaa1b017c01c550b8902569a9f8c19927e1431e1fd90c70801098e1318f2caa0310141fd54ffa46a3ac43235481a902349aa7dcca51416283417386cf1b1953c656382011e563632a77d05d0b6553b602882c4a9cf1bfc39354e592b6477c0f6953c8273038c20e81388d9f102c2ba88950d26468444687fb0aea142c795958f03aa1b3aa71cfcf27dd536606982931f4d535e4868ca8a96b172ca5a54c19322539aa5ac47d284552ce02d805f039552c616583c7058944de4578f6b226d52ae2408e1aa9534b6c2c0549784da4d92a48c6732371522e137825d0071521e7c2858d2afd17362e585cd1b9152169c885b2a8f7039428f821f0b6551a62cf85b2a8af04ac1fe53ad890e46da370cfb70cda4eb437048638e5a218aa2ac2011c9d4eb633b94b28acb08048d2888d0ff610b4207840d11161d24440882911061f5c380814524c6050c0c48e891cba56d43758041275a4af424a85950ac9513e1b28da8a86f0d9416e949aa85f44741f1541b8cc61a7c36b53ff8a8a1bea9e1c0530aa94ede7968fdca6c7108421180e8a6a302dc7aa53199322229288ec383079205c409483aca13b19b43704dc982aa3722838c45d22d9412e278858101564b6a7dbc72d0cda3eda7b7c72d10ad3ac62c68eb49673151459c4e338a1e3a9a187c405061e10b26e4c14d007136ee20c84469a3b2ca42c48cda852f0a5c8714d15880a0492660c14b00712ce682c930e9647052c9734aa388320fb47bf496b82520f8a3cdcf112096563a284c6ff0a121e6c19f84050e2e2254444858d0e8e560c91448eb859a56ba288cb2312d623aca2a88831112211c42c87470a22330459c8aa3177644ec01d4cc1977a44ec6154511a8aa220c423896b03ce0e1459c8cc10a2234c2660cb3911d65154591896b0dfe079c0148bb71676162468b8545184b193c398886f070a475c1f791df0342438410ec21d1d612ede44091a711062164752942f27552ce64e681e6886b133c21a4b23a5e6079a551c6ff0cf638ec820946f0d7242940279318939f57d435c498b9e5a41c24b5cd2311d6079c4b59205166e31fc440888b234e1d242c487312372344c33385451a424f0c2c693bd1546137c26d8d070aaa16cc0b1813d1edd25ae0f388eb240a31fc691888311021f5c8d38413184a0de41ce813d139a34849e191b922361634274922891ef28d48c648eb83ce349c644870511d630bc1bc95b928aa2f0444188810fae564411f83611b5234d42dc944e91d70e1469381e728aa220c42391b90cce34d4288d53f28dd104e0a98dba83cf25ac0f384130a221c149028881111a469c3f087fb131623ac4e789cb199230ac59e840b1e2225fc88e903f293210ac28581df0406535a475d20511061f5c4758b23181e51dc54948eba40a22343fd88810fc2469c44187d70e0a102c788897f1e924eac94c842b0cee142c47581d51ebe47f49a881b311ee418a4c5cd231316330a288cc2f06f251ea209c1e712d61c142098b3919863324591886f240a220c42c8589198214445db840512b60b347528cc7112e199c17195e924952ede9028881234e1f9470393ab28ad2ce64b581e70826481444687fb16722cf4a4c820115512ce6902888d0ff6102c44a858d0fca19dc340867b2532563c1a48bb71ee24ef459c84d117752ce6288886f167238cc1008aa6976f2edc662d09d15cd2ede59c85891a2a3d2c68b4b3996723d2c59d498b881648143f2888d0cee1a0433d87fb1a3e3484ac788df9e960d245db441390de079c4b58d3916823334a2a888d0b121fec68e8511155a0804a1884b7080a2f0493091af0cea57a20f3d3ff276e4d8c0d3896b0e0a079c6e48cc9131e262c607913b17423314209841111be331c16e9591047e259a46fd13b240a22243a3867b1c76237ca0d4dc9a40a22048d3870508163c444bf850b1b92273c4e58d191856164c88e874525320c743674dc9a40a22048d38f110cee102c44687fb0e0a3d249d58dc911d751a4a1b8b7a83cf067438292051106) (q (ReplayFast.packedGroup 6 0x2a6c63989a5134651ac1e181410e7a0c943e043e388e616ec2ef42c780761c7444187d7108e4484486839d047e328c65986e90052177c2388f1928550076adb82c7003a17ec1f1863915421c74441885910ae24445438c8b162e1c0c93186e90dc1215e30d8f5f121a1c1438e888d0ff62204396891d028a06cc54b8f1710ad2a860708dcb0e2e220c42c801d058e0f8c31c8aa11222300a550c0e1003a0b1c6e58717110621641f18639122229cc5818c1510f2102c62949118b721b821f1c2c7003a079c07085fb0e3a22343fd83e314c2048c6528b95150e31bc9ed8b1682471c7444687fb11121d1c4418859108e56e4a3794ad274609145cd8b8d14aa2b8c4888b91049a11cc33e91ef10f208040a2812294c31c7444687fb11061f5c4408705121a3eac30d891d028a06cc5638a97096e297248ec04b0fc20de4a8d8a49168a2474aa3461b8e3a220c3eb88470b724d7ca5643e38e3a22343fd898707c62e045398b03189e4f6c60a43e38e3a22343fd8883108e52b423883e3027a24a430d85890366304ca4c8c48930f2fec6048b7914d24f6c57c43e38e3a22343fd861b07c6306caa68c1e87c70f8c53e954314f10f8e1f182012a8612dc5c5461b95f62c24aa18b0c85271c7444187d705250b1e070803b003a1c7444187d72b6e0a4e14995b9220a2d72149d10715e1048e96988730636490a00ec01d09720a24070871d1106211c3eb8293024608fc163946f0d2244847d58a87028a2c5a163c71d11061f5c1f8803b058e3eac545814516350a4e04c802d01ae03649b88f688247038425c871d1106211c00e828907e2186c4c382932aaa584c68e840b2a86048a4c3d4ad08e215544948547268a19d49a8469198a6300c62795431829186e070871d110220a400e83f100760b1c30d82938a8a22948d785a50d52068432788a701d20224149461b8d2205142c48aba858f24346398a8b163608047a185af235d007625c82c7003a0e0485342c781c21f3c2a982c723b649ec095840105fe298217ed141229612ac8a942c78512079c2a880e10aa60fc4163861b1542261c17e4aa18702016453042fd8aa21bec30882fc8c3703842a986f30c36261c17ec0e107e20a4c16082fd0a112986a5191ae85fb0bf417d86de949f00ec4868c731516515458d42c78f9e450416386f30dee0e449ab8e65096212b48a991b522950b1e163898780a602240ab80d102562882163ce65058e12b4310914a8beb18dc2fa4983abe63c9a4b6c6f125d51afe8e384ec85270a4c1aa82c081c3038413293ef02a61afa452c6750162375a36fd31f09e91afe070826527de0e144378289294205549a286010df654bc37e8dc9215e11ec13291cd0cea1c8438c88811052220c42c880d27de49d409e948f05ce528c98f95e90a22014427683af0976471c15d89b325f20b3435f93972c263474aaa86472a6e1b3a35fc6bf0d231a445b846bf8b122aec69f8c991296080466f4691949a2c6c5a48c4d16a51426b03904e882345ec8c584ad1d290f068bc9187095a3a4a1ded20528be22221d7d31f09da07fe8e38e8281c3038431b9226824f1be42a485471f9e0eba070d0af01c1019605a806481c307fc070412399d62b1c43c8b5e81c3048c1f7886f01c20e144c14123824e1afc38c88831102211c414886f070a048c0a986df252e4ed4a888a611b1a32945638d49189a359a091c1270d7e1c6444188592a6e1e742fd85110782048c6598c75151a2e6c58e943f10f2080411f84051c9e4fbc45282ef027a062c0dc41238e3222343fd88810fc210445a58b6d165e2bcc5278b7502c650fc2ba8f2b0816563c1218691024608141de44118e3222343fd888b0e92220441487e1234e220c42c85890a122eb467c89a7153a340466a8ce1287e41040b18771009e090c239813d1296061409180f5095a55242b58569082216544adc54124791426247887907c6102c09e8d9b27de08fca1f448f95aa2af45318add287e563c4bf82e90b1a50821f1c8790402102c4a58d5e8783329467594f116bd0bce69a8d272abe3442093c12703ff0e0c0f8c71307d60a541ef83e303e2447209ccacb19de21e45b141278a2221bc1c282f3024e0fbc28491d7075a477c09c814d01c225b2093cc950e2e049c44687fb03fe31cc5458ca3173200a425b8201163507fe44487470cf62edc63793f71729049e64a8717111a1fec444874712b6261c0148717111a1fec440882911121d1c441884713622a6c66989ff134a2eac4d18b2d189a337c2a28127027a4fbc5309510824f1c5c4458749110220a43f088890e8e220c423888d1296061409181ad03fe01ec09384b1095a1ae4aa487230ad5049e2f385df04861b9c37485bb0ad2049c1e0848f082248f2530c23f07523fb24d8c40b2a96466c578887914c1261e5ef956119d1256e38b88811052469c44188591c2e550c5db8405199e170c4ad8c4d059a53fc66d42f38a220e1443782f307de03844c1d1d7075a477c09c8153029a25b661281a485e7325438b888d0ff625b41798bf31b122b6467e84b7005208045b8496d930e2e7c4c18c79069212dc03a842a85e7325438b888d0ff6220c42382f32a2247340a9823f28de55ba179c38503f200a49da8d4d15962f9467782ad23be0ad40b18349280e3f120fccc950e2e22243a3867d111a) (ReplayFast.packedGroup 6 0x1776a3794ad047e185c4a58189178e1ea46a843b187622ca459587bb165d0ec6972871711120ec42ee86838e8e213c33c802727ee2ba22eec7171102469c4418859070a48945ba43b196ce550c5b541fda15e07f2125c569027a14ec2aa41fd8586003c9728717111a1fec44487470a2207f41d8824b15aa26c456c43b19112213c6698cf119d233e424985b71b7233f2125c2010866092c5ef84b71b09092e125816b201611c411f83b1175604f41a4894b1791092e6c8834917cd07f638b888d0ff6220441488890e8e220c4238b2d16da2934480890316ca2d245ae8af1096e2c1c8f785b72016124c0b18c5507c6090c12581fd0ad21a0c4ad42c389720b0a243c72d180630145ff85b9090e31520c3c20110f20ee40c345158e5a121c30444a3960a186c5ad44878a663eca161c48707e20b0c134800f25ca1c5c4458749110220a4444884f094614542ee85bf0616321463a8c09163a3244546897d0926408c43c820124c60514aa0868d257e1a3c0c18e890fda52fa2eec3f104d230145448b1918e20514100926303124b4c1bb8079067e578c91682c08a2b1c5c44187d70a2a17741bc88571dfe12048a44857959e1dac5b345dd85ce254c60d89510d9e319228ac2690e2e22048d38889109e0c2ca258276861716fc9ae867928a20b34304833f061609eca8a44a3a5ca1c5c444884f0076512c6418b1b195632cc5458c8f0926498c65b86e91b71121e1618269075e11fc243855310ad0ebea5084a302aa0ec2161c00f25ca1c5c444884f11061f5c28883af0586340461b8b5d158a51dc01d42c3801e18f41d783f10a224b9438b8889109e220c42c87d7108e0b0c5f683e328de52b49d184750a2a31d46048b1d192232b45468143092621e43da91b28a2b4b9438b8883108e52b423a8859274651bc1f1888d0ff6222c3a488890e8e213c33e8b79180a2a2458c8c71191a091410091ef10f205142198183063601aa161c7171112213c44187d7108e1454a3794ad047e2acc68e85dd092646cc8a5827b094a008c16145dd8bba30e268ec5dd18ad2ace38b8883108e52b444091a711121d1c4278b790c3609da28ac03b121a14542ee91411dba2acc249914a95672d940a28acc8bbb3d7c23885dd206114565a4814515650ebe288800f25ca1c5c444884f0a2a0ebc680cca51942328c0138c8a875f144431e92e50e2e22244278883108e0ebc5f6ccab1966323c2db913d196d14561328511001e145497287171112213c5f68c37986e32666738c7999d6009c6674c37a5ca1c5c44091a71112213c61b94fb2a86009c6c14c379a8a35247a48d4c97db2d745628ce91a8e08045dbc617129514561328511001e18f497287171106211c28a83afa95a11c413283b102aa229433a8089075d2de633c8c370ead1456a5081730a2218f4972871716f2334c67889ff092605ac7f58471094e1454acd92a696f32de45d5cd9115aa2db46ab816b040211c44a5813d07612de644091a716f22b347a48ad896f322343fd8b7902c646bc2d785ab1f4a3fbc100954b16e12de644091a71a9e3d246ad43878df20e1a5a5c02d2a39053e437814e8a731cb429c4aa18e0647e24c1c70923fd082e07e820a90c303d4430420f930657cc10749dd8a6654e21e9c08f1d9905de1e9817680d701ac92147b580da1ed24d1c06f1d350d5e04a835692e321bc870491d895e3a8242bd48d1ce91dae382876a8f8303ecb0c40c983aa0322004c1db001118969b886248f631c7caf44691abf6492a105c1d50415170e0ee87b08a7f49f4a2e44a3a91a3a62142d27d24c1094e93e918c804f1c3401341c9a95a0506a37807588e208fc39e401d994656e45cc400fa15e56dc142871d111a1fec4448747003a1a4403a813d0f82003c6528c6f12ea05045ca93f70cf632a20a0cfc10172099c12c81c90332128a007c01d050a079c34880750f821c7444085fb0e0a3d7c0a0800f13362a5c33f8cce801f17ec007824106f222343fd88810fc2469c444874711061f14129853f0cfe170c563467f80961f841bc951b2a8d14fe9f98a0c84a72abc4ee8d490cfa47bc9fb84b70cfe07f40bc888f0785003e52e800f178905067af87050f821c741738141152e003c66741419ebe08fc09e871d269e2232007c04b11021f841bc951b110621640a081630a7e0f0c007836b299e0eec12947c1827a1c7444687fb11061f5c42388810b7252b4a3795b90c3611c411f839722921dcc381925b1f822e4203ac69103ce0a1438e888d0ff6222c3a488890e8e220c3eb801d121a56d41ce86e90dca1f046528c6f12e22a1c4b9867d1d12215c5ca93f7096e0d2433d80750e89215e4b88c6f0e3a220c42c82e71952385ca0b95af081e116a3e0c71d11061f5c1ce86e9224208fc42c8847295a11c4014873d92ce2fb49864691850a1cf407086908e7b007439e80288f5312c48cd473d8e3a220c4238285295a11c4163801c8b7719d498f42c7a35e02e4a514285ab6e079c070803b0e3a22343fd88810fc222243a388830fae00742fd82c70b7633a46a38a0919462b146c2870306f23d7c0b191ef028e21dc1e18407081208a4142888f0f5e14943d4919b04a516ee070801d03ce0b1c09e803b0e3a22343fd8883108e17ecac8824d047e09141cb83e30b763f0401445bb8e3a22043f0925b13fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c12f81871102236c220ca990b36334212fc889109e220c42395f302a6099425c825f041e11c4a568c9884974b9438b888110521f8454d89ff19a633c424995490ad215ac37390230e4633f20aec4b902b9064e61a861b1a89057600792e50e2e220c444884f11021f8400c815d1d5a0fc417387d70326110412583791f56546c11f830b11c21b3c56e44418326003c00c815d1d5a0fc42df92e50e2e2224427843b0882124c62a81630c160b0caef863c888316fc61c861b0bba12046a4443ba6ba2ed4a2842c39fa6495493a865f0949064e00792e50e2e220c00c8ead111a1fec3eb8193270e29d20c9c193001e236c9728717110200640ae8ead234e08b413bc27718ad08b644187d711023eac33f91fc8327003c972871711060064756888d0ff61f5c9c38c3482bb006400792e50e2e22343fd88830fae3ab49c3803a827f220441488830fae15a429d91491dba3f34091c17302ea04cc0c94019801e4b9438b8889109e220c3eb82c300320fc409f815d045a048c6348bfb14fe2e346388c6b028a56e401383a118de31d411f8409890209fe31d95a68247003c00c82c3027e4b9438b8889109e0fc40ae812317fa31ec5408969190225942b28c888247003c00c82c3027e4b9438b8889109e0fc40ae822d0246424c1f8827f150e2954adc8a6884ff4b9438b8883111a1fec44587491112213c3eb820110f210cc19f831b04fe050c0a2926307423a240c481830dd208fc03c81dd058209ec149860b092612444b7928085272e5cadc8ca084ff19b42434123801e4b9438b8889109e0b0c00c83f1027e0574441822d111a1fec3eb89870a8216fc0918481229221d41bb837b04fe2a0c0138a8c84ff176c9728717111a1fec44187d70f3a080443c8145086610141d083b70372062c1fe4123a5ca1c5c444884f02463402116c3f125ca1c5c44587491112213c44187d7007632ac5458c73191e320c0a292630402124c1d08a4f03121ba4305823f067e01e4aeb415da5ca2b8c57c8b1316322c6c588848f2b72124c2df8b170c16181c335863b24aa44bc252413f8586006400792e50e2e22244278293027e05742e68c0f2126061e6088c17004e306a0aec13f001e4b9438b82c30032057414981870876424c4448747045a2a944e38aa8845b22343fd88830fae51dc10084b71855061e09f815d0586006400792e50526424c38b888d0ff622244278187045a16fc341824b94f2009c537422d94ea2b3c52f890d03f306cc25b41878e2e22343fd88811052222442788830fae51dc1008481030e06b425b8c390926058c125894a835b2df40138b86830f315c25b8b82827f05741618019001e4b94149813f035a061c60741ad8ed6186c54b4187982a304460b85b91ce6408a09fc00f25ca1c5c44182c3003205741498847027e520421d946f2b7211047a88c2e827f05741618019001e4b9438b88830fae0a4c44687fb11161d2444091a710b2211c0fc81ad0e5a14cc336879b027e29f430d8aca827f1cb42df8717110622343fd888b0e9222244278859040221e42198409080e0cfc28a86dd04fe061c1dc867701ee01ec0c186430c0e04fc4d141ad87e24b9438b888d0ff618f411681b3036a06b47b98f0d204e0164799422d886641ac19f86d5272216b411684a726160bf20fcc6170d6a07e453a861b158507e6a3b8b83189607e4a37461794c22e0c62b93db14e90a4e01d82930b9b3d7c48684a3847e51120aec0190586003c9728717110205742518afb15ca3d7c486837928c208fc09e85771651128e251800f25ca1c5c440801902ba17342df861715fa1a0e24085dc8c2f128c00792e50e2e220400c815d058617342df88890d0612042ee90931611177644187d71102452438745cd91b62c145a38a4b0b373d7c33f890c8947003c9728717110200640ae82c30946166ca4091810875166e38b888311121a0c8578b5f15e63c94584415d82ba2cea00cc019076309b498195f90b9a15da0aec8290fc22cb45268b651692124caa4840b16e10066161800f25ca1c5c00c83b1215e4b9438b88890e8e213c44188470c7a144468094ad091e05746388b7918e9057697287171112213c3a38883108e52b423a847107c621649d1946f111a1fec2c4854116f232445468c9b092621e42a2864f125246cc25392750f6a05747f54541972e2a249ed8cac891f2c74589802716310ec6444884f1946320c0fed0af17d90066161800f03fa42bc00c41f9840221e42198f2b1dca1024203834705d24e5c34e94cc80334b9438b88890e8e213c44188470a220ec40fc848f18f252b400c8b79153900662df8717110220a43f088890e8e213c4418859108e51bca5693a307c611d45bc89a719aa2eb42c4849302c6408c12195490ad615a4345868d03c2166c2a08018891f33cc673954d19ed07e628892e50e2e22243a3858903f217742478a5d138e2b1a247c717111a1fec44091a711121d1c427888310b2211ca568b79091d1776972871711061624288888d0ff6222c3a488890e8e213c42c8847040221e42198ee50812101c2ee953f111a1fec444884f004e12dc5e245dda8de52b49d183e3047e2de42ee834705d24e5ca6685050ed117765db8bca83f34b9438b8883111a1fec445874911121d1c42385dd159e550c0fc45dd840217745ee84b71afd) (ReplayFast.packedGroup 6 0x472c75348579c3e38842558e1c90232044718483fa93e51ba408ce2d095638ba026c04d096212bc86f404d809a43a23ddc03f007a004a3c7ce4b095639322eec78f0bb91ed6164833908891ece07a820c8f5312c42568fe68ed33c842588f148e9b34dc6928d3b09de1c2433d92e929bd1cd687684ee8e1f0ea42aa865f0de21bd4252829d22e11b9e9b38e948d9f12bc8c9469da2a6399425891408d1f352c6b4858f1b1d0ecea21808902aa0eca10ec73104391a3655a8adf15421a0e33d91d48cff154ca88459b9832166caa28e6083fb11ec0fe466f844656a4ae7466b9cca454c257914a8c371bdc2e885d3075b37241d646178e123ffa2eece631a71167e31e91588b37543c2558e5a8ad7026c27745658e9a34d22a0d5f909024aea083c83f0e31016e2bb95f9090219c48548f5500b64b9caf180bb01aa041c26b91ea8a2b3cf474f4505908e2164a569415214912d6396858d0b3a167c22a8fb51f65123e37f84878cf64dfa220c58b0ffa12fa21dd40f0c023f721c3c66f070d0f0e9cb94cd089e1414a64432b8e06421a031d42b293654d4195822f0132018c22f8bce870f0d9414a863929da0c4a185d37d22410b4611f9590858704f46f942938aee1204af1827525cd05062dc8141208109de9d190a5272e0c8c1684193979e064c01c425f81fa48ea125d2d7161108b642c873c841f18dca1141fd870e0eb20e6c1b323f907262bb9303035b05440a591b6832f15dc9818151029657e48db419383324a4c9474187929e50aa0b0c471027a27da0aec2cd12cd04feb0084ad1cc900ae2dc8186803b16246364019a8fe4aba007c019001e4b9438b88890e8e213c015801d18d23204641813f041e0fc40ae8b8f138e424c642415d84d2424c1858c84827f31fc28884b9005100760158019001e4b9438b8889109e05741f8813f003a05840c98c6b004e124c0cb8c748327003c97287171112213c00c802b02ba0fc409f801d02c2064c3a381cd0926065c015813f003a16fc00792e50e2e22244278747003205741f8816103260734249860b18aa1a3c0d688830fae08a414187b30fd648ac3468027173625f424081c8839b2e444e39093192106b65ff8027092630240cbc66b0c7644bc252914a832716fc972826921260c2c6488c550d1632ea0b0c3f10326065c0b08b8d2b7231ba0b0c5bf25ca1c5c444884f035a124c305806d1022220c3eb8c550d1a1a3c11482830f664a1491587eb005225cc5438b95039211c476e9195096a03e493481cd02c205d47e641c998aa124c38b88811052220c3eb9149241615a4a5f92bf068e1d120d6cc8b2b722e420cbc0291805064e2df92e50e2e2224427888310b2211c25c81c91a01061e03a94ac803b04fc015815d0032003c972871711121d1c639803b003a061c5cc8193212632ca0c9d3f70d0232da0c3c97b030d00764bd92e50e2e222442788830fae211c00e942d1946064c4588365285608fc12c83a11316178a0c9cbed194504fe015815d0032003c9728717110621644238cab180a31c409f8193172e065c8498cac832f1c5c444874727ee19ec658419392ee061e240867304d21cd499392e10b960544660413f99563284149813f28de16e403a415d8032003c97287171112213c441884728fe054c107855508e20574a5690af1a010576444884f03fa328a09fcca1295a32aa015c0190056061c09f8c0f198e3d7c486861b047e04f42bb8cc2827f003c00c815d0056061c97287170326065c09f90930b7e22243a3868316f6271c6154197a5ca1c5c44187d7177600ecadc8f5f23fa128c6904193845a34a20c3c20f027f42bc288402b82ba006400792e50e2e2204015824b027e065c0c981ad212616fc38b8889109e1a0c0c341ad849616fc972902309260fc473985bf25ca1c5c440870f0a7a14ec30d85dd152e336c76e81631f9a36940ba41938b7e304401485dd0902333a09fc7171106211ca3f8153041e155423894ad19ce333c2df90230d1633ba015c1932126064c12f813f005616fc0ae800f25ca1c5c0d68c550d06222442780271ba106b62df92e50e2e22243418747109e30e44e381ac8327097c09f802b02ba006400790af07e216fc972871711121d1c427863d0326009c2498c550c160b0c0148163158d064e014819284bf04fc015815d0032003c97287171106211c444947f02a6083c2aa8471295a42bc3a3884f0326009ca9f4193978a271c6a4402b827e057400c800f25ca00ac0c9909303261c5c44187d704be3eac25191fc84bf22048d3827683271c5c44081930052236c561859b189504fe0ae8019001e4b9438b888d0ff62224408825f07e200ec7af890d005208fc09e843b0786424c5628d4702c6124c09f43c386f215dc44087e111121d1c5628d4717be18f46c2816327ee0b0c1e1443b8aee35f212fd47f02a615542388edd04be083c857843a841f09b4107443b8c7a05ac5628d471b0a2f7c24984b7096a05fc7c1425f80524fbc1368d7c82bb057400c84b904bd08b646d8c27154a08b4684425fabbe14420aec4b902b9065e46d8441182d057600792e50e2e00640ae824b04be0fc444088291112213c0c38379090e3bfc29d843b004e124c29e8a9d19c2058c2b5858d0b02065c64991c702e23f3221dc43b19a9121e00792e50e2e2224427801902ba)) (q (ReplayFast.packedGroup 6 0x3c741894f0ab906ee0fe82b503764fba1dcc807262613c408194ee874f16245b0432f8b56225a0ddc21d0bf607f415d82b50552154c2a883a528da05540a6886f0c024e0437e86191566003c93a81bb235e4be433a952f0b560b342768a8909761ec41978a911a6e34ec7078d32865f003c02683ad065e43f41dc8589163d0cbe54d83a7065e383c65a81631ab10e9e56b861b1c162b220ddc00f27021bf493a85510aa605340dd868d074e262c69b8ccb1a76321c6878d33177e0d247e343a7801e49d402683ad074e0ee42e18a9b196a2c7c65c8b9d151e08044c6c67b01bd1a3698f85a313190e9e327886f02aa0e9c29080bb294613bc2668dc9188608f47cd85b28377003c2a98a83243a528c39093bf243a427c00792750d1a101487e83fd037616cc2918589001e2d345288b7316ee163c54c468d801e2a3427785230b5a1a3400789a316ee16246bd49a3801e27b44d18acd153a2dcc1008cfe953b003c3418a990ae235ca4f6c00f065e2a7434189ed28b233ea566cfdb1fca12b46f14a8d81ca135c26d8037151a07b48734ab383fa05341d291450aba2a2254dcd6115362b7a552c6670dbd2a761978a991ac22a6e0b18cbc9533479c33d8cfb16de32d410095928c372b5c56d867b15bd171630d85c51ba52a2e737906f02fe3dda544c86f1b92538a52fcb4509262d6a093d191024d192e2eb864a94bb368c1ba480788be1364403948509ad049e09385548d1b1a3456b435d86ba1552325c35f0c9602644ad49a7a9124b6c2c143b387662a3c56f840b153d268e6ea8f9c916341ec84284ad1c251f8e568868115bd17460738f5284db16dc30393d10bc1095ea5b8e0684a317444d18628800f0944003825683fb09b40fe942904d91b5e06980d50d61192e259835f0ca6192c06c8a5e8da71c2c39387e311351a761708a5c8c4f135423746259522269a23bce6f22ce12bc8b144698c7a39e2212ceb30dad0ece56d8ad12b422b221aec6f529063cb2136c26d07660874290805101a2034c1c291cd2a2228841fd93c704b605340d2862505c90cbe65c81631ab909b685795110aa605348e6826b070a4f1c10e826d0a4202ec1ae85a3213e28844f484ee84db4734136832f131654442a9814d04d621bc12d8f2d1b920e141fe835d0b4627a4212940511621a72212ce8308de180431e435da39a09b4197862713150cbea888553070a4734135825b278e0874197872d274a477c850847706ba109436986390b665014544442585925364916432f843a2a2c290936d070a544454091cd04da087419781e71996343c59f93d5190d0cbe54595110aa621bc8e6825b1b920e1410e86270b46427c2cd8425280a11a4197861929b12a2e1c2951115024734135826d04b64f1c10e83fd08ee39645458a9088ef54440a6886f0daa169c0dd847721412a460f38ccb190e102c69d4a8b870a54442a991cd10de096c6e486270b46166ca028a8b08d1189ea888553029a0e149e3821d0c4e166c2d5931f15224e2c5414a9181c6225c8504627aa22053443791cd04b637241c293c7043a119423493bd0e2a189c5418619150e0b22546c4ef23b20e9a545c6190d392a26007859b1a5a332c59f8c871a7634cc34595fe886b11ec21a8720950f038c0688374950706945104a81a80e4b241fe4a7f90861ba42f04a618baa297252fc5d512b6472c3584a5d899e4d6a52ac6792a311a363468ada949f50fc9ec8acc949b3994835817d1fa5292e5b489ff8b1235ba4fbc4ab22f5269e2888d371a5a34ec9398d2492ef199c0614971899e4cd230ec2cb0c3a0b02367d18b0d9e3a523dac4b30aca45623a6c4ad216d19fe84584af2105186ea758f4c874f186c1d384ad0962458230dd15d1cd212bc8ad45dd875a177418081790cfd17760bd85dd0c351cd625884af223119fea898dce8c373d142568f468bbb05fc0be8f2f095a3cc2209ce231caa0ba472343ef89da4e6474141fdabe6054c0fe421d88260fbc10e45c5a7c237a2263cde9077238d21d3ce6b095639b210ec3a7043a0eca225c4cf0b9e11bc1c2862087bb26441ee44458cce13ca1d3c9cd074d107e8e3944912790e9e8e690af074d0f7e4bb8e2a875b17143d485dc874f19fca478731226a269c0aa844507be131c136825b074e1ed430d8734874f096c89a815510de0eb426384450aa2523c1d382c906b6107c8e38734874f1cc412d874d074e0a6c2258401184a06ea3a6c2e501a6038c07389708c37471c74185111a661d3468744c78b5a1cc42258113088e21bc2988a3487bf111489a948f0e62269c26383df238e13ba1efce830c360f7c25985652326462c8bd8f231d2a13ec0248dc08c3708d49fd44c78e6216b46dd444584da44d42a883a7029a0554398863d04b621bc158821d075a186c22288b108de131c51a49eda5122fe24d8cab5157e163c56f49a7a4e24a2a2eec9ed1bc107fe0ff87348acb17742b243ad87120eb24d1c6f108dd19868e3916d0cc1262e2888aaa930f2a0c548858f150925f68e3859a92f73b743354977a1a212bc86a494f929e5122061c0c30cb525be98a931882cb39dc0b28e8092b7196c32e809b06bd253e8b6862308d1240601b84a090235124237404d809a2042470c6191d4d107e2e8862d1d7a11ba1efc3830e260f7c20f83830e2650ba458c61908d2) (q (ReplayFast.packedGroup 6 0x28fcaef442f8ba610ba1d7c5d50d3909ce13983ae8e7f1cc4a344735a7fe20f2387d56d18f91bf606a947a8d97006498746b381fa3912328c3912a5d14de1c99456897b14dc46584bc86af04141ab464d85ba1b2a314c66905ba4c5cb0393890185189ea3c95268c4b0c7439f46218fde52a230fc0f3253d167e3749262896b0a348a241ad8dea06b42aa4291871610649fd8235052111b616c93b6885f0e3421744698072154c9f8443582160c4a212c2dd1b590fae2688da123ea1b5c289931287bb2e1c5798b9b28ee298a1dcd43507f90606381818087674e64a63865c8763173c6ee41f18dee3fda02dd3eb00b503868228faf02fa388a00cc0e1070a07c400c4371825241a212dce510e6a1e3a070d0af00324c9400c83eb04b603847e484b3292e167a12dc019101a4d9412d83eb086a48221a9c2dd06010bce86e8d3a827f452c8a0813f05f9099624285f683fb008405d415584ca00e2070c0e1101a00620a6cf5500b20cc405d84ed01aa11b2070c3b101c1049e020835281c311a40a681270c7203840fe8713052a530a093c14d003211a4a7b866d0c3e049c0aa855307ba2772093c01908d253dc0a685330cda187c1b894710e5a08749ef8127047e109423883b90cee51ec35986d51f8612d443282f3287a36246c1832b1a990dc61b883b287bb02ec08283b2865f16d49e2429187ba0ff2132d2db0c4d053600c838308d20534389829501c2173c7ca414d803211a4a7b8383239a544412d814d086a0cba0a6c4692a2221bc8e6825b1b92053411f801929ee087430f8265080a0a4438086ff19ee2dac43c8ad285231c5c44487470c420a443128cee8523225426694f884cb0e0c8e6825b04ca545c14890008c4b360c6c68be5138e3622310c717111a1fec4418847287e293c9ec8d9117ce2d949ed8cf08c3f11a4a8891cd04b60064a7b84348b874e24a0e45b38dfe4e3229cc75724323baa290c5b70c11136e34093f6898f1ae423bc5230a0911a61f5801888c714cca968fb68897125c95e443590de05546e4866708690ecea628538874b3e246e943a3a73250149de432fa1ce099474b43018802581c74b42f9860209ae7c384b113a90066857801884cb038c172960680330ec400c4251abea1aea113c20101bd079e8f293f68377163433b93ce82a73cf40e3401983ce07f40dd821d02a651cc00c93ef04b609ac1d181930e2a118200cc01903cd054e0a981e783fa06ec31e821d03ce003c2598fc9070a089c74a805105720acc1538f2322664fbc85f90f71502014c11195a91fe2022417c852108d1089e10e81bb03ce0e14007844b1f9212cc31e822722f6154c9f78f8b047e09948ef83b3280e05ec7f84227801e3f2425984ad0962462cacd919283cf07f40f3822705664fba113c1e7044e09949f74227843a07f40dd81e704a2089c9f7825b04d60ab414e832f1dba4fbc1d182510c7a21bc1d284e1017640a4333889701a214842d28a2108ee412ca0384c6874b3b7431e825107461c5423088970b4a3d5c2d7823f08e218fc4378f2d12de1bec1f4866709e2195c32885c50766261c972871b1102469ca1e8ac32a3e2b1c7a48a9684a33efc3124227954a079c0dd822709ba199c298890723e9089e31e81ff8cce0fba0f3c1fd03760ea41d281e700a6022406694a106be1c549c041e783fa06ec31e821d044e0a848cc81e700b209440ff80bb06621b5c33383ef09c21972128c6692bb9089e0fe83a9037618f416281e7012a43cc17d835512ee17542eb8dc883ff262c2888a911a6e332c69d8d2d167e080423141bb83fa06ec15993ef043a07f40dd82bf05660a9c0ff8053074a022406980d50a42502c452862d07f6240417241ffa7de01440f3c553154906ee10e81bb03ce51cc9f7825b04d655b40c941e782a606ee0f38dc503ce089c0dd82510aaa16ac8d781fe84a31bc437a8547236a4aa4289862883ff05340fe83a50752079c11381bb043a21bc98f855109b61a345419207150e0b14147862104a237220f3c21d03ce089c22581ff04ca16cc2a993ee8b6707fc0dd89491d0507fe11381bb03fe154c0fe821d070a4fbc12d829d0b864e3c2d945c381ce174481541ff837607f410e81e7044e112c741870f03fe4fba225c98b1a6e2cfc6658d3b190e34cc33d95fe83ff15440aa81fd07520e140dd8e830c4207fc1624227865e201c2e781e7043a089c4c58b3f199634ec64382012afa162433b8da11a35089e0fe838510de25bc30f81e7037608742a993ef04d60ab414e854f0b8618b4352822707f6193401886fc844f1484a9e8227017607b42e2844a8c3f0cbc30f4807870a21bc2e782651b524c5c16e83632c0e4e2230fc1e70376187c59f91e92771187e0fe83850b9e3a0c38791c70c3e4e022d9cdd929c9112e5288adb153e3c0453241e78896087400781e7037621bc1c293ef04b609ac79685c3065e07f49f7829d0c5a21bc156826512de0e1410e800f0b660fec614864d0dfb1c842d785a5277a11dc263c5c51eae261c06081e120ea131c0498f89007e3b4c92e83250636432a2d9c00f0d4a1484113953d263a07b42d984010e3e30a4989461f8c46130a225c5530895170e8e3861f0985112e10e800f029a055443785c3051e2a24796844a8b8707f41d2821d001e05341d485cf03764514544832f03ce) (ReplayFast.packedGroup 6 0x197e3408d8886e31c4c1b846298dda1b34743438d936e4fda1b1c7cf0cbd095e12b91c481bb0e2c9d493d708420e34314836301b90e362ea819906be49ec0598d4285b723fc39440ab871a0b6a043c08701560452566c66701aa132c298931295670e3414691c928ce4b8a552c52309764a9a54ec6f50df23e520aac92902a2052c1af8154847719ec11d872695370e2c9d449878e260a544c34a9997820924617475790a22124282886b0a461d5a2ffd1c70bfe13ca548d0b1216612bc42b4a8da6c62d2a16dc25905b50bce1798d9680cb120c0324a1f8cce287a544c2951fa10dc61b88fd0936f19dc4db4a838dfe3de225ac38b0969261e31c94c292fb397c01d44c78cf6131a408c47b0aba133c408497b94c211ec26782ff09e523ce8be864f01d1202633a825924da202493d48b7883222da30ec09925690b2e33390eb051e232a0c9c1930e5a261a147c66708f6133c27641ff816a38520c9c01d032602e44c4800f0cce1c8498f85af1505064e4c4800f003a176c28881ff0b9e199c9a0801907e222a4390931f0b5e43ac54180af00a2235c165861d0aa611ec270819314ae0a3c47948f992fa13b230ec5cf0032199c276859b099e158ca0f861d05c623e20ffc6670bb64bc400c83f10c7a199c98f8a8300a225ec0ff4a8389ea154c0e54a5784f208bc98d42cb8b9e006446b8a5705952a060cc840094c7133c01c4a578b9e235c47c828f0591293e0cc895a88ef19ec9d5868308ee2262510cdb52149273e33384cb0a2613b2409c5531026446a4c4c731130f37ac00e496f894246d428d922892c718f41f7494f929e02224afc15129d1254679683aa929f043490b493b8aba5074171803891e70b04115805109e51b8e11f84050dc6178200dc19d27963a7c00d48cb939e2f3a00ec019003920f677686031e350f7616e8357101a29841ee479baada151445383e887bb0e4c93d42c38996197200ec3dd0586003c00e87050e32220c3eb879b2b7220f47af823f06ae24ec57b483d8586003c1ee801d0f361c1416187192b7222343fd88830fae003c7af890d047e0d5c41e94770366526452b435785ba36a46a18a61012a02dc7e582530ba20d5a41ed5b90e0a1c6444687fb11021f848d3883d15c91e6e3828719111a1fec44091a7119623cc632895f183e1e6c5c584bd249d1e6e38c88890e8e220c423866727ee1e6c8cd867709a2148c6d0832f09d923ce3828719111a1fec44091a70cce23cc16e89510b12253cac7840b067e1b8c85e8da892a30b9c60d895312a225fcac78f11200a5262479c7050e3222343fd8881234e23cc2c4894f12fe563c788858d069219dc9e78b7e929f304c2688545277a24042c685cf1cfa305a479cc1b12fe3c442c68677279e092a465cafb161a2c24ac78f111e920d2433b8b051e962b8200ec2c3001e232cadc88f3003a2e7c4c484bd2ad5007616188cb2b7223cc00e800f240a220c44687d70ff6253c4b19591036608fc9ee843292c70e741d08377047e21ba4a7c3dd0586003c2c48b9312de13442a285810b9e16344c3401d801e2e344b184bd003923ce16195b9001e2c3c5718b2111e60b74902959114c2223411f87fb13d9232e1ee82c3001e372c6068af90e3222048d38589129e173c465483d95ee23bc5798f49107927b66a1886f016e3f2a0ddcf11037625fa1eec4b907b927762db8c5492970b7428443dd92960f724e7c2e304a5252e37f8705139e372a1eec2c3001e51c429987a907ba1c643cd888315ee2e2c5cf87d7127751dc533479bab72493a1eec2c3001e14cca38872d0f52199c9028881111a469c41487fb0f3624eca0d83dc9277003c29994710f52199c31c9205111a1fec4408829234e1cb41ee479ba40a22343fd8881234e14cc39682c3001e199c89d92d10f3649e21eec93b07ba2e3a49dc93b0f362e945d48e71174524ee5c98b971ce22e423d4c545127647a235ec63928350f763cd8ba08587006439891af0f521af41ee89dd2b722e7c2c48705121a2f6c16190408f531af41ee8c0d1b962c3438c9041111611c492787490a8a24a43278c3d027a30bc53e92750f9e058c4a584a1030a06d425687a91d7e14d488b49dd95ee518c59049d58cee141235ed2f313aa0f74adc8b9f15ee1c1435e814514cd27564e6803a939f56e45cf448785ae03a21eed2f30032109ca9289d5090e4814441884728de16e4444874710b2273c90288830fae0f72243c9d5090e273490288830fae441c01d49d5939a54942ed920511161d2444188470dfe44ec01d85b928de4104247824b181215143b8864f187204f43e792750d1a29e428884a102c6271e3d48184890f109c4e6952500324814444874711062164423848715e22bcc2dc89cf28dd121e9028883108e1bfc89d803b161216e4243946e934719dc7a544bd89a21b1c48c86f509790d9e16e93a926f60d9c51a4987a40a22048d388cb2b722e6c73e8b9692df253cadc89071725253e60089078a8a24066d093cd0cee38e2465cc091802301473e85452ba9203616e8f4b0d4e142214dc6390e5a2034630869f0536425a3c7c3910f1d21be9d48ff31b5121962e78fdc907b3d7c1bc8575207e563c205897f23c61a1c0ef90632861203633192d4900f16dc89e47ef8d0231521b7c36f0c72565a3c7c5d7228919462e986508d3b)))) (q (q (ReplayFast.packedGroup 6 0x34dc9028881234e220c42c88330fae116c59e89d10c561a8c202840b190a0e2c09283fd0332039c13a91b7260509d6242831f26e908d633891b726ee2f3a073c45b167a10142058c8507160ff40cc89d1047e039c00c827518560e8409e90a881cf101422d8b3d081632141c583fb045e0ff40c581251a3234dc4068d3105ca08d491280e7066e34ac4b69392901b0d5429e917f0d8f19dc391893d097615ea351c62b08b62cf469b89d10fca225494c858d03ee1a8c698801b0b2e3462351cd370cee109c31f8e63243e003a315cd3708b62cf4288801902b9116e315845b1a46120433881a71a6e162468c84c50a8a24a46988355125a04f438c9211121a2aa444488810dd20ddc642884f234e4e4c8dc8d2b1a721594664903b0c0e08042af88728b2f163c1aa43678b92382425e82dd262e1b1c4b882531f964bb49eb83672c0e20348d1886488b734dc69c92051102469c44186a324261634a73850b2b722ef433a888d0ff621644e595910b12091468c8545279a4ef48dc83551a6212ec66485970b721924216842b0406116a351c1a71a6e007469c9205110621643eb88472b722ef437f8405170e34c42dc904128de11c4027858922920f0c43a82cd06ee0fea1dfc70b077e370c901462b803230aa0aecd390dfe1c64441862b02ba34aa315cd390dfe1c644418d23185644ec5de89d10c56173c05c85f3047e18c409e8a9b26f64ac451d93f48c5734e437f8719110621644238d23185644ec5de81411a6105766918d39185644ec5de88590bf616dc31585651a62379c322823f02b918ae69185b71a7230ac89d8bbd108e17cc11f8ea90c62178c1bb813d08e24ea42108dc68be702e46a14409a88234b21aac62b081232fc1aa8d072a9e1a8c6868d111a1e17cc68486810fca1014a018409197e4ff419f94748d47102465f8b350e621a8a59acb350be634246888d0d0d02500c1aa8d071a1e48145c685891a160fac68246a386aa542468344098812344234fc5c92bc110262f98d0908121a043458d0d1a160d54683843f8c7652aa204c4090d4631ec21f8d0d0d3e343a5c6c5bf110622244408859109e469ca4e86070e4a15c496e469f871617cc68492050fca2224202874727ee2ecc1fd8a9b059a4d74685443f86aa424c68344098be6500c1aa8d07047e1a7c204872723da226442c843f1a1a3804acc85b50c8a342a21fc33f0be634241a492b91766342c339843e88131a7c2f98d09080a102c63d8b8d081234341a48bb315362e3a204c23f06aa10246834b8d881631ec202869f171a2ecc54d8d0b172242bc6864b8f971e342a5c8c5f31a122e3e9ae8d0e971b17cc687845516fa1634444888d0e8e1fec9fb843328fa343234fc23f06aa341c34f8d0f2a1645dc31d8d0c8d3f0b3411f833f05d22ecc339830c86ab0d54685869f16d6343a34fc5f31a22500c684838b1a1e504c38c43558be63444a018d090b6e343c89d8bb306aa42f4a2743559a221a7c65f85f31a123434340856717662e3419f83550d762a6c43384051c51159e7928566971b17cc6848d110d0236a411f86a324e631ec5c3c40515351a7e6878d11131244ecae88bb28c57006461045f38c56344434f85f30cee343c28882950e261f94202894c8d3f18ac6888d070be619dc34f8d0b1a1e1bfc5b587e50e3210144418859299a2e1616693f88c5f3a9c317462b95a62e1a2f9c62b170a343463091c7171a17cc26c8634971b343c6838193170a34344c3862a970b343c00c8c21170a2ecc5c695b91a0d2e3690f8b878032308463d8379170e220c3eb839b047e22ca5c3cd0f240a34425c2c62b0cd20a2435a8d0f0c5614443898295076118ae00c8c211a1e18ac5c28d07243e3d7c63d4b859a1616e46f38d108c57343c6858019184208fc4598d07049234445d986ff240a222482086750c5618e4a2f8d0c8c57343c4598d0708e22dac14a87130c5a18ac8e38e33254d12be6d58ef5095e3be25bec719240a1c046974b7985ba3da213ac27504c200e23ddc7bb010119fe33f8e1096db0c647c04b67ab2246c2457cb6716d619b445786f516da46445bacb850aa92db62388b6716d622bc2da953a915f18e4457847b22612dae4c4800e915f18e44578f410c720a54871866d23223f74232905a96cf261c0c94b4b8cc61b622bec22f003209e2284d3d70dee1b1a1b0c6790af90d5616e866906aa0d8406186f70a1127562e4932b05ba382453082531f960cf44a546dd8a661cb433689d50db92cbe3989308954b1ae45528642965b21f4abd85ec8c2b1854a24487d89f221f2590c4ab207900563be88050abe141c00a8450963b010c04095c701ea413258dcfd7085205f472a4b1986c612924b5c7cf02ae3cec4b5406582a2019258bc05907892c4eae28a64953b1bc454e429188320a42588d0d10a0e435a148c73107da4e741484b0f811208ac9e14b07a116423c35b905e95f7163416d4af985b210ba0b2ce8d02ca12bc258916e95e71bd47048f2c8d7f1afc12d4af195d62ba42c78af6913f227c73e4ae5a732566c76e84ec95c7124c84243eb8ce217241f54ae18cca46e2148d1b90cce0a4256ec71711121d1c29c4ad98e1240eca5b8ffe95ab21a404e87c505ed2b4e31b9136959f17246d049b7a75a06b22f4c5e903590f861c583e107f91b3613c94fd20ad) (q (ReplayFast.packedGroup 6 0x28e36290d501d60f7c868810b0202042403784fb095643147749047219e436404686130eba028c86d831d2542073c0e8846ba00e0b4e4c88fb08147042c862806f0d8a435427d8109208e0404774808d0c261d6c3e090cd0eca20943fe80eb0146435c16990d308a6130431f95ad0d6a4702169c10b218a042482381011dd202343e090cd08be11ac86082d309bd028e08590c502023ba436290d50212411c3098765104a13ec07581d50a5a1ad4051446b8caa0fcc235946d29890b4e02387b9011a1b1486a80d5062e0b4c93580c90c7e401c86b857f09ad184e6d384df856e4242051c6c521aa13ec037889121a60404774808d0212411c08590c501d60adc848804705de137c3ad80a289bf1b1407587c1102a433418b90c10caa228c26f83f30c26183439a489182023ba40468109208e042c86286c521aa13ec03780eb01aa034c22982b72122011c6d382ef0eb622443fe87c1062e130486690c10c7e1ab41f9854f28d91dde0d381ab200e04ac3bb480d87ee401a3b6d0fb02fe4a947ae47119c7a43ec331c17f0cc51b6e05182eb0db30fdc86046c581a2034c066907e8d0743ec331d32d1eb918ae2d190d68c53154c7ae4437a08e38ac87d817f246e3d72209c5b9017257b42918628867b067416e833c8337066c2a6894687ff45548a684ab22850da61a4904286cf521ca70413ba7221b54701876d02750b6e14092d884e728fc1b3422787fe089c2408273235e19d416d8b6906d233d4a51931f0b5e34b40288ad11632080417c43ff844e19d46cb836919ea0b6c5b48a231b0212e46ca8413195e102c385847707fe364a209cd81044e12e46ca8d9705b62da42098d9309663f2421b82cd1d4a216c42c85891a5a18f442188691ade52b435c83a30956462a21bc22709723f241c586751b2e0da467a82db07f641947b38401080a45d421b88f311fe02c47bd91ec886f0b6c5254413844e0b6c5b48a2307ff12f44ff4227a15e0b6c5b485891ade15145f5836919ea36541a4801918b2089c6c086db0bca1f1c3fb8fe8844f365416d8b690b1235bc5f5836919ea0fac7e4822715a10cf68c288ce85b70cf41b48cf505b610141ff8d6f1b2e102c657838b07fa06642098d530b1e10da2fac2d905c600a221bcd811bd61c7c857836919ea4c7c2d285af1a5a2b9431e8f571c860ae48ab441394464c2433889b7243612049818d530b1e4c7c2d282b71a5a2b940b243ff880a0da467a8125195e102c6cb42dba15e0ffc5f58d9706d233d46ca834908561fcc8d384131ade354c2c782da88272bec45d43ff8cea02e41b48cf51446365c34e83ff2562350c19f823f2086037465743ff9b02365c6ca8d9311fe11da1b4d2f306d109469d5889d0e8e382ca6d82510d050da64e68d9300322cbc6c086db17d60a446578c591aa60da46b795250c7a3f242598715167242fa1b4c7110a7a53ca1a7c3ed27910cf600c8c58867710641f687312739053e4a593a9067a053a19cc7090cf64542174c31f0bea12ca12bc4fd0a06463a11bc019007503862278ea32a560282032c01900ca316c13d823704ae314c380829d0e3222244278521111a1fec60f82a1054e0aa41f88a7d078e0f3407082e91ede3192174c01918b6307c25b8679171636a401d4257853a0aa4a8540658dfe006411b82a1054e0a74154827b0e3222244278257078e0f3414682e9238a00ec45a8065182a148433b86810672306a032c0190dfe1c64444884f238a00ec45a806514e6148433b868114f20ce6331872d0db1019600c86ff0e32222442791c50076038419c85210d0219dc00c8a9b0cce1574032816b08e23dbc12584d1253a2c5c4944065804a01945e743398dfe1c6444687fb116a2a6c5c084b71ede313a174c019182e29d407082e92a16312a174c019182e1bfc38c888d0ff60ba400c86ff0e32220c423803b28de410402788890e8e3dbc62b84b312fa1ae471d8e950962572a174ca9b170612dc7b78c5681c307dc58d820101c23f5c3628e6e84af1bfc38c88810fc209ec8cc8257180a305c8f18377218d095e00788b523321bfc38c88810fc2469c13d82570cc6064c60a8c031e22478c33b83770cb6175c9164257832630546018f49189d08de14e82a907da095c4c4950b046d0a66010958a84af006419c8b8904ae0fb453d9199084e0a84153829d0552104c174829906750ba68cc8b8902be29ec213924905d205ec19d42e99eb23d941748f6c86770da41ff834f06763ef21ffc33b1f890da67d7833ba80e0ffa19cc3ed23320a8414e92f884af00641f6919905420a7413d840506722e2412b8c6686730fb419c8033250e10dc00c8a7b2332109c15082a7053a0aa407084130c560a66406817d0825095e62c92cb06d200ec12b8c62846f0fb48cc82a1054e0a74154827b0032312c6288c032a4a313c14c82370676314a315cfbd069e3f12218c89700750ceea808430853326246259199084e09ec14c833b18a64814444884f238a00ec3158c4f0d0244cc74a910b069e42fa4b6c3772a012036708904520be0d3c82a472fa31627dc8c946c38d863aba351ccb91312329234dc3290a164afc391869a846b09d411a462b8e5e2d2a242cf4b1a65116e0fa8f7c81cf039c69c415d8b924c0a073c45b167a34dc0738cc9043a12140ae8510890b039c5978cc881cf) (ReplayFast.packedGroup 6 0x27c0bb90cd0852082c297879e813f040c823810101d63ec487d8eab0f464a0c3094067800a028c36280eb0b4e411c11c809f219e031c7158067163a1d543d2820720ba043c77485a7208e04dc80381a91eba0164002812d013e433c0638067093e028c3628e2b163a1d3c3fe80af21aa03342b685ed21a611941c48156826f027c86780a30d8a169c06380671c562c743a787fd015e001486a80d1026e06944f4861e821f027c86780a30d8a169c06380671c562c743a787fd015e411c00290d501a206ac087900721a604dc0d2856d0bd9031e05785a7208e00140808ee9018e04860d88f5d00a60e02063c09f219e1b1486a81011dd200142d3904704721fc43ad8791018e05dc1fa905d1f62048480340c7821602bc2d380a3088502be0d3809f219e1b1486a80c71c56019c50880af1dd1031e0d3809f219e00142d390470472028c36290d501d6042c08090c51dd21fc43b087650f4a2094ad590db0d864bdc866409f800a169c823823901461b1486a80eb018e38ac0858101218a3ba4046937921a201bc27d8359031e154c7ae81c3008a185404f875b0a5e2054866831d1d5e436a0c7c5a7208e031c71581011dd20d6408580050146110c0bb8fb1031e2912221d0c5208e433422192ce86b306c4314423983a6074486681771f61043e0d8810e818f169c82386631f62074403c806700d2001436290d501d64de486884fb06b2041486284df2506480486082390d06024c04790d3200e04dc0634683800a01e42d3904726f243441ac8105218a01a43318fb103a21b1486a84fb01d6019c26f92832402430434183f321991a0e03c85a7208e4de48688359020a431436290d509f6019c03487c10e9e184a331c00502664a8a033c5a7000a1bdc37980d100ce43ea30fc56d0c3d185600286f70de61be417586148c3f17b48694615a1124302309ce2b09bf028c956418f85fe04240c7904685ff38ac0bd8628831f05e4314410f8eee3d72005ce97200d001630982ff1dd2043c868800b0212411c36290d509f6028c07580d120ba15b4294881f0f26205c3ae84df21f2156400290d31eba15fc3bb92a5200e3e640c7461385fe3ba408790d11c561b1486a84fb014603ac9988dcc86b33ba471586c521aa13ec1ac44df81d603442ac80a121f2137a17fc00b014604040818e2b208e0bfc95686c521aa043c86884fb014603ac3a78759104a14ac402800b021e040408182ff093e433c8238105218a38ac36290d521a213ec03780a30d6a1adc86d852f219a1ffc2fd92c309c2434a297c40508521f04221898e893f040c8238105218a040471586c521aa434427d806f014603ac06a80d300864e1404085fb0e9e1d6494187fd104a127c35a86b721b61ffc35690cd0c7e074cb04964b21821954869449f8d8a435427d80a301d614ba17fd0470eda38aa087c0d50016436447094048017435c00590d105fe3ba40879047062f042430a410f811a01bc36290d509fa028c0758613021e1b1486a84fd093e38ac08590c506360c5c86690c11122207c40b875d0c3e434c2298ea31019187e07580d30caa369c84893a705ce0fdc34180a4893f1b1486a84fd06b3028c075835900f207dc05180d10cc512762a990ce821f436c24f90c5021638ac087904700de028c36290d501a2187c24e887b1042198e9418710893b127c862810f208e042c71586c521aa13f405180eb0d0a0d6405180d124ce4a0c24e8e3d0cc63ec230fd047011a1b1486a84fd014603ac309c0c925b1127e046806f0d8a435427e80a301d60c7435b95ab0d66207c40e90470eba0a049328109219a401c715803d0db50bfe00590d100de435c05186c521aa041408190c5208e127c869809305fe436c18e86b70d650bfe0808e2b0d8a435486b80a30c260bfc867461389fa381217fd0d30126040c82381d5020a43140808e2b00de1b1486a80a305fe430418b87430c261aca17fc05d21a604140808e2b0d8a435430f812705fe4bf42be41279c56049c848461f8d8a435427e80a301d61d3c3ac8805104a4b0c29786138bf61ad436b449f893e1d6441280a30d8a435427e87b8893f040471586c5093e4352005c6c521aa435c27e800b0c3e434c3098ee9020238ac44888212506127e270849e8c27435c36290d509fa184c3b288251121184e86b800b0c3e434c23280cd0c2638ac0858109218a411c18e831721b6430432a91d91b4e15648488f5d025e08bca8648a3a5063732341c1ab200d187e36290d509fa028c06888911042207c94188170eba187c8628105021e042c77490471c5615643418e3c8c3f1b1486a831b062e433486088a30c3e433a451c5ed0af2203230fc0d5271d127e24f90ce80171b1486a90d709fa002c7748101020622447158069208e1b1486a84fd014603ac40e861f24ca43ec4c890069123028c36290d50f7303ac294461f80d2208440e92830192000c040400b8d8a435486b84fd0146002c8238109138a38aa30ace2b0c2700f436290d509fa028c6e0400b811a1b1486a90d709fa028c06986130ffa03240348001001638ac08590c5238e434c30f84c105ce0bbc175863f21224e9c860461381461b1486a80eb25b1137e7ae877721a5028e86c80a30c2a028c06a90db09be4e3c86744df8d8a435427f80eb096238ac0858101218a3ba435b95810c25))) (q (ReplayFast.packedGroup 6 0x1eec3a780bd1f620054062c5a721ad02f609889e4815f02f40578001045502f6715803d1eba43540798045000a4ca2057d0d5007a3d740228005219e1fc43af8779029200f47ae8119023611aa051c4dd01463ba43af87610eba023407787810f4a02f4803945b015d02f600289de815f02bc0f7857f259902be868806f007a3d74002800121ae2c440ea80492542423418a8fb103d6495a051c03d1eba137402ac5591dd101262af82d2808f571c95b887c807b1274051800126aa38ac0578ee9007a03b4002804921aa16b42d1904721ae075405e90d30a06113c02a9007018e1ecc02380c51031011e21390d3008e12fc2b68e9703da433421490c50da22a1a063c0050f460316941935280ab06ac070404980aa00049aa8e2b009213e48e390d28147028c86980bda38e0152051c5bb21aa00049aa8e2b09f2028a057c001008e445c33a92590002011c88b80550a46154c4a440a38092127202ac00126aa38ac86880a321aa0f7c27d80f90a52015441040a3893a16b482385a321ae075400093551c5603d458890d100de0014256804301021d3c3aa9283002a1e947d887b3265e23348669269081a2ab2024c005237a571a023c0050aa6433c05190d500923ba40e09047037e401c0e781a701fa081c3d192832b8e011a051c04900cf4c847744049893a012407680ef1c5649dc82340498002028c7d893550092069c0028e2b142243542d68066814701240d38005000204a495190d726aa38ac50890d50b5a411c0ea933880cf411c99b8eaa80ab38ac00292c480130a440ba400580124354002800b8b5a411a004c055001200148238001018e028c71580af000201540029047018e087c03380bd018a1cc421380090146002c86882e7031a0c2418390c50fa2049a063c00900a2002c8688005208e07947d881e921ae157c29183df06a9019e02a8009000a411c0008215014638ac03380afa49240a47ae801f02f605c47d8406780020014823800900aa08540518e2b01f21cc4213800b21a213ec0378309031a4244181830700cd028e97d8be880cf431491090c080ab0024002904703823d7402a8e2b007e002c29183df27a6434202ac0510011002e00480510012148c00290471c56002c02a8f5d238e4a9c92440559c56002c8678005208e05ec7d881e51322401c8e3933d21a6146c86b85791659002e00290470aa63d740bd8fb103ca042c0ba8a9d1dba473c86c40098016433c0048fb105fe002c05190ce8013002c8678055014638ac004852307be001482380671dd1028e002930b208d019e0f28171005a019c4e24009800a411c93f8f5d1dd2264480381af03ca05c408b800b219e4de48e390d70012434a02ac00b219e0014823930b0016433c1648e2b01463ba400290470aa63d740bd8fb100aa434427d89c480ab1174085854f00a9028e2918005208e00047d3822b1c560f7c22e854f0aa63d740bd8fb102160152005cee901e6000400584ab0962434471590d9056e022415e9091004643141778da70ac61d8c86d87d3063a0d42005cee908e2148c00580a30ad638ac0248005208e019c6e040a3801638ac8628ee911461d7c40c882110a6369cad582e705d6424486d90c1045e30a419b82e521a618fcb254055a39e1292005cee90016008c02a909101464362052c9e51f61028e02482bd218a369c3af876510062094ad590db0ac60dfc868406789fe13f486d90b921ad00160028fb102f2019c7ae400593220014715806700f301e409a8001013f08ac2aa40799eba000480381a9288601448488ee921b20af4862889326e64332033c005008f38ac029800b80020222002c1f700f205fc87d8f5d02520014005817302e20dc407284a6801705fc7ae80790aa6433ca4990d1008603d400587510105002e400837e800b01e40fb817f1eba43ec1c592748003033406880050de6031c82380011dd20404715800b034e011c0bf84371eba0e0c02c896a808f000477481011c560414862806721ae031c82386c521aa028c075809f008e430204fc06903aa13f490092832559011e0008ee9020238ac0348105218a019c86b80c7208e075436290d509fa001437b86f30df203ac84483f3200e433404784292471002e000809f1dd1000603390d7018e411c36290d509fa028c075808d0a52207c40e88230eba1e94005820b01420004023803d0192424471582af218a0d04052400b82063d740639047015e03440d381ab0015040e36290d500ce435c063904709fa028c0758045036254cc05040c781a2034c06a8f3f018d02be03380050df215b42c186c521aa019c86b84fd000a03441fa90cd07f20e2c0f090c1015e3ba40808105020638ac8629047228e10a43d284370f6502be00280af034e0fe4860809107ea4334918806721ae07840878e2b02120484823410f8d8a435403390d709fa028c01e964e821704cc4f240af815e411c04f80c79dd2019c18b90d6815f027c77486c521aa019c86b84fd000a028c07581d5015e43340bb8fb1018e433c085859910761e0493786288217019c86b80d50abe4e3c86840c7aa661fc2057c06721ae075436290d503ee001407580d1015e081c1058429218a042c87d813302e102be03390d70d8a435427e80a301d61e9a04fc6c521aa019c86b84fd000a028c0808105020638ac862904700d2) (q (ReplayFast.packedGroup 6 0x29c2003d2051102469c4418859108e003c01d838b00aa001ca378a730512489453a40558b7216fc539828914e9001e11f82e7001e0e2c9028889109e220c42c83b5007629ac02a8405081a0fec16695af14f20e1c53a868b238a53347c083bb000d01569028881234e1bfc01d93ab0fca29e4345838714e90126a738645008f10145c2403f8cce101401f8a69081646e4535403f871629ec2a2803d928e24044c886ef0b9e44b403283e68047163c66d40158e02041c304400b806e008c13c4005a80e55dca1985828003000400284a108ce002c01e8554800b002c86780091c56000400a90d3000a143c02390d48017000486c845d1dba128430c860f0906153c06d8fcb0df500260048049208e0054985805109dd0026024800a800300fc024904700aa079401e800113ca00b409a8133001204ea01fc049208e015400a90d3007a3d7400281a700ba38ac01f80a5017a401c2d385ad21ae43541ef81db0af203e4891405d8092411c02a81e5000255740b84055a1a201248238fb100ba015401e8f5d1f62046400a90d321a2114c280806f0092411c04980670efe205c3ae90f9098215b431f806921ae15e48038081034e06f47748045014203c40538737218a0b9c11082cf247e4302040c049208e078c8df81a480d301242d3904680cf005486990d11f62114c2808055007a3d7408c806f0126001422881692b92435c80390cd21b20adc848804b00ce130440c8739044a1b62033c001012e3cd400a83f70c8101567d890d1002a434c01e8f5d000a38ac01f806700d20154a2340698092411c2d683de80cf3ec48688049208e01762af80c480ab202c40791d10eb2509c846404980ce02bc774804900d20202024c05500ce435407e801521a6140c0ea8093007a3d740028049036648ea024c067015e3ba405190cf00aa435407e801521a6140c0ea8005018e3ec402e804920e2436c18e8323218a4304075827d0d6a069c2969563040d012603380af1dd24344024805107bd012600a90d308a64a0c933806721aa03f401e8f5d000a12640248fd91c55017603380af1dd2028c867805d012a015486a80fd03aa163400a90d3007a3d7400280010f462084103820d2382069c0d483450176401c86282fb060a04c476b862129aa1602063c06700aa435407e81d5007a3d7400280c7218a038435a80eb21b603343c087a31159033601e8f5d0232028c8678055000a0332075c31500ce02bc77480a3219e00041948323219a430417d84eb087a0dd2070c03d1eba046405190cf00ce015486a80fd002a434c28181d5000a14b441088230f021e940b38451041a0ed48688427080e4e3c2e890cc818f00f47ae81190146433c02a806721aa03f400a90d30a06075404980050c4a436c063852d10421e04066c45120e24342063c03d1eba046405190cf00aa019c86a80fd03aa00141a290d9041a08643d190d10f021142051c067015e3ba486a801521a60014023808180a238aa033c05503aa00f47ae80050b82019a03cd1750aa9012602a803d0092157c03c4055a1ae028c02a862b015e03ac1ef4055a1ae00f47ae8005019a0384715803f01ea02043a8875d018e139c02a40c7800a00f47ae90d701c238ac01f80f501021d64412874f0f22028c86890d5015e3ba40778fb103a2031c07640efa1ae03340578ee900ba025486a83550146434400a90d30a02114c002803d1eba0384715803f01ea02043a7880509361c343ac882500de024c00081f301da073c11c81d3200e433409894071e6a0f6486d84610bfa00e41108733023a047c413941881db025400a90d30a02114c402849b00de024c0008815062a03a428f90db0d0a14aa057c03d1eba06c405740e1800208ac066d0cf002a434c05190d10a0200f47ae80050b46435407e80470a5238ac40f875d0ab203aa063c1ef260e401a051c51b0942119c01e93790aa9005600a8ee901c2411c01e8f5d0362028c0574015819a038482384dd21aa00f47ae800501da401c04781cf035203bc07980c7002a026c000831501d207d4866832924620c6c86d90c50caa0bec0fe82e481e700f407080ed038903be27d806f04bd03b600a80c703de0cca063c4dd21aa031c86784ab09f6038482380fd007a3d7400290d701da07541038529035220848039267009243d200ac4dd21aa031c86784ab09f6038482380fd007a3d7400285170992435c07681d5040e14a40d381a9103a401c00a8ed71f6103b6066879f01da001406390cf0f464a0cae38e2b24ce435c0709047007a43d4024801500f301e47d840ed818e433c25580cc81c3038477484dd21aa033400280c7219e03b471595c70eb220943a78805250603e4034816f01de3ec405e81e5200e023c07981db018903ce27d80c7219e026c0009269062a03a428c90db0d0a2c82077c0a5000a031c86780ed1c56571c3a7877d08a20312052c03d1eba045c08c80a481db0384075c0511dd1038601e8f5d01c2401c0d785ad015d0386046803d1eba001405e8fb10232169c86b81df01c2044418a91c721a22c442af925301da03c471590c5057a4362070c0bd1f62169c86b803d1eba046406390cf000a435406480cda38e4342064c4ab09f611442af8787101e4cfa063c03d1eba00142708ee9238e434426c90d5015e03cc0d881af208e401c9858e2b07be) (ReplayFast.packedGroup 6 0x58402a80f502e2171c33880e70aca12cc0ba85f902ee002415582a91cce450c85680f7009e020c3a8880108f21134227914d2732453a004c1610b8e005c02082bf001242b45b695a900a23c3a020ce251cf638dc5b6804f0f5e200423c844d089e3a149cc8e8a802f03dc00b90e5212a013c0418751100211e4226844f21de4e6487840178632010485a8043002e50e2020c041137e2db20bbc1610b8e16d40c683ed05760afc88f90a31cae013c35d886910d621c442c888510921fec5be89d71a76332c699822702ee2aac3218db9081e10348f795f0831b1bbc88a82a505da22dc202817716fa1f944468e53199905de69d8ccb01da089a0bac5c701ea12cc2b282690bd605d48ac82ad226505d6259856501ce45641f682b3053a05cc5be917b1d2a43dc441804328720c643eb874f045207620b9cccb06922efa0b8c1610ce23dd42fb85f10c6e0ac415a829f056e159425980011cce44548a1804328720c6400bc74f0ea249044008283002e11e207ac5c905225794332909301ce05c44eb8d3b199605cc1398bbf0692120470d85f70c6e0ac415a82b701be206c1138e49221a074c2068355083e010c07a844b221d05ce33b921f081105c61aa8ad309021c0c38c88830fae19942e492e10bee08fc13783a1027a0d720b7cf2d074204f49f4405582c201540b3d09301cd01560b0816f1912321c040867112d225940b38055047e3864640416f991225a44b2863b0c6e039c6438c8100ab481444487470d021f946f8811b00aa45ca0b4c0ff09fa0b6a0b3c481061609c20b0d0af02c2144469241619a4a349c07386ff0e3222343fd8881234e0e2c0b38161080a10643f28e072756330c33b8d1f1a42237c21541679a4e039c37f87191102469c4448747137a270c4e08b370b12344c0b38d210cf64eac91a941700aa1ae20b3c5450f52168c9e641619386349cab483fd032a0fec68982cd2386348409bc2cb05c241fa09ac5b70d02226444d889d108e21243a395291b7212ac35c41338926420a097c719110622243e28747019f465c06793f6825b04b4124834905ee04bc0db83a0825f1f5c3fa81b5096d04b612487c70f920dcc3fc81f90741049e2e283c91515048e9b18f928243061c0b08fc0823b369c0c881b882371a048bb4111907a3c8a087cc4716ae51dc64e405589fa0c6c07f82da80930064003403f8a8a160c49490591e65001e5368a7d007e29e453d800714e656dc2408a7514de1a04195804900ba00ea024ca6f007e29e453e8a711bf2227c738403fa12629cc53d8007807e001c01f8b6b009229d401d85b9021e29e453e8de7047e0dba01fc055007e29f202aca7d00aa043ca068a78821f064c53e810f007e0a4402a410f8076001c3988a7d0cf60fb49a4405da53a15144948065128d001e53e800714f5012601d85b914f62dac90a8883110221648d38a7d0d16012201fca7b007e042c535403f94a629ec02e920511121d1c01f90af27ee29e202aca7b14d601543f292050cee22047a591a714ea42bc7038a78807f481444687fb0dfe230445e8a530cce00fc538858927ce37e453c88950692474c25b86870d12103c12f403f8dfe42bc01e803f2719042e1488988820f28d49b1800e82073b6476a855f1d6d03e668d85971a7503ce00c8c2c81e34e7c7b940ef87160ee2076c70723d903ae2e585f681c30b7c83240cd946a0fea063c31304c602dc16c8038818b067433d8ea5214a0b3425d88d9080102f633d8675082502be0f08414814f19ec12840a5a4ea50cc09140a3a7123d2a040d21b090257e40d6406f8d3e00ea034c38b2af2049201ecc6512aa00f403780a3188a4814440882900d2313c0408192814715140cd89071e820d7a040cc3918561bfc7388c5707160a54040406f807a01bc63240818e2630e438b8c652aae2202034cc6500d23194240803d125a1c5c44091a7110620cc4aa81ad260630e44548c450a7a163c8bf88950cee1014363855d1196062c74e40678a6a485a01ecc65240a220c440824b10b2469c2a2803d189e36fc01d836700cd00f612585450c9e48cc2508c2b240a22048d3888310b2211c584801d07c600f401d8b6706ce315c389808107164ffa040c7130ee204f49028883108e52b453c8c2b187221644a989550dee02043008053014618441488c1b040221e4a818872814711c40278e830b460f049de86a90b2a12ec4c890a5272e3ca4349822500fa12b40358fea81031bdc3898129025e163444a840520ed00f61258545007a173c480403da40a220412591a70a8a13449de8a1f1b7e163437b8c4f112a0074202803c80df48144418859108e1bfc01d8069189e05040144069a40a222442786ff007630ac61c8fff00cf56dc62b406580b204ac0df815680bb109c0034055880a102c54d8a68800f003c1da803b14d61bfc9028883111222044238859109e1d1c8d3800700aa29cca3785b900ba29d434591c528a640ec3038f850d56141c22985712aa5017601d800714a64814441884714d6003c42c88890e8e22048d3805514e651bc2dc848f14f2003c9028883007629ac42c88890e8e22048d3800700aa29cc2dc8639115e1b8401d405594a6230c02a8a750e260a54459921f0b8e097433b93f729ce29e420286351efe0e2c946838f07cd015601d903b1f0a163425d8571277a))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c01c81a5047a07b40f182a11de63b442148eee821302440468c5f1dae3ae49998ef900ee1f5c1ce8427033e0b94768821f021212bc6d5817b00910b96048808d1de21f5c419808f01264a54172855f27622352172c08d012221846d582bf1df50b4e10986670206022c047809301221384273901526b64424a5e85b50b9e0d7c82988db07660664098870122062fa47dd87731c82156c43042cf8df20ddc1ce813d2ada229c7e5417980ee22343fd87d70426022c16e8a6113da084c04584bd00ee040c16e86690126024411f83a1073604f41bb93d72752581c202842d085607dc19f93f5256245d476b855509c219747dd867702f21f944764213859e040c1098e912745084e00c821314520b3c081803b2b7212e449542139462040c03b808f01224814441808d0f8a4ecc495883301260b4c481821313f226844f142d3820601dc213800f011e4814441838b011a1e7442382cf0b1227e42a282d311b61c4c37d85b511ba177c100847126fa06e2169c2cf020648144f18889109e201c4e442cf820601dc213800f01160b3c5048a31240a220c3e287d707160b4c51482ed1256006401d95e313c62bcc9c9839913921fbc46d42d3859e424c50442cf82063a440818077084e003c16788db05a60b941b58a7714310b4e0818077084e003c16788db0e26023c04990af141a28f42e39205110620cc1c593ff13f626844f342cf812602442df864880ef0b6c03b82cf165e5494081810b14190b3e03b82cf11060b4c174810313120bfc5158a0886071c9c70386772b7e236a17fc2d311060ba435a808b00320bfc139803a85ff0bfc169888305d2220c3eb830303b225e2181c6b5011609ca0ecc1d91f550bfe169801911060ba444091a70dee17242e38a3111b6381c20283fd1bca09a4032857685d3040c4c4885901260244323949114310b4e081898911062164049809105d2191c50c885901224ae446d8671043a57dc3eb87c505fe0b4c48942ff811a024417a42e98206262444187d70f8a023404889cd12f228244958019007647f425182f485a73eac48742cf852201de174807713520b3c48a8103011a0244adc899b05a6220c3e282f5047e22cc46d935d02ba2692172c103012602446ed9204859f0b3c03b89a90206024c04882d31106220442c91a7136a191c4d28a9b080a1f94703830685a7040c38c870313250b3e17489610206003c046809105a62454167899b0b92073c3e381d905e90b4e081800f01160b4c4ea899a85a7064c0814077803224dc849899b0e5a040c16989b5227601dc48a42d3803224dc849899b0e5a2694169898512290b6e38e8102859f0234048955a82070b3c16d8093011a02444d78909215e28dc17285451482193c4f5870905fe24bc1818a2d0c8e383c33d8855080a102c44e89810e4a46bca69858d0f6216bc14284a111ce264405b820102050c0e17f892f05ca022c25e42ff85ca290416d89af215e28dc0458093011a02441a493b30f861f2c42088710c8e28b4ac187a885cb0b3c1728908859f024c04782cf0f8620c418182ff14010c0e16787c31082024c0488a41215e28dc32388a914590b3e181892f05b626bc0468091276628dc8498a13117e0b3a181c08b011e023404880b90d3a284c1098a01060620d442a93a3145a0b746a18ec714c25482183c9a311b5084e05c808b033a47cc98283d318be084c26484868607023c04982ff93d6268452042efa272419c214911085db02340488a2927662692175d039201e180c81741058c063b2a080c08b01d20ed4047809118be404c79f8101020a0f241e38dee85d3006449b42e58b12280216dc9cd145a1cc400c8959235e4c244978a1305a7023404888b8859f00644ac42c9855613849368d4285570b7433489190a12497c32e42a5803230420a7c385029d0a5e33384ed09ea02d412542938cda4a4213fc06107d1036e04c809b01b2036c8304271808230b2131c4091a75022698580890202072a128c63d027e094212fca9110ae12c43a642518c7a1ed2125c09b14c508e60288435011108be6d98aa11ac108b63138fac844316245a24219803230d210ac3630941027e93b8109013d05c60b8863c841b1c4c1d8420b9d060aec2cd4207847e08b20fed233029907e67f18e7b02fa41ea0fac8970cce16ac47c41f3863e0ad470d41efa8de00ea0f5c19914c20d7c333825324be196a0f4c01907e107961b286dc839f1c149cd41c1826a381a024c1cf01ce07045538049087e0582024caab039e07940248aad047e039c0e08aa72276513c52c41e58032564400341cf80922aac35a81cf02c22ab4902888d0ff644ec52c898b2b2208fc55581c1154e042c1c5886f1525073e0e08aa70b92073c0ecc23f2605073e2ed8aab1ebe01020e1c67b081650241bc870b113222843eb885910ea1fec8fe864308b2047c21681b30ef5070655588cd119242bc0738aad02d3481433d941711121f9422a831b0e8e05a435c41bf8e0a4e82066d0a7019906f613f82e8836319d44bd41af8bae12d20b8c66d02e106ae2e98296835357e4149419b84b219420c7c03d18c501fe352807e831b4d2c2364177a91218820bac669084905c6396846281ef173c32540f58a261bf2041cdeb26120582021c70508161d12020c1610902002200bd0a72a46439a004c1612126) (q (ReplayFast.packedGroup 6 0x1c4564800d14ca04b40148a50801b01c4564803f15ae003455f858914a202f456f4071801a2afc038869d255501c653286b5007e2b5c0068abf156a2b7c30d81e7067100fe333803f27ce2b6a01fc03f15921724240921b260607cc15b81f5009100fe0388a65069200642ed8b130d6a00fc333800711d22b7c1b48a8f00ee0b342fa882d263e43ac7964077871600fc3338adf001a23a47b3906507f6100483f8405033243ac21580f7127626c43f986770e5501c601f86b5001a006400388e905ba259c11f8adf1362534406e8a8e807f4acc006cadf215e01c430d8ad70032001c0068ac915b600fc528812d14ca2ad4384807710b6226c046d0a501173ac43924077800615143278019246619d456485b915b6001c47488e31086179411f824d048a22940e18a8f26c652b41428471016e1b7a038c019000e003456490af15b600fc528812d14ca23a425e403f801a2b248578adb156a1c2401f88a915ad00fe0628855113a502403893aa801b42bc01f800c80e33454547403f95b61a744548a6515ae186c1a48ab51fbe1c2454780379a2a47b2006c8e9215e0034139867300321c84240805b005f528c2d280650d5100360178851215e2b6c5328349001a10ac2058a8f071600642a2848127262ad4024805d044e009c56b402fa15e2b6c532834900322944006842b08162a3c1c58405096e1f140da854527664e4c55a8481059a089c3f183eb09662c6402489292092124c0328f1c801b42bc56d80190ff21d1c240805d0c364fda005c3a9212609a402f925105660ad415686712b6e1204006800b09ea386c2d383ef01761594073804928162c1c373817d1fe1002e01785330b5a16ac298829d056a0ab439086670752017c338867504f2002c2a888c7262207a43578448805f0ea402f85ab261246bc13c800b0afa00bc11882330aa21bec38a915f27f1004e248849706a90046338931e801b120433885f92846386c04094b5007e0532001c10321020b6c00c800d00061f1403b808d0122243c9d990af12a500360018881234e006410982dd0cd201dc08193e7127e063c4ae8703060610142058a9b1269000e0bc839504260234048866700060034241848114ae15f42708efb056a3bc2006c7d7000608fc1d0813d2ada022c0bc855512521524008948b001900462aa85490dea55b4109866700ee109c045801125ce24ec46591e1042600d4333808b002500d633384cb139e1962009c8cb00ce4d8a008c1ff0b5a257a001c2130cce05e40018021003e120c18f801109a2003498f8296801b1f1404680910019004624182130cce1f140468091065a111402c8929001b003445f89210b1223ba006c9f30b1223f2001c08b0fae0b3c1098667000600dc01a85470aba133c2ea847b08de25443118ae48007022c3eb8077059e05e4444884f10661f1442382130c7e023c049808d0122042437486eb06f204041718f2d000615dc973847107d2003400983970bc63b8c761892513e619541fb93b30af63b9c34d8ede801b022c109810105c64b9c796808f012603042708f39072e400a001c08b04260b3c08082e300723cb41bc800d017e023c049813d029604ac09483a1128e0414924833101762fa4879921d01aa000c7fe89bb1bee406c0be8070800704a409582130022000c04786550cae13849818dbd02e21c4c2d0939911b604c417580c9022240dc7cb90331bfa157c48e40c98dca1ba4064860a826301dc04783cf07ae3fe48108429202d0326006808f05d63e348048ded201a3fd40be80c88223180c6fa8ffb1f22217480c41058116084c1718039025601dc213808f011a0f4c76486550cae07a476793b71b7a236c1e79399020a3b12080c3790dd2084c045813102f6040462f812b06be00e4981811102e105ee109808b011e024c048901526b604ac1af41018426022c26584e1063e05c40888039029604ac05d921d0806034c080417182f6040a098c3790dd2040c0458577026205c427092e7022205ee0c9897282e3024c048909b072e3d8a098c08d01223b6c1cb80128223040c109808b00661e3c2eb842f127609ec46d86770029042644091a70fae084c045839d027a15dc08486f50a923cb449d8677035e01dc081819312e63c4450c41098fae01dc1ce813d0aee022c16781790426109c04780930aaa04241718039022213840cf80c10e1e07a4432838f206a194c0b840c18116084c171803909c2067c27382e10cce01dc04994bd07ee0664098889704aa2fa413e817b01aa219425480c10dde0f9c154912b25ea4592060c0d5042601dc04986590b4a1ac414580c11c85067e03b808f01264094a5e83f7033209f417741118116084c17180390fae0e7409e8555011e024c04681111e0e3b2432a84cb271e0fdc0988f0f1e0a225c7818ebb0b4a3c2c391855f13dd0446045821305c600e43eb8077073a04f4167842702221c3c1e98657071e07a2088c08b04260b8c01c82e10fae0b3c049808d07ee0664098817b02221bec1f3865705523c7a0bdc077084e07a2088c7130f560f3c46d8213011a42bc56686b10c7a0442084c7d700ee0e7409e855501160b3c0bc88810426109c046809105a63bc462f8109033207ac46583cb07550426109808d0126024477b84cb0fae01dc1ce813d0aaa022c167938f07d2136462f8ef10212) (ReplayFast.packedGroup 6 0x2c8ca45408b84c22efc85780e71a76022c33b867b090a098a045c25502c234ec1308bbf0116321c1c590af01ce27642c48d1b0a8a193c25e8675235e0d5469987b10e1209942f2823f114a2a349b180c729a60684091426590b6226c4ab425581160e5412a42618106332c85780e7025a022c1ca82708117020c6658d3b0fb20032041d0af01ce4bcc5df821d185a020c59f85891a3615143988b2f112e34ec0b08d3306aa092433d85b90e12179442d889b0116190a041c731010509562ed827082d334ec384816101ce274c11382631cfa16dc8fb88991136227424a884710ea21243c6874727b20dec1be85210d76093418c8168849709bc132409b8132026c9ad423d87224eba0f5c09703320d7c33285f703d611f417183f7179d08661198bd283fb0ad409341e18ce24c0c2bb848103f905de7b8817680ab01545fe40ff81fe08646a2848103c2334434e8b470ce646bc558820106aa2b94a51931f0b5e014417c421981fe078466889e100320864113871d1106223442388590ff62ac411e8d4f0b7251bca56823f08e20e2c33a873d168e080443c85890866101469e9233235e0cfc1fe81a3018d08f607f8219044e1c7444687fb03c2334400c8c3507160b4443742198326089a0e1cf1112fe142c20583790ff61f7c3a5842b085a3eac8f180fb03aa070a07fc0ff1a8a2f1c11380192b7230d207fcbc7044e03fc10c41e1844e07840858d4483c3089c00c8c3501fe52445e340ff81fe173464640ff8e3a220c3eb90931aa20b9c4f080ff07360e841bb813d215215dc00492c700b503fe38e888d0ff6278411f950b26062ac42f48291168e4f6c66840af9be2078408d917306360d2c27e80af0829005634085b7076a1c7400a8df10236402c3f2888916da213c3a392851b7245cc27d80ff033d03ae23f80ea846b33bc70b8ce884670a54922423195e6098457c421fa63e166a109d24f2b72584a0e9c1d309fe03f40dbc417015f1fb40b840a18ce242aa022cfa908c213ca004c23f02f61f1c43580cf00120b3417882f506860d2c0578291047e05ec44d8a830e32220c3eb839b07421ba41bd81b7008a0282057c29104de097411f817b10d61ae433b921f127a092c04e817b10d62a0c38c88830fae0e8409e81b7015e45cc7ad8b32815f3d6c59540a185222a0c38c8889109e027433283b50a461adc050875f0eb64a1414186092bfa487c67b899f29ce07b422a4009847e05ec3e3886b019e0a44adc83b528764cd433b86bb0d720d0c1a5852300122a0c38c88830fae0e6c1d0837b015e0bd40db804501421d7c9428283042617bc87f829d218502be11f817b0f8e21ac067943b0cee1aec1a180ae8427172433285f10082158c15b829f0099002633283b508ca3bf422f82b5056e166c00440af852218fc11f817b11360ed45418719110622243eb884f07361ba41bd82d50f7a1efc94287eb2446182410994e7015e1152109cad319ed05ee1b9919c82d305ec2b04003800605a20fac003247507ce001906280d7000c03541ed80060a020f3c003106d0796001923c83c7000c62e41c3800654c20d2c003297d067e0018dae82fb000c39d417b80061cda0bcc0030e65032e00180ca82e3000c3b7413180061ce208ec003111d044600188868213000c940410580061f32081c00310fd040600c82910716039c0808161272604146178c0f16f6040c1a48afd282e162401d88f51845041608083b50081040e00c934b0716039c6178c0f16f6481437f8349111a45dca0b87fb0cee00ec219842b287604bc0fb840505c608fc8d595690469040600c82910bf6039c14a8f7f000210140808c2f181e16cc5bd41018006039cadc959117822e8437f87e5112a4f9494c40c99b6e040408180c9003230bc902888310b200ec2dc8639070e22bc37040c98206032408082490c720e1c5e09205110621645dd88af1221040e5be8881234e220c42c8019020630bc01d8c2720763e142c684bb277a0d542c78c2282072df444180c904921cb400c866d0a66040c8d78bbb17721a2c28241039532079469a40c9ab221cb400c8c2f240a220c9d280c88203006411f81011b6e03244418b7c820308fc4c380192102032642381ef28de3c9425c8bba818300349ca8201203d008e0118cee817f4e0c11340bba2023102049cc4517ae56e46b340918ece465a047c349105e4ff203bc01918922b046bd807719ca023c5ac871d11061f5ca3b8291193d023e03b8ce51af600646248731043602440478d6b0d3a01c4570929b1ebe47749fd8c9e81230064624823f00e235ac4c48249069e2f6a03bc019189235ec560882f0e36220c445888d0f3a1f5c3a487fb00ee2d64a3b8201028a050c7278183085a39740ee831b082e1f9c3c9875d023901de6bd8019105e312403b813d011e35ac849869d00e242a46bc8bdb047e09bc12e8ec1025e0ddc00b408f9af620bc38d8883003231247928bdb10b2211c5028193028219d46ba93e701b901de6bd8019105e1c6c4418859108e3124502890d1cba327c11f80711ad63c9471f8bdb01ba05046ba407184ea1504981403f96e62dbc33d8b76801b003433a8076801b00640388a651592003454f803f15ae001c1489463151d01de00691b9153d01c60068b2f153d00fe00689cd153d003600690af15b5003601f8019000e))) (q (ReplayFast.packedGroup 6 0x311c41780db18261c6c44687fb11121d1c07382011c9e0cfc03b8f2b1802054461f90932b6e12043388c45188212dc29c806f16fd05461c5807701b60064609842d080a30c40a8872d07fa311411980151881054606d8019182646bc5bf84b7188a3dbc14986390cee277462040e782a22d5c417801901b62c9c38d888d0ff6220c58080e715a62d3c7928aeb02aa2d54ac8823f0cea0e2c4378077077a2d4a0aac63910c505465a18b5716a2039c1da8493105e1c6c444884f11061f5c00c8b0102a22d3c4ee8f8f064e08a414187410f5d054607380191602424c5aa802716a61724981826900122baa073c01916020554073410f816e4eda06dc29101b605445978d69003201dc0b081671ae619d4a2f87db021e00320b3ca2b02c305445978d6917b200646238c9d0e62518c44b8d7282ab173458a4151965e039e00e801902aa30fa06dc0e701b635dc00e8d6681b7036c0a880e7003a055664b8b4f121a051455b415181ce036c6b484b917b232741bc940d28c235ca073c0e7212635da073c0db2126173464d40db80323114623801d212630fa064c019076a032400e8b29182a1dac54b40d18bae00cc1718391047a14347b040c98032032444191a0819303241da801d18a6034400787d71f5608fc1ab40d18e0a0ed400e800f01922d8c5f290af0cce36341a4871923a64ff444185230cee1f142c4807709a2197427882cd013a4eca064c3b5001e007438280c900321c64440888d234e070c5818589037630fa064c01908163b843828895277616340fb8fc3076a00745af818f03662432062c00f2b62555205dcc6f001e2e541a486ff12ea1d148e980b3880a148c16540ad8da641441df850b0d32075441c8170815302f40144055809229546be404980921a2c33c8d8c809f35f452a8d7e8093197c6c2404182c650246e1903e806f02b40598a9b07164d8c9eb937b03320d7a001c03700aa0064020816116d61c744418847000607bc617803b295a013c38e8883108e22048d388890e8e21641aa80c50192039a001c03700aa01040b08b6b0e3a22343fd8881234e22243a3888310b21f5c4239591047e0934054800301760d54064829101ce0124062d4ad0cf6460c19c8a20817700dc02a804102c202a40148002809304846634003ab721c74444874711060124662867500062cec26380ba800756e40248cc50b12345c4dc8003017712e407340498dfe56e402480bb1776245c00190af01cd01262a286ff0e3a220c42387710aaa2cec23880490b3e177a05dc71d1106211c00c813d24221ba42ef8471005e46ba054c1612b22093438e888310b2211c00c8d35153252b423880a91682162433a83c300ee0b344948355237204f43818ccd242201244b688788153058438e8883108e34d4a5684710b720064ac882071531010601b80550152176c2e680408153424c0738019127200ec0018c2e811719ec1324055806e015404585110522015404580a90cce00dc00c816101b6031405d858901a204562a2879b2466040613f805c81a3276c61140c581b614441c5871d1106211c00c816105ba4f5c832960722ea03141a99233114e15544328471049e030a062c0db097902ee57395b915f902a602a808b0cce1c8401b8511018a009402485af015202ec0688101022a2534202936f29623e9ca5981270aa21b2a08ac38b051a04541e383cd07fa17140cc815112a104561f083d5149904063778a5d02020f6c1e78a4c82031bc41c580191f4e0b141e586cd05c60fea068c05126aa072a05dc7210a2205841c583550032034c06880d50202129c05d86f10dde030c17186cd022a4c8c21c931f059504561eb83db079e04947e9914b20ba157c8ab40bb87160354080804901760ff41fd83e1298206644c882e3054e25440a885c48177035438e8883108e039c25383550032101408a85b50bae17842ef8a9908e2005444a858f02aa02ea08ac0d301860fdc8f94101852a1c4c2e7862e815300dc288838b0e3a22243a380e70c7a1e1414a871302021bec1d8894d05760afc15a85470a9219dc35281af00721ae49b185230152045207cd1c70a3a173c60340c5806e144401280dc811701540b08037032600dc02a80c902c1015601b801900aa03140b3871d11121d1c44187c501f2057411f80cf011503e62e480092605031602a83b50bb6010400c85c92bc22dea045c291181d015621f80190b9200dc073808b00aa1c140629303047e04ba079cf490385031601b85c9260608fc00c805504d23d7c5bd40558bb60152045c0190116220c3eb85db00aa172457081d9181d022e01b85db0032468402a4037806e03ca041c1f7027a02740e5403781162cfc0418ccb215e039c69d803702c203e40b4819d067a4fb49828d33027a07dc062885b10be0dcc3fd91fd085a345464341699a76020c6658d1b00920d540b48c8706f2102c8fd416981162cfc07c90af006e058469d80e713b2037405e8d3281f300dc0b0808b167e00a433388a9177e020c6658d3b215e039c0b0824906d2321c68d817306aa03e429e81690e260a544a6820d080a19dc40d403781162cfc69d8083199642bc073869d02e6095445483551a661c247ef867b006e321a12ac08301162cfc33885db1a760e5466589d9010212042f485f701f208fca68827082474c0c240826f04ba) (q (ReplayFast.packedGroup 6 0x311433285c90496579403d4043817a08fc0338043016a01dc37f812f00ce01bc34e8b930e3a220c3eb839b0dd22b4c5e18bd30fde000a05ec07100dd02d6037869d00322dfc38e888311121f143a38073019d010e03b83b500ce19942e4824b00de006403e840b008631140e787f7113610b478881f70cee24f47af823f063e07ac27081c68087019c021806708163b84037869d00320d245bf8bd3241e22ca054cf4b188102760378c9700fa336c03b814f1e92070c61f407d80fa2734597801900ce01dc37f809d240a0ddc1c58883111222044c487d710b2213c8d389f1192e30fc6b187e91aca16fc9b08f8520763bfc8fe8f5f0c0e089408f84590096155c2a1817c80fb2cbc03389cd1546262403b806f0436359439888c500f90276597806700ee01bc10d92050e62220c44094b910b2469c4c48d63244a359203ed5251acd01ee11f825d02dd01ce11f807080cf019c8578d7680cf01ec6b4848100de01ec6b48a03035a019c03d8d690ce217dc11f807700fa35cc33d806f0d3a2f648dc853119c601cc1a48ad527ed019e03d8d690ce217dc11f807700fa35cc33d806f0d3a2f648dc806719c60d249fb886910ce1f148d382f705e2502404e82cd193a13cc8328f672581028e1c5936307f60ff4170819501d101f6037807b1ad201f42e480351406083c2e486710d6a02168fa84cf024501f603d84811ad101ee03e8847015201ec23885df0bce16d411f808502ea2f6203dc0a900f61c7c037807d108e280c05a8bd9017254d46a192b1022608fc8dd93d9260a089c0ca80a2816b02d403e40a980de01dc0548d72816b00647928c46810b092405f407d90d21ad4501806f00f61c7c03e8085017a027405a80b909c22f6401480c314c24d6c7e58a8101ed030e23882cd297602fe00c8c46817b021405f807b0e3e01bc03b8a032bda13c46b980c3294a02f417080e9032a054a05ec07700f61c7c0378085017e57b46b994a509e2030c6a18bd90bb61ad450180bd27ee1aec671833f01aa03340af80e90dee18f4353865a8187133c03d871f0d6a280c03780d3019617d42eb839120e6030a065d1ad2a4647ca05fc47100ee148c26c91830d721e0c6b986770986089a042c07b0e3e01bc03b8a03030e2f6401480bf0bea0b8406586770d021574113807f0986021429184dd2336338c06a925725fe085c0cc895f007103561088f08810b01ec38f8a0300de289490b808526c6101451a8c9d0032338c8928c46819701ec38f8a0300de1ae49fb852319c6289490b84ed016a133c2658a35119502fe03d871f00ee280c0378a61017a1ae49fb852319c6289490b84ed016a132c47b40bd8cee1a0405f407d80f61c7c037807d03fe16c4a59407d80f61c7c037889910d2176c03b8a0300fa2f64014857d14c2232c7e584050802381c0cc822712b619dc39393f70e16338c5518c9c80fb01ec38f8077140601bc05c80bd1ae60b749588a61067e3f2c35d93d70cee293a03dc06f1bd64c246b4406f80de0034037807b01b61c74441807d1e4a296c33a8a95105e032cac8823f01aa22343fd87d711120b3c4378abb28be01da06ac9230c3a19d419f942525bd032e03d871d110601f4792806f157a12e452d407d803201bc003407b803201bc003806f148e20bc037807b212601f4afc8481035204f438e8abd11062224139921110b21d1c03b8abb0dd219ec552407da12620bc06d806f157a2a544688a5b06921c642e691d327fa1d144468a8509fe0ca43fd8ad308662ae410181fb023606da03dcab700df000c03d80db1a8201f40738ce3040200640988d77019635cc06a821500de089c31e8133092619e48c586d50d59035603d807d0262006491980db1a82039c6718201272201bc252813280df01ec03781311aee01f46b480e7019635cc07a867501b6350467180770e121f6423b8c9d080a0a5438980ee819701ec03e813101ea19d406d8d4101ce338c1008a0301960354072939100fe03e4099c2270c7a04ca065c07b01b603d40658a03028736a416e83571ece4f02098c4b901eb01ec03e8d6901ce036c671820100de051400c8bd904920e843ed87d710961fd49ec84b7044e35dc91986390a661cb47db909d283603d426b40cb80f601f46b480e701b6338c100806f028a08fc1d087db0fae212c42a87f501962f6425b8d7727b2089c14d8639122235ca065c01901ce01bc0a2823f07421f743a4807b00fa35a406d8ce30402280c6a0818302c63274133825907421f6c4258fe10bc2179c11385b508e21c4cac492e680fb039c06d807b19c608040378145212635dc03e823f07421f5c3fa84b704d22f6203ec0db00f6039c6718201003248cc24086710aee22cc981831f029a45a47aa950900a216ac2d782f880f7039c0378145105e050c0a882011cba4044727871b0ed6498c18d88831102222c1bd837d0f3a20a43a48ee50312060c1db807b00fa07740dc81910f2a1e643cb878102621fb4065816d0916105c2ca954082a320bc06d8cdb2126338472e823f11664c0c240867119ba172456e8cde8287039c037814501b6007438e88831112222c423879d0fae3c9431887470e92050cada823f049a05441008ba5097219d46708077077a005466f864d19b905467728189030605441f1813082a31d7c3ca88530372075c0c8406f8032) (ReplayFast.packedGroup 6 0x19c424084c5001e334c569853901fd01be1b6919f06b628d40d091f080bf2d7c5b1955116b9016e1248fe0802b2f9c5f78bdf002a2fca011cd8b1cfe51ba007c00f00de008c0289443021a0282025c7cf215100d62878214801f003c0378019004600d402d805f0532476c0ab812b04d2439a01ad233090219c40018e1b056a56dc8b480110b35003e01180810096003c31b84812bf206b401a8671010901be011815d001f008c597800e80cf01640328fa28097008c31d95252956003a011c1930096019c00c8c15000601bc5d38c6f19de03240d38705133248147af890d1102091c120813d10523e7c6678009004631344c194190292122c0bc877480df012c0338c6f0192267400784b9199e02940f48a9702c63f4c1ee863c80cf012c007806700de03240388be5143601cc444888d0e8e1fec6db8d8d249a02cc8cd407180de012c064801900ce003c6db870500e22e045f08719110222348d380f280e3102c0d38705271a00f450591a106f2102c4418881111a1f5c8d387e10ff6070c788897f037e563c21686950d2e4a540ef834703e901be0258067001e32a45ca8c8b234a22243a3806f215e32949fb86812aaa19dc9778ca080df003c05d8db71949019e02580670192322c0648ca912ea003c8d2888310660aac06284bb031612f44d0800880cf012c007800300e622048d3882900ce32a4645833d001239c48bf89a31941019e64a804b0032003c03787191102469c19e800900e2314c0338c3280e33d7c9b4874480df012c0078019080a102c9d48c530df20e441c9890d059241b2033c58f2405012e4c480670006012c6548acb237201bca6b821b027a071488d94071a9a0144ab684eb09d2058c4b783ac809701c44c4920500ee220441480090b12012c5a28c4d1491012e033807100ee243409e80092ada1624001911b014a01444b7890d027a086c88d84272372204c27485dd075a012c17c40778e622624aaa821b112e328c46293470d4501ce902960e80e34bcc03391b90a8a01c450e821b033a138a038c989215e27342a2864f0e6232549b8806f00e204f4494868d289a1cfc9de858d0b4e2254202919f089101c64c4890d242239745ca86a319461ba4247404b9ebe24340258119029248bc3d0820880df32a45b1876b1595019e10e95251312313c629873100ce086c462843080cf1cc410e95251312300c3828003189e1c5c44091a7110621646298b030b1200242a2864f1866225c01d800724660854002868d29fe385c4628163059a101404f825309060eb2031c5890011011e09a8e7c806f19a416e8a9b006e1b8c188404390d2219c42391a727b239f4a298f81250a067a015c67b00750026857806f00861a74023804300ce002438e888310b2211c0378019007601c40158c3e808f01bc021806700121c744418859108e01dc37f80471ae205046b3404780ce01dc37f807d00de010c004800f0e3a22343fd88890e8e220c3eb8847110a011c0318d652b2208fc090406380ce1c74037804300ee1bfc44091a711121d1ca0b918327560cfc291840500c5011e66d8cdf0cf60e2c13240438012010c047804700e62f44014806e80e7019c03e95b919b601ec6b2404780e601dc004804300ce011c0499416808f019c03e800f0e3a22343fd88830f8a337c5ea924d008e465a049c0670dfe01f4004800f0e3a220c3eb808f008622048d3885901260d2466f839b27560e2c374840511d60fea049c0670dfe01f4007871d1102469c441885917aa4eac1c58405244a08641fe407380e601ba047c04300ce01f40048019182600ec5bf807b8692505c03b407183de30fa021c04300323112021c067072a024c037807300ce00246b8871d1102469c44188590fae0e6c1bb80431ada489403b404380ce01f4004800f072a2b4c049400980ce006400480430126010c4fe806f01ba010c0048d670326019a021c06700f6064c037807d00ce01ec04795b900862e944cb80dc8087019c03d808f2b7201dc9028881234e22340378071049a091407980431726247c00a8bd3071602743f28405015102762e7871307161bec29d8295240a220c42386ff034e19dc34386890c66122400183e3248e101444a8745069a0272054c23307f90276902888110521bfc39193bb03aa079c0fa806b0ad1010e03d806700ee023c902888d0ff622243a388830fae211c021812100dd023e0338077240a22048d3801900fa304c047809d180215d47a486770151027603b808f0032250406e806e811f01f400c8c1300ce481444687fb11121d1c37f8b7f0692136c9c6958f188210149238c0080f701dc00489f500ce01bc9028881111a469c03d80dd013901ee0339205111a1fec444874700fa336c5e88349249a12dc04784db2336563c202840d081e1c8c33b86871ac603f464b8f7f2996173c0888713052a0e2c15d90c90c66427c8d44043847e019c004807d008601c4ac88cda80e3019c004806f1ebe56444fa8c970e3a05ec44187c70fee1f5c1cd837701ba2f448cb94012499010e11f80670012006403e8c3f182625048058c410b9e199c021871d111201c412c826703624eda038c747187e0e345bf404380ce064c64b8f5f187d002600c807d00ce01bc34e804319c2304c5d280bd047e00247af8c6c808701bc038806700861c7444187d70032)))) (q (q (ReplayFast.packedGroup 6 0xe2c9a593fb08020fecb03840522ea10ac7ee8cf080a719d41c5934b0dbe02dc05882fb0802581c043917509da15540298300811f19d4390896705b201ec98f953480f711ec03d407983261c7444188590b72001c00f9591047e211ca5684710e7a19d4390838b2696018c2d58078810f0e2c832960720fd01e6003867509da13d425d80b701624e5c02982cd06021004b038078810b46449734063803e0b440c9871d1106211c003810b00c64d2c1c584bd01a2350c0a18353016e4dec19792e680fb00e41af8f2d08762042031c5f3000d014e33a901d050a1324083401f8e3a220c4238019003e07bc11f88590076001c2dc94ad08e21cf4029871d11121d1c44180070cea493c25c84c70079014e0c9871d1106211c00c801f0076001c44487470cea42bc390803d098e0d8462d8713016a014a00fc193000e4d2c25e8193003e001c1b2810b00fa4d2c33a82dd20ca3d9c9588f6901622a3435082c2803f01f400c801f012e02644788f1300c5007e085807d03261c744418847000e0b741c590651ece100425e830114c22de48d1801f10ca25dc2da90990bbd01f60c98007269650dc06e40078216001a029c54526e224a4ab688a708e23cec04785de800f064c0038029004a36dc6f58667263e16bc165828f21d6005411e801d9982071200ac4210cce06644c883f701ee00e43308977035e0a340d582b51fa9001e00e871d1102469c441879d108e0e2c2ed80c9000e01f42a293710c9e006410a811516ce005438993ff0b6a177c238892900a6055c7b885370b1a10149098a6715ee21e45d84053925204f42a288c7052a17ec001864f26e215b41c5801f00a60214ae0823325461aa2042c38b084610849b1907f0416013412d808704460a1c87395a903ee1ebc0c581b90e81005611f801d0e3a220c4238003215e176c9b88019022a0f8c919854511121d1c42c838b0c7a005425994ad08e211d44948251053217649ff83cf07a23ee4042803900a60b1422b8411067e1eb43608bf6810b045c0d1941104ed01f6003801d0716000c004801d0e3a220441491a70b122ba457b8af10a7a39c4909818100fa2bba003c01d0e3a220c42388810716176c7928019000e05ac2ef94ad0b6a00ec04d81150012084c2c48aff135a2c12003c003003a1c744418f250032001c44687fb071611c4042805d215e00ec5b3803d0b72123c58693db183d021600e871d11063c944408829234e176c00482130b122bfc29e858f1ce2484c0c08b0500fb10140ac907880cf13d45f4859a8037019c00d800880cf0e9c03e806719d901f603e8009074e01f46c78d4b0d1e1c240428be30126027c39488a10ff610ac1a48db71b15027e0498d8f142a10142058ca707160ff41fd8195026d024e0428be300fa00246a58d8f1b0e42bc6c583490cf621b419c4085834e02ca030d35910ed006e03e8ced043a1cc400d93bd289a0184494401b942a01f4676821d003616742d387311b1e2d848d78897012601bc224407d80362d8403e8201159101f603e801b1b1e02141ca8a15215e48cc6c580610f36361c33d809f131a2f8a04fc545114e193c85791af050a16bc3578f4e80c3006c03080b5235d0216042801b9b1e352c0338ced0e12006c202840b024a329a00dc19d142a027c2c688cf27961be41fe83350176134c79e801a8177234c25d88cf059a361c8578e0f1b15027e50a819d00ce33b400c8c510e52226445087d710b21fec21681f7038a04f48fe839d194e1ba41bb812508020b3404f936309a64cec2b98d86813f06748f940678e62225c04f406197c6151414c87cf16c2363c006813d18a2000c05d8ca706f247f43ec87d50fba33b43f087490e62352c0b188771c4e061420281f7088e019c2248691057601840da868d0ed102ee5b08d8f001a0a4467682010a8a1f3c50a90af1b1626340808d86816b154c01740b396c202960528553058d029633a92f127e9027e6c395251b16363c33d91b904362b242728427013e329c0048d8f1a961a3c0b1853d295d027eace8cec813b10048f9845a812731445648a15080a107420c841b194e1c2ca3b87d5234e1ca42c687312ab1023e2da93fe810b2d840a28ac880fb0064628407b890611a203ac0570006352403a8d7f092619d4572863d096601248c540759a920e2c3898d8b1b1a1c7444080751266002203ac6751b161c74445874925e633ac39087130032313c001934b07161514463864f1d4e15143d88ac70d1a16bc2d288bb1ee22d7c01c81450402120c135818880af09a403a80570576542a02bc07500e619cc0758057094a000c3398481043d01de001931f0cd5015e15e82a30572015ca6e4075a69601cc339831300a203ac252800300320e2c173869d0352120498480b1016e055c0958129263e16bc54683fd1366087c12d83ad1c1a0be427b83c703a2041418c804c80e74d2c1c58231272501c68779129217619bc78e403799ae01c401b8cce80e31c7444187d700e2265400c8c11039208fc1d08481027a06b48548122806f0a9466b8071006e334c38e85b91106211c42c8f25295a51bc03a8ba2806f335c03889952b721c745d188831102211c8d38cd9006e003a038cb2500e2333c4ca85890012006466c8c112b722e8c25e8675215e334c1de8cd480e32c948498cd50e3a22243a385890012) (q (ReplayFast.packedGroup 6 0x5e4948019005d00060098019000e003c33a80030e3a2204414801704d20964133923300020a7415a82b30b764b7c93d91af0b4a16bc7b88009006a3a0c2a9801f005a171498a853e803f18b49238677080a1f9400f40358032004c91980170cea16ec96f927b001e09a48d785a51ee200242d780010566001c38e8881234e2b948e39247254e10142a9801f03fa484c2c78aae8063160c00440018cea4c7c018801704d2004c0018675000e000457282fd229619ac2a98a5f2bb201440784001801e005c1338019002648cc33a92df1e7649ec018915304d20b9c38982951fa235540008991080a01b4813801f112a1f940ed867703c618b488983050bfd00c6018801704d212e431e4031801e005c1338019002648cc33a85bb25be3cec1348259006a0214404829f0e263f446aa8991080a00c201ac29f056e003c001801323b6154c1b88ae50c7a14cc2cd4017802e46ba018c71d1102004c00f88950b1a1aa4004955700f1007e009809f000e04e200bc031003e11ec241800f2686005c2a78865052a1c7444687fb0cea027c0038387047200d44c8807529a610141e48235241a0b0201ac09f001e4d0c00f848308f63cec2a98013114a00c438980170a9e181409d867504723f7414a8007151207c4ae0840507ee0c3419f82bb1156049c54b40318cea003c5729343003e120c23d8f3b114a005c38e88811052000c00385530a9e12e431e822b0b5e01dc98f85a5006a138418880310d9e0124055807d279a195c004838f0b8a00b201acf57074a19fc38e888110520ed400980070b02095c004802d024e17140bf8ed7079a3a3c7118e351bf603f46ef402d95862abc7388aca803f007ca278017005a19d4001931f09ea01444b1402d801e007c05593430b9e19d4007801300324c7c27a9233021d007e0098019003e471c01a92a6803f003c00f82950bf6229433a802d009e1554001801300324c7c2d285af0f9e02d4276820b04be059402682f909ae1afc0ea84f703e5013e00782950e261bd437c8633263e1cd2016d3552ada24a40288f54803f005c33a8ae50006001c25c84b3009218f498f872e802f003c1da8013000619d400c82892a1212040d480eb2a1612948938551114a4c7c2d285af161e528c8f582f90b36082c12f86bf02ca016403280fb0552561c3a9804d075a13dc18c8b6d24560692009c0170cea02e42ff801329360c4415782ad056201da009c0170026007c23d8483235e00b42a79466805b02642344017801e027c00b80970132035c06c934d2091005e00f847b0906003c79d800f003e11ec241802d002e0a34009894d001e00b404090af000e007c23d8483002e03841468405084655cc0048055009e2f9202ac02d0102001c009800f0e3a22048d3888310b22254aab85711a8e44fc6a4404f81021c7444687fb013e001c677924d1b19004e857802d001e007c23d87ab0e26020438e888d0ff60ed4001809f000e18f4259804922b2462c1e783cb07a2154c87b916b1fe23e2c192811903ba013c0098493199e352455791ef0211013e00787130102001c07f8d830abe1152024c049009d00b6007801f08f600b43d587130dde199c24180810006027c00c87211b6e18f42d78553263e02249fa81cb0cd6138446b83cf14ae0b12016c01f0a9e007c01691af0aa616bc9fa402d801e2acc333801f0906020400c94fd005a01540a593f10e4100b633380810e3a22243a3809f000e02640168095133a249c96f895b0a46056c8cd815f0d92283a02ac38b0755007e16390af0162020400380551a920204003800f0e3a22044148889109e000c00c8d8d0716007c6bf8e710c2e002402e8d84803f003c38e801f1101015604080070162003c38e888100aa2f141c58be50166007c5ee40b381021c7444088291112213c0018019000e39c430b800900ba2f7a02ac0b300a9018e14a86670419015604080070162003c38e888d0ff622243a3838b00c649349fb8405248e0b2c02a40638102003c38e8881013e001c4cc803719de018c673801f8e260a5400f95570a8a0022059c081013e001c058800f0e3a22243a385230a6214d405980b7014633bc8c18ce8816f02cc29a85310a46020400380b1001e1c7444487472336028c5f2918317bd02ce058800f071614d4298800f0146001c0408d850a6a14c4007871d1102469c44188591b1a041c91292471afd02c6040871d11121d1c04f80072bde267449394710a46466c50740818ce2065c2408081056e0ad4001801111f102be1c586fa813f0a44007409b876a1c74444888d0e8e1fec9fb919b096e493419481d2812712f400440878b9e026c06980e305c2170a03cc0070441018e38e88890e8e0ed40578ee080a7503c432401f96ea1bea003c193000e018c00f83950e3a220c42386752b2208fc03c805328560c4c97c80b705b2021c04287cf000e19d418980b725f20b6438e8883108e021c04280b126964d54a1587210006031c54685310b4a02d42768009238e16240b28b490b1e2dc2043d34b0cea0c4c05b92f905b23cb416b80b128561c84238847b0bbe54a406385b5151a06340728b650b1223cc004405380f2007c0c99591047e001c9a580630e3a22343fd88830fae211c19f808f00a611c423d84830bbe54a42da86e9073a021c0c68b65067606cc2198cf0810f) (ReplayFast.packedGroup 6 0x3c02a8163003e0104713801b010a029c0fb806f11c9005e0058589001200140068145004e0a4400b40278a8a00444639371004e193c8d7801b08e2120c83e8039047e2294546401b816a24a200bc0050b72000c00585890012151400888c7001a051448d87130c9e0e2c75380af0bb62ce414a80170cf600d404287090402007c494801b0c1a481c357932d26d5007e238848302ee529c2c68dfe80370a5431685fb12520dc415d82bf116216b42d3924924fe0594038855f0759005e03c812d00e9002e01580bd0006002c00080050b72007c06980d10022012401f8709003611cc01688450faa178412480bb25e619d402784770816101400b82cf015100b638491a710820ce439290a50b2a110200dc7090b72177c3768f37047621142938321234e0ce439281ed0b150046001801b01b600b48498671001612048dc8ae5017a031400680bf0b12124c100800907d624a400884b3210a16b492480a0805b000c06d8001003600b4002803d215e00641d180d5096600ec24980d9018a00d406180470492163475a883e807b00242c4804901ba2b6400f402d8002036c016803d0012162400f80090b12000c2c78047215e02f201ed371007900b606480490b1200f4004401b81b619d40018045001600b400080c90092018c00d858901260012022c67525e62b9400184b901b602f406280cf0b12124c00484bd01aa12cc8a6803b00ae07a201dc63d231500b633a8ae5000646bc25c80db00161a04000863d0382011c202802d0012162406e402da4fa000c2a284bd0f6212cc142868d09061cba013c54b1ed5004633b8acf01a9002e33884812b6e036c572800d0032012c00580110bee15dc18f85b5000a19e401382a905760afc016814d037a00ec29185a31d6a3a1a01dc671090217dc2da8577000613d48f586bf04be013402c902909760c64ac388b11d0e0eb40fc8525020612ac742402d890219c49708019000646e4a8485ab0b4a16bca5182f902ca016403289a70181009e00180272a1216ac0de83fe804f19c400180672c0206f4a4a4011890219c400182b504d20042005c003090219c42fc8db1001604fa00dc0270cf21d5a002c045000a424c04f4005812e1ad400d80450ce61c842d280450036018400c803b0ce61c8400193bd238e01a405b8005015600b400682010fb216bc04d807301b603542598ae280d3006c34e804480c3011400d869d00d20022022c003005a018404f8001003601f404b80c70012163c02380db0a7a02e433a800501560264006956701361c4c8d7808f07160114980825900f5031e00d807d017219d439094a30aa64fb203ec0b700fa026c01680050156006401d87d9001901f600d91af013201a400485450f62193c03e858d0d523dc40d0867524f64f04063407d80c2001401680970e1202dc04f8003000202ac02380db001a0804187924680d3162405b40618972006e11b807d000a02ac857809f069200b400680970036026c205837900c1006e04b801b016e000c016802900d2004c00080090e3e16942d5848126ea163c8f5894f23b2059200dc00300fa001405590af013e00b404c800d012e080425b87f50fee1f5c4248019007604b40a287d90b1200041ce809b00120b3c3748545272644f406d40018002006a011c0010045030600080c0807f000401f400d80020032070c001045d0376000901e81b7000411340d980020bca06bc0010f6d03560008fc881a7000448240d18002242a067c001147103360008a32819700044d540c98002290a062c0011ab9030e0008c3a817f000467f40bd80022dca05dc00115e902de0008b6e8167000460e40b18002302a055c00119f5027e0008d988137000465a4099800228ba04bc0011ab102560008c76811300045fa408580022eba03ec00117e101e60008bf880ef000449840758002340a036c0011b3d018e0008d6080bf000465e405d8002319a02ac001173901460008cb8809f0004598404980022dda01ac001179900be0008b88805b00046ce402b80022c2a00fc0011699005e0008b1e800b4bcc00c80010e6200145b78013800200a4984801a800b00041488cb517e200ec0d38589237200243388545000a48cc006801b1ab2193c001814502c612841cf822d0d1a1e2c4e3400f80022fd45f8867b17f1001e0008c670056063a000d0af000e56dc000867100261204007826f078a4e6497080850006002c008c01100cd003e00384810002004c00c831f03c2005c9844007801e1c744448747013e001c0008013003e2ca447d8aed16be026c1a493f70dfe136c02f867700c62d6a00fc00f0e3a2224427838b0006027c00385890012012401a801f19d633a401b8cef046a009c71d840519ce1634017401f8092007c007871d11161d24444884f0716000c003802d1b0a35246c686171afe1c4c14a8ac7028a080443c9503030500d600780070b120024024838b00022f8401a8bde80934dc4009803d8032045201ac00f0e3a16240048881234e222442780030002001c5e28be50e06009c71d93ab17ba1634202802f84661aa2016d371001e1c7444687fb11121d1c0038349233612dc29182010f5200b450b809a805b001ca0b8ac4803f003c38e88890e8e027c0038001002600644a28943160630545c0803d0692466c04d8589282e148c00487a90075))) (q (ReplayFast.packedGroup 5 0x30a004c0a5000200349f380030052002400583b50026036c38385b7002a063c00783490d0221ac43380ed01be21248d3840d040a36e43048e7d0a0e010a00ac0a5001200a400980db000e4f9c0058f25105621a426d80c5005a260a001d3e72372029400080290012001c00580cb016602fc124800d1e4a21a444c8015012a004c06d87071c0e541473e86811fc20f94136837b06fa16442c986bb028e0c94001834b03c90056792882b189a00da009c08700fe3cf44af838b0146014c29a854f242d003e0c784db01b5002e05280350016006c8578013002200a40008079001e56dc2c780db09662b942d2802d2311002e05280770016007400f801b0cce003403c8db7010a00d429e858f2ace015498f90eb002a0b2a00fc01d032a029403b83af20fe0a3a00ec0a500ee08f444b8667263e16bc14790eb0039006e00380118e3e02943338012801746e433380a50065001e0088007001346e401240078036002411e800b003e1be400383fd080200e419a8514803f008c0154009814a002437a86f70dde5192004c01b003e002401586f9013a0ff200fc01b0e42029401080312aca16a474f80270802007c7e54027a3e6007c7be8fa28043006c05286f90802477c87382df0bea3cf400081c709c217da00dc01b004d002e00580210055009e013800980220022019c731002500be02d807880071234001402d8926000a004c585001100ae2c38008804f1324004402389a20022010c4d50011007e2668008803716740044011833a0022005c54b0011001e2a68008800b006400286672372004403f85cf2682001cadb8001246604540048589017a00ac027800b002e02ec0a183dd04ce4eda00bc2490ace19dc9c182cd232e024453f87c68017173c3339341004200cc0cd893b017619dc2b34007800a004439685330d790016857801900220014adb8000800b002c2c48009000a001c0c78017109a1f7c06b8fa123fa02240138050802f002c2c48009000e00142ed8023295a46bc238801a800f00142dc800b0b120024001801700ba030c0038709003e00bc016847108ea11cc494813d001a00ec422878910ce178433e91830d76090c29384b1068601ac0c2403ba34e2104046402d8b72177c51388450976469c9f193bc803f19d48d784770f62006c20284830509005e00285b9001616240049371002e038400f92f3235e1ec400d84710906177c7e58285109a210c20287fb0fbe022c03a805f039a10b200fc00b002e00142dc801f001a16240048545028a0a6448d855500aa11c4a8391fc803f002c006814500161624004801701c200142dc85450c9e4dc448d8079006a) (q (ReplayFast.packedGroup 2 0x405293e72372000c03a806d069200a400c805d0492005c79280db0fea16dc01784b70106281a001c01927ce02940018001005218fc003800b00120034124800f019a01441bc870b29a215bc821840b0b22164c2de85b7068e0d0408e80ac801f159c00b868101b50036003800b031e02c41a494f50b1e) (ReplayFast.packedGroup 0 0x1404080110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40267 : (runProg 6 (evenMask 217) (s40267,get4 s40267 0) p40267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7310 u28 28),(R u1 Z3 1)⟩,⟨Z770,(R Z4643 u124 124),Z770,Z770⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5319,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2629,Z6780,Z2629,Z2629⟩⟩,⟨⟨Z163,Z3858,Z7471,Z163⟩,⟨Z935,(R (R Z4801 u76 76) u100 100),Z935,Z935⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5449 u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2830,Z6866,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),Z4105,Z7660,(R u71 Z361 71)⟩,⟨Z1109,Z4944,Z1109,Z1109⟩,⟨(R u7 Z1990 7),(R Z5651 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z6990 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z568 u44 44),(R Z4363 u124 124),(R Z7821 u52 52),(R Z568 u44 44)⟩,⟨(R u57 Z1251 57),Z5202,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5855 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,Z7155,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7353 u28 28),(R u65 Z22 65)⟩,⟨Z811,(R Z4703 u124 124),Z811,Z811⟩,⟨(R u93 Z1590 93),(R (R Z5354 u100 100) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,Z6801,Z2655,Z2655⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z7520 u52 52),(R Z269 u38 38)⟩,⟨(R u84 Z1001 84),(R (R Z4837 u76 76) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5494,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2854,Z6889,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),Z4223,Z7712,(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z4965 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,(R Z5694 u100 100),Z2024,Z2024⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z7029 u52 52),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4451,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5235 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6713,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3470,Z7197,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,Z7404,(R u1 Z38 1)⟩,⟨Z869,(R (R Z4731 u124 124) u127 127),Z869,Z869⟩,⟨Z1652,Z5392,Z1652,Z1652⟩,⟨Z2735,Z6823,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),(R Z3987 u76 76),(R Z7568 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),(R (R Z4882 u76 76) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u38 38),(R Z5590 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z443,Z4284,(R (R Z7746 u28 28) u52 52),Z443⟩,⟨Z1184,(R (R Z5001 u100 100) u127 127),Z1184,Z1184⟩,⟨(R u57 Z2099 57),(R (R Z5794 u107 107) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3327,Z7071,Z3327,Z3327⟩⟩,⟨⟨Z689,(R Z4491 u100 100),Z689,Z689⟩,⟨(R Z1364 u28 28),(R (R Z5257 u100 100) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7444 u28 28),(R u65 Z70 65)⟩,⟨Z897,(R Z4780 u76 76),Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z5414 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2771 u125 125),(R Z6843 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4039 u76 76),Z7607,(R u71 Z329 71)⟩,⟨(R u93 Z1064 93),Z4921,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1957 102),Z5629,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2930,Z6952,Z2930,Z2930⟩⟩,⟨⟨Z500,Z4319,Z7777,Z500⟩,⟨(R u84 Z1219 84),(R Z5045 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2208,(R (R (R Z5816 u107 107) u124 124) u127 127),Z2208,Z2208⟩,⟨Z3376,Z7102,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4604 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1390,Z5300,Z1390,Z1390⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6757,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3572,(R Z7270 u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7324,(R u1 Z7 1)⟩,⟨(R Z781 u48 48),Z4679,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1559,Z5324,Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z6786,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3862,(R Z7477 u52 52),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z942 u20 20),(R Z4808 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R (R Z5453 u100 100) u127 127),Z1765,Z1765⟩,⟨Z2834,(R Z6872 u52 52),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z365 71),(R Z4115 u124 124),Z7673,(R u71 Z365 71)⟩,⟨Z1121,Z4949,Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4368 u127 127),Z7831,(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),(R Z5206 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5859 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3432,(R Z7165 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z7370,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4711,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1614,(R Z5359 u100 100),Z1614,Z1614⟩,⟨Z2660,Z6807,Z2660,Z2660⟩⟩,⟨⟨Z284,(R Z3927 u100 100),(R Z7525 u28 28),Z284⟩,⟨(R u84 Z1005 84),(R (R Z4846 u76 76) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1817 u107 107),(R Z5498 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2872 u127 127),Z6893,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4235,Z7717,(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5698 u100 100),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7040,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4459,Z653,Z653⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨(R u112 Z2490 112),Z6718,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3489,Z7207,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7415,(R u1 Z42 1)⟩,⟨Z882,(R Z4745 u76 76),Z882,Z882⟩,⟨(R Z1656 u94 94),(R Z5396 u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6829 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4001 u76 76) u100 100),Z7585,(R u7 Z316 7)⟩,⟨(R u84 Z1021 84),(R (R Z4892 u76 76) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1899 102),(R Z5595 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2910,(R Z6922 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R Z462 u42 42),Z4297,(R Z7751 u28 28),(R Z462 u42 42)⟩,⟨Z1197,(R Z5025 u107 107),Z1197,Z1197⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5804 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4499 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1373,(R Z5281 u107 107),Z1373,Z1373⟩,⟨(R u121 Z2538 121),Z6740,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R Z7448 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4784 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),(R Z5431 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),Z6848,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4044 u76 76) u124 124),Z7613,(R u71 Z333 71)⟩,⟨Z1077,(R Z4928 u107 107),Z1077,Z1077⟩,⟨(R u102 Z1966 102),Z5639,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,(R Z4323 u100 100),(R Z7794 u52 52),Z515⟩,⟨Z1223,(R Z5049 u124 124),Z1223,Z1223⟩,⟨(R Z2213 u44 44),(R Z5826 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4614 u107 107) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1421,Z5304,Z1421,Z1421⟩,⟨Z2589,(R Z6762 u52 52),Z2589,Z2589⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,Z7332,(R u1 Z14 1)⟩,⟨Z787,(R Z4686 u124 124),Z787,Z787⟩,⟨Z1571,(R Z5343 u107 107),Z1571,Z1571⟩,⟨Z2643,(R Z6791 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7491 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4812 u76 76) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,(R Z5478 u107 107),Z1771,Z1771⟩,⟨Z2839,Z6877,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z369 71),Z4193,(R Z7691 u28 28),(R u71 Z369 71)⟩,⟨(R Z1127 u94 94),(R Z4954 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7002,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4434 u107 107),(R Z7846 u52 52),(R Z625 u29 29)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5213 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2415,Z5863,Z2415,Z2415⟩,⟨Z3441,Z7181,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7381 u52 52),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4719 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5382 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2664,Z6813,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z289 102),Z3959,Z7539,(R u102 Z289 102)⟩,⟨(R u84 Z1009 84),(R (R Z4871 u76 76) u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1831,(R Z5502 u127 127),Z1831,Z1831⟩,⟨(R Z2876 u127 127),Z6898,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4248 u124 124),Z7731,(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z4989 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z5702 u100 100),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7046,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z663,(R Z4465 u127 127),Z663,Z663⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5246 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u112 Z2500 112),Z6723,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z7427,(R u65 Z62 65)⟩,⟨(R Z886 u20 20),(R (R Z4749 u76 76) u124 124),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1669 1),(R Z5406 u124 124),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2757,Z6834,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4017 u76 76),(R Z7590 u28 28),(R u71 Z320 71)⟩,⟨(R Z1044 u29 29),(R (R Z4896 u76 76) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1905 102),(R Z5620 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2920,Z6934,Z2920,Z2920⟩⟩,⟨⟨(R u106 Z484 106),Z4301,(R Z7760 u28 28),(R u106 Z484 106)⟩,⟨(R Z1205 u20 20),Z5031,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5808 u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z4504 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1377,Z5286,Z1377,Z1377⟩,⟨(R u121 Z2547 121),Z6745,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4791 u76 76),Z907,Z907⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6856,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4060,Z7622,(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4933,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5643,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4345,(R Z7801 u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1227 84),(R Z5053 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2297 46),Z5832,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4625,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5308 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2607 u122 122),Z6768,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3613,(R Z7292 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7346,(R u1 Z18 1)⟩,⟨(R u112 Z799 112),(R Z4691 u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u93 Z1580 93),Z5348,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2647,Z6795,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7505,(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z4833 u76 76),Z969,Z969⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨Z2848,Z6885,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u100 100),Z7705,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4961,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5684 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7017,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4445,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5218,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2423 u48 48),(R Z5869 u124 124),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3447,Z7189,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3743,Z7396,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4724 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1639,(R Z5387 u107 107),Z1639,Z1639⟩,⟨(R u84 Z2699 84),Z6818,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3974 u76 76),(R Z7550 u52 52),(R u102 Z293 102)⟩,⟨(R u84 Z1013 84),(R Z4878 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5506 u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6905,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4265 u100 100),(R Z7735 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z4997 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2076 112),(R (R Z5706 u100 100) u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨(R Z673 u30 30),(R Z4481 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1358,(R Z5253 u100 100),Z1358,Z1358⟩,⟨(R u57 Z2512 57),Z6728,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7225 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7437,(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R (R Z4772 u76 76) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1677 1),(R Z5410 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2766 u125 125),(R Z6839 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4030 u76 76),(R (R Z7595 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u93 Z1054 93),(R (R Z4900 u76 76) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1951 102),(R (R Z5624 u107 107) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2926,Z6943,Z2926,Z2926⟩⟩,⟨⟨Z493,(R Z4307 u124 124),(R (R Z7768 u28 28) u52 52),Z493⟩,⟨Z1212,(R Z5035 u127 127),Z1212,Z1212⟩,⟨Z2202,(R (R Z5812 u107 107) u124 124),Z2202,Z2202⟩,⟨Z3359,(R Z7093 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4508 u100 100) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1386,(R Z5290 u124 124),Z1386,Z1386⟩,⟨Z2556,Z6751,Z2556,Z2556⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R Z7466 u52 52),Z141⟩,⟨Z915,(R Z4796 u76 76),Z915,Z915⟩,⟨(R Z1735 u38 38),(R Z5442 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2826,(R Z6861 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),(R Z4086 u107 107),Z7636,(R u7 Z341 7)⟩,⟨Z1103,Z4937,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5647,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6977,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,Z4355,(R Z7815 u52 52),Z547⟩,⟨(R u57 Z1239 57),Z5193,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z5836 u127 127),Z2310,Z2310⟩,⟨Z3415,Z7145,Z3415,Z3415⟩⟩,⟨⟨Z759,Z4635,Z759,Z759⟩,⟨(R u93 Z1490 93),(R (R Z5312 u124 124) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2612 u122 122),Z6776,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3617,(R Z7297 u28 28),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7314,(R u1 Z4 1)⟩,⟨Z772,(R Z4644 u124 124),Z772,Z772⟩,⟨(R (R u93 Z1499 93) u125 125),Z5321,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2632,Z6782,Z2632,Z2632⟩⟩,⟨⟨(R Z164 u20 20),Z3859,(R Z7472 u52 52),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z4804 u76 76) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5450 u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2831,(R Z6867 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),Z4107,Z7667,(R u71 Z362 71)⟩,⟨Z1112,Z4946,Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5652 u124 124) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z6992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4365 u127 127),Z7824,(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),Z5203,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5856 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R Z7156 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7355 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4704 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1591 93),(R Z5355 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,(R Z6804 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R Z270 u38 38),(R Z3895 u76 76),Z7521,(R Z270 u38 38)⟩,⟨(R u84 Z1002 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u100 100),Z5495,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z401 1),Z4224,Z7713,(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),(R Z4979 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5695 u100 100),Z2030,Z2030⟩,⟨Z3231,(R Z7036 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u93 Z644 93),Z4453,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1316,(R Z5238 u107 107),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6714,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3471,Z7199,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7406,(R u1 Z39 1)⟩,⟨Z871,(R (R Z4732 u124 124) u127 127),Z871,Z871⟩,⟨(R Z1653 u94 94),Z5393,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6824,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3988 u76 76),(R Z7576 u52 52),(R u7 Z312 7)⟩,⟨(R u84 Z1018 84),(R Z4889 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1895 u38 38),(R Z5592 u100 100),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2905,Z6918,Z2905,Z2905⟩⟩,⟨⟨Z446,Z4289,(R Z7747 u28 28),Z446⟩,⟨Z1186,(R Z5021 u107 107),Z1186,Z1186⟩,⟨(R Z2105 u42 42),(R (R Z5795 u107 107) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z700 u110 110),(R Z4492 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1365 u28 28),(R Z5277 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2524 57),Z6735,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z7243,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7445 u28 28),(R u65 Z71 65)⟩,⟨Z899,(R Z4781 u76 76),Z899,Z899⟩,⟨(R u65 Z1695 65),(R Z5415 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2800 126),(R Z6845 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4041 u76 76) u124 124),Z7609,(R u71 Z330 71)⟩,⟨(R u93 Z1067 93),Z4922,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1960 102),(R Z5630 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,Z4320,(R Z7780 u52 52),Z503⟩,⟨(R u84 Z1220 84),(R Z5046 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,Z5823,Z2209,Z2209⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4607 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1391,(R Z5301 u124 124),Z1391,Z1391⟩,⟨(R (R Z2584 u52 52) u58 58),Z6758,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3575,Z7271,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7325,(R u1 Z11 1)⟩,⟨(R Z782 u48 48),Z4681,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1560,(R Z5325 u124 124),Z1560,Z1560⟩,⟨(R Z2637 u52 52),Z6787,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z194,Z3863,(R Z7481 u52 52),Z194⟩,⟨Z943,(R Z4809 u76 76),Z943,Z943⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨Z2836,Z6873,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R Z4116 u124 124),(R Z7687 u52 52),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),(R Z4950 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z6998 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,(R Z4421 u100 100),(R Z7832 u52 52),Z599⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5207 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R Z5860 u124 124),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,⟨Z3433,(R Z7172 u52 52),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7377,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z4714 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5360 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z6808 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z286 102),(R Z3939 u107 107),(R Z7528 u28 28),(R u102 Z286 102)⟩,⟨(R u84 Z1006 84),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R Z2873 u127 127),Z6894,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4239,(R Z7721 u52 52),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u38 38),(R Z5699 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7042,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4461 u124 124),Z654,Z654⟩,⟨(R (R Z1336 u94 94) u122 122),Z5243,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6719,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3491,Z7208,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7416,(R u1 Z43 1)⟩,⟨Z883,(R Z4746 u76 76),Z883,Z883⟩,⟨(R Z1658 u94 94),Z5403,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2746,Z6831,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4002 u76 76) u100 100),(R Z7586 u52 52),(R u7 Z317 7)⟩,⟨(R u84 Z1022 84),(R (R Z4893 u76 76) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1900 102),(R (R Z5596 u100 100) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2911,Z6925,Z2911,Z2911⟩⟩,⟨⟨(R u106 Z473 106),Z4298,(R (R Z7752 u28 28) u52 52),(R u106 Z473 106)⟩,⟨Z1198,(R Z5026 u107 107),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R (R Z5805 u107 107) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7079,Z3339,Z3339⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4501 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1374,(R Z5282 u107 107),Z1374,Z1374⟩,⟨(R u121 Z2541 121),Z6741,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7249 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R (R Z7451 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z4786 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5434 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z6849,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R (R Z4046 u76 76) u127 127),Z7615,Z334⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨(R u102 Z1969 102),Z5640,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,(R Z4324 u100 100),(R Z7796 u52 52),Z518⟩,⟨Z1224,(R Z5050 u127 127),Z1224,Z1224⟩,⟨(R Z2214 u44 44),(R Z5827 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4615 u107 107) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1422 84),(R Z5305 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2590,Z6763,Z2590,Z2590⟩,⟨Z3610,(R Z7276 u52 52),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R Z7333 u28 28),(R u1 Z15 1)⟩,⟨(R u112 Z788 112),(R Z4687 u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1572,Z5344,Z1572,Z1572⟩,⟨Z2644,Z6792,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,Z7494,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4826 u76 76) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1773,(R (R Z5479 u107 107) u124 124),Z1773,Z1773⟩,⟨Z2840,(R Z6881 u52 52),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),Z4195,(R (R Z7695 u28 28) u52 52),(R u71 Z370 71)⟩,⟨(R Z1128 u94 94),(R Z4957 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R Z5681 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),Z7009,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z626,(R Z4435 u107 107),(R Z7848 u52 52),Z626⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5214,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2417,(R Z5864 u124 124),Z2417,Z2417⟩,⟨Z3443,Z7182,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7382,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4721 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5384 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨Z290,Z3963,Z7541,Z290⟩,⟨(R u84 Z1010 84),(R (R Z4872 u76 76) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5503,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2877 u127 127),(R Z6899 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4250 u127 127),(R Z7732 u52 52),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z4990 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R (R Z5703 u100 100) u124 124),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3317,Z7048,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z665 46),(R Z4466 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5249 u100 100) u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6724,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3503,Z7219,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7428,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4768 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5407 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z6836,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4018 u76 76),(R Z7591 u28 28),(R u71 Z321 71)⟩,⟨Z1046,(R (R Z4897 u76 76) u127 127),Z1046,Z1046⟩,⟨Z1911,(R Z5621 u107 107),Z1911,Z1911⟩,⟨Z2921,(R Z6936 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u106 Z485 106),Z4303,(R (R Z7761 u28 28) u52 52),(R u106 Z485 106)⟩,⟨(R Z1207 u20 20),Z5032,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5809 u107 107) u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4505 u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1379,Z5287,Z1379,Z1379⟩,⟨(R u121 Z2548 121),(R Z6746 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R (R Z7255 u28 28) u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z7462,(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z4793 u76 76),Z908,Z908⟩,⟨Z1715,Z5439,Z1715,Z1715⟩,⟨(R u126 Z2816 126),Z6857,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4064,Z7624,(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4934,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5644,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2957 121),Z6973,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4347,Z7809,(R (R Z543 u76 76) u107 107)⟩,⟨Z1228,(R Z5054 u124 124),Z1228,Z1228⟩,⟨(R u46 Z2299 46),(R Z5833 u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3410,(R (R Z7135 u28 28) u52 52),Z3410,Z3410⟩⟩,⟨⟨(R u71 Z749 71),Z4627,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1484 93),(R Z5309 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2608 u122 122),(R Z6769 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3614,Z7293,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7347,(R u65 Z19 65)⟩,⟨(R u112 Z800 112),(R Z4692 u127 127),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u93 Z1581 93),Z5349,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2648,(R Z6796 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4834 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z5485,Z1788,Z1788⟩,⟨Z2849,Z6886,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),(R Z4217 u107 107),Z7707,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z4962,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z5685 u100 100) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7020 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4447,Z632,Z632⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5219,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u48 48),(R Z5870 u127 127),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3449,(R Z7192 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3753,Z7399,Z35⟩,⟨(R u65 Z856 65),(R Z4726 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,(R (R Z5388 u107 107) u124 124),Z1640,Z1640⟩,⟨(R u84 Z2705 84),(R Z6819 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z294,(R Z3982 u76 76),Z7551,Z294⟩,⟨(R u84 Z1014 84),(R Z4879 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,(R Z5507 u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6907 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4266 u100 100),(R Z7741 u28 28),Z436⟩,⟨(R u71 Z1174 71),(R Z4998 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R (R (R Z5707 u100 100) u124 124) u127 127),Z2083,Z2083⟩,⟨Z3323,Z7065,Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z4482 u100 100),Z679,Z679⟩,⟨Z1361,(R Z5254 u100 100),Z1361,Z1361⟩,⟨(R u57 Z2515 57),(R Z6729 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7439,(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z4776 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1680,(R Z5411 u127 127),Z1680,Z1680⟩,⟨(R Z2767 u125 125),(R Z6840 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4031 u76 76),(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨Z1056,(R (R Z4901 u76 76) u124 124),Z1056,Z1056⟩,⟨(R u102 Z1953 102),Z5626,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2927,Z6947,Z2927,Z2927⟩⟩,⟨⟨Z496,(R Z4310 u127 127),Z7769,Z496⟩,⟨(R u84 Z1213 84),Z5042,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2204,(R (R Z5813 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4510 u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1387,(R Z5291 u127 127),Z1387,Z1387⟩,⟨Z2560,Z6753,Z2560,Z2560⟩,⟨Z3568,Z7266,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z156,Z3840,Z7467,Z156⟩,⟨Z917,(R (R Z4797 u76 76) u124 124),Z917,Z917⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5445 u100 100) u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2827,Z6862,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4097,(R Z7641 u52 52),(R u7 Z342 7)⟩,⟨Z1105,Z4939,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5648 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6980 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z548,Z4356,(R Z7817 u52 52),Z548⟩,⟨(R u57 Z1244 57),(R Z5196 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u61 61),(R (R Z5837 u124 124) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩,⟨⟨Z761,Z4639,Z761,Z761⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5314,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2613,(R Z6777 u52 52),Z2613,Z2613⟩,⟨Z3619,Z7300,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7320,(R u1 Z5 1)⟩,⟨Z775,(R Z4648 u127 127),Z775,Z775⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨Z2633,(R Z6783 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R Z166 u20 20),Z3860,Z7473,(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z4805 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1757 102),(R Z5451 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2832,Z6868,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4113 u124 124),Z7668,(R u71 Z363 71)⟩,⟨Z1114,Z4947,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4366 u127 127),(R Z7825 u52 52),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5204,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5857,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7356 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4706 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),(R Z5357 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2658,Z6805,Z2658,Z2658⟩⟩,⟨⟨(R Z271 u38 38),Z3915,(R Z7522 u28 28),(R Z271 u38 38)⟩,⟨(R u84 Z1003 84),(R (R Z4844 u76 76) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5496,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2863,(R Z6891 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),Z4231,Z7715,(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),(R Z4982 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,(R (R Z5696 u100 100) u124 124),Z2036,Z2036⟩,⟨(R (R Z3232 u61 61) u64 64),Z7038,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4455,Z647,Z647⟩,⟨Z1317,Z5239,Z1317,Z1317⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6716,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3472,(R Z7200 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R Z7409 u52 52),(R u1 Z40 1)⟩,⟨Z873,(R (R Z4739 u76 76) u100 100),Z873,Z873⟩,⟨(R Z1654 u94 94),Z5394,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6826,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3990 u76 76),(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1019 84),(R Z4890 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1897,(R Z5593 u100 100),Z1897,Z1897⟩,⟨Z2908,Z6919,Z2908,Z2908⟩⟩,⟨⟨Z452,Z4292,(R Z7748 u28 28),Z452⟩,⟨Z1191,(R Z5023 u107 107),Z1191,Z1191⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5802 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3333,Z7074,Z3333,Z3333⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4494 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1366 u28 28),(R Z5279 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2525 57),Z6737,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,(R Z7246 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7446 u28 28),Z87⟩,⟨(R u84 Z901 84),(R (R Z4782 u76 76) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),(R Z5416 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u76 76) u124 124),Z7611,(R u71 Z331 71)⟩,⟨Z1072,Z4924,Z1072,Z1072⟩,⟨(R u102 Z1962 102),(R Z5631 u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2941 57),(R Z6957 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z509,(R Z4321 u100 100),(R Z7785 u52 52),Z509⟩,⟨(R u84 Z1221 84),Z5047,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2210 u44 44),Z5824,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3380,(R Z7116 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4610 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1392,(R Z5302 u127 127),Z1392,Z1392⟩,⟨(R (R Z2585 u54 54) u58 58),Z6759,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,Z7272,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7327,(R u1 Z12 1)⟩,⟨(R Z783 u48 48),Z4683,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1562,(R Z5326 u127 127),Z1562,Z1562⟩,⟨Z2640,Z6788,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7486 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z4810 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,(R Z5476 u107 107),Z1768,Z1768⟩,⟨Z2837,Z6875,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z367 71),(R Z4118 u127 127),(R Z7689 u28 28),(R u71 Z367 71)⟩,⟨(R Z1124 u94 94),(R Z4951 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5677 u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4422 u100 100),Z7834,(R Z620 u29 29)⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z5861 u127 127),Z2401,Z2401⟩,⟨Z3437,Z7175,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7378,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4715 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5361 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6810,Z2662,Z2662⟩⟩,⟨⟨Z287,Z3951,(R Z7530 u28 28),Z287⟩,⟨(R u84 Z1007 84),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z5500,Z1822,Z1822⟩,⟨Z2874,Z6895,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),(R Z4246 u124 124),Z7724,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z4987,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5700 u100 100) u124 124),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7043 u28 28),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4462 u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5244,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6720,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3498,Z7210,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7418,(R u1 Z44 1)⟩,⟨Z884,(R Z4747 u76 76),Z884,Z884⟩,⟨(R u1 Z1663 1),Z5404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2749,Z6832,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4003 u76 76) u100 100),(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨Z1023,(R Z4894 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1902 102),(R (R Z5597 u100 100) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2914,Z6926,Z2914,Z2914⟩⟩,⟨⟨(R u106 Z476 106),Z4299,(R Z7753 u28 28),(R u106 Z476 106)⟩,⟨Z1202,(R (R Z5027 u107 107) u124 124),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R (R Z5806 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7080 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4502 u100 100),Z705,Z705⟩,⟨Z1375,(R (R Z5283 u107 107) u124 124),Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z6742,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,Z7454,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z4787 u76 76) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6851,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4047 u76 76) u127 127),(R Z7616 u52 52),(R u7 Z335 7)⟩,⟨Z1082,Z4931,Z1082,Z1082⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5641 u124 124),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6969 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,(R Z4334 u107 107),Z7798,Z519⟩,⟨(R u84 Z1225 84),Z5051,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,⟨Z3386,(R Z7126 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4618 u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1425 84),(R Z5306 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2598,Z6766,Z2598,Z2598⟩,⟨Z3611,(R Z7281 u52 52),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,Z7337,(R u1 Z16 1)⟩,⟨(R u112 Z794 112),(R Z4688 u124 124),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1574 u29 29),Z5346,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2645,Z6793,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7500,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R Z4830 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,(R (R Z5480 u107 107) u127 127),Z1779,Z1779⟩,⟨Z2842,(R Z6883 u52 52),Z2842,Z2842⟩⟩,⟨⟨Z386,Z4203,(R Z7696 u28 28),Z386⟩,⟨Z1129,Z4958,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5682 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7014 u52 52),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4436 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1288,Z5216,Z1288,Z1288⟩,⟨Z2418,(R Z5866 u124 124),Z2418,Z2418⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7386 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4722 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,(R Z5385 u107 107),Z1637,Z1637⟩,⟨Z2693,(R Z6816 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R u102 Z291 102),(R Z3967 u124 124),Z7545,(R u102 Z291 102)⟩,⟨(R u84 Z1011 84),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5504 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4255,(R Z7733 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z5704 u100 100) u127 127),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z667 46),(R Z4467 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1341,(R Z5250 u100 100),Z1341,Z1341⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R Z7432 u52 52),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R Z4769 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1674 1),Z5408,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2761,(R Z6837 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4019 u76 76),(R Z7592 u28 28),(R u71 Z322 71)⟩,⟨(R Z1049 u29 29),(R Z4898 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1914,(R Z5622 u107 107),Z1914,Z1914⟩,⟨Z2924,Z6939,Z2924,Z2924⟩⟩,⟨⟨(R u106 Z486 106),Z4304,(R Z7762 u28 28),(R u106 Z486 106)⟩,⟨(R u84 Z1209 84),Z5033,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5810 u107 107) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4506 u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨(R u121 Z2550 121),Z6749,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7258,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,Z7463,(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z4794 u76 76),Z909,Z909⟩,⟨Z1728,Z5440,Z1728,Z1728⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6858,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4074 u100 100),(R Z7630 u52 52),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4935 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5645 u124 124),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2961 121),Z6975,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4348,(R Z7810 u52 52),(R (R Z544 u76 76) u107 107)⟩,⟨Z1232,(R Z5055 u127 127),Z1232,Z1232⟩,⟨(R u46 Z2304 46),(R Z5834 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,Z7138,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),Z4628,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1485 93),(R Z5310 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2610 u122 122),Z6772,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3615,Z7294,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7350,(R u65 Z20 65)⟩,⟨(R u112 Z804 112),Z4695,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u93 Z1582 93),(R Z5350 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2649,Z6798,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3884,(R Z7510 u52 52),Z247⟩,⟨(R u84 Z998 84),(R Z4835 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R Z5486 u124 124),Z1790,Z1790⟩,⟨Z2850,Z6887,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z395 1),(R Z4218 u107 107),Z7709,(R u1 Z395 1)⟩,⟨(R u7 Z1139 7),Z4963,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R (R Z5686 u100 100) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7021,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4448,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5220 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2429 112),(R (R Z5871 u124 124) u127 127),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,Z7194,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R Z7401 u28 28),(R u1 Z36 1)⟩,⟨Z859,(R Z4727 u127 127),Z859,Z859⟩,⟨Z1641,(R (R Z5389 u107 107) u127 127),Z1641,Z1641⟩,⟨(R (R Z2713 u100 100) u124 124),Z6821,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3985 u76 76),Z7558,(R u7 Z304 7)⟩,⟨(R u84 Z1015 84),(R Z4880 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1883,(R (R Z5508 u124 124) u127 127),Z1883,Z1883⟩,⟨(R (R Z2901 u52 52) u54 54),Z6909,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z440,(R Z4278 u107 107),(R Z7743 u28 28),Z440⟩,⟨(R u71 Z1175 71),(R Z4999 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5791 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨Z680,(R Z4489 u100 100),Z680,Z680⟩,⟨(R Z1362 u28 28),(R Z5255 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2516 57),Z6731,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3521,(R Z7236 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7441,(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z4778 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2769 u125 125),(R Z6841 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4035 u76 76),Z7598,(R u71 Z327 71)⟩,⟨(R u93 Z1058 93),(R (R Z4902 u76 76) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1954 102),Z5627,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2928,(R Z6949 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z497,(R Z4311 u127 127),Z7771,Z497⟩,⟨(R u84 Z1215 84),Z5043,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2206,(R (R Z5814 u107 107) u124 124),Z2206,Z2206⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4599 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨Z2570,(R Z6754 u28 28),Z2570,Z2570⟩,⟨Z3569,Z7267,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z159,Z3841,Z7468,Z159⟩,⟨Z928,(R (R Z4798 u76 76) u127 127),Z928,Z928⟩,⟨(R u102 Z1744 102),(R Z5446 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2828,Z6863,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),Z4099,(R Z7645 u28 28),(R u7 Z343 7)⟩,⟨Z1106,(R Z4940 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5649 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6984,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4359,Z7818,Z551⟩,⟨(R u57 Z1245 57),(R Z5199 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z5853,Z2332,Z2332⟩,⟨Z3422,Z7152,Z3422,Z3422⟩⟩,⟨⟨Z764,Z4640,Z764,Z764⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5315 u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2625,Z6778,Z2625,Z2625⟩,⟨Z3620,Z7301,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),Z4675,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1558,Z5323,Z1558,Z1558⟩,⟨(R Z2634 u52 52),Z6785,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u84 Z179 84),Z3861,Z7474,(R u84 Z179 84)⟩,⟨(R Z941 u20 20),(R Z4807 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z1758 106),(R (R Z5452 u100 100) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2833,Z6871,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z364 71),(R Z4114 u124 124),(R Z7671 u52 52),(R u71 Z364 71)⟩,⟨Z1118,Z4948,Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z6995 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4367 u127 127),(R Z7830 u52 52),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),Z5205,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5858 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,Z7164,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3703,(R (R Z7360 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4707 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,(R Z5358 u100 100),Z1606,Z1606⟩,⟨Z2659,Z6806,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u38 38),Z3923,(R Z7523 u28 28),(R Z272 u38 38)⟩,⟨(R u84 Z1004 84),(R (R Z4845 u76 76) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5497 u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2864,Z6892,Z2864,Z2864⟩⟩,⟨⟨Z410,Z4232,(R Z7716 u52 52),Z410⟩,⟨(R u7 Z1148 7),Z4983,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2049,(R (R Z5697 u100 100) u127 127),Z2049,Z2049⟩,⟨(R (R Z3233 u61 61) u64 64),Z7039,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4457,Z652,Z652⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6717,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3475,(R Z7205 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R Z7413 u28 28),(R u1 Z41 1)⟩,⟨Z881,(R Z4743 u76 76),Z881,Z881⟩,⟨(R Z1655 u94 94),(R Z5395 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6827 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3998 u76 76),Z7581,(R u7 Z315 7)⟩,⟨(R u84 Z1020 84),(R Z4891 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1898 102),(R Z5594 u100 100),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2909,Z6920,Z2909,Z2909⟩⟩,⟨⟨Z454,Z4295,(R Z7749 u28 28),Z454⟩,⟨Z1196,(R Z5024 u107 107),Z1196,Z1196⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5803 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4498 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1372,(R Z5280 u107 107),Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7247,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7447 u28 28),Z88⟩,⟨(R u84 Z902 84),(R (R Z4783 u76 76) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),(R (R Z5417 u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4043 u76 76) u124 124),Z7612,(R u71 Z332 71)⟩,⟨Z1076,(R Z4925 u100 100),Z1076,Z1076⟩,⟨(R u102 Z1963 102),Z5638,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),Z6958,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4322 u100 100),(R Z7789 u52 52),Z514⟩,⟨Z1222,Z5048,Z1222,Z1222⟩,⟨(R Z2212 u44 44),Z5825,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4611 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6761,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3608,Z7273,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7329,(R u1 Z13 1)⟩,⟨(R Z784 u48 48),Z4684,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1563,(R Z5340 u100 100),Z1563,Z1563⟩,⟨Z2642,Z6790,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R Z7488 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4811 u76 76) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1770,(R Z5477 u107 107),Z1770,Z1770⟩,⟨Z2838,(R Z6876 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z368 71),Z4191,(R Z7690 u28 28),(R u71 Z368 71)⟩,⟨(R Z1126 u94 94),Z4953,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z7000 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4423 u100 100),(R Z7835 u52 52),Z621⟩,⟨(R u121 Z1277 121),(R Z5210 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R (R Z5862 u124 124) u127 127),Z2413,Z2413⟩,⟨Z3439,Z7176,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7380,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4716 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5362 u100 100) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,Z6811,Z2663,Z2663⟩⟩,⟨⟨(R u102 Z288 102),Z3955,Z7532,(R u102 Z288 102)⟩,⟨(R u84 Z1008 84),(R (R Z4870 u76 76) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z5501 u124 124),Z1825,Z1825⟩,⟨(R Z2875 u127 127),Z6896,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4247 u124 124),(R Z7730 u52 52),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z4988,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u48 48),(R (R Z5701 u100 100) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3305 126),Z7045,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z657,(R Z4463 u124 124),Z657,Z657⟩,⟨(R Z1338 u122 122),(R Z5245 u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6721 u28 28),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3500,(R Z7213 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7420,(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z4748 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z5405,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4014 u76 76) u107 107),(R Z7589 u28 28),(R u71 Z319 71)⟩,⟨Z1030,(R Z4895 u76 76),Z1030,Z1030⟩,⟨(R u102 Z1903 102),(R Z5619 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2916,Z6931,Z2916,Z2916⟩⟩,⟨⟨Z483,Z4300,(R Z7758 u28 28),Z483⟩,⟨(R Z1203 u20 20),Z5030,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5807 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3351,Z7081,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z4503 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1376,(R (R Z5284 u107 107) u127 127),Z1376,Z1376⟩,⟨(R u121 Z2544 121),Z6743,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z7252 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z7459 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4790 u76 76) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1706,Z5437,Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z6854 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4055,Z7617,(R u7 Z336 7)⟩,⟨Z1088,Z4932,Z1088,Z1088⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5642 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2955 121),Z6971,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4335 u107 107),Z7800,(R Z540 u76 76)⟩,⟨(R u84 Z1226 84),(R Z5052 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2296 46),(R Z5830 u124 124),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4619 u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1431 84),Z5307,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2602,Z6767,Z2602,Z2602⟩,⟨Z3612,(R Z7285 u52 52),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R Z7343 u28 28),(R u1 Z17 1)⟩,⟨Z798,(R Z4689 u127 127),Z798,Z798⟩,⟨(R Z1579 u29 29),Z5347,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2646,Z6794,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7502 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R Z4832 u76 76),Z958,Z958⟩,⟨Z1782,Z5482,Z1782,Z1782⟩,⟨Z2843,Z6884,Z2843,Z2843⟩⟩,⟨⟨Z387,(R Z4205 u100 100),Z7698,Z387⟩,⟨(R u7 Z1132 7),Z4960,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5683 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7016,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4440,Z629,Z629⟩,⟨Z1296,Z5217,Z1296,Z1296⟩,⟨Z2420,(R (R Z5868 u124 124) u127 127),Z2420,Z2420⟩,⟨Z3446,Z7187,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3742,Z7391,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4723 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,(R Z5386 u107 107),Z1638,Z1638⟩,⟨(R u84 Z2696 84),Z6817,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3971 u127 127),Z7547,(R u102 Z292 102)⟩,⟨(R u84 Z1012 84),(R Z4877 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5505 u127 127),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2888,Z6902,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R Z7734 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4996 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2072 102),(R (R Z5705 u100 100) u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3319,(R Z7051 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4478 u100 100) u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1355,(R Z5252 u100 100),Z1355,Z1355⟩,⟨(R u57 Z2509 57),Z6726,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z7222,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7436,(R u65 Z65 65)⟩,⟨(R Z890 u20 20),(R Z4771 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u1 Z1675 1),Z5409,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2764,Z6838,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4026 u76 76),(R Z7594 u28 28),(R u71 Z324 71)⟩,⟨(R u93 Z1051 93),(R (R Z4899 u76 76) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,(R (R Z5623 u107 107) u124 124),Z1923,Z1923⟩,⟨Z2925,Z6941,Z2925,Z2925⟩⟩,⟨⟨(R Z487 u76 76),(R Z4306 u124 124),(R (R Z7766 u28 28) u52 52),(R Z487 u76 76)⟩,⟨Z1210,(R Z5034 u124 124),Z1210,Z1210⟩,⟨Z2200,(R Z5811 u107 107),Z2200,Z2200⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4507 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1385,Z5289,Z1385,Z1385⟩,⟨(R u121 Z2551 121),Z6750,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7263 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z7465,(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z4795 u76 76),Z910,Z910⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5441 u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2825,Z6860,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4075 u100 100),(R Z7632 u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4936 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,(R Z5646 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4352,Z7811,(R Z545 u107 107)⟩,⟨Z1235,(R (R Z5056 u124 124) u127 127),Z1235,Z1235⟩,⟨Z2306,(R Z5835 u124 124),Z2306,Z2306⟩,⟨Z3413,(R Z7143 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z758,Z4631,Z758,Z758⟩,⟨(R u93 Z1487 93),(R Z5311 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2611 u122 122),Z6773,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3616,Z7295,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7351 u52 52),(R u65 Z21 65)⟩,⟨(R Z805 u76 76),Z4699,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1585,(R Z5351 u127 127),Z1585,Z1585⟩,⟨Z2651,Z6799,Z2651,Z2651⟩⟩,⟨⟨Z268,Z3885,(R Z7512 u28 28),Z268⟩,⟨(R u84 Z1000 84),(R (R Z4836 u76 76) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1791,(R Z5487 u127 127),Z1791,Z1791⟩,⟨Z2852,Z6888,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z396 1),Z4221,Z7711,(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),(R Z4964 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5693 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z7025 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4449,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5221 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u112 Z2431 112),(R (R Z5872 u124 124) u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3469,Z7195,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7402,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4730 u124 124) u127 127),Z864,Z864⟩,⟨Z1649,Z5391,Z1649,Z1649⟩,⟨Z2719,Z6822,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),(R Z3986 u76 76),(R Z7566 u52 52),(R u7 Z308 7)⟩,⟨(R u84 Z1016 84),(R (R Z4881 u76 76) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1893 u38 38),(R (R Z5589 u100 100) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6910,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z441,(R Z4279 u107 107),(R Z7745 u28 28),Z441⟩,⟨Z1182,(R (R Z5000 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5792 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z683,Z683⟩,⟨(R Z1363 u28 28),(R (R Z5256 u100 100) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7240,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R Z7442 u52 52),(R u65 Z69 65)⟩,⟨Z895,(R Z4779 u76 76),Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5413 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u125 125),(R Z6842 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4038 u76 76),Z7605,(R u71 Z328 71)⟩,⟨(R u93 Z1060 93),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1956 102),Z5628,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2929,Z6950,Z2929,Z2929⟩⟩,⟨⟨Z499,(R Z4312 u127 127),Z7776,Z499⟩,⟨Z1217,Z5044,Z1217,Z1217⟩,⟨Z2207,(R (R Z5815 u107 107) u127 127),Z2207,Z2207⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z4603 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1389,Z5299,Z1389,Z1389⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z7269,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z7469,(R Z162 u20 20)⟩,⟨Z932,(R Z4800 u76 76),Z932,Z932⟩,⟨(R u106 Z1746 106),(R Z5448 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2829,Z6864,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),Z4103,(R (R Z7650 u28 28) u52 52),(R u7 Z344 7)⟩,⟨Z1108,(R Z4943 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5650 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6985,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,(R Z4362 u124 124),Z7820,Z557⟩,⟨(R u57 Z1250 57),Z5200,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z3424,Z7153,Z3424,Z3424⟩⟩,⟨⟨Z769,(R Z4642 u124 124),Z769,Z769⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5318 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2626,Z6779,Z2626,Z2626⟩,⟨Z3627,(R Z7305 u52 52),Z3627,Z3627⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40267 ok40267)
