import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s21741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151745449995) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 139651667558452) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 7969930265536739541004) (lf 42336231399437) (lf 42336231399437)) (lf 140753998905528)) (node (node (lf 106507) (lf 900803493995544600) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 128656551346252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 7969741119849947774998) (lf 119860928987282) (lf 119860928987282)) (lf 3227943)) (node (node (lf 10403094675) (lf 1035947771532460060) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 828739306377019400) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 8191327236412815376420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3441009)) (node (node (lf 120409073868947) (lf 126457259802696) (lf 120409073868947) (lf 120409073868947)) (node (lf 927851487757353094) (lf 7969885227341442498568) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 1071978769453793374) (lf 15638241481) (lf 15638241481)) (lf 1106004))) (node (node (node (lf 1597575) (lf 1026943869403299936) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 918839882200645686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 7305658332095684329492) (lf 114912724033677) (lf 114912724033677)) (lf 1153061708849987774)) (node (node (lf 95118293049477) (lf 128657491427352) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 128658163056740) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 7453367393773962166294) (lf 48934106603545) (lf 48934106603545)) (lf 3408183)) (node (node (lf 702645114753925252) (lf 1523764) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953575601) (lf 828744803935240200) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 7969930279830390702118) (lf 15369789635) (lf 15369789635)) (lf 702645113813434392)) (node (node (lf 103914386186381) (lf 2080852) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 5682272791614206427148) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726093) (lf 7969903275824812474438) (lf 15906726093) (lf 15906726093)) (lf 94567060389932))) (node (node (node (lf 2483200005) (lf 8412417942723020161048) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 17047175254) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 936849887495585812) (lf 6375989319) (lf 6375989319)) (lf 3514795)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 107762072190996) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 6494019610548032061466) (lf 122610245001371) (lf 122610245001371)) (lf 3342667)) (node (node (lf 86871620378758) (lf 15033172022) (lf 86871620378758) (lf 86871620378758)) (node (lf 13624729795) (lf 7969741112153366380552) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7305793455477668479024) (lf 128108474179749) (lf 128108474179749)) (lf 119856968171531)) (node (node (lf 1826975) (lf 15705342052) (lf 1826975) (lf 1826975)) (node (lf 128107132035269) (lf 7305658327697637818380) (lf 128107132035269) (lf 128107132035269)) (lf 1076488969238724782) (lf 9060401206))) (node (node (node (lf 581639) (lf 17046896664) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1053954476413124680) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 8191246162823429537812) (lf 5436448841) (lf 5436448841)) (lf 3211543)) (node (node (lf 3288473609) (lf 102265051054108) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 114361021104176) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 7674755346455666966554) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 119309428007061) (lf 109964048269376) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907571875973) (lf 909828288926007304) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 1044942878038360132) (lf 131407143526567) (lf 131407143526567)) (lf 85767678558219)) (node (node (lf 12953297041) (lf 128657491591212) (lf 12953297041) (lf 12953297041)) (node (lf 120410416455883) (lf 909828289194442764) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 109960491597896)))) (node (node (node (node (lf 286731) (lf 17046339595) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 15704162356) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 828744804740546580) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2105533)) (node (node (lf 1155211) (lf 1144024266716020760) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 123151745466452) (lf 3288719399) (lf 3288719399)) (node (lf 186922681532436) (lf 7305703369191469744150) (lf 186922681532436) (lf 186922681532436)) (lf 3440941)) (node (node (lf 12013723795) (lf 12483657772) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866543) (lf 7674476113383164837896) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321433) (lf 891813892429758502) (lf 15101321433) (lf 15101321433)) (lf 3539313)) (node (node (lf 8043618172539877081226) (lf 13690912844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177349128326) (lf 7969903241739952013320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245291) (lf 7969885257028256448574) (lf 131407546245291) (lf 131407546245291)) (lf 15033491552))) (node (node (node (lf 1335443) (lf 128657893974112) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 139651667558454) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 6494019607249497178132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17249067233)) (node (node (lf 6346382602072256233604) (lf 1144040759390683160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1053968771675111520) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 7674737329858134196246) (lf 53332287332425) (lf 53332287332425)) (lf 3440961)) (node (node (lf 85772108734596) (lf 688180) (lf 85772108734596) (lf 85772108734596)) (node (lf 12953559225) (lf 8191029983444245594120) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 1044936280029069354) (lf 15504007331) (lf 15504007331)) (lf 774702707851493400)) (node (node (lf 14832345237) (lf 15435874390) (lf 14832345237) (lf 14832345237)) (node (lf 57729259970569) (lf 7231799293808627335180) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 8560226107782356140102) (lf 15906480301) (lf 15906480301)) (lf 1026915282100977708))) (node (node (node (lf 11074084997) (lf 94568200896536) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 900825484228100160) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 1071957876316946452) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 1695883) (lf 774704901304713244) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 93468823470106) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253801626) (lf 8781415875692177211418) (lf 999920078253801626) (lf 999920078253801626)) (lf 3539277)) (node (node (lf 48929945346069) (lf 2080822) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 828755799051681800) (lf 15235375299) (lf 15235375299)) (node (lf 1062975421309026468) (lf 8191246178216592326704) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 139648178380824)) (node (node (lf 12819095703) (lf 2081002) (lf 12819095703) (lf 12819095703)) (node (lf 128107668971721) (lf 6494019602851450667020) (lf 128107668971721) (lf 128107668971721)) (lf 7449944113) (lf 12483354708))) (node (node (node (lf 1630343) (lf 83566508015640) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1035937872303784008) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 7969930269934786052116) (lf 114912858317001) (lf 114912858317001)) (lf 3326231)) (node (node (lf 1187981) (lf 900805693018800156) (lf 1187981) (lf 1187981)) (node (lf 855787295844155546) (lf 15973417070) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612319) (lf 7305658340891777351716) (lf 140202699612319) (lf 140202699612319)) (lf 3440993)) (node (node (lf 7969822186296669536392) (lf 14631305280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412634141899923931268) (lf 1044936277747367944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 999907981276201030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 139648445939723)) (node (node (lf 15100747921) (lf 5637586996) (lf 15100747921) (lf 15100747921)) (node (lf 129207314784459) (lf 1071957875780075532) (lf 129207314784459) (lf 129207314784459)) (lf 17114783975) (lf 1026930672914726923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745466379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 125358956118068) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 7453178241490100633620) (lf 130306155323595) (lf 130306155323595)) (lf 140753327849660)) (node (node (lf 1155085) (lf 1008889885857841176) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 126458467762260) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 909828289865531414) (lf 48934106488855) (lf 48934106488855)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 11543429164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 828743704423596040) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305049) (lf 1044936279760633894) (lf 15101305049) (lf 15101305049)) (lf 3219847)) (node (node (lf 156132597514260) (lf 15705145420) (lf 156132597514260) (lf 156132597514260)) (node (lf 57729259987013) (lf 8191327221019652587528) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 7674737355146901635140) (lf 131407411765419) (lf 131407411765419)) (lf 15435874315))) (node (node (node (lf 1089541) (lf 139653412872294) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 17047568438) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854107422429315212) (lf 7010555462912068419604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248821441)) (node (node (lf 139275) (lf 10469425180) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 96766150443016) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 7969930271034297679894) (lf 15101272265) (lf 15101272265)) (lf 3547567)) (node (node (lf 47832447000599) (lf 15435874356) (lf 47832447000599) (lf 47832447000599)) (node (lf 17248559281) (lf 6272631650169745866760) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 855785096081817648) (lf 1876069) (lf 1876069)) (lf 864774700399067160)) (node (node (lf 2080595991) (lf 15302606948) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745161) (lf 7969669056758351577100) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411994831) (lf 8191327257303536304202) (lf 131407411994831) (lf 131407411994831)) (lf 109960223064116))) (node (node (node (lf 13221601413) (lf 112160387203096) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 119859653034048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 7969849205141493235732) (lf 14966972619) (lf 14966972619)) (lf 3326221)) (node (node (lf 1433759) (lf 864776894657495068) (lf 1433759) (lf 1433759)) (node (lf 12886417560) (lf 12349374500) (lf 12886417560) (lf 12886417560)) (node (lf 14832853197) (lf 7969786158045244817434) (lf 14832853197) (lf 14832853197)) (lf 3391829)) (node (node (lf 1261056275853246472) (lf 1523796) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55530505183301) (lf 828759097586614280) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 891817192172601406) (lf 61029942616103) (lf 61029942616103)) (lf 85770967089180)) (node (node (lf 12953313437) (lf 102266124795948) (lf 12953313437) (lf 12953313437)) (node (lf 8560262142083443769540) (lf 7969759128750899150860) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 202317522337840) (lf 125356808634379))) (node (node (node (lf 9740205138888510980100) (lf 1035911484024455192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 1035937872303800392) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 828747003898052630) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162395)) (node (node (lf 14026940553) (lf 8486403079600620503068) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 114362363281476) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161129118) (lf 7969786163542802956324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539297)) (node (node (lf 1270031589404983306) (lf 15705047104) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1044946176573243466) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 425995)) (node (node (lf 1008893188419813520) (lf 900825483422728244) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8043708269824413548682) (lf 7969885229540465754124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577798329) (lf 112155958018059)))) (node (node (node (node (lf 1335429) (lf 17046355979) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 139653278367796) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 7674584206371291693076) (lf 112713566560397) (lf 112713566560397)) (lf 140204310388927)) (node (node (lf 81000834017446539126980612) (lf 139648177963032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 15705260118) (lf 12819243183) (lf 12819243183)) (node (lf 1540279456911376406) (lf 1044936278686892054) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3424565)) (node (node (lf 46732801155093) (lf 126455380754476) (lf 46732801155093) (lf 46732801155093)) (node (lf 21475369022) (lf 7674512142180183867400) (lf 21475369022) (lf 21475369022)) (node (lf 17248821457) (lf 7969876236634862157862) (lf 17248821457) (lf 17248821457)) (lf 1105931)) (node (node (lf 10537361557) (lf 15033172052) (lf 10537361557) (lf 10537361557)) (node (lf 44535120453641) (lf 6272559594774731063308) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 7969930296323065118788) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 2080907))) (node (node (node (lf 4630585349) (lf 702645108377616408) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504774) (lf 125356808634452) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 7969786154746709934100) (lf 5436465223) (lf 5436465223)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 112160655638556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 111060070252556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350219) (lf 8560262110191096102934) (lf 122610379350219) (lf 122610379350219)) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 13690830902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 7969732104954111623176) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 1044936280431722544) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 83568521052171)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013063) (lf 7674539165976971395084) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773452495) (lf 8560289168072744091736) (lf 140203773452495) (lf 140203773452495)) (lf 5771788299))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 918844280784126024) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7674728321559367811092) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 1187857) (lf 1035913683047710748) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 127554489745446) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 7305793443383040573466) (lf 14832738461) (lf 14832738461)) (lf 3539285)) (node (node (lf 10268876937) (lf 15302344804) (lf 10268876937) (lf 10268876937)) (node (lf 125907571876035) (lf 8191147077034557440008) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726957799) (lf 1071961177267748926) (lf 135805726957799) (lf 135805726957799)) (lf 918820090991050763)) (node (node (lf 15101075615) (lf 8265042159511796252716) (lf 15101075615) (lf 15101075615)) (node (lf 8560262142083443753096) (lf 828759097855049740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023635) (lf 105558753935371))) (node (node (node (lf 900799099506311300) (lf 83568521297944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 8412724213885960978504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 6493992586751244533782) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3490077)) (node (node (lf 1543675923) (lf 128653330120732) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 118761215164496) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 7305766427282834440228) (lf 53332690018385) (lf 53332690018385)) (lf 3506533)) (node (node (lf 102814874558611) (lf 13422477384) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687948871) (lf 8191237149027105013768) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258185) (lf 1071971072872398928) (lf 7047258185) (lf 7047258185)) (lf 12886007872)) (node (node (lf 1008911880117485712) (lf 109956934729780) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 8634058124478159274122) (lf 7969903243938975268876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248755897) (lf 139651667558411))))) (node (node (node (node (node (lf 155653) (lf 125351037141003) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 14630420532) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8191327223218675843084) (lf 44535388872717) (lf 44535388872717)) (lf 140753059381432)) (node (node (lf 221195) (lf 900803494129762328) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 139651667624012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 186922882998340) (lf 6494019608349008805910) (lf 186922882998340) (lf 186922882998340)) (lf 3260711)) (node (node (lf 12013707411) (lf 1053965468576776220) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 7231754255613330292744) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556769360) (lf 828759099599880230) (lf 193520556769360) (lf 193520556769360)) (lf 3457393)) (node (node (lf 6862900449933387776138) (lf 15705112648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 1071984267011932264) (lf 128108541542600) (lf 128108541542600)) (lf 1106006))) (node (node (node (lf 1204363) (lf 1026943867054456843) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 105558753935414) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 7674593213570546450452) (lf 130306155323533) (lf 130306155323533)) (lf 1153061708313116862)) (node (node (lf 112710479093893) (lf 139652607705112) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 139653279334500) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 7674728322658879438870) (lf 53332287348809) (lf 53332287348809)) (lf 3244351)) (node (node (lf 85772108734610) (lf 12885426228) (lf 85772108734610) (lf 85772108734610)) (node (lf 141300197744817) (lf 7305586267904576503816) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 8191327237512327004198) (lf 15369789603) (lf 15369789603)) (lf 702645106632753163)) (node (node (lf 121506572230797) (lf 1785942) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 6051207673089068548108) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 8560199086184591867974) (lf 15906726061) (lf 15906726061)) (lf 94563771711499))) (node (node (node (lf 4630683653) (lf 8486204919017992585240) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 125358956822628) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 972878684514615316) (lf 7449731143) (lf 7449731143)) (lf 3178761)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (node (lf 102266595197074) (lf 108861583835156) (lf 102266595197074) (lf 102266595197074)) (node (lf 120410684874907) (lf 7305676349792728727578) (lf 120410684874907) (lf 120410684874907)) (lf 3440973)) (node (node (lf 86871553228934) (lf 15301640246) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 8191102041038283653128) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 7969876242132420296752) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 1008889888475185176)) (node (node (lf 10671579287) (lf 17047519332) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906181) (lf 7453232280287582666764) (lf 128107668906181) (lf 128107668906181)) (lf 1144045712696787118) (lf 123154362794038))) (node (node (node (lf 1122439) (lf 774702702281457688) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 109956934828104) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223437) (lf 8560181044298291658772) (lf 6510223437) (lf 6510223437)) (lf 3227927)) (node (node (lf 5435957257) (lf 7379562406379015110684) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 118759067680816) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 8781559990880253329434) (lf 140202833862863) (lf 140202833862863)) (lf 3342687)) (node (node (lf 12416393353) (lf 112163071557696) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311429) (lf 936849886690279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 1071964475802632260) (lf 135805726941351) (lf 135805726941351)) (lf 119857236639755)) (node (node (lf 15100780689) (lf 1053965469650518060) (lf 15100780689) (lf 15100780689)) (node (lf 129206509478091) (lf 936849886958714892) (lf 129206509478091) (lf 129206509478091)) (lf 135255098540210) (lf 109960223178824)))) (node (node (node (node (lf 286739) (lf 14630838358) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 17046339636) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920055308) (lf 7305586274501646270484) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941725)) (node (node (lf 1269899) (lf 1144026465739309080) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 15704178772) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 7969786155846221561878) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3457325)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866527) (lf 7969624018563054534664) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345490641) (lf 909828290939273254) (lf 141302345490641) (lf 141302345490641)) (lf 3252619)) (node (node (lf 1286173) (lf 14631403596) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 7969930263337716285448) (lf 1646665) (lf 1646665)) (node (lf 130307900137643) (lf 8560181067388035842110) (lf 130307900137643) (lf 130307900137643)) (lf 15033524320))) (node (node (node (lf 1597587) (lf 139653009899531) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 15704162358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8117504253868195217548) (lf 828755799856988180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17249067201)) (node (node (lf 7526974222789667537028) (lf 139653681446936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 139653682036832) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332377) (lf 7969885235038023893014) (lf 53332287332377) (lf 53332287332377)) (lf 3473729)) (node (node (lf 30238247673875) (lf 704564) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559217) (lf 8559964864919107715080) (lf 12953559217) (lf 12953559217)) (node (lf 15772442819) (lf 1071957877793341482) (lf 15772442819) (lf 15772442819)) (lf 774702701744422923)) (node (node (lf 12684861581) (lf 1917014) (lf 12684861581) (lf 12684861581)) (node (lf 57730333810761) (lf 7305586270103599759372) (lf 57730333810761) (lf 57730333810761)) (node (lf 1067481769849749676) (lf 8191327255104513048646) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 139649519812619))) (node (node (node (lf 13221568645) (lf 10200973336) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 105558888316992) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 7305766418486741418004) (lf 14966989007) (lf 14966989007)) (lf 3178765)) (node (node (lf 1302663) (lf 7379472334386467536924) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 111061009776666) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 7305703371390492999706) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244369)) (node (node (lf 48929945346057) (lf 12886425664) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 7674611221371986198536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070777794724) (lf 8560181059691454447664) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 10470088732)) (node (node (lf 14966579351) (lf 900814488306352172) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013001) (lf 7305676342096147333132) (lf 119311039013001) (lf 119311039013001)) (lf 7449747505) (lf 12482936843))) (node (node (node (lf 1122313) (lf 900803493190074392) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 128656282910792) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 8191291198819703324692) (lf 123709085573325) (lf 123709085573325)) (lf 3408153)) (node (node (lf 11879456909) (lf 900805693153017884) (lf 11879456909) (lf 11879456909)) (node (lf 846779546229620890) (lf 118760007204926) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479630) (lf 7305676355290286866468) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473761)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 1071957875511640072) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 1044943977549987910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 11543830572)) (node (node (lf 15101075609) (lf 125351036895284) (lf 15101075609) (lf 15101075609)) (node (lf 120410416439491) (lf 7969849200743446724620) (lf 120410416439491) (lf 120410416439491)) (lf 17249001705) (lf 1035937874518523976)))) (node (node (node (node (lf 1106053) (lf 125351037157387) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 126458467762228) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 6272631656766815633428) (lf 114912724082829) (lf 114912724082829)) (lf 141304358887647)) (node (node (lf 42334217805837) (lf 1026904284635758616) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 15705260116) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 936849887629803542) (lf 52232641372183) (lf 52232641372183)) (lf 3211569)) (node (node (lf 1220629) (lf 14631141420) (lf 1220629) (lf 1220629)) (node (lf 1144019321196232862) (lf 7010429355525432049672) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101305041) (lf 1071957877524906022) (lf 15101305041) (lf 15101305041)) (lf 3416479)) (node (node (lf 156132597514252) (lf 17047322700) (lf 156132597514252) (lf 156132597514252)) (node (lf 40136939708425) (lf 8560262102494514708488) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7969885260326791331908) (lf 129207851638955) (lf 129207851638955)) (lf 1917063))) (node (node (node (lf 872488965) (lf 17047568395) (lf 872488965) (lf 872488965)) (node (lf 95668720124038) (lf 112162668970060) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898083468) (lf 7305703368091958116372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162371)) (node (node (lf 253963) (lf 12483526684) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 107761266884616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272217) (lf 8191291199919214952470) (lf 15101272217) (lf 15101272217)) (lf 3162439)) (node (node (lf 47832446984211) (lf 1916980) (lf 47832446984211) (lf 47832446984211)) (node (lf 9445602264933595545776) (lf 6493992579054663139336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195720049893444) (lf 882806693846089776) (lf 195720049893444) (lf 195720049893444)) (lf 900803497418096664)) (node (node (lf 4228112411) (lf 15436824678) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527527676485877828) (lf 6272586616372495335436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407411994799) (lf 8191327260602071187536) (lf 131407411994799) (lf 131407411994799)) (lf 9060384820))) (node (node (node (lf 11074183301) (lf 10201235480) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 128657491755072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 8560145015501272629268) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 1695903) (lf 900805692213329948) (lf 1695903) (lf 1695903)) (node (lf 105016045559979) (lf 118758262374436) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 891813891624452122) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 10268893333) (lf 1523798) (lf 10268893333) (lf 10268893333)) (node (lf 55531042054213) (lf 7305703361494888349704) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 909831590682116158) (lf 57731273252903) (lf 57731273252903)) (lf 85765396856843)) (node (node (lf 15100797085) (lf 864785692092792876) (lf 15100797085) (lf 15100797085)) (node (lf 7969930299079227113608) (lf 8191120057635816423436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 202317522141232) (lf 15704997899))) (node (node (node (lf 9740205143287027277830) (lf 128653061423128) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 128656282927176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 7453178242589612261398) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195163)) (node (node (lf 1450129) (lf 119857237098524) (lf 1450129) (lf 1450129)) (node (lf 12685107357) (lf 118760409858116) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621381278) (lf 891813892295540772) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391845)) (node (node (lf 87421711769747) (lf 17047224384) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630151028807) (lf 7453367386077380771848) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 972891881070067792) (lf 1908841) (lf 1908841)) (lf 1105974)) (node (node (lf 1008911880251736216) (lf 119859652853812) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8634004080183119200394) (lf 8191246158425383026700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577667257) (lf 1008918473160097803)))) (node (node (node (node (lf 1597573) (lf 125358956118027) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 17047568436) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 7969732111551181389844) (lf 130305886871693) (lf 130305886871693)) (lf 140203773386943)) (node (node (lf 95118293082253) (lf 1008889885857857560) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 139653009899606) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1071957876451164182) (lf 1777753) (lf 1777753)) (lf 3473717)) (node (node (lf 46732801187861) (lf 15704883244) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369008) (lf 7969660047360073564168) (lf 21475369008) (lf 21475369008)) (node (lf 9445746397716005191888) (lf 7674737338654227218470) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9060139019)) (node (node (lf 10537361549) (lf 15301640276) (lf 10537361549) (lf 10537361549)) (node (lf 57730333745223) (lf 7231790286609372577804) (lf 57730333745223) (lf 57730333745223)) (node (lf 1062978719843958954) (lf 8191291225207982391364) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 102266124468235))) (node (node (node (lf 1409392645) (lf 7084252369413516525592) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 126456320278612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8560081965106489327636) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 1187979) (lf 10469670940) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 82473304375316) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 7305649328194964455450) (lf 122610379350171) (lf 122610379350171)) (lf 3408201)) (node (node (lf 711652314142883974) (lf 688182) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624713411) (lf 828753600028393480) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 1071957878195994672) (lf 128108474425541) (lf 128108474425541)) (lf 83571944112152)) (node (node (lf 1302683) (lf 15705309280) (lf 1302683) (lf 1302683)) (node (lf 128107668906183) (lf 8191048000041778364428) (lf 128107668906183) (lf 128107668906183)) (lf 140203773452463) (lf 14630158347))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 8265060189303468556360) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7969876226739257507860) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 1140957193) (lf 128653329858588) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 111062083518506) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7453376403172240179226) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 12416393365) (lf 15436562534) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 855785093397463048) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 891820490707484740) (lf 131407277777095) (lf 131407277777095)) (lf 85770967351324)) (node (node (lf 10537345169) (lf 119858310840364) (lf 10537345169) (lf 10537345169)) (node (lf 1663051) (lf 7305703363693911605260) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 105562176667712))) (node (node (node (lf 900803497552822404) (lf 139648177717272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 1144037464076976200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 7305649325995941199894) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3522845)) (node (node (lf 1812111379) (lf 139648446398492) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7674737337554715590692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539301)) (node (node (lf 120407060603027) (lf 14631370824) (lf 120407060603027) (lf 120407060603027)) (node (lf 98530627489893313900199942) (lf 8560172030501967134728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 999917876880851032) (lf 15638257893) (lf 15638257893)) (lf 12885426187)) (node (node (lf 2617548835) (lf 1008916274136809524) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8191264172823892541452) (lf 1679437) (lf 1679437)) (lf 15638143161) (lf 9060401236))))) (node (node (node (node (node (lf 286725) (lf 126452897726548) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 125351037141044) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 8781695091172493295628) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2105581)) (node (node (lf 352267) (lf 8265042148516679974936) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 139651667640396) (lf 1433647) (lf 1433647)) (node (lf 186922882998292) (lf 7969759134248457289750) (lf 186922882998292) (lf 186922882998292)) (lf 3309863)) (node (node (lf 14161191059) (lf 11543150636) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 7305541231908302716936) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 7305703377987562766374) (lf 123710025212113) (lf 123710025212113)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 17047289928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035937878814244998) (lf 8560181037701221892104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245347) (lf 7305793463174249873470) (lf 131407546245347) (lf 131407546245347)) (lf 704523))) (node (node (node (lf 1335435) (lf 1035951068658057312) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 139650862153782) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 7969741118750436147220) (lf 121509793800333) (lf 121509793800333)) (lf 1148553160883421374)) (node (node (lf 112711552835717) (lf 1144037460855750680) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 139653413552230) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 7969876227838769135638) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 83572884127876) (lf 13422362676) (lf 83572884127876) (lf 83572884127876)) (node (lf 17248559295) (lf 7674521149379438624776) (lf 17248559295) (lf 17248559295)) (node (lf 15772475619) (lf 7305703380186586021930) (lf 15772475619) (lf 15772475619)) (lf 10201653272)) (node (node (lf 10537312397) (lf 15033172054) (lf 10537312397) (lf 10537312397)) (node (lf 44535120437257) (lf 6272568601973985820684) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 7969930297422576746566) (lf 15906676941) (lf 15906676941)) (lf 119858310512651))) (node (node (node (lf 9463472261) (lf 1053928084912439320) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 139653010636896) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 999900282278887444) (lf 7449862223) (lf 7449862223)) (lf 3211529)) (node (node (lf 1302667) (lf 15704752156) (lf 1302667) (lf 1302667)) (node (lf 20669964324) (lf 90170020102166) (lf 20669964324) (lf 20669964324)) (node (lf 999920078253867210) (lf 7453250302382673575962) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457357)) (node (node (lf 1253401) (lf 15435874358) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 8560036922513145774088) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040484) (lf 7674737344151785357360) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1008889885857349643)) (node (node (lf 12819095707) (lf 15705358438) (lf 12819095707) (lf 12819095707)) (node (lf 119310502109321) (lf 8560036924712169029644) (lf 119310502109321) (lf 119310502109321)) (lf 1144045712428351662) (lf 17046757430))) (node (node (node (lf 1237127) (lf 7379472332187444281368) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 1008916274136907848) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223433) (lf 7674755343157132083220) (lf 6510223433) (lf 6510223433)) (lf 3277079)) (node (node (lf 5436219409) (lf 864776895999770652) (lf 5436219409) (lf 5436219409)) (node (lf 855787295844221098) (lf 13289062470) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862815) (lf 8560226083593100328986) (lf 140202833862815) (lf 140202833862815)) (lf 3375457)) (node (node (lf 14563877001) (lf 12885590080) (lf 14563877001) (lf 14563877001)) (node (lf 1026932878649893058) (lf 972878683709308936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143297191) (lf 936857586492899398) (lf 131407143297191) (lf 131407143297191)) (lf 1008892084880637963)) (node (node (lf 15101075613) (lf 139653681610796) (lf 15101075613) (lf 15101075613)) (node (lf 120410282221763) (lf 972878683977744396) (lf 120410282221763) (lf 120410282221763)) (lf 2089207) (lf 1008916276754251848)))) (node (node (node (node (lf 548883) (lf 14630436875) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 14630436916) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 7674521155976508391444) (lf 114912724082885) (lf 114912724082885)) (lf 1941693)) (node (node (lf 1400971) (lf 83568655761432) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 17046356052) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 882806692101259286) (lf 52232775721031) (lf 52232775721031)) (lf 3506477)) (node (node (lf 12013756563) (lf 112161729380396) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299262110) (lf 8559919828922833928200) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321425) (lf 936849888703545382) (lf 15101321425) (lf 15101321425)) (lf 3449251)) (node (node (lf 15944730714125) (lf 123158993305676) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 8191291192222633558024) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7969930293024530235454) (lf 131407411962059) (lf 131407411962059)) (lf 15301927012))) (node (node (node (lf 1597603) (lf 128658162089995) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 17046339638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 7969759133148945661972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2105569)) (node (node (lf 7527046280383705464964) (lf 94568469331996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 139653682069604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 8560181045397803286550) (lf 48933972287513) (lf 48933972287513)) (lf 3506497)) (node (node (lf 30238650343447) (lf 1785908) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526449) (lf 828747002958528520) (lf 12953526449) (lf 12953526449)) (node (lf 15772442787) (lf 7969885246033140170794) (lf 15772442787) (lf 15772442787)) (lf 83571943833624)) (node (node (lf 14832345229) (lf 2080854) (lf 14832345229) (lf 14832345229)) (node (lf 48933703852041) (lf 7453160222693544607756) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 8560262136579375169606) (lf 1957999) (lf 1957999)) (lf 12483354676))) (node (node (node (lf 10000375941) (lf 12483493912) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 1026926274868314176) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 7453340371076686266388) (lf 16040730831) (lf 16040730831)) (lf 3195149)) (node (node (lf 1433735) (lf 774704903452196892) (lf 1433735) (lf 1433735)) (node (lf 170428463505430) (lf 118757591285786) (lf 170428463505430) (lf 170428463505430)) (node (lf 999919527894007962) (lf 7453277323980437848090) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342673)) (node (node (lf 48929945329673) (lf 13423296584) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 7969759126551875895304) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7969930285327948841008) (lf 1892455) (lf 1892455)) (lf 10469212171)) (node (node (lf 14966841503) (lf 94563637559340) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035209) (lf 7453250294686092181516) (lf 128107132035209) (lf 128107132035209)) (lf 7047094321) (lf 12482953227))) (node (node (node (lf 9739988966106397196292) (lf 119856968400920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 139651399188552) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 8560226080294565445652) (lf 123709085556937) (lf 123709085556937)) (lf 3490073)) (node (node (lf 14026940557) (lf 8265042150715703230492) (lf 14026940557) (lf 14026940557)) (node (lf 855786745484361882) (lf 127556100358206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 7969759141945038684196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490145)) (node (node (lf 10404098780955983101962) (lf 125357211287616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878448541828) (lf 7969849198544423469064) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 1071965575314260038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 11543085067)) (node (node (lf 15101075601) (lf 17046093876) (lf 15101075601) (lf 15101075601)) (node (lf 129207314800843) (lf 7453376395475658784780) (lf 129207314800843) (lf 129207314800843)) (lf 17249001689) (lf 128656282812427)))) (node (node (node (node (lf 1138821) (lf 15704178699) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 15705260084) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 6493992585651732906004) (lf 121509793849541) (lf 121509793849541)) (lf 141304358887615)) (node (node (lf 80999653353768227677749252) (lf 1035911484024717336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 17047568468) (lf 11879702699) (lf 11879702699)) (node (lf 1540282755513507910) (lf 972878684648833046) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3244337)) (node (node (lf 29139004497941) (lf 123156845821996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 7231790284410349322248) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 7969849215037097885734) (lf 15101272273) (lf 15101272273)) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 704596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852103) (lf 8781623031379431981064) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 8191246189211708604484) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1916939))) (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 12482953300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 7453277320681902964756) (lf 1695823) (lf 1695823)) (lf 3187075)) (node (node (lf 385035) (lf 105563585773596) (lf 385035) (lf 385035)) (node (lf 105564995961004) (lf 108860778528776) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564270233) (lf 8560226081394077073430) (lf 14564270233) (lf 14564270233)) (lf 3211591)) (node (node (lf 47832447049751) (lf 2080820) (lf 47832447049751) (lf 47832447049751)) (node (lf 4765294659) (lf 828752500516749320) (lf 4765294659) (lf 4765294659)) (node (lf 195720049893412) (lf 891813893100847152) (lf 195720049893412) (lf 195720049893412)) (lf 918817891967762443)) (node (node (lf 6375596059) (lf 1917146) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614661) (lf 7305604284502109274124) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485263) (lf 8560262142076933308496) (lf 140203773485263) (lf 140203773485263)) (lf 5637570571))) (node (node (node (lf 13221666949) (lf 10201251864) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1053965470992695360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 7305793440084505690132) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 1695919) (lf 119857236836380) (lf 1695919) (lf 1695919)) (node (lf 105016045559963) (lf 12349390886) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 936849887898239002) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 101715094462613) (lf 1786042) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 7674638242969750470664) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 936853188446388286) (lf 61029808136231) (lf 61029808136231)) (lf 900805696441352220)) (node (node (lf 12953313433) (lf 900814489111822380) (lf 12953313433) (lf 12953313433)) (node (lf 8560226109437932765320) (lf 8560054939110678544396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 202317119488048) (lf 17047175179))) (node (node (node (lf 684626317392527492) (lf 139648177700888) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460010125) (lf 139651399204936) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 7969687076654419230742) (lf 941365585509941392) (lf 941365585509941392)) (lf 3440925)) (node (node (lf 1712273) (lf 1026906483659014172) (lf 1712273) (lf 1712273)) (node (lf 12953559213) (lf 118760544075846) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 936849888569327652) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424613)) (node (node (lf 102815008792731) (lf 112163608428616) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687899719) (lf 7674728314962298044424) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 999913478834339920) (lf 7047274597) (lf 7047274597)) (lf 442379)) (node (node (lf 1008911880251736208) (lf 918844280247222324) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8634058124478226456714) (lf 8560181039900245147660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17248887001) (lf 1026932871938015243)))) (node (node (node (node (lf 1204359) (lf 15705260043) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 105565599039542) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301381) (lf 8560027921910960783380) (lf 121510062301381) (lf 121510062301381)) (lf 1153061708850118878)) (node (node (lf 112710479126669) (lf 139648177979416) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 17047568470) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7969849206241004863510) (lf 53332287348821) (lf 53332287348821)) (lf 3506485)) (node (node (lf 86321931657363) (lf 17047060524) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953575613) (lf 8191020976244990836744) (lf 12953575613) (lf 12953575613)) (node (lf 15504023779) (lf 7969885243834116915238) (lf 15504023779) (lf 15504023779)) (lf 112159246352395)) (node (node (lf 12684861595) (lf 15435874388) (lf 12684861595) (lf 12684861595)) (node (lf 48933166964745) (lf 7453151215494289850380) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 8560226106682844512324) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94567060373548))) (node (node (node (lf 2483134469) (lf 7379400274593406222360) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 15704997972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 882806691967041556) (lf 5302214727) (lf 5302214727)) (lf 3449251)) (node (node (lf 1187975) (lf 10469687324) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 90169885884436) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 6272640667264605274138) (lf 122610245066955) (lf 122610245066955)) (lf 3457353)) (node (node (lf 711652314142883974) (lf 704566) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 7305766433879904206896) (lf 125909316706469) (lf 125909316706469)) (lf 83568655269899)) (node (node (lf 1302679) (lf 17047486560) (lf 1302679) (lf 1302679)) (node (lf 119310502125705) (lf 7969732107153134878732) (lf 119310502125705) (lf 119310502125705)) (lf 1144045712696983758) (lf 126452897726516))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8412634141893413404744) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 7674737328758622568468) (lf 53331750412365) (lf 53331750412365)) (lf 3326223)) (node (node (lf 3288473613) (lf 139648446136348) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276715) (lf 12349472816) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 7674737332057157451802) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408215)) (node (node (lf 14563877013) (lf 1917114) (lf 14563877013) (lf 14563877013)) (node (lf 125907840344261) (lf 882806691161735176) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 936856486981271620) (lf 131407277777063) (lf 131407277777063)) (lf 85767544340491)) (node (node (lf 12953297049) (lf 128654403862572) (lf 12953297049) (lf 12953297049)) (node (lf 12175202411205714526218) (lf 7969786150348663422988) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859795) (lf 109960223162440))) (node (node (node (lf 900803498022609030) (lf 128655343943704) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707655931444491223180) (lf 8486529204579442917448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 7969732112650693017622) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 1812127763) (lf 128653330137116) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893667069982) (lf 6272523563778688778248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 193520556818520) (lf 7969885242734605287460) (lf 193520556818520) (lf 193520556818520)) (lf 3285391)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217785703672605851654) (lf 7453376393276635529224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 1044953873154637912) (lf 128108608659657) (lf 128108608659657)) (lf 13422878792)) (node (node (lf 2885984291) (lf 1026930672914726964) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 8560199054298754662412) (lf 44535388921925) (lf 44535388921925)) (lf 140753999036632) (lf 14630420491))))) (node (node (node (node (node (lf 548869) (lf 15704162315) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 126450682986548) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 6493929535256949604372) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105565)) (node (node (lf 614411) (lf 8486403077401597247512) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 139653681872972) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 828759098526138390) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195179)) (node (node (lf 10403111059) (lf 11543167020) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 7453115184498247565320) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321437) (lf 7969786164642314584102) (lf 15101321437) (lf 15101321437)) (lf 3506545)) (node (node (lf 8043618172539944263818) (lf 13690896460) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035941177416278150) (lf 7674755336560062316552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407546245323) (lf 7674737351848366751806) (lf 131407546245323) (lf 131407546245323)) (lf 1785867))) (node (node (node (lf 1597579) (lf 128657893621771) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 109956800512054) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886822541) (lf 8560036929110215540756) (lf 130305886822541) (lf 130305886822541)) (lf 2105599)) (node (node (lf 112711552966797) (lf 1144039659879039000) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 17047568602) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 8560172038198548529174) (lf 48934106505241) (lf 48934106505241)) (lf 3408193)) (node (node (lf 85771907383428) (lf 13690830900) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 7969669054559328321544) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 7969786166841337839658) (lf 15504007363) (lf 15504007363)) (lf 10200743947)) (node (node (lf 12684861589) (lf 15301640278) (lf 12684861589) (lf 12684861589)) (node (lf 48933166948361) (lf 6493929530858903093260) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 8191291226307494019142) (lf 15906676909) (lf 15906676909)) (lf 1008900880973791243))) (node (node (node (lf 10000343173) (lf 1144000077459849240) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 7527172407557188288576) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 1044936278552674324) (lf 14027448523) (lf 14027448523)) (lf 3227913)) (node (node (lf 1433739) (lf 17046929436) (lf 1433739) (lf 1433739)) (node (lf 20669964308) (lf 127553416003606) (lf 20669964308) (lf 20669964308)) (node (lf 999920078253867162) (lf 7674611231267590848538) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490125)) (node (node (lf 13745439023113) (lf 1916982) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 6494019600652427411464) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 7969885249331675054128) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 1035911486239457304)) (node (node (lf 14966579355) (lf 17047535718) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 8781397853597086302220) (lf 128106595131529) (lf 128106595131529)) (lf 7449944145) (lf 109963645616139))) (node (node (node (lf 1368199) (lf 774702704428941336) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1026930672914825288) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 7969903248337021779988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293463)) (node (node (lf 9731940489) (lf 7527172387765978988572) (lf 9731940489) (lf 9731940489)) (node (lf 855787295844221082) (lf 13960151120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612367) (lf 8781587012478017601562) (lf 140202699612367) (lf 140202699612367)) (lf 3408225)) (node (node (lf 14564139161) (lf 12885606464) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 999900281473581064) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 972886383511928902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 128653329661963)) (node (node (lf 12953264273) (lf 105557411676212) (lf 12953264273) (lf 12953264273)) (node (lf 129206375243971) (lf 1044936278015803404) (lf 129206375243971) (lf 129206375243971)) (lf 2023655) (lf 1008916274136809483)))) (node (node (node (node (lf 548899) (lf 123154362794070) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 125351037157428) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 7969669061156398088212) (lf 121510062301387) (lf 121510062301387)) (lf 1810621)) (node (node (lf 1663115) (lf 119856968663064) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 125358956118100) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 891813891356016662) (lf 52232775720983) (lf 52232775720983)) (lf 3522861)) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588751483038) (lf 6493920521460625080328) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821471) (lf 999900283486847014) (lf 17248821471) (lf 17248821471)) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 125358016593996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964805) (lf 8560226073697495678984) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 8191327250706466537534) (lf 131407411962027) (lf 131407411962027)) (lf 15436144742))) (node (node (node (lf 7158066364012550996100) (lf 139653278367755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 15705260086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132620) (lf 828759098391920660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105537)) (node (node (lf 7527046286980976582794) (lf 10469408796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 81372987424776) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 7674755344256643710998) (lf 53332287234073) (lf 53332287234073)) (lf 3522881)) (node (node (lf 47830836387863) (lf 15033172020) (lf 47830836387863) (lf 47830836387863)) (node (lf 17248559289) (lf 7969687068957837836296) (lf 17248559289) (lf 17248559289)) (node (lf 8634112179769926238370) (lf 7674755355251759988778) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 102264783036440)) (node (node (lf 8117414155484147122316) (lf 15034171488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874249) (lf 7674521151578461880332) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485287) (lf 8560289158177139441734) (lf 140203773485287) (lf 140203773485287)) (lf 105557411659787))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 128655746039872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 7674701299961603538964) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 1695879) (lf 85765531271196) (lf 1695879) (lf 1695879)) (node (lf 12953526425) (lf 96768029491236) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 7674638252865355120666) (lf 15101305051) (lf 15101305051)) (lf 3375445)) (node (node (lf 1261056275853262868) (lf 13691732044) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 46734412161093) (lf 8560054936911655288840) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 8191327243009885143088) (lf 61029942616135) (lf 61029942616135)) (lf 774704900767711243)) (node (node (lf 10671595673) (lf 900814488306368556) (lf 10671595673) (lf 10671595673)) (node (lf 128107668906121) (lf 7674611223571009454092) (lf 128107668906121) (lf 128107668906121)) (lf 202317522337872) (lf 14631256075))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635496472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1008916274136924232) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 8191327227616722354196) (lf 123709085556881) (lf 123709085556881)) (lf 3522841)) (node (node (lf 1187977) (lf 8412616103305648078876) (lf 1187977) (lf 1187977)) (node (lf 12953559227) (lf 108864805060676) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479582) (lf 7305703376888051138596) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3514795)) (node (node (lf 10404098780955983101962) (lf 126456722931776) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878649892996) (lf 8191210127429340741640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 936859785516154954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1105972)) (node (node (lf 864778000343957648) (lf 12482936884) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 129207314768067) (lf 7674737324360576057356) (lf 129207314768067) (lf 129207314768067)) (lf 17249001657) (lf 139651399606344)))) (node (node (node (node (lf 1204357) (lf 17046757462) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 128657893621812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871749) (lf 828752501322055700) (lf 130305886871749) (lf 130305886871749)) (lf 141304358756543)) (node (node (lf 81000833945388945089052676) (lf 128653061685272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 123159932829782) (lf 11879702695) (lf 11879702695)) (node (lf 1540282755513507862) (lf 999900282413105174) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3391797)) (node (node (lf 46731190542357) (lf 125355869110316) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028272) (lf 7305577260705321746440) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821465) (lf 7305793449980110340134) (lf 17248821465) (lf 17248821465)) (lf 83571943604235)) (node (node (lf 156132597465100) (lf 1785940) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729796874311) (lf 8560289124092278980616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458690218) (lf 8560181070686570725444) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 2080903))) (node (node (node (lf 2483101701) (lf 6346382606463792283672) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 14631256148) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 7674638249566820237332) (lf 5436465227) (lf 5436465227)) (lf 3195139)) (node (node (lf 647179) (lf 109961632350236) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 81373255860236) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159866572952) (lf 8191327228716233981974) (lf 123159866572952) (lf 123159866572952)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 13422362678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 7305649318299359805448) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 936849889374634032) (lf 195719848296484) (lf 195719848296484)) (lf 83571944095768)) (node (node (lf 4228112407) (lf 2080986) (lf 4228112407) (lf 4228112407)) (node (lf 119310502125765) (lf 7453178237092054122508) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485231) (lf 8781623070961850581072) (lf 140203773485231) (lf 140203773485231)) (lf 9060401204))) (node (node (node (lf 13221798021) (lf 14630977560) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 139653681774656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 7453367392674450538516) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 1026906483658752028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916399648939) (lf 118758396592166) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 999900282681540634) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 14563877015) (lf 15033909344) (lf 14563877015) (lf 14563877015)) (node (lf 112713432342723) (lf 7969786148149640167432) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777123) (lf 1044939579503476798) (lf 131407277777123) (lf 131407277777123)) (lf 900805696709787676)) (node (node (lf 15100797081) (lf 900814489246040108) (lf 15100797081) (lf 15100797081)) (node (lf 8560262142083443769480) (lf 8781415867995595816972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023651) (lf 105562176651328))) (node (node (node (lf 7379382255801213173892) (lf 864774695634255896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 128657491820616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 6272631657866327261206) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3473693)) (node (node (lf 14027202705) (lf 1035913683047972892) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 118760812511306) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1044936279626416164) (lf 1843297) (lf 1843297)) (lf 3457381)) (node (node (lf 120407194837147) (lf 13422461000) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687883331) (lf 7969876220142187741192) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274569) (lf 1044949475108126800) (lf 7047274569) (lf 7047274569)) (lf 1523851)) (node (node (lf 1008911880251703440) (lf 109956800512052) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8634058123378647646346) (lf 8781541968785162420236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17248886969) (lf 128656551280651)))) (node (node (node (node (lf 1335431) (lf 17047437323) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 17047175222) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323589) (lf 6494001592850987663380) (lf 130306155323589) (lf 130306155323589)) (lf 1153061708850118846)) (node (node (lf 112711552868493) (lf 1008926173499752472) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 128657894621280) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 7305793441184017317910) (lf 48934106603593) (lf 48934106603593)) (lf 3522869)) (node (node (lf 86321931657349) (lf 442420) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953575609) (lf 8559955857719852957704) (lf 12953575609) (lf 12953575609)) (node (lf 15772459235) (lf 8560181054193896308774) (lf 15772459235) (lf 15772459235)) (lf 9060401163)) (node (node (lf 14832345243) (lf 1917012) (lf 14832345243) (lf 14832345243)) (node (lf 57729259986953) (lf 7674512144379207122956) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726117) (lf 8191327254005001420868) (lf 15906726117) (lf 15906726117)) (lf 94563637493771))) (node (node (node (lf 4630618117) (lf 981870490874511384) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 17047175252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 891813891221798932) (lf 6375989323) (lf 6375989323)) (lf 3482023)) (node (node (lf 1302673) (lf 14631010332) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 12349243412) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 7453232287984164061210) (lf 122610245066907) (lf 122610245066907)) (lf 3162443)) (node (node (lf 83573018345606) (lf 1785910) (lf 83573018345606) (lf 83573018345606)) (node (lf 15235326147) (lf 7674593206973476683784) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 7969849220534656024624) (lf 130307766132933) (lf 130307766132933)) (lf 119856969080856)) (node (node (lf 1564831) (lf 126459138850916) (lf 1564831) (lf 1564831)) (node (lf 119311039013061) (lf 6272640659568023879692) (lf 119311039013061) (lf 119311039013061)) (lf 1144045712696983726) (lf 17046077451))) (node (node (node (lf 319495) (lf 15704719384) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8486421118188385828936) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 7969885233938512265236) (lf 6510223439) (lf 6510223439)) (lf 3162391)) (node (node (lf 5435957261) (lf 85767544553500) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 107763951239216) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 7969885237237047148570) (lf 123710025195727) (lf 123710025195727)) (lf 3424599)) (node (node (lf 119307280490633) (lf 2080954) (lf 119307280490633) (lf 119307280490633)) (node (lf 112713432342661) (lf 891813890416492552) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 972885284000301124) (lf 131407143526599) (lf 131407143526599)) (lf 85770967367708)) (node (node (lf 15100780697) (lf 1008926174841929772) (lf 15100780697) (lf 15100780697)) (node (lf 1486230763019452426) (lf 891813890684928012) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1859763) (lf 109956800512011))) (node (node (node (lf 1138699) (lf 864774696976515096) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 139653681840200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 7305658333195195957270) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 10134659219) (lf 1008926173768187932) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405487) (lf 6493884492663606050824) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818512) (lf 7969930278730879074340) (lf 193520556818512) (lf 193520556818512)) (lf 3408241)) (node (node (lf 120409073901723) (lf 125357748158536) (lf 120409073901723) (lf 120409073901723)) (node (lf 113812943986883) (lf 7674737322161552801800) (lf 113812943986883) (lf 113812943986883)) (node (lf 15638257865) (lf 1044957171689521246) (lf 15638257865) (lf 15638257865)) (lf 13690830859)) (node (node (lf 2886000675) (lf 1035937872303685684) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 8781559983183671934988) (lf 44535388921869) (lf 44535388921869)) (lf 140753999036600) (lf 123154362794068))))))
set_option maxRecDepth 524288 in
private def p21741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1671f837c8def020471d467f810219fa05cc05f017118d603086348deb15cc6fd46ef810239621d5c3ad075501c602d807080db016c036406f80b601ba115c05f04550266040809882df020c0b74171810605c21bec06106f90256040809486f701841bd422d80be08b209cc05d027104de02e813687bb021c1ee40978102025a376c46308090f7e04383de8dbf1c3436f46bf8e1a1bd2329c70f0ca518ce38786328d631c3c35f46af8d621aba34fc6b10d3d1a3e358868e8cf71ac433d466f8d6219ba371c6ef0dd91b5e37786d68d8f1bbc36346798dde19e2362c7050d891af638286bc8d4b1c1437b467d8d4a1b8a008c711002118de388867c802318dc00846338c660042731c05f1cc539ce073804500e9391e0df8e469c1f02347074e0b811a382a6e9c0f51ba50fc604783f0815b022405643f3811e0fca1fbc08f07ed08de0338236846b019c11a4257811a095a127c08d049d0946046825084a702341294dc1811a370212ac08d04a937160468dc4870701a41c1414380ca050a03bc06300ed01f6031807c8157022405540a9811202a2057c089015d04f6032813c80f3018c03c4dbf811636fa0c2c08b0309060e0458182870b01a41c2438780d20e1a6f5c3411bd50f1602583c48477019c11d4e718c5218420aac5a50c21054e0aa8712827706f40328153027538e6295802e8d171c143454def81c237ba713c4230a15342e0de814180ca0502343ce390d0d1c2e2d48428809b069402681288d47070428481f0871301a41c44681838213ca17ec29100be06cc17e8e270d021c2c3514c919a160b2c64846c18d4a1b02338c70f0ce139be1408e6d81d60aea732c08b038e3992381c0670e0539ae10082a50465370e0468dc29cd3018c02480789ccf11542b84ddd80923772732c0f70e13112c06b4639802218e4327467f8cfe0262359c6b30c8508be38486b10d5e0c6a05cc22f0171398e1468e269cc3023414a80d687eb023c1fa4e5f81e607c2719c0b91c6604e21fcc08f07f1397606180d5056d396e165800a8473019c11c4e598066026271ec0c30575195e32b80b89c5b19fc04a46e18542170a32bc6570c8e01c235bc51508f1197632e80b88c731c2c31c46538ca602e2342c33906cd192602d86488ccf191c34a407380b601ca324c03700d9002e02d86490dc21a14115800b000a38b2324c05b0c92199c71e422f8d6e08ba72bc25905651a0e00880b90d0618da72ac0d508f1394e101827e827f019409f46b98d4a1ae233fc67f01711bf6101821c8cab195405c416d81721bf40b64e518c8e193a727c299061d08f6042823c8d9b03cc15d46518d9a1a94328438180d2112419c838091b7014c0924873908a21cc504811711b521164228115023223e2422c89702362112389c06501fe04fa32dc65b01711b4638986d09c9b11342e14e4b889a035a724c1c50625391e0b1831f01de07ba11fc23f01721a0c3434e4581a603541894e438e161a02323c70b0c8d37be02f8dee9c6303d428a81f69bdf00d4036464d8e22193235bcdef0d0119fe329870f0c9518ee0228047035d18d633f86850c6a18ec32186b71c61390632b80b89c6338c40384e3f8d0a1b8435b4e3d80da000c09b4e3b812a0ab43268e398e221a4a71bc08f1c6b111c06b46598cb202e2331c70b0cc538ce3318def8e16195a32cc6591bde04da718c00706f9197e387865e8467019c1194e2b9c5619fa717c70f0cfd01d603180748ce71c4433946b38e1e1aca37ec6730d071c4432a41878116061a09dc0ff0275199633286fd0d0538b609b806d0cbe38ae3878642844b02341124e298c761a12112c29f04a5087e10f80190449062604581889c4f07fc1154189820e0622348c2ad01721a4438786528e070804119407b80c601ea31fc63f0e05389603483390709388e00d802d0439083604581888417082c10685e29c43027421946978e261a5a24ac3750929190637686410d5a0c62103c207005d387e27e8e1d8dd21b4c24246998da21c4c373463d8d320c6431e86a89c3719d4369c70d0da538662f2861e8e2b04c40a7466d8c8219b2367c6cf0db71c5436d4e1785ce0ba415f82509c2b19d4709c70d0d313846014802b0a5d383e10882a104a138362528131092d382e14f824e88f7168426883e9085111c623880c308f5382631385fe9c0f127c2414e05840a080c1754e0385ce0bac0468203053e0942700c30305cd372e1a08dca9bff023c227834107f137ee6fd8b8b072e2e026fec62d0c0537ee1d58b8f07362dfa6fcc2f105d537de3158df585ea18426f9c0c301a607c21d5c3ab072a2e126f8c069070137be37e86649bdb0324067802e840f081410385e29bd701a422783809bd317942754de782b604826f2c45901ad378e26a842e9bc307042764ddf8c5e180a6eec0ef00c6058c03a43c581de018c0b283c500ed376e26a843283f302f406581f483e707e405f81f29bb312c43014dd78b5218426eac5e50c01374e286844b08f137462c185e70bc5373e079832d0575373614d85c49b97023c22783f08a171464289861089df142c2828610876b112403483b506720e0a275c4ef01a613aa6e4c4d905f218426e3c4d90c2137162c48dc38542094a6e0c209049d1bce38986f29b7f043c0c24dbd8556175211dc209053a08ea6ddc3750765) (q (ReplayFast.packedGroup 6 0x1c863a887208f931f243d681190e5d3e5626986109f271d1c39983750e753e46392878302621dca7c5c4b51f1612d42f2849b0bf61b7a7c7c06900ce3e3236fc06900ce1e243c1877d0f0213ec37386e90da21b7c703849506a61e3c3c68f8d8a3a15b27c5c0cf0bca02f403480210026382423c8d651f160dac7c4878306ea1df27c5c06316c601a46b28d5d07261df2774c013003e088a372cef71dd11b6e24a84fb0db61b927c4c57b0f1d3e1e6ba8f85819e02f423c4f838ee61c947c0c76f0f0238367bf86cf1c193dfe08c8f04879f0f3c03e46358c6a08b273ec2f105cd0a4e149822c8d97119c73e86ca81cf011407380769efb14942ce4b4b88320cec1f848f5897e0832449c20b046521be12c825d04a22d2a420c2f31b8d196e02e81b90cb51ece18f832905c91d6e1a485e280f3039c03c473788a616341a483f28e5b1cb439b8841023223d239bc1150236224a396c86f11ae045c50247218e421cdc08d872c8ea31ecc3a881190eb51ece08b81150f653dee3c682150edd3de617786109eef17a430e4df58c6237d27bac5830bf93dce0df8f149def15e41a98ef69ee31bfc2ea4f6f87d210c2651c51d19453be62a2854300ae3be27b6c51f0486165a7b5c6070c0a0f8c217436185f216a4053827e86b30d641b0802e9d2f023c0468e969ed3180425a85829ecf179c7b2c62f0bfd38ae70982c49a6338ac0384d03990e340c1658d309ec7136c27f4f61822e3d42651c57d0a852ebe047808b09a613225d4cca3175e0ff45d44ca387fe10046514f5f851a194a266c0c9018a023c04585d90bca13cc2664f5d86aa14ca7adc6d7090500560448023002a022c09281ae9eb313642174c51899e31427abc5351eab1a9434d4f53822a0b1a628c08f011613842644c2598a2052c1658c2498a32c4c0a58c509ea3128424244978262128408b84970d9e12127a7c4851e9b0b1c7a5c69f0db13d2600a80250439155e2ab85e28d6710f43594f478c7e174a728c479085d01be019806f1ca21bba79fc2971e7d3d1602880ac9e87266c4c3835112ed3d0610782110bc53cfe10082349e7b3bec17c80aa9e7702fc23b463380be07ec3194f39810e10fc3294f37838a0b840c14f3581e63cce0df80d69e63135420b86109e5f03cc796c1c101ad3cae28a84b69e53115c1c34f279a6a3544792c1bf05320c841864f2381de39ea790cbe70076311a78fcf1501ae022c1754b9b87fe0ff45cd4f1d8b3a16841f84f1b828e05346454f1985a2180278bc3ad074a329207ec1b101fa05ba74fc0db00663a74286847303163a7a78ac08d053e035a789cdff1b9616842cb4f118a0e06b40fa4f0f821a0832719c05d1c653c362a082229e17015c01746878c521872143c2b105ea16a404f827e847b0a1c156868704793c26083814286df113c1b74f07838a0b8414f830c9c3b0b8470542bd9c3a13ea15ac2bd01820ad2354ce130d5137f62598dfc9e0b12742424f038de614d2094c62f0c21048e094801702453c0614f83109dff03b423b4efd859e18021b7c34107050d961b2801b06dd3bee07680ac9df30cec1b34ef78de614ca77ac6d109053bce0be81ae867b17742a2854300ae0cf41b34ef1849237e2777c51f0b293bb626883e909893bae2698ee69dd31b9c27d4ee782fa131a772c523005d0c3e14f830e9dc717642624ee185e2184276fc1e303a6035a131c2ab04c53b7608d81949db70bec18c4ed98492165a76bc24905c93b5604380811da7118c2034ed1810602040c94e49853e0b847244ecf8106021c040818f080e3b3636286769d97022407480d69d93005c10e4ec789a2132a762c339076e37c2761c05101553b061fa83f90676376a75fc05304453a7607a8e9c8d6b193435a46b3866e0e7c1bec37d0d6601c2384c1c101ea1c2275ec5250b2900fe06e8401007e19fa6a0cebb1a8e0e9c6a04ebb87260e746a14eb997fe15545f64eb78b5210c26dfc4bf1b7d3ad629285c2826f06dc1658136820304040dd819903053ace06f803f08060262748c59f1d21061e0c18187021e13121e5c3cb00f938e62968e389cc7112c279434385320ae2147c3450686178a0b6c085051e05b2715ce2b0459354e28a84708ccb0b2c07c8e630cca04da648cc911aa53ac6198832b0c213abe22483829d5b123c09c4eab83f61924715822a9d5303dc15d4ea78c8610ec3294ea58a1a07da751c5a10b353a8628f854285670a6c1594e9f87f6025a74ec50d03e93a6e0e6830c9d330c0406b4de5839a379274bc5250b350dee19a837a9d1b11647464e9588aa0e226f2c2a71bc93a4e22a83869d23147c2cd4e8f8a4a15b2746c61b1d093a2e338816e9d13030405f830c9d0f2fb42a98bfc8e1b0b1434b86a7062d09de074870c84eb09dc13a86108d7300b41b440078ca6197432186b900e2001c1bd4e85854e1712741ce05043909f613e830c9d030ce41c44e7f9c56398a73ec64700e139ee024807484fb0a9c30e427984fa183413c4e79809e03a413a81ab015139de2d086109ceb186c15383109cb315041b541c98392050271fc64700d938ee2a0821e9c4f168c13f433f867e0cf42f14dd5809e09dc21380ac8c2b0a9c30a831082b3189c6ea404781de056402380749bf71b8c27d471185121c3e06e803d04c21bda07fc0ff02791c3623c8e2708e9) (ReplayFast.packedGroup 6 0xdcc248c729025e1e820d3cb5900d2018c37a839b071601941ca838f164a2e3c5ba84910a1e2de403180cd0042004c00f81210c2214fc6e7836916aa109c2d485a10f4221bc584412182b6007400981a702412de6010801309aa0d9a5acc06900c62d7c5b2839516c51f6e3c480391d6a14341cd464f851207ec13083738cfe02641b9864f1c8608b23e0c5e50bf91b7e3ed82ab0f410e6e1c580cf019a02f40348063003e2e445b38b830f820e541cd838f171a2e5c5bc8c6d1f021b7c30286090c623aa43ed847516b2108415582830f413e060108013168710741b346df80c601a45c18b91071e2de41ca8b8d0f82019c5a1838b019e032c05e815b0dbe07bc0d38f7b8c22107e20f8474970f2e1c2008b089dd3033c05e841108e93ad66cd87889d3b0084009836b0b4a0d9a6cdc15d0fdd363628a8d9a99f705840924c6f82c21fba388c0cb017a01a40ad81f103ee062c0d283150e222fc209ac06900ce347409a8d1a98c333f41d68cfa963b2c741d683af1b592c766d283b11b511e266c68789163a01a40318b1718de31741d68c5f0a12318272cc38b1c7f0084009836698df01a458e8c610a1a31ae1c58f84963b36343c48b1d073a0e64635850d0a1231a2635cc6f0a2a31aa704c0cf017a11d258ec063163a00e403185090a1a37ee58d83951631363e23c8b189b1b13dc01c439187222dd26bec51d0a89343e00e801309b2049a636c5411d7d15be23c8c6c8ad715bc2eb856a8e8f032c05e874696572cac1d8839d1ad52cae6b3839f1af920c641883a9072635aa418cd5b073e3582412cd6510430e4c6ae47ff8042004c72c47eb8a823ba2137c54104de08823f2ce3f0c9d1c6638c86528fc70fa42ca47dd8b52029c21947c3863e07da3a3c16703ed0f7619b83dc8e67085429c471d80c60204043871d160210645b046cf8e3e38ca280cdc716bd125623287c286fb032c05e8494825b01a40318b5f072e2da2007c00f000a0df201cc0cb025a02f401c8495828a07da099c06900ca018c5958397164500e601c8133090f11943c443778bca3822099c5010e4a12d43be412d9b6e04b41678724825b36dc3178501007204b42ff85e706ee36340998f9f00ce363c68741338fd612d43a3412d825a1404099877d0e6615ec09681130072125424384650ffd121e280849b00721194243449580720e946fd4487901e209424a86cf090d1cce01c8501025a04cc089857309361ccc3f287ff10420d4c24387558daa1a9429947338fc604ce00e8013096a0492096c501025a12d4099412d8e6600e401080130eaa04b41b5857b08ca01a4407882506ea30fa3aac7330a02126c3f28e1f0fb91cce2808733026612d401c80690042004c418836b1b8e1df2399cdb70a021ccc25a87248e6736dc74e87330fba07743aa4e9d8072018c01080131bf62d74418836a9bf700e40348063071a2d7a341c06316b904b6034812d07320e9462a412d80d2018c58b838d162904ae096812b0d05371e1cc83a51ab520c641887889b6f1e243b98f810f05363e2a98d7e9b1b01a40318cb71b5e0ebc5c14cb787320e5c5cb4b3d8b4e18423c7c1190915140675a803908b61e3c1bb87430c4e17f43c48501106316043f145018f1a14043f1c4650ef914061bb87430c4e17f42b9806900c60f4c1a685008f1f3ad401c806900c62e446d5839908b601a4031877d07ae0f4c2c08573069a1e34280c5330df23d6c3c0413580d2019c0318395075a2cf201cceb500720ddc28087430c4e17f42b981350fc616042bf8831019e02f43c487730ede1e3c3c687fb08ee32dc6a7c5351eaa0b1265bc7730ff60334065806900ca3dec3b585a9196e32ac1658d89061a353c1788dc69a9f032c74e4cb78aaa32ce2e78dfb0e0d20c60338ad68ff7032c03480651962369416585551b1a39d46db47e386ee1d0c31385fd019e032c05e806900ce01940318021002611e45c58cb11a4236943b9877d05960e4c6c68d991cea36dc2aa8f8906d51d0e06780cb09e50de61bc8743101e12bc3f14743894a129c3f243798e861ccc251873a86ef033c06587fa826b20c416781338f063e0c3c44039906214040328eb5196e00e41678f90807314040348eb51b56019c6918065196e36cc3c187c1019a032c02c87190ee604d409982cb1966363c18885e50c4e17f43a8857f0782353c3c78d9f05120384113837906ee00e43414cb38a021e0c65987c09f0f3aa46a74eb58f061e2424e87808f8301a4032806317222ca42488b828dbf1f0418f86de906314044188eb49967019403480cf017a11e46d98cb31b4e0e7424887e29d6b35ec0348d6900ca325c5b7c4910f0520c606780cb1062189c2794831819e032c30087fb8bca13ca3f7c01d002604923e2c14719251ec606580bd03ee0bdc0f846df80ca018c59482cb16dd140636f85010f061e243c087c51c1a1dba3a4c7fb02321eda36fc5010dbe12d43a446df8dbe140406580cf09e617ec7c346df89363e7425a87b10be61b7a3d8c5010f62032c06784f3096a3e7c41887ef06ea205a3d8c0cf019a01a403385e70ada3ad42b747558eaa046c3d84f9f80d235a27cec5010e913e6e34b82c69f333e3c1b54f9786ea1e0a7c5c4d903e13dfe30884d906cd14067c5849b0e4a1e0c3c487810a021b9c3688f7f0edd1d4606680bd0575))) (q (ReplayFast.packedGroup 6 0x1842394c069003a0a24148828d1a7a3cdc692471f891e1cea388c0cb003a067416a81828cfb3d7c325466980c601a455a465b9d3a18422b7c39116f60e345c74505819e02f4211847487230e5c1c844dd84c20262090c51d0a8500fe249873a807b048401f801d002633ec01f803d09ba14142b78b3700ca1454606456f8a0a1374090838b007e196c1cf85fb0add08862a082208adf033c05e856e8cb7018c06780bd1b1d141626e8121007e018c1cc83970bf62c7a26ec121007e01a426e850518ba01a40318b17075e17ec6314505824231bc01f44f98992202a090c12109bb0e2c01f843f819e02f435b41a9962230fc1cc8c40824300fc0908d9b188104860d48063007e0e6409043278cd219f426e41a9807e01a46cd8c3e8243366c588403f87160084009803f024206a41938b4300d2018c1bcc37916be0e9c6ad4379873a0e3c5ae43278352048401f838b00d2018c5b28d671f020e4c6af41a9807e0e2c010801d002606a426a84d706ce0de4093832686f30074009812700d2018c1bc8b17074e31521bcc39d071e2c520d4c121007e0e2c06780bd08e6107426c81a9064e0de416781f8864f01a40318b1b18be0e4c62d41a9807e0e2c09080cf017a343c2394121807e1fbc2828121019602f40d4815b03e1048600e801309ae379a01fc03d09b6019c0328063003e0c9c01f87ef0a0a048427c8441092210fc5ab8b8b164e2d040728289071a124c5bb871f18da196c59c8e2903f608ac1658b6d0e222e3428d4711819602f40ad87c2887f13e424884db071610fc0ad837889f301a403186f509b601945bf8b8116462e1427c848f101e10fe2fb851a82431fbc0348065024210fc1d68b59195110fe0348b1d026a136c032801f1b4a351c65583a501c610ec14481b91b2631b463080370e22032c05e806900b2146c318815b03de062c0d28bf1010209847164121873a0e6457c403f871601945be8b8318d600fc1c9839d087e303c6528121160910fe01e8b37007f00f45be8b8318d60e2c034806700ca00fc68e8c2118fe0e9c247812116a6345a01fcb7d170631ac1c5806900ca00fc6558c0b074e04845828c9e807f00f41938b7d170631ac1c58069007e30cc6a08d470242123c5a9403f807a06e45be8b8318d60e2c06780cd017a01a402c801f05121ca40a58c5f0242142c20f8d9304ee3ba423a8eb717e236842d0843f04a200fc398c25d1a591ca61448b7d01c200f40dc8b8318d6396c5ac838b00d2317c6c48121171a18440ad831f0e62033c05e84750b521ca25c6c0cd019618c431483108007110402c81b909261c7c07082890ca638cc321800300d92e0e5be8069007a01945c18d67166e32525c1c069007a01941ce8b59191d2df601e806900c62df45c08065166e2c9a5bec03d00d201940318b5516462d66247878296ab12343c14b53883e18443148816961318c41948610864f0e2c06780cd017a01a403183270a0a2c2458b8b1b071e2c54754841f16a611e2584c3270a0a0e2c06680bd16120e4c1ce8c5b1f0a3aa420f8b539bea0ada584c505019a01a461f832d1d51141603485051612317c1d68c5c96130e741cc8c688a0b01a40318dfb162d0c9e2828b090fde0c9c3a84b3789261e0a584c60d019a3ac475445058716033c05e806900c614143f78b0916be2d941c78b5d160a11e2584c7ef0716033c05e806908f22c246b383a7160a356a584c7ef07160e4c1ce8d5f160b107c28547ef80d22d643d0c7a1073a0e646b947a19ace0eb46b2449180d2018c1b986f509220e545c747898f12364c1d88d968f130e9c1d48dac8a0b056c3f74373873a0dca248c06900c61bd45c9437387320e7c6da403d871603343c480391d6a00f41b9839907260e7428284910f42373c6b947a187160e641c9839d0a0a18b4437841f0f421842437c0cf019a02f46af8ea910de11d2282cb791b3e14146cc4491807a0dcc1ce83990f1200e475a8491160a04846b94b058f1200e475a803d06e612441ce87a18a1a04846bd464f842a0b247aa8538892318b4248839d07260e2c308841f0a1a367a248c39d073e0e4c1cc838b00ce019402c80210026007c6da8d211b3235cc6588d4d0c2231b4070815b0a7e33fc1b4803707f616a42138c0104c2124432743738f1200e475a803d0c5a01a403287a106e60eb46b28ca90296056c3924373826a01a458e838b019a019402c80210026007c6b38cab1b4a0e940718d9316f231b467e815b024200dc308853f1b9e0da46a383fb1e6216a421382891b422fc421b83728f431e2401c8eb5007a14343d0441f819e02f420f486f864e375c15b472985561ca23f2c2ab0ef11f5e15587d68fb70384034806719d22f0401b82610fca1bba3d0c62d0716033c05e80691b5635a41d383ad1b2a369c7c081211ef50e6e7c38db2834f06dc72d403d9d6a00e43c4838b00d2018c1cd87db0dea2d640d38b81026a2dfc5c283a116e2143c0318069003e31b459b8b7900ca2c8c5bf80cd00b20084009815b0242184429f8dcf06d22d4c1fd8f31084e16a4072828916fa2c1421b803d06e70984248867e834f2d6403480630dea0e6c1c580cd00ce019402c80210026007c0d38b2716822e2c5c9838d16ee2de46368b3903f6143c0ad81210c2214fc6e7836916ae0fec21385a901ca0a24585803d04c2) (q (ReplayFast.packedGroup 6 0x2c8407c81a716c60e3421c812d16ba08840dc849306562d44008803b00822c041378b3480230da41fd833100c604d41c5803d00ca2c8407c81a716c603f421c838d16ba08840dc849306562d4413986610c9a04b40338b3b019a02f402c8e9d0ffe2cd40fd8011066e2d8420a84191d622c0406f8e5701310da603181350716069c5b180fd071a38fc5ae4331826a018c07e81a716c60e345ae838b0e3a0fec71f432b80c60194590806716760a2407286ce844304d403181a704421fba139c13500c603f40d387ef007a019459080f9027208865b385090071069e1c580cf017a11e409a80fd007a044c03280630a2a14345b2816916ce123439d4135826a038406d80fd07320e4c1c581a71a6e34cc13b8bd8834f04d406d80fd07260e741c580cf017a069c23a84790442108428a8d5e844314545f241a780d203f41cc8825026a036c0d38be283f30084009842506cd069e06680bd00261c9415d82b703ba0cc41958273015610943084135807a00d409a806c82df107c06780cd017a3aa423a8479056e10746fa413581fa0e7c1cc838b019e02f403486430d6204d44188b2b1aee145423983fb081a35c421e83dc826b190c32f864501fa0e6401e806700ca04d40b787ef1926343407c81371aaa08840d38509027235d20d3c03d01fa0e641c5864d006a00840098367019600741fd8417082a10645f18097031606340fc8cd5064a069a110c03d01fa0e640328c9301f2019c6868643006a0e2c6b78087066e18cc3ff8cf482df03f41ce838b019e02f4032816f0d6e32520b7c38b01fa0e7406780bd0d6e018c07e803d02260e2c03281691f0a143401f8d7a827306e42498138826b03f41cc8393073a357c6ae851501fa0e4c1cc8c6b1ab903f61c580cf017a01a4334813502de03f46e3822081fb05bc3348069026a0e2c06780bd01fa35ac1d782218d6e35920d3cf79030503f60b7803d00ca01a409a8c8f0cd2051c1c58013003e10fc6b280e301fa190c3248f0d19e503f609a8669007a01940348c8f028e03e41c5816f087e359407181a70a1235a40dc843b04420bec28b8511017a004c33883691a6a3c9c1908b170c221c4417982f119a602a407e818d17bd0da603480671a1201641448718844301940348c8f00ce342402c8d5105220b2c10bc71b0cb1069e0348135071605bc21f84871ac905be334803d00ca01a409a8c8f028e018c089838b0f42359c0b48f850a1a1c7c6b441358cd200f41c580cf017a01a40328ab50a0a05bc09a8f1b1a8e32241d683b11a8a352c0d384730a1a2d646a441a780d209dc5ed80db07f6069c32286490fd633ba0d3c0db00d2019464480671a0a00d400e864d012e02643f5818b031a33bc665825f0e5234947558f37059634f209ac16f0716141401e8669006a01a405e8021002608840a381a706d209dc09a8def0c8a18dc3f58c6103f638fc212842706d614c410b8259015206ac2fb861086d301a41c580cf017a004c4078b1d162a11cc79e850a834f088407c814701c20e2c06780cb017a01a40338059034e2c741b484dd0e7e0ec468f8da3051237bc32186450cbe193409b8d8b063e3a7c3988dae8e7f051c07080cf019602f4034806700b234745a18da1051237bc18f86430c8a193474f87311b5513760108013081a0d9a1b4cbf507622fc20d3c221028e038401a838b00d2137409a8def0c86191432f864d0c6e1fac63081a717de0eb45f841a783f6008400981a704c20fec10b853106d1137606780bd08ea10341fd814701c200d403686430c8a197c32687eb0fb60a240d38dd30e7d069e034801f012e02640c684dd04b209740d38cbb1c3a33aa39fc06900b22fcc5f6873183723ce2110c0e1006a01a41c580650026007c65583ad029a0ec4654806d195a19143268277175638241fd809904b209841108c7a84ef033c05e801304ee108479e416f871600f4334843f0bf605ba38bc0cb017a004c0f781f1015202ac28884271be9069e034806518f633e407c813682df059c55a80cd019602f403480670e62051c07c8717034e0c7c3a381ef0a12062c3c483af1a3635146d38def0372190c338830d02de1cfc0be8cdc8f13051c034806700b2347c6d48d4b1b5e0a240718def03723a9a0d3c73100d2019c3c48d1f1b52352c6c5828901c6069a3c4c06900ce0ebc68d8d451b0e0a2407081a68e6301a40328ca9075e32b2282c66900d20e2c2828789087e0ea2282c66900d200f428285fb16091b7e155831a8a0b2ad4034838b019e033405e801f087e35046358b390a0a11d42d285a90b4209445a986df0e621ea43ce8353093e364a398c0690fae127c3988bf096a707ac0f28720967331ac2898b0916712d0e070806900ce01946558d1d1b120a240d34b39956a01a41c5806700ca2ce46a08b43195634740a380f91bde190c32f8671026e36247c2850b0a1a1c446d58cdf036a05c25a1c0690716033c05e806700ca05341d38c9f1a2e03e46f786430cbe11e40348065193e019c68b81371b0a142c28687111b2a33640da8eac967314543a343a996720e941d48da8967336441d78d96962f033405e802100260ae42d485a706d12c561c58069163a107c3c44b05960a0eb41d38d90960b364c1d28da4956b0cb43a8480f963a10843c4480b819602f40b3874703de144428b87c38356) (ReplayFast.packedGroup 6 0x7940c9875c8663169c2d1882c865f0a5c0438081010a209c2d1859f0f4e208c10a82650d1a1b1c204835510010cae2bd85fd0ad2159c15184551d8a1c0c2a3432789621fa41aa87de852f0a5c2cf85a50fed0a5e14b87f50b4220b214bc2970eda16a43bf4297810a020410a82651c561a22149c1191ea109de14b823884e700a400b822284df147c2cf854484433c742cb421788a60a842c885c0801f003c31a41f98c5218820d5c053024d069e1cc83a8830b061437a419d830a2e3c1d58b92830b0dcc58e416f86aa0d4c4ba416d821e23d2099c529005d03f6189831105de0baa02cc1c51e11010e07783ce807f22b44618215115d00f62de80d50b7d00ee124827a80231554149400380ca0e2c07e8003007600fc1ce839919623e1401d800301fa00f4008838b007e0e74032839919620e4c652841f16f22c241cf8cb902de322c13b8bb1019602f428587eb18fa098402181ef05f21daa021c06500ce00fc1ce8c81073e32e41c98ca50fd631f40fd838b073232c40b78c8b051205146f780430c8500fe0328063164e0e545928c6b0a1a2d54594403b80ca018c001801101fa0e2c01f803b087e0164592403b8716033c05e8479073e0e64032803a807f1454032800300c600fc592801100b317ec09940439c5e3e5c116403f81fa000c032801107320e7c01dc5fb1969000e07e8003007601641c98399008614246c6803d00b2051c07e8185007d016601d8003002203f41c580630bf610fc2b7403b800600442fd803b0716000c00880fd007a01640a3802100260dac0b685f31f1d05b6033806302da06742a9843f167d067640281190f7905b6031843f171d025e36886e70a0501660c28003002203f41c58021002617cc7cc8f92807703f41cb83990716061400180110076025c06580bd0042004c0f887b100b20d9c03184d90c22109c2fd8b0c812f00ec07e839707320614001801100c639642fd8b0d0e2e109c0f2880a807703f40c28003007a00ec0084059865e1d1a01dc03b0bf60e2c1cc8e9d004202440b6801306ce10540ce83fb01be02041cb8439019a032c05e806700c6016400f8b450a2e14247988cb7065206e40f7818b05f20bcc04b824f0c963d7c5a7419d8bf21ec4308416d87163a74010801306ce116c06580bd02da378c7c541858006059c008416d8042004c1b38e9d085d04e62608184825b1e043a5811b0edd010624085e2800700f407c80fd00ce01041ce83930732051c0218003092234846cc812d03d61d446a680e11bde0a24321865f1c5e1fac67f8eab03f608b409c87fb1b6504b6020803d028e1c92001c043071603f4020803d028e03e400885130a1a000c26e8277083e05b4584873b092604b2001c0430a1a144c28c803d0082051c07e8393073a0e2c0338d191b3e21bc0018eba82db00f402181eb0a1a0e2c07e8041028e03e426e8277166e04b607e839f073200f401a839d019a019c6dc8d23180636c41cd8081066e37bc32186330fd63402021c0fd166e00e2020c0fd16de010400880fd007a0e2c031804317160e3421c8b77034e05b40ce81ab036e04b45b641ab81f2018c02c86590102021c5858b89083238fa0cec063019a03940ce412d8716018c07e804317160e345bb81ab16f206c45978711025905b61c5806301fa010c5c5838d16ee06ac5bc8011007a03e4020843902da019c5a080cb05962db45c6851b1cea085c0fc8b56842f2ad400841f980c6172c5ca41ab8086018c2438b8a834f019c0318b41019a0a240cecdcf16ad05b6033806316820164196831f16ae2db414480e5059606dc10b4043808203f401e838b019e02f40218478826b0c6c28186e30d59010e07c806309ee14345c881b90882124c19381388083018c07e803d0716032c05e814500822ddc1c68b8b008607dc2868b9109261d22021cb531f0901060a280110716032c05e8021002601040f881f70f620cbc7bf838b1d3901061c5801116f2010419783290cb501061c58b7901fa018c01e8011028a01045c580cb017a07bc021812d9d3a03f403186110c52143c5c88493102d010e0c5843900c603e406680cb00b2007c0d5819d05f20bcc5858b2f049e037c0d88b4d02da0c345b6404180c6032c05e84dd083e3e145bc850d0a162e44584849303de067427c4011807a018c00880410086051c0a48b648087010407e806500c62c841ce8c94808300f4008806301fa0e2c032804116420e6421f87c4808300f400880fd00c6051c021804109262d9c2848db68087018c07e838b0d060e3421f8b62808301040318011007a051c0a280fd0716032c05e843f16c610e4021837d03de2de428b850916ce06e471f83fb0e3a196c0c5806700c62cec0668059003e06ac17c82f31602093c06f80970cfa2d22021c06700c6004401e814716760e2c21f8b63025a2cd40fd80410042004c09a804306cd04d6008803d03ca1d7c08a87b68087004401e814707f61c7407c814501fa032c05e806300b207c40c584d90086109c20b8b0116c2037c04b83370c7104b6008803d028e0e2c3ff812c8087019c0318011007a051c59d81450f6204d4308404180ce018c008803d028e2cec0a2838b019602f401d804300822c045ae8b3503f239e413b8dd50c222d8c28b81f7026b0c945ad82cb0929004607e803d00ca018c009801f026a)))) (q (q (ReplayFast.packedGroup 6 0x201e25483530905201602b836a875703a4054437d822e21d212ac60b06fa095422983aa90070c0c1ee48019e9a122a3ffc17f0616131c2ec86208ff7127c39447f78a9615141b18ee48feb0bcc26887d707c205f41b984c70bba178470182e70a920a7c1b182510efe007c7b947ef8bbe380a3f6cf4d1e091fae08c883c8fd30bcc308477f813a1dfc0d747df9e9a0a4a337c1310db219bc0a7475b842a0b121b9c4d305e60dca203c3470eb50ec6177812886630ec42038331011e0954179817d01aa034c0d78e17024a077418843b1805200ac1d847dd809e02aa3edc4470a351f5e23f8181098d1f4622383f28e331c6434e47c58682113c1f943d187a2012c1eb43dd87ba18823e0c0a504fd1ef622384788ae3179c2b847b787f2111c21947b181a60c423d4c02b07f11e9e17a81288f4b189c2de47a1852a095a3cfc0290056095c06a83f88f3b00ac00d81248f37046416347958c5a18423c4c1cf01ad1dfe0ed81248ecf0d241fc475f8c523dda3a8c62b0c39122624487498dae1be239fc45305421cfa3a3c2110406151239fc257005a0fe239dc35d19451cc624d8f4e8e533d2c242471f81ea11e238ec63d058d16fe18185be8e3715ec28e87108e331b5c24441218af6048238bc6ff0b9d1c462f385668def31242e58c408deb384c16446ef82360464423456f895615ba0cec11b0d5106160c2819c8d9f046c08c883a8d530b1c354831a8d97006c11146c9803e033412b46b785620a0a2dfc62b0b7d1ac608d8f048d1f0d4c70346838ae215a42bf8df08cfb119453f4671893a046c04b8f048cd311b4258851a8ccb015c219466189521274539465f86c6086c2a4465b8376035a324c36308650aee14a82ba8c8b046c31bc48b0c6b3d2c164463394d6128c54545bf8c4618842f482168b7b1794310456f8952127444145198aea353a28bc0e30d95144e06e86f68a1b06dc33241a788b6069a01dc5a300750e461cf83908a0b13447b744f983823c4226ec2991e690e6e269839a808705940214139838e04e224ac4d90fb9124614d8dce891b168c7b64487839a39d2239c0db0ddd11061778e00887f18b46ec443d8b3e3bba0b6c1c702d901e631387c0808b011403c4421838e36fa20fc58f1c1d10663138e18882b0a746e044098b16106c13683318662101c056425587ea0fcc01683471dce0952203c01900360ec612880d507e50eae30586050c3a188c2ec82e1098d0e6e0be84c886fb1834305837382fa0cde26385e105d50cc606080c304a200b41f9432788b20a5e15080d68327385416340af8ee2064c05783270d8a20741b986eb09b60a5c23184fe865f118c27d4327903a0df414b40af8ee20a5c0438081010a168c2cf80af0f4a206c3fe821506aa09941988408815f1dc40c983270b460a5c1fd8087010213041978ab901d202ba198c68f0d910cbe14b817d06620cdc76a832e86fb3b541b9c32f09c220ca198c4e102fa1f52193c083010e0214565858b1591064e3b8833103260dcc14b860b0c0a021c04083371daa101c197845b0a360e6c2cf8326866f1b2434783aa864f0a5c3058605010e020476a8409080e0cbc22d851b06fa1f2a0c9c2970c16181404380810326167c19b83b10812101c22d8461064e146a1d8c1930b3e168c3028087010a1b2434783b10bca18742c3858915b50cde0c9859f0b460a5c1fd8605065e118c76a86c90d1e0cdc1d843cf8bca18720c9c2970ece064c1978ed51d9a3b420c9c2970c161814041808701020e6c28d845b080e3b340c9439b852e0e6c4034373852e0fec306860b0c0a0dcc0be84c7099217642f0847d05d6162c1f984530c3a20ca1b9c29707f60dcc197881d079e207a1bec35506f90f3e0418087010202141e785870b122f340cd8cc4879f18141e781e30b46183404080850c3a188c2ed830905721054175819b17ae172c5e444158106021c170858b19c6172c66643cf8b461814041808701020f3c30e8f770c46176c2eb879106121054170858b04762edc65f8ce119c6155477d80ed19b6004c2248f72882b1e443068081010a16741758f1303362f3c5eb8bcb088e155478e8bbf005a08d21e7c5a300fe020c0438081010a161c2c485b70b6a34bc5e68cc51df603b40ba801301ad0dce14b83fb0c0a13dc2318ed50d921a3c40e85a3079e0cde2f2861d0b12021c04080850b0e16d46978eff17990cc63b882970c1a18140438081066e0cbc76a86c30d921b4c33d868f06e60eac19883cf0606188c31085db0bd23804172819b042e2ae2198c5a30662201c1aa8815093a120a1e7c3b10b3e20ca1d5c3ab0b461f4a1d5c7d30b3e0f3a1b9c60d0c0a0dcc1d5859f079e0ec418186230c4216241eec5db05c90ec604080850f560ec441743cf810202143e883b10f350eae0418081079d0dce2d18794866f1dc414b860b0c0a0dcc28d845b01ea07940f583ab066d0f3e0c987668763085413243ab87f61dc409183ab0b4602bc1d8811902361c8a1d8c087010202145cc858b17390eae3b388451d9d0dce14b833706e60df42cf839b873612c43f6439b810e0204230834f080e1b0c3698e0710290df6043808109621fa4230834f080e1b0c3698e0710250dce24d8297010e02041aa840906d31b0c3698482866f020c0408085100e168c2cf879f10060854132868d0cf2) (q (ReplayFast.packedGroup 6 0xb2455386e50baa0b2431986610bc20bcc0be882d003e0bac17383011c0618bc2698f790b56078478a83e10736136c4f28a9d14622a5410a8e0d093a1a244558a7f096a2b4a41ec2150a311b961648a1a8d1312a437245d58baa0b245534265842a1a2413245d585921754198c17d05e619842f082eb066221d45c9433189a605f419884c88cc3134c0be82f31dd6132c43a8b348bab0b242ea82f302fa0d2c2f081cf17251756330834b82fa0bcc7638eeb07c221d427942c985e62e343198bf105920d2c4e98a151542294c4f082ab042a29dc2328579107a17524e9c4d905e605f459b877f0bc20afc7638eeb05d2023c26d84e9061200e45b6483d9e061bfa117c22f0ba91c5e1558dbd0d560c5a38ac83d08311b9623286e485bb3bdc38b42bf857e0b745e7434b8592189c2f284b71e310b265f882c9069605f44da434b896a01e42bf85e50c4e18041a58840859324cc5f88627108218cc55a82c902fa2a4c51788a110762a645c48e0c8593126c1798b1d09b218cc51187150bc23b1c775841b09b613a40fb81af09fa030408986e71c2e1b4417d848505911c561798b1d09b2288c1608b2a85931c7452689d31496085438a82c906ff1a5c33543578c4e106422c85bc8697302c606834b018a031c0648c208697189c179834b06ae034418484ed0b790d5e70b830b18410d2e16082bf16720d2c1ab835f1bd90d2e23480cf0bbe178426c842b01462c341bf834a984313b42e083ce981b0bcc5ed4c0b89b22cdc3bf85e11d8e0f9420884170712058c1e9477f89b22cdc1798b41105a0bac1738019003e00a414f830b0efd2cde27383e109912cae59b84d9160a07dc7188125034a030c00d835f07f210aa511c2f3165620b238aca230e2a21fa601c45109d92fce16285731ead2fc6313863305e616ac30884d313692ad62f28ab497df16ac3084bdb905a0bac0148bda97cb0a3c1c44bdb805a12047a04bd98e9214e25e7c419054209425e4c07902ce0dda31bc1190c6d29be1528892843b150c02b821c910b12d45cc44af895e298c25288808feb1fd453784a111092eae2c084b69733160403c46ab8c7e1aaa195c51d06552e5e22c84ec9713136c17d85bc96c3042c09f4b598bd2187a597c0f503ee034c23b4a818b5a0bec20c489b85562592446c2ab12d11fd624f84ad113512be25184af111919f625b86028c670bcc3198a810c5e1bd433e817d09a629cc3fa8b59105a2e5c597801900522a1c0924b5989a605f417985e10bb60b042658f6508a20b3c1f9801b024a2d625a9c5fd15730b3c25b467d8cfa18ca543c4b5059e377a540c6330c5e1bd44dd82f30b0211c433e84d302fa04a4539853f150e0bcc0be8a7308c62bc453f834f1529298637187068cfb0bcc55c8aa68c6719f42f289b509a618cc1bb807902ce12dc3308eeb16c2136c01c466182fa134c1798b888c6726ec33e86270dea16042388b5314c2118c57c86610c6529865308a810952119457c4b53937619f431386f50b0217ec2388b4f14c211945734b4f88c62b9a58bc4b505a11fbe02881ae8cfb0bcc33e8aa709a605f43fa8b4f09b621d401c87ef172617842ed82c10996023c2288b1707e6181400d833b0bfe17f40b38b5316b12e5e5a7882d1c06006401683670a8d2e5659a84ca97270bac78082e694af0aac2e8467d856a16044dd8b9308e219f452b89e505562b82595c01900522caa5c9c2b50b0226ec37a85f5152a295c4f28a7f055612a45714b91805200b42404b8d94e605f455c47df82321f7a5c4c5e108fe20b400c8b2a96c30bcc58e817d169e178c4418eeb058221d41ac8b0516a7236c2a34b17969e2d4c5b047ef89b2169417987ef06ba0d8c5a48b1697072454155896a96fb030c2794b79955629ce1818a7296df11441f94b6d83b6035a5b3c34f1c0d1fd60be84d30fea13225b0cef9067a132a5a9cb530fde0afc160835896b7136c3104b59835e03a40564b55803200b41b34b53969e380c2a24b1785e62d3c2d285430a8a0d6c7028b168c9313642d280a30c912d3e2ef852310592cae0928b2a90eb031443a4b498112023c05d80c91ca12d1658682e4968737c42b54b4181160094416480f81ea203a59fc46308ca27d255cc5e5060623d420c845909da031455c4b3b87ea2ce62288453079d2cde068830b1c2d2cd622884f2965f0bcc41681af003207840564b2b85e62c140df82e696530b9c174808d16192c96045808d05d12c7605d80c503ed2c5e1798b0d005e2c560bc882c961b0afc160802e9613022c04481ae94e70ba4173808d0bb629ca582c1af01d207da3dbc7b708612b6e076847895930aac18b4ab9838e21d255ac6271e3129ce31583031c2e0ba44bac2a10c3d242e172841f0bc523d631583030c41220e15f85230bc51fbe2a187ef0a9515a62b6856908ae37c243ac0d1039a385a39dc5a50e751bd62d288408d131bd4344477f8efe035a401c5e110060b9a38cc71910df046c16348478236211638c82c6907b16b42e847f589a60dcc19885a50fe9206e049881a90070bec38643cf8c4e0f3a2dfc2ef0b7e18ac401483b94a62784550883185560854386482f842a2452416c2eb05ce0a7c1284827842a244a412c2fb05d1208e2ef82e4903b045440dc1930329205e7ad86f8902b0854485480f89b23882405c1190909) (ReplayFast.packedGroup 6 0x2fc67a08e0a8ccf199c156400f8aa6003a5f7c2910ca5072e0e58140847b02140418bb283fb07f412d823c93cb00b401589e4879703c41e54b058b4e150a14ec51d0af61512104c209053a08ca0dec1bd1609113e07781f68683113c1a083888d77167c35d4bdd87d23b1a5edc4cf09c2131a5e8c2a504711f6e08c8f9a89bf137c3ed84c4979f181409043498bba131c265834916dd2ef62d0812897270fbc26240e581ca10ec3484b8d80ae29325c4c4131dfd1bb631684b10bf90da624e83690dd92d062aa85511ad51f261258241057d1f0e0dd808b01ea38d23d6c1ad0f851dce2d482b48caf016c32b420b841608da129c08d053a035a108c253049e08442ca472f864a0c7430846e18b221b8235dc51f0b2d0b7623282dc8d431b4435d42cd8f061dcc3cb803909b60b343d68227019602f45a042cd8e5e04c431382270072136c31082fb059a1a8434b82c7044e00e426d80cb017a1f245a0c8f503ed1cbe113803909b62d0447a872e96b70bec5ad4b7981c201c25b6c52510512d7e0be85e105cd110e17982e68023110c0fd8010968302f406581f6966f16441f94b358b7e1312595c3931b39089e2f28796825708a4113812a96530bc476b4a959052092441148298b463b62334c4d50cd11d0e05387428e7f134c414465f8b52197a382c5910e7d00ee178803a8a0b168428244f981d213e22dec6270b790cde26983368cb3169c54a412b80ba04aa216c05d0cb110ae0a38c248657179c195422d885a182c21540118aaa1c14008406d80da00141164b1d85620abc06b45bd8bca187415385bc962f17a42dd861e962b12cc3004aad81ea392a555c1ed060d2aa61998aa785363cba183c307060a035a550cc4316ca051c64a4a9d85060a0415782568d6f026c35b407b809601ea54cc089011e10c22b1c5630bc52a5629182190a891d1e3a38256951b05ec08e81ae950300bc0bc8b28949b023c5264a77839a0b9a53aca751a4e2f7412f8cf094eb29d412d826117a129d65de825d19d929ae73184c8866f05ec19b4a5b852a0a6c2cb46fd8a3e151437e821d80ae150a102c5df040a087252ac1c3020e04f2529c1c50419293e0148ec8949b0cec0174a4b853e095a518c34707e118f631e82c4945f0a8c11a417382e606f40884a2389a611fc0bd8a2316de132a511c4d30afa131c1f9817b1bd9286e0bb84c68217042c2f143af872e0ebc5af46fd8a3e166c37e8544942f000c3be4a15854a08d2504c1af039e08322b7c0a71eb112be2b784ae93cb0b0c19f49e3820604142f148ab8bfe2c5c2fe47898186034c0fb41db83b61e2244ec15d035d1d0e26c8eb68afb134c26244878bf6357213ac1ad04e90cde23f84c68647257c010c2f90a3e168c1248597064600840be84d3066e121c17440218a3e168c12485970b36114c45583f10042023c17c889d0e8615f244ec51f0b4609242cb859b08a622ac1f8833b05f204846e68e85113a09fa4eec5a305f225d626b879491570c8c28f85a30492165c1b0829b0d9922760cd82e88e87026c079827e8afb16dc06b830b12e90c8e28f85a30492165c2cd808f11561d0c19182490a3e168c2cd859708a6227417c808f07e200844e982e902ea035c157827f03461e9a191c8ab0492147c2d1859b0b2e114c44e83230bb6023c17c80a709b2197c1b083e7050237dc5868dcd1f1e15f42a084790865274e17f8e988e87227417c817d09a60cdc1748df70e8637924bac17505d122ae2d184d71be90c8e04782f91bf20b940ba817d05fe035c01083f10dea0c8c1b0489d85f2026c158827e911322ac44484ad093e2272455ca8d1132129c536488994ea1284444487580260084031806906da0f4a41dc45507ad1046208861087a30f5c1e88074905305f42654825818202fc188452785320c4212ac52704a91c5610a890e8a4f0afc0f28527104a2a9a293c2bf0bb6178441481e50a4e1c5450a8a5313c229dc10a82ab06a615e418b85388e2b293c53589dd14120aac2bc870d842a1d6c386869b05f618fc38a45278c5a12c42938600905313847754825857e18b42ed85e11dd6077c2848f188a4f077c168425584aa149a401c1e5057d1dfe2f3862d09621bfe2bf85fc8a4f0afc0f285268b5718b42598efc8a4f2a9c15f82f302fa074c5c9446f991a17ec653425584aa0bcc15f84d70b561e5212ac5e5057e079412a446b89660b4212ac52704aa0afc314887505e62d045ed846b08de0bec41d452784aa2852237c90b0c3d11ae0ba862905e617642408021067e0d1c235830912ea0b92235c4d708d6066c215446b88de11ac06b4255857e18a41798b4109ae05f427082e7105a1ffc1cd87e90612007c12a81e3166e035a099c527026518ce26d85ad0c490d2e0f080d686630d541a98a5a85932fcc03c42bf857e0b2431989b8857f0b2454f82c9057e0bcc0be8b78857f0b2455582c914aa278c17982ab057e285c10a88290e1a146417d8aa9083216ec70b81750dc90afe15f83310c66134c179862717dd0afe164817d14aa278c50b821505e60aac15f880306950afe16489e305e60aac0be8a17042a1dfc15f88250e190c5e37d86f30d5e1bfc18b8a810ba121d6179802916291b9631385bd06ae13b2330c375195517562f28627035e056c0ae86008603085448e42c986020b243198aac8603))) (q (ReplayFast.packedGroup 6 0x46c38e447589be11d2448c5251121288e07a8cbe908331fc4204397872e2dea09cc2f10271210e0e08ea489bf133c26f46b380521aca35bc2f70d6d095629882548fff03dc651429589aa0a521bdc43906f51fa60198c608dc3111c5c4425388a61b82033c06704a519a631686688b7318a42dc423d8b3e3a820e1c081047906260e181888fa30bcc540468385ea2a72215c5e70d0501ae035842a8d67005c51143ad81c21aca1d0c2ef14e50e7627487fe872b134c3f443819bd60e0421742978b2a166c22b8296840f03a4761405380a6081a1c7c3a110860e741ca838f16e90e863e883ad074e0e845bf43ad9b220eb45b847d18fa2364a280c5011ac91d262eb85df16950a8e15182388caf195c2ba87491eb9210615f85a9108112fe2f085d911ea12fc22047c18c562e9a171c5a905c61f045864cdd8d7a1baa1ecc5e70e363e347358d7c87af0f6474083d699b715fc7b34cd988362dba666c4d51ce1332e2d48ee0997f113411547d18fa2369223acc0d08ea146a65dc11b0915064608d8190997311946dd43e589a216941f2835b0861328e22684789513139c2da8750912316bc75e859d0b4610523fac5250a52095a257c59b0b2a0a842e2425b895e1fd45328891094e2a2211fc085047d0246048825b1749328607981f6990704c41bf4c81860616bc20c4ba7974e188263fc5a1108131e61818ba711e91b062cf86c098cb31944874c778c560bbc63f4c65893a244232bc49d0cad23960768e9106c909ae1e484708153045408c88e4809f147c07685a50d821414101804f04d602a262cc55d17a116e62f484e30b7218722a5c35d0a952e9e3158333154e187a479c45111e52dce5ba83ff16e521c65d48ca082df05bc438898e974701543ce836a8123024412d8c7704c2320a5cfc28f1be1281e1518e9a92ff00a40168b550fee0daa44ac9fd13ea0d544fb48719e8605bc1a7897e82df05bc7a146ef8dde225408b811b10e1225644a8115140d2e762f4862084fb09f43104b8181a63cea5bbc053009e06ba1bfc115029e0dfc1634b4b851e0e124dfc59b0502114c5a54981930215d42bb897e930326042bc89be8fc716843f14b2185c205b2564c5a304920bc41404aa188c6173a4e6c30306ad23ce19d83f88ba30aac56486ab0ba1235646a88f3022a280a46ac11702322352466c08f08a23cb2464c6050c1a0cca0a6cc931882051c5b1414995420524604814d164105260a581491621219e50a85968fa3210c1d28b808caf0d5424146538b4609242cd40ed87d23a8a054c0a9018203b423d82508adf16842d482be882716a42b7422b854e3cca039c4131df6006c3e8405b807a1714229859a800f0f8c2d08ebc800b016c3298e410cae001c3218e43000a01cc098822a852b16a46fa404b809601d2133c29504cd1b0628f85488ce7168c141465d81ee197205cc4511945000600080b88ac7095c73e82508ac315842b146198c32163c2f1465d8536392a03bc01b00ed0dee1c6837a8cab3d0412b426784ce0ada2acc0e30cad088625e82211901042e084810a87bf0cfc78543cd805a37c20b8c3cd00f900362288c808013197432a86c10ce60f7c0068170800300040048d308aaf15642ab484390862ddc1cc8d9890870e341c98b8a84bf0bc4421425b90ce097c12d8ba690cf2e8c12e8c7890c70df444c4837906e218c46681191191218e08a8117139920de43388370236218a50dc4d314352e6e5cd8c5888032e746328401173d2e7620183fd173932de02b836c80df036c0374cb580aa049a47bc84b10a6046c41a48d988ae0e22235c5fd08d617fa421cdf9038a0b92377c84311ee046446c437d8dde0df446e450d828e14320c1c10d03052056491881512d92dee1cc838d16f52d2600c802d06d52cce23185028903135c7384023804e008c2404aff88c619c257ec25f04ba30523ccc5a91b91159e047808d1ef90ea62ed85df0acd0bb6019851281fb15cc1cf83a8818b03f406380c50ae61e643bb82d115fa0c441764afd81fa1e64168857302ce01e2176c08d01160bb417485db0c12059c2fe47998ae60ddc3cc40fd8eee03140638573011a022c5a3830301fa176c18f8f64953316945a4835d15312bee57e8b3315f6096c57f4b3384ba097c59944cd811e022c2ec84cd099e132a5a3c08d01162cc617782e895fb2bf45988261168d1fde2d287f6995b00b401582c2995316942a146c985020a0c3648e60994f147c0158249058220a47488df908a606041f84879811a023c74840ab84920bc401d828101d602aa434c2e30bc520e64348879023620e2651c4c11bc120be41789b8993f299408d88ec992b03cc1414c8f82362302646c5a30a4a165a644cd1119320b2c6ab4aa986060d5c3d2841905de18ac554490b85c610844854c81868e12f41fc4c7f86060cca243c4871b311ae600c86b898f7169c2a24c6f81de07c2195c62708320cac1e74aa788b22a9a636c5af079d2c8e1f4839a94ef071c53b406180b601740308b22803f00b4012801f00320bcc5a24c6b84023afa09cc5a304920ba417285df021a04e42cd454b8b4a152a631c08d05422ab2630c0db00e1317601e85c108b2188262ac2a104ad31262248386984b18ac183862098430d442994c0d81ea146a2e1c5c31d1e1712605cf41049d2fce0e282e1030d) (q (ReplayFast.packedGroup 6 0xbec30d868709821cb41b1836508e203ac16988ef04be239a169c11b1c3d03ae53c88ed0662327c38c40cf800625ec0a184e909ce13844a685e50c4e092c17984d302fa31fc308847105a6186c06787e114ca296406b846301d62be2169c4190b120ba2067c00312f6050c270894d0c4e31fc16982f309a611c41b2817d0012185427484e70bca092c17d861b0d0e1d2c3ab876b0ace035c07585fd019e2bca075c4b7113a059c0758ae915ce172c56e476b94fa297c12fc46304bd1d5e53c883113b11d2e2a685e50c4e3dd42a684b70b062f22169c47106ca27ec44a8b3f15e1050e4bd87a5129a189c2c581430a3e1bcc34382fb05a60d8c39680cb116d1cb64fd8b3f02951bce26883e901da2fcc26442d3879e050c28f859f0f4a1a1c4a685ad12f6189c2c584cf08ea1e5477084b305aa0b4c43284c901da3be42b9820a86c7299452c84630295050e3d2868705f625344bd86270b1631b40a18a6911e2137c4ff414392ee050c3d2894d06160f3c2da897b0c4e162c2f2824b05ae032c3d2868705f60f3c2d6862712f625344fc89fb13fa195c2ba89f50ba2134466589ca85af000c4a6875711d6234c47688ef05ae035c28c86571196084c59b88e682871e944a6830b12f6189c2c58c6d099e11d43eb84b302861bcc1b18a7113fe1f7c44346f3824627dc53188e9144e220408a813115750d8e4a6897b0c4e162c23a84b30246133c1e7836307d2161c1b28ee110ca0b5c06586f286c725344bd86270b161e9423a84b30246163426784c90ca62fcc0b5886501da239416b8363107a1bce44a886b022e2b021b1ca5d0e5a206c4fe42d791a623bc3798518849b03b41b1824d05ae32ba12dc59f0c2e186c21e86bb0972096a392c00317522e4c0174475899e18a427086a90bb23bb423a458d899e13842ee85d7098a1634320458b87360e542c583728e430bcc77946f391a6085447746ab800638e2354c00309c231445d386408d0f00244b0465d8b5e2db2320c4e10d0d15662688e76898313441f485a10b32096e169861084970c242db861e84171b7c3558a568013156400484e112f500264bd80030ab225341818b4705de18ac25f84e709d219044c1824b1902179420c82cf0cba082c2db814108e2035c06c800905d21304748858315da2b1c56c82cb126d0026749821704921cfc48584b704b62be456b8af515ee2b34575805f052210e404381b30011092e0018303168e15b463b85db1e5e092c4e7465d89a216847bc4641929a000c2b9807906062d1c55c8aa88ab3253418187a4882b23d42ec84cf16690b362d78f768577117c2ac425f86aa2bc2113c5a30c21052e3208502825b000c1b98eeb048a2ea2093c0030b46145c12486530b32177c12f865c821703cc15d40cf8af605ba032c10b0279007629285a30b3a10542b8401396e62c0a001c00316560b3c39287810f06049c0018b2b059e033c032801d0026128409281e50e423e44607412794de285a067c0030c5e285c067822714de1802067c003059e0b32008c3350021033626d85ad0ea1032e08d8f4e817b168c2cb40698942120a031cafb14ea052c0484039810e020c639400380061df401c82cd0962049c50b85730d5200e459580cb017a17dc3c680630ed6033c3cc81ee80c71de403480630fca033411786a708b61bcc1e9834d0a65033e50b80bd0d5200e4065879303de033c05e89dd02591aa600181270b021df2093c0790f2d033636f87788073285c01c878080df0be4093403980de2cac0b381df044e1e5c59580cf019a032c05e80790afe16042fb803909b60f3c13e85c118fe04b623b8874824f029c2d4828280df1aa409684b500c6004c00e8127028a000c3a5876f0fca0b1c3cb869b0d3a01e444286a50cf215cc3c681971eba01bc55746a98ef204b4354876e96b318a45ac4b858bce1802595ca170f2e0564537c4b509620b323f7c5750a65015602a87ee8c2b168c1248ef105d2177c0e686110c2a20a22b6c2ef06062c9463c4307860e1f020d3c1a7171e2cac6d443a98bbe176c2f0856d14de0ea21cbc5950b360a8460541a7834e0e5c5c2432b8b5e0caa65fc1cb196b07243d245238a4608042a24bb79bca23342ca4a31905e24ba32dc08b0cb50c4e1868751062519460408087176d119e2f183ff897a11445184099886e0ffc2338651013113d627a84ec995f178c5d4c47f08fa00ba438cba910e22eb42018cae89eb13d4314861e9947172469b4c619d52035407b4a818b022a025e5c1c10a3521b628f886d095d2e9e31481f91446146a0d5c1ab196a1522212c4251d852e26329845310512cde04f8ac882c3058409146b58b4614b412385968a2f0bc41248e268303114c59b4111830211fc088437b86f61ad47594327811a0c9a01bc0370a2d0eee2c183bb02b1060e0e282df0305275e05f80d308f1273e18182ef05c90c06180893490cb275c43289cf1396320c4654afd95fa2ada553c61f154e188207bc0f708f12dee042808117952dd612486ba9697029c2d487b68d43127c70386a107652a762db859685bb15e416e4a8186ba08f2539c4db09f923ee2d78ebc91ab03bc734488f8dce1a9c18c8b5b09f9218e0df827c86fb0df443188fb022a282a436c5b31d7907f607081fc836706cc0d88c9c8e3b2354447811b10d905c6078817089bf) (ReplayFast.packedGroup 6 0x35a35dc62b060a2c5a309c5e90b4616bc47d87511bed148e1f484d117ba13242ee86130fc508de2cf82370d76148a286cd29188e32646888b690a1a355a3a8c4b90ea1282626c8b4a93ef18a42d78c8d059a2d6412189f693ff386c7b043438686188a41dc83b07ad27f62de85c093f72acc578839915dd27e6229861c93ef139418642259b86089430f48cd861a22720e4c1c903961882274c4e91435208657e8c1280830cfc020408d9042023435588cd005d21c622c84ae8fd71fac214458d87920f0c23d458989c216342c486f30c2910062d08ccc85d70d542448f5c80271004009814710e10b9617281c505d50246048814715f51616296858483eb07d438f47bd8f7a10c22c2c6ab0b0a023441047b181aa1ec24ecc0c1018617122c2c03d0d56163c2c280c713b127d623685a11bb527c60dc8cd693b314ac4108ded0b8927561f38ea293a72e5426349cf954a15d4551465584f20a0c2d18654880310045cd8c5693971194230898c937f32c478b8b2688af115c3a849859bd63ca421e46bb8412316435d497d871a0022344c62f17090de61bc8688880735dc6b0840317cd0a8602d8596849f0a8412748218b2e166404786aa8a03030406881f080db038414482ad0d2a191c721806c81ef112407b41a7806a00cc55b40fd81fa069a1d7c3af12f90e36280838d10422d8a4bfc4931ad925f65b48d77073235aa4bdce931e520f3a4b0c1c9039607e2344c6891abd242e49d8131132923c62bd8f66871b371c1c68b5c8d1f35b468985531b051a265b283931acd0b761a98bd90d1d033616e80cd0d11234e1ba86a090ff05ec017433b80de0d8424a84130406023402b833b0fa21df419b879e9087006c1fc45638182158a3f5c34107a51d7e270875e8f43150424a477980de042c15e46cf85021e8414140a98d9e02a443f46158bb207e20b9c4950ef2104a0a0c6150fd6234a084c13f028204240b9412d975e04b212ac4d904a90d1e01283468443114411047578a421d5a0c1c5db03051c86269872084b70bc412d47e181ea210a359c02b0d65148629088f08ca3020c328446b85c2242a171c9bf0b2d0b6616c82e287b318b4235439f8af60f62007c39f001d0d1e00c87e084430d1c11040ab8b4602aa37ec59f0df91e5e5928796830717840c18bda8e5b0c2c184872c90c718a4270886303f1226e181889c9003226c487444b8bd21aa2189c44b089a0c4a0bfc17f100213242f08a76900305fc2654111858204423eec11b06aa211213dc7dd04f50e8e08d8800872303a413f418389c2060c0fc40fd81fa0e445b883a316fd0ebe1d78b63073e359249bc2f91679249646c8e950c3923c61ad8ca8867314747c683390ad123be2d38df491db030406a847690cf03d423b423b8476219a246c235142a1232475c34104591f763ee827e840b177c102854491d323540b441f58186034c0fa48e7899e1842108c2110b3123966478998904f209c49647b7817e2df21fbc3f706be02943db46a9899e1aa231ac11b0c6a1212471c2f1152911d626c8474919b0fbc2ca45b38b6216cc06b48cb894a320a45bc4631925227662e861e912b030c06981ee910f05d43c9482383c207446f0832702fa2cc21fec62b0642208a009c013170e0ff42018b069063179441883ce85a70fa4169462585f2029c50442bd85f20af215cc2b905320a6c3124885837e1882440ce6f04f506f652a81bc90eb32b45cf47eb8c2a1faa435c3030c5623d45cb861e882b138420a400380062eda193c003064d196e001865a860f000c183486580062ea22b6c0030ad920c60018ba680a7000c029482380062a9a14bc003052d206e0018aa88fef000c51147c180061f02171c00305c51f9600188cc8fc3000c4bf4133800604ca3ebc0031c6d0f7e00183de8fa3000c5c6422b800608aa1a5c00306951f0e0018c248f4f000c631479780062d123c9c00316391e360018aaa8f07000c556478180061f0a3bec0030fa1076e00181da8ef3000c526476f8006274a3b5c00316191d5e00187f686b3000c1ac474b80063c52396c0031e3d137600184dc8e33000c765470980063b7a375c0030e111a1e0018e6481af000c06b402f800600ba30ac11b022e21aa2e9c6ab105116262708eec84ab332c63f82548ab3077425b44f3893a13f20c3c187099113062d48df688eb000c05384950e861f0c0d743638b521e9a198c25718aa0a7c30f42d785ee13645de42d38b4223ea15ec5a9014e0a0212fc2f10c29096e12488230ca509361798b5f0e7d050e0a182e117b9050e2d083e901da16642928e8c801300244c240eb9dda2c8c2ee86f2819f116427940098012260a027c4d119950026004849b12f611d44be8977093a25e2004c5e50c4e25ec4a6814309b61384067859f04b610642d6839502722494027800901d6093452388e308c6292408d82bc849b093416984fd14b22754375846305563d1a126c8cb11ce0aac231832f14c2174a027c0030b3e0e5443c851f0ab2093402740eb94ca327c7a740cf828625ec27084db129a033c0758419027216bc12f89f714ce29944ea8a6909fa15d410a8f030dcd097e07584190b5e16b40a1894d019e04e44bd84e909ce13842f286270496002412f80cb05ae23c212fc9f113fa272c4ff8575041503ae067814312f6138426d8627129a))))) (q (q (q (ReplayFast.packedGroup 6 0x14841ad8743088e032200bc2f90b4e005c033802d0056006c285817280cf005c17c85a70a16029c2d38f59002e192426c86b700ce114406a81d305f212040038a2306220cea081c0070ef1019e0f181d305f2169c7608f950a1e0cdc09685610d91005e00380a709b20be454c8789020a005c0aa812507f2019c32483250cb21d5c432817b066e13a40d78617194207dc081856306c10c9624a80070a821de2033c00709b22a643f0833700cd049600385a70056006c1ad880f03ee03440928474802f001c3c481050192148400b4105882603d41f1401789b22a6405d80070f12005c1fc40c9800e160438f87a10ef102ee00380678ac21de200bc0070f121a0419b4007814e136417c80070176005c033821b043215043a18495088e07740f081d10f26035c1b0824100de06bc064802b0249032617c84d9014e001c05d80670436086400b85410e86125422381d10f260d840f080d7048201bc0d781e5098200bc504810513a501be39f83e510fd019e26c806f0b4e3ac200bc0bb000e029c26c82f90b4e1964290875700ce005c3418611064a1df205dc08f017603240f283e280cf13642d380671d620d82033c1d103c214843ab81e50436196400384d90982169c03380d507c60fe4432817b14b10f8e209874306ba11e2033c7470e5e1df2003c4d90982029c17c85a71cee21e403380071d6207840e883610486035c1f18f6b14be10f2033c4d90b4e3ac40f081d100de0d842a082430e861f5c24a40078e7621e426c85a70a423ac40f081d106c20e14003806716850dce0b381f285b3097c1b942878c0a0be404d8c9484b70bd4594824911c6096c09c852b0bb60ba414384530f86373416c427b85ea168c12488e304b604e42df845313b2373413d45b38b4e09244fb4197822a065c7a944919372269c24e899a882336044bf8c9a870b3a5c2d942078c5a146c2678207136d05060a08976840f18b428d84d500f2104426b87a502b2391c18f82fb099e183c3058ab503d20e1403c8159092215cc49285ad069a081c1b28541073e285c14189830ed6258c23088d28ed717444f04385871e002209fc88b08c6229203bc38b00ee38941c28c49005604fc4df471b896219a4236883a812302443d488208ad3148c26244f18c5a2c52076c5e70b0502ae2f384f080a3169c28f802104921b0405580ed00a10a9628e857b0bce15a438180d5054a37c438d472d823212ac7cd888e8d970b94524456184360864017437d86fa2afa2aec2a5047215842ae83a8878f0f1c03d46b78112023c21744ef85e218ac181872d0d6d05fe17984d30b420fa43658b2302fe1774277876a8d533b8c354455b90ea37c2208c55b1e510b7e16f8f0e881f103c2084925837e07043d2428f851e2492252c4a1094a2662531c7a5083213943a84a61985a2d340a38c849447035471e4941944606ba203c40707e1213e4a0813113491876424820b109d0e1e1518bd1083101de1c38385018601da1cccb2d19aa0e64669460997be2c041cc8be28c0f3a4c794861c889f182430381af0376113a52fc44d0b8929762e68d7894b3134c4e9491788b2399a187c30f1c9e09fa278c57b0bfd0a361558916847f114427841ff83fe0a3411f410b8502042c14146258056029c1f2862493fb27f41e74a5788ca1b6a469c96f12ca234c4b347578cb200bc10d875687230e4413d4a4d89a20d8a511c1bb194127e63138798897b12f427649f78a3e0a824f8c7491c4a150a100c2010475055626c815493ab168c1f785230285065e70a8196910f397c1994871893a12a44bc458d92ba25542c6894e8f7b1ef4238481786a614da403c933042a246a3d4cab715fa0984614464590a620d423dc645109510c6428835510a506f623d884881ff03fc0de413d80ca384409e43e787ce1d0a16ec21505b90e066f58381086114de40b85368913122429947558012199640385790ea911ee10a884a88d316841f4847b08d212bc2ee8bdd1dda071c73140f181e210ca00fc245003d028e26c80a30cc91e5e12382bc800f16cc003476b8b42378c2ca8ea3013a0c9a291c8710b29033e29182f30d96177406745238b421364179861102fa148a0a1c4d3066e050a39fc7a904191bde3f289f8836b1bdc61741b1836227c463841b1836206d464b472d910e145a365c3e90e7d033e26c83e90fc62c8c0bf80ce85cb00b436540a5978a15545fa409f8b420bc41248ac9014a027c29580890ed61e5c172872d0ea20f8c2cc40eb87d2194c12d85dd01d521b632e89f68ccf0384333447585f211d2411c59f10d908862ee82208a5714ac4ea446b88b2208a16dc2db08d51c9658481da87ef006c1fb462589b218920a1ca230e49007600e8ebc81d7050c075486d81aa21b238ec18b0e390b6604582d88d6f092409c83dc8d57168c01d8ac90d6e022405088870ede2e242ef86ab02f23bc2524c65317120fc2443c24904b62cc44718453110d1cce7aa8732948f0d440044a27995a101a511c08b011e132206fc2f71f29026606f80988357278c0d543238b4e0be4240832285c707540f38a1681570bc412482e280a302ac0288ac8911b22344894a1b86ea2b92046c5b3011905c607e83d50011009e73981710459009601280270a5d285e43c8750942b118c42848fb868223642cc436987b60da23a8c5b70b6a) (q (ReplayFast.packedGroup 6 0x319c58d8437006d0d1e645814716ad018e0de80a900c6241c4888497115904ae4d4893d0f0a04aa1a1c58106ed0c4e48682ab12c50b7e1a9863685ab046442242d38606226c30f80c1041607c215cc5810f2a178c1b685a10a5d03b66fe80ed09e10ace2f386fe84bb119477b8f70844f0be4113418d96720fca02bc51d0af61aec02b8547031a0d1c119406780ce045c08c88ae82832e2c6588147028106f6159826f10b610c442982b90936212c12e885f091223dc4308857109a0b2426982f30c4e089c0de425d8572126c2b9825c85732184137885b0566214442984311dea215c373806116662162159c861109a212c137885b10ae217c07582d3109220f442e42a589ae24da13dc4b1173109be128886100c2215a12dc5e70be627c41d7424d8b02152c791824c84a3096c5d5825084b7094412d885f150212da12dc85f047a0d34137821304b6094424d864484b721844298859142a094424d825b09f61b9c3688483069a08f442f425b8c4e136c42b885f0b162132128c25104b6218405d884c84b7096c2bd825d80f22182128c25104b6179c2bd85fd0c5e07ca12dc859142a214c42a849d10ba21845cc897b001211c41ba8da484a320d442c885310aa127412d885d04a200245cc886084a3214c42c885f0a3e094212dc5a5053a0484109834d08f50946232849d0db6136c43087a50de6215a085c605021503c643c80f0849b1dfc38d41ff87162602013c3c7004d05fe06981fe819f05fc0674219838a0b7a105c1e508d507fe06a831283d314942c241e3896205620a7c7db0cd6053a02bc57b054a148402b8e2283af096c13d41d38b5a2dd20d8c2b51a8d06362f3857b0672151a0c3c2f3072a09340be872108120ba20c1c7e51122245a0b4c42110d103c610c805081cf0aac4b9407b81ce01f403d80f082b71e6c34e86d71015050662085fb18d10186030844b099e18a41a884e10ebe0b3425984b118a216e42dd892501ae03cc2f48169173a1fdc38c80ef03062e7c0a08863197e0b442d685bb06ee02ac2b98557001211f41c6836b06ca201400c8ccb123618741288090814b0294602406198a2138431484cf00c2061c0f1819917b613242ec815b0dee05a20c3c0610283133c2708c51106212cc09140a9921e0244429406189c21e9403084e10c52133c05480c303c6303407a80ef096225ec4fe80090b120d942c180fc815306fc1a88c5109c218a426780a904560a9c3fb8453061a146c1cd84b303dd02a627083ce80c30d442708629099e01840798141167a0bc47928623053602a449b889507c502a614d80f306a2138431484cf03be075c054845303d217020a0c2b3068502a626484c5030e176431082b905aa2cf2030c35109c218a426780610d52132426281bb0bb2188413e815b0c823c1c0be8e910b8212cc44a406189c20f3c1a88c5109c218a426785ad08a6085c1ef87090b82162428f83ef0b0e0e2430881e903a60f8c05f80d9181a03d407780e90bca12c43d2827d1df20b5477085730bf601840d8835d03fe050441b818d041602a446841ff956e31046158c2f188a10ec12e81fe87c73144270865b045618545ed41e983d2075c50b43df89c216f21a8cc5109c20d443c687a486a3034c2708415099e079459c81868127024c2bc846106a2102c36186bf18410ed63a885d2873f0bd4113439988aa115a1aec2d1070e2b52037c57b00dd0d6e31485e509623c621a2c4d519950cee7a8878f064f0d3c4bc421d843a15120d4c1a91c463aba0d4ceaf076a0d142a4418d8c120e640c681a8864b247c483821512850c8e18089c2837b06f442d41098e262d84084431196661a64149421b842618d208ac117022a27a210cc51f0ca6086410d8ca707de00ba17fc2ef04820bfc17442d989aa1e5202bc5a702420a741cf80570d0907e60df8c6e820b134c08241d394aa072c5b084c6830b0aac49141698e12056e2708641054e07e20a4c2390bd2224a092c8d9195a2f9208ece7f0fd1043656a8b410d1d041e1708a4a8177189c4204089811602242ea8014802f029c28280bb07d216a43f186b50b3217742ef85d704862f7400b83df0ca904160be824905b1040e2d68210817705ec23f8bdc80df179c2fe4067917624a408a885280571d2c19384f4802f136420986870989001e00b802b0176147c4f184d905f239dc00385eb0479001e01580170a3e02ec4f18007023a019c3c4810502063c8c03784d905f239dc010835d081a15046f885ed030a253205dc06f0a3e197c43c85610f2e00ba037c35b07cd00ae0338017004200ac312812480cf0c8c00b402b85f2136405381af002e21e473b851f000e27e454080bb0ef2041c087817b021a23542f185ef0bda05a40a488a2802f001c05384d905f2169c00b81cf0056192424a8f590d6e0d6c03381af0ef208642b0817902f601bc3cf80d501931b341b04067802e169c015849506b6136435b811d017500ae00b81df02b6001c01580c90056005c0ef815b0cb2019c3ab415b89b22a62033c0170056029c26c82f90b4e04740d7810702f2043c0bd810d0d9e28241ae853d02aa178c03385ed11d1019e00b81df09b22a6400380a705f2169c0ad81af0ef21584033817b02f228241ae871f18c203543a3836081931de4033c0a709b20be42a08561151a2822015c01703be) (ReplayFast.packedGroup 6 0x51e04085510aa62fdc2c88b7a8283021c0408e87178502a63b881410e9a02bc0418081032e051c39387cb02363b7470d80a8828f179404180870ada23d41d882cf097612e4091873902363042054c5e500460b3c25a856d0f8e1f2c05487cc828318ac17b8129815e3e5208ac5cf0c6613ea07dcc190b9a307206ecc2f190e051c5a840ad814e1ef424a407b9ca60a0a038c76f05cd01ae0e08c6e806b1794147402781823952011c035004e0b3c0de80230246019c03584a500e222c445788c1117604c47068c0f09b632d4463407180d6008c01382cf037a129401a8067024601c403b87df127501de46587df133101c603b81bc80d7009c16781bd006a019c091802300e201ac03bc91f0262342c607406b8046009c167803500e201ac0de88bb12160dfc4944071804e0b3c0de8023094201964d08061132d00d601382cf037a008c01a81e5094900d6013806500460b3c0de891f026218bc01a806f1262342c038800900ee1982038cb991269019603889510c5e009c032811300f601c44cb407b863e061a032c0270c5e00d40378071133a008c16781bd121601940048b99134101c60118027059e01ae3ef81bc807304640a74035804e00d416781bd004618bc18a831f065a342c0f081e5007201ac098812f109e01c403d81ad073e251a03dc023004e0b3c0de83150c5e0c7c1968d0b00d604c417b82830b46251a038c9390eea017412c818b1bba09d403d807116162fac070828b0d2210d422e8477180101ee6ee8347187234fc0cc8c6b1d7e3344683820305fa349a038c071050a0a2414587031a2901c606e85130d2200cc21a845d08ee2e2a035c25903163274645828b00d631f46ee8b2704ea0bb45d8406b8516062c0de870f176239cc0d287ad04da2c9c0fe8a608073342c0c581bd043e00e463e8c9d19160a2c3878bb11ce606940cd8f45015a2c9c03d8c75194a00c407080fb036605bc1c580711d16190a01cc21f02620c94569403585ee009c16781bd004618bc18a82d709b20424035879902520c7c19681e5006a04c44a34035843e062c0de8c7d193a322c518828b0e1e2ec473981a50336108c213841b164e01ec63a89bf196200e401a81b3057501ee10f8c0f183604c4192406b85ee18bc0aa4023822a008c16b89aa8047045401382cf037a2654091806b00f6050425689790efe008c4d64141822a01ec26a802700d6269c1678123125606f44ca811906c6087c4888215183501ee013892b059e06f44ca8119058e1a7436b89a509561212035c027059e048c45e892b037a265449e862f00de01ec4d2806b0a0208e203dc62f00de009c1678123117a045449581bd132a046426a824d00f50456013892b059e06f44ca8119127a18bc4c48115134e01bc4d58237028222f409182c70d3a1b5c03589a5135a09ec00484ad067501ae08c82c70d3a19b4255837f02a20c7c03541418b3e037c4d141159356009c4c4899506aa14c449582cf037a046431781411352179c2fe85730afe193c0048365122212b42308115073e121c09184d708e1050608c857505d504f6399875a80f7009c16781bd001212b42d2836300f62c6c1d183a5072631a40d48c5e822b12b41a98c5a80bf017c5f740c79072045446f8119119d02265928776805739cc73d8282804f00ac013406586ea129c03b8cab0e26317a020c27311b500ae032834d008200ac317860302b202242c089ad13861fbc37c86d7018e07ac4de8f051341031e020862f0c0602242c081590056270c032834d0ae604f432781e5123a26f43cc80c6827b06f446389c31ea63d543f740898112056409e8141027a02240ac81e31536127c4cc41e3827a128c2548994828325e453d849d14d904f60448065069a010431786030ae6056400489bd135a119465c8cdd0a05022601581e5011207ac0918c42811305640f5888880cb18bc3018689011201942c140898c5e180c2c0808900821a240ac89c309ee26dc4e48469018f26b44c9865713410226020802b0c5e180c2b98159011216044de89a113860bac41e8993052a2472054c49f0909022631786010bae176c2ec86031ba201960ac868901122354032408980120de44c289c880cb1b044e4406388e210741b1404b88ca0022020c68902b2271a015c02b02b2268201bc2a304ee0cca015c0270232046c0ac886103ba231a013c1591269009628888ee8047179433481e3004607b41684023804611b426a84e30a12012c0f180250bbe0184015802700c600dc116870b07a63a5400d83ab03ca0b4201bc0230bbe135423684e3004a018401585090c52012c01380631d46078c26d80410c1a16a42138037018e022444e831f03dd00de10f85df00ca00dc168404189aa0104738406386821f941e98417153a23ca013ce73078e009c03a89f51085012e1eb8e7301de012c47583d08047008c0f1804186520b42012c62909ca2212011c4d508da18a403081e30dda12c433482d9051e10045e584db09c616a409e80230bc600943b3802707a60cfc213835f05723d04168821f006f0794031402385b216a410f84d508da18a42588bcb080204f433484db0dda0a3c1c5806109ee17740118b91001a009c1e984270082043c0d7882d066200dc031c3fd00c500de01385a9043e0fec3b981bd012220dc01b8911094202a201bc1411836))) (q (ReplayFast.packedGroup 6 0xa60438083010a331400086270052005a010c001002e189c0418087010a10640108cc5005337143d640218002005c313801f8342068c0aa40178c4e17940438081010a2f343288225002e1e9420c816d1b8a107c1cb40178c4e17940408087010a2f3411286511c162fc41078b2117f631b4147805917da2eb424987848003021c04080850142000400f801700422f3432880530f4a0f3c2de8a53043200a4087861904ad008604684530041023600b801f0002028404681c30042028c2f289f90f4a086420340a385f2070c05280c9010a02040e18189174a2f4c6e580a316f50296068829b1c4e1cfa046c01f00021c14010c017079e014a00bc01f000202840418081010a005c0e381cd0ca22ecc382841909d5005e000801f0142300c6f48651041a3c3c0b680290bc613b40408087010a2f3406a845908aa1fd400b8790803f0004050802101760234052823f003d029605d82f9011a13640418081010a034c0ba8bb3035e09240e7879d07f1007e0508001004202ec17c808d09b2020c0408085003e2ecc5dd81af049237fc5da813b1742028e2498818803f008405d801f05c2149c1b0401f803e05e40508001004202ec046800709b215bc05180c10f920af41b087d104460a6c05688e307ed028e0bc80a100420be4420856f014a05cc051810a814b02ec3c0808d8ade01fc7ac8127106500860508081010e00840428bcd048a0924328810702ea000404686e509d502360108087010202840428bcd048a092432881070f4a014a010c021049200040524021800202840e18175011a0084052cb3b103d023610c808d16721ec2046c3f5080e145c2f2852680432b2401088e30e6e1b2a029c001103d005e75c823517850006050807f01060204042800102fa1c8408286511766091412080530d6602343c4807f02fa1944041808501022ecc120805300fe1c840be8651010602140408bb3048a0904359808d015e1e745b78016811b076c08f83eb1bd9014e2b780bb07c2076c340801789a60be40be8721066e131c46d85e10506137473e4001800227e4050805302ee20cc2d482f900fe021c040808507d2005c7ac87a71799014e32883e91065000617c80010037189c0944001814220ac00087f90ca2020c04087d308c60fb44338bb8800305bc2d1817b09a6028403f801b0182030c3db80010bba15f402985930119000600d87b7018603040bd80a100fe00042be805302020fbc03f80a109a6168c0468181018603041138287089e2cbc2b08cb7014e0d0410080a50bea0f4c2c140a78bce224c215408d85f20a0413f88db1281014e2be83ef0b46134c17c8725023e050c03d82470d6a3734029828080030be405081770b460c3c269822700fe021c04080850bb217842618bcd17f61654257824710ca206400080ff023e1c92000c54d016202dc05980b5010e02045d68493091e2fb45fc8b9f0aca17e41de838b178632440008b06803702840bb85a309a6089c03f808d0032006c2ee84c3052e16541c287910476020404381410bea291451f8a41093a2fe200dc07f0142134c046801b0b4605dc17c80a7023e04b40c380bd0b2a090c1f68724830f168c17c8081010a14943c88187050209fc47d8b7b17ae3cfc2aa8bbe830f14943c884d3044e0be404380810486164c39284c517fe11545f6854f17fa17dc5f0412d8b46021c0408085070a04b45e6858f0ad104b62d183ed04a6373413f408d8b4605ec0bb82f903d20234017807b048e1ad452d8385054102362d1817b03d205dc016808d13a9029e0bb81f680a7179c02940a185f2061c31381290f9e061c313819b0136028405382f900fe020c043818f025a2cec565412d8136028417c84d3073a0e54096826d09ce0ba418480d6831f3bc412482c105d20c2c1da4187903e066c05384d31056061c053818f08c61fe20c7c2f90106021c0428ce1198e09b413482531f2a333c67385c919aa17dc67241878dc22e04535416f82fa1f4a0aac0af0c21053e0b782f30f9e01843ea41478d16098a054c0a903ca02a40a78771028e008c25884b3093618c40aa82f5052a063c0c34155810602043a7872b02aa1e8a0c7c0af11ce1d04041808102320cec3b186d90cf63b720c3c08301021d6439a87f102ab27fc76e414f8152008c259808301021ed40a78738828f008c25980830102051c3da873903ca053e40e875c828f1dc4011849b0966051c0a781e50e45053e011849b0966051c0408085023209940a7815482df02bc4ba41558046126c08c84b10c620cec7a8880d10261d843f885a501bd051e0a386750da6055408d848482ab212c7b087b8828f020c0408edd032a045c42540a98152051a0a8c4b70045051e40681470e821eec3ef87fc829f1b6434f879a828f01fc167881f10361f3a054c083010202a431780230faa051c0a7892f0e8a12d440887e7133202bc1d880df09a21d943f98edd1c362d9a0a7c1470faa18bc0a780af01be1da20a7c0af076213443df88090046126c041808102363b7433a86d309163c140a784b50e79053e19387f0828f18bc0a380af01be053c3b480830102045c0c786750da63c140cb87b8829f020c040892f103a1d920a3c62f01021ed4057819701be1d72052c791010202140528147177e2f0410b854f178d02963c88141010202145ea82170149) (q (ReplayFast.packedGroup 6 0x24b41a982d5037a26bc023803d062a14c44db80330716013201dc047125a00cc1a9803d00760b54450805300b2227c38e89dd107d016601983531089014e1a986648077011c154803d00660c54298838b136e00ec026c4b3136a01e44368582807700cc01d84a9135d00ee1a9838b102e1d5454f82130076255a01ec033136e15e401e8315111a00cc1a98579136e0c5c4138538807b280c01e89da808f014c4b48997008e06f44968023093600cc41382de808f00cc4db85e5019a15e402385ab009a0b744ef405392d2265c4db85e50066033402985ab135d014e0de893f136e00cc2f280cd06a615e429889af136e008c2f280330716258414a836508de04c44d1404d936e179401980cd0b562a5a023c9b70bca00cc50189f3019a16ac497403d85561c3201bc5e51155006e181801b0cba075a019c9b7125a00240198037028a0c5431385e5132e1cb41ad89ae806f0c5431385e5006e2e6415989b1136620f428c8913042600f44aa89b5049639b4564403d92aa00ec4da40338066002201bc4b5037900ce01984b1004625a2019c5e512d2255447a81c110d500ae25a8022804b289c1f8401f84361b02008c01f00463d942eb8f670c5e0ddc17a80110666271c2ba8577138600242d3854300b20efc0264011803e00440158f671eca175c011837705620abc133827105423ac42888025150e29fc0ff854300c6096a012c0231eca007c008802b04e23ac428885d71ece0ddc15782b104ce016c19082f50c5e00dc56a80251a1619f41c580330aa22dac64d8d2b1ab22fa4165811c80673d9c1bb89c680573d9c7b285d706ee31ec4e18575138d0046012801f1eca175c0118f670c5e0ddc17a825901de0f140b28d0b006e3c8c023807d079631ec1c5843f077a00ac157801100a6168c01e810d1389004656a806b1be6171408680330dde305c61f80111879014e06f89ce805703bc03a8f2305ea0ccc015827903f2182c724863a809b013452e8d3a809b171c65140338822358c5f48d7906f635b2012c0e9003e3d942eb8f670c5e0bd40128a8703ba26042d38b3d084a150a012c3771ece3d9400f802501d203142ed85d90c5e0bd401980d3037601c44af403381d20bd40f881ad03362cf44e989ce804b008c25880251301007e00080231ece18bc17a8259062a014c6858c9900ba00dc56a801f01d200cc3518d7f009a06e419081bf1a7207c414480e50a2a35da026c01f05ea18bc7b3806d006e014c6858333009a09a42864033803e18bc1bb81ad073e272200fc00105ea18bc7b3806d006e2b54029807316d2342c64c805d00460ddc12c831517ce00cc06d807f05620abc1908d57003e0a440db8081087e020c0c581d1012a0d2c325843500bd020e5f386a31be635fc2e2810d1b060edc1dc8445080619fa040c2f50c5e014c6858f6700da00dc18a825900462f9c03f8321191202040f28123018e311a040c62f00a619f203fcb6901b600cc56a8d3905120ab434a86930c8e19345bc847307160fec2308d531aed01b60008023078a358407782f50c5e014c6858c9900ba3d9c12c80371e46011c739807d07962b5467b8c471e422f9c1de8d7703f603e46b58eb3066a18e2029c02302ae000464c805d1bfa2a1c0a280231ece18bc17a81d502ba05946238b6901f200dc56a806d00a60c846ab801f052204dc0db87930cc610d472080e31aee03dc3ff810c80db008c0b28c9902ba311c07c8b6903aa37f454381451eca3d9c1bb8aa5149a1334238806d01c635da036c00119323d9c31782f5006e01b456a83210f26355c6448435052206dc216407380da0bd43178f67006e342c1908c89128901b65b482f50c5e3d9c01b8ad504b20c5469c8945135201b409881451a163262029c259028a0c5456a8023150e00240ae857700a6311c69c8b690452199c6f74059807a3a1415385b31c89014e1bb89488053002438f80fc8043167c21e84b90c21007e5a3877680370c0c17b862b09de09241ee88e301360ba40e38750802f14043754001800202a43bd400180021db40408085002e051c33b40179da2006a000c01f0cea384c00b80010ec61eec43787fc803f005c000808301021d8c3dd8edd0ff9005e00f87bf003e000405480610ea61ebc4978ed10cf21ed43568edb002d007e05480830102006c00f87d91dba046c0c9401f803602bc00f862701523b4433a86791c261ab4162886f06360c6410982a905f61e943e582f11dc213e4141401f80363b4433a8e1310de202200dc0010e99005e768867b0de21e9426d84f30f710006054814f0f0e005c179801b002e000415f80cf0ef620ac3d5808701020214131868d0d8e3b4c3fc40178faa01fc00b8b39003e1e941e78e890455007e00f80170002189c2f280210052106402981c30b0e1eb2029ca27038633643d640298106021400f8001002e00840e1802900e6331c30d8cc9039a2ce42f2807f09da134c0298349013a035c14c85cb1981014e11085e3010a020c6648cad140e32f42158791068215546614029802e000400f80210c3602140418cc9005202bc2cb402981060214292852d0f220d046618555145e32f2010cb390c4e179411285910832073425e8bf0803f005c05c87a50b7a071418640178c4e000400b801f0042000431385e50106021c0428cc5044a0a7c01480af0421) (ReplayFast.packedGroup 6 0x3a042c47d001d020e269800e8103133c00740338a3e00ca03fc047017501f6091837c80f715e400440579342015c49a40178956005a03ac2f316ee3a0a038c1e51379007e4db801f12bd01b606f800e80d7131400740679cba39144644061869e002202fc4b10045016e24f800880b3045c7b084a10cdd015e0238847118d014e40a896d124614644b7405180ce23da027c38f07a60022026c62d056611b40b187ea808f0184007403d8e2a266a01dc38108922b6a01ac4d1001d007e07580f0801f007c4b4804d001e008c03a8558806716042cf8542803f00f4019838b136e0c5400789af08ca007c44682b512aa02ec018c47115c1007e0198997135e12a44db800f13f2262c1a78ef5003d00a62bb8008804b1184004400f807a003a010c3530011003e4aa89af117e003c01089f312ca046c3f68a50804300ec45f892d003e1a5c4378a8f117e24b400f869710de2a4c45f89b7006600ec010892d003e1a5c16282130aee11940078051111a08ba010c92d003e1a5c4378a9113620cac549401f8d4e1b9c18c82fb136e00cc3d284651ec500662f2856c801f013403a80090046126c18a8019059e00840078a0d008e28444788a1314ae24cc4db84db05c60f3a007c9a300320b3c4db85e50ada00ec317800f0156290a007c9b700b6006431785e500ea01b42b980090042119400782cf06ea1a841a68f690032003c011849b117e007c4da400f801e26da010c075001224bc47f899900b22a5a00cc07502a1005e1aa85368027135c038400f8bca008c317802b059e15b451e8009001e28dc47080df15120b5c0b2859f0ab611c41b28a3313f6291c51c400f8bca0b3c2b6802b0c5e002451a800f00ae181c50d8a3a801f2664015800908ca1794167856d13de28dc51e862f00da15cc011849b1472003c4e88215012638ac51986e90e0216841f481150b9e0c14081400f8c263da2001c00f0006002402989ba8007003c0018933004600ac24d88730026240c3f688fc80271ca4437400f800624cc47c800f112e2a2c03b8a2a801f1794167856d1479000e4cf80030ae60ddc1b980788007189c001869b0d4a14cc1aa803b0a6a201c4ae804f1321000e499800302362312001c2c712650006000862b00461794492800305de0c0c2b688f50112106419685fb059e14240e58021071621ac10584bf00d61a8c00b81230a020364074811102920b4c00788831f1a0d643e2826f002624e4493898d1312232c45c400f8bca0c0c20c856d004617ec16788f50396048c01284db037a019c00782e5196e06340098939124e26344c48e0d130d003e08884bf06060bbc04488f5062a0064141860b001e110426587c50751003e2a680b902d2157c099800f189600c46298b1318620eb4626402591ea087c1d082db003100862f2800311ea008c28480230bca15b431585fb00d9006e4e58008803309e4010400392ba000631580010bd21aec29282cd0b5e187c181831f0006030c66d80190ab615c200cc89107fe0522001c5e90c5616bc30f831f063a0c0c2b382cd0a4a1aec0c183068003000c31580230bca24940008303168e092c47a856d139a0e1c30f83fd0ea21e0c16785fb0e32006c0f081cb037a087c0918067156e006460a8c31183e301c16583248033087c07d8261000b244448287df121d000601285b7124a16d438c85e50046000c315877707fa1d443c181ed01de079c0f08001063e0ca42fd87a5039600d40de867300323a4c01486b91746001200cc1bd024a048c1ea89e506da0064002c24f000900d62db89250b6a1c6410f82e504e6168c03d8cb7058600d40b84001924a00943bb875103c2079c07780d90b6e1e0c2f283fd17a216d438c8023000618ac1bb858307760f0c0e4838b024606f4033814d01ba30245888c3f187a2b5421c8289034e0cd4000812f025500960018419079e0c7c1bb8583071600942738032804b10647928777079e0c143758003063e0ddc02f892501ae078409181bd00ce06d2010c0050379000e31585e5000610f420c83cf16720c0c18e80210049000e03e800305c60542001c00301021062001c00301ea03a407981e103ce03bc06c80c3017e0e2c03e851f0b3e18ac18a807f05ea01ec713848d042e0204443858100462c140b08ec5010a020c6278c530b9a30c2042c00f0107019c128400f84b2003c6138c1f0b9a308a007cab70522020c5878c3b186e30d461981a7001e117c04c4083855a1a5432387e91632173458f407f80fe020618f834280ff147c2cf85810f4a179410284670df9000e0018925142d000e43c851f0b3e10641e78305000501f60ec81ed142e21e42cf807d0e5e298a03ec507079d01d61c5803280e71274495407185e61e5201bc627006d01b62f28b5306ed00160488905120e22b448888cb12290006000800480c7039c48e405f8056160a02ec0ab0c0a0a7201ec03b136201344db862700660e2c01e84b300de25ec4d1805f111a26cc1ba805d0361017e49689b70c4e0a9401988bf00b2265a02ec49f132d016e0198a1312022a4402cc86f02361fea01ec04d136e179455a83d90af6215c4d18033093624b401e893e809b24b44db85e50b56215c026803b136101364db802300660e2c02b893f0066126c4d1803d8262265c3ed86dd09320dd44d9403b932e00cc2bc803b04ba)))) (q (q (ReplayFast.packedGroup 6 0x257c4e480870046097c77885e1001d008e000821f0646018c15a8ace803f000400489bd093a231c49a801f1326001c03182b50fbe06f456e816715c5007e0008009137a127400983fb12be272404382f30b3e007c28f808500be018c03a854500aa0d9c030802a8027004c4d6401d90e2018423180971975004e49a8009137a00d4041899315fe231a004c013138600f44c989a106aa00243bf89c7139202043f786fb0d3e18b449a82c50082089c18040098026270c01e899313420d54004836515e6016c4d64013803a257c4e480330b3e0d340098056803b26844e48001007a264c030862d001201bc4e38029004a25cc00e83db080a1b1c3838dbd003e247200ec51f0b3e18b4037843d1046148c52f8206801300f44c9849b096612c40de89ad1342018403486d50d4a1af4362863f139200244e1859f0a3e009420280ad07b6271c2ca85e70af6048419c833d043a1a142ae4009800201844b980bd138e1494012807b004610146de80090b5a0f6c48e83711052007201ec935008a00f40de404593920004028862d00ce12cc032804d00de011422d89c7005224d44b986c104260b1434d863f1b7a24741a2895e808b13546ed8429008a0dbc027404d926a00f40de805101da24d401e81bd0966019c026405180a2019e2d089c880a313542368935007a06f4032842901222722026c00109aa0b4403289a100ce01444d6804d00b5019e316895f04aa1bd44e14065869a077c02b40518196231a020c8c70fba268201ec9ad0fbe2682015c001056a34cc2fd8d42804701ec2e74011802224a200cc2c50c7a1a7417d86e314e61e92008c0011342004401b85810afe266c4ce883d0a32243c1098951133e005e00082f10c4e179412485a304962202008c001132a01944cc80951342259402580110296200417d87a512a204e44cf401180960232000c62f000200440158011000218bc0368017057e020c49b401780ce2542008c01900ce01b400b893b117601dc4ca400180ce2654000806712760b3c0de81310046014408981090022087c03e401180ce00444a8402380ce000416781bd002e008c24d895112160dfc45d804100220104033821f007a2af2020c00100ce005c011849b059e06f4485837f117625440a9804100e201f601e8ac480e3019c355899e80db019c032403d807a005a035c1bd0fbe2692033c01700ce046400c4067802e1cc4011401980020b3c0de40118c5e01b430582f50002021c00881af0bc209b43d940118106022c317806d0b4602dc04381d105fe078404980a70112035a000c0110032000403e4019800226b400089a100320004008801700ce1ac446340678002004400b86d90d3e21bc4634019814a005c011849b00323d3c4cc4059806a332a00cc0a30022239400b40158bca05fc1ab4001802a000410f8019002e2b4401cc909042a2562000c0a90001005600a80190686012c02c85a70eee01ac01c8019002e019c08d895080d7179417a87c10032011c0bf871e80cf23c41a183770bca00440118c41024606ac0af853b0e9225f202cc0150686012c573834311e2005c01c83770032011c2f28011004609ac2d281a912a2256c4ae811b0a3e06ac4a98099158500e600c801111650056023801912ad004601c800100fe0b5c0088a3d03ba005c16a887c802300e41bb800107f601fc011858d03ba00e417b800109b200542f281e100220d3405a8e7300b20c1a01cc1e503ba008c25b80670c5e079442081dd002e008c24d807100d600e4514887b062228b2035c07100ce18bc0f2884100222d3c542403980e2336c31781e500ce21040ee8023093600e444c813f111622a428186570dce229c368858109063d941a685d7047a2c14401403980e2019c0ee8d0b0c5e07944208011002e00e409888b71505019e5208a3f03ba005c0de8039143d004617b81e50c5e01ac433844d088e23b401180b9079200447b280bb033e18442eb837703c20adc033833305c21674401406b804602e41e480bb033e3d942ec81d103ca0ddc73182f70c5e103c03540bb8106008c05c83c91eca17640e881e506ee398c00740b983ca07740a84059873225f200bc01700b203145004017818a24cc00b85a30c5e282c03680b8802f031400b405f8b0208f437e834d06d1005e49480c7126618bc00b802b8b3e01b200bc0bb00be00ac425892f14320c8c00b40c7925202e649580bb0056212c05c88dc818b016400040bd8aea3d7202cc05905ae24ca05bc62f0f31016605b80bb00b22a0449940598056212c5078a0511ae01644f540bb926a008c02384b7059e006449040b980b227b205bc0b7125200ac425892b115e016448f40b7816e212c16780a5125e02e4505801913dd02e60108754816f008c0a284b7008e24d205ac433045a183459c8306816708e444985dd0e2100e60988023093600e2058c087088502ae2f3857b01560ce45e7408d812a04d2045c08b011902be048859a815b02640148008815300d4260403b807611c2053c09316de003a047c035012210a2046c08f01250216042808d0125015602a8b770a91028e05180a58966008a051c1e500a1028641287b108f10276014894480130ecc004409b874e002204cc375001102562518008801f131c00740938996003a048c3e9001d02361f7800e81130fac007408782fa) (q (ReplayFast.packedGroup 5 0x1402a800d008e24544828c650031003601082ab15c62b3c71d821f15be160404d800d1561008e76d82f30162008c04385e1035e10240494015808e005423c40018bee0002013c5f1000100862fd8000801f21c457c400b8106089a003c24905d10016000800502ce00ca002c07900110006027800102ae342c000c00f009e00144978001096a010a000c005000201340078999125e1e2c03b8007137201ec01089bd027a27e448a40078a3a15ec02e85a5000e148401480ab043a293c118802e800b001400085e7009a003c03b804b09b22b9c013800b06ee17fc302803b005615ac2e185b11c9900ae2f38209046602cc29480af1c9900a602e87030155002e0268001001e001403b804f0bea21040258ae713ae179c6e9807112bd0016000857f00c10006026800f009e000425a800b005200140158067003e00dc70681bc806f013c24d805b00ae0a4c02086d10dce011403f832f00d90016007804d0002002c014804f093612d40de84fd0de21abc004803707920f0c36f800515ce1254231892702b6261a021c06b1331002e0078001001600a60278999125e12d4035400b89b6013c00084b5009a00240de85e50c4e00dc1a187a5079e15cc1e482fb0b5a2b9c231800b0ba200144fc89870e5a249a005c05313f20192000c00f00ee0134000800900fe00b2000c00f009a013c042804b15ce00040138239001617d4420895e8017003c03a8043009e2b540148d5719322da469c8c89052206dc79580e1028a002a014c04d0052260404e80070092340a042c04d00fe003c0258ae7002a1c7a021c04f008601861bb8008809b003c027804d0022003c027849b00c224bc06588c080c3003c025808515cd013625a806080932464155804c801b39a47a48e23149e0124006802e80ef006c2388ae6809f0564004402d808e255a006c00901ea03bc03c800d0af600b45a4804e805b030c1e6400d81ea03bc061802d0706013c03c85830a7e2d5431385e501ea03a406180bf018200d4217809113fa01dc00688828003000405040538002014a01bc001006d02360008800811700045c1408980020c4a042c00103e90206000818480fb000474440778002233203ac00118c101c6000827c80df000440a406d80022882034c00112d9019e000896480cb00044b14063800222d2030c00103e5017e000897080b7000443b40578002279a02ac00105690146000896a809b00044b7404580022892020c001143900f6000894a80670004168402b8002259a011c2f3010e0ba200fc0011245004e2d0808e801f011c004c9a1135a24d4007811b00121fb44de400f935a00044638013003e) (ReplayFast.packedGroup 4 0x1abc011401f800a000400ec95d001622ca009c959002e2702001c0470ae6062c00183fb0fba26e44ac84630039000e00980030b5a106417d84de802725644c7809f1381000e0238847069a062c437869b000618fc00b85cf129e116c00940198012001c00c821300be005c01e4019808e01440338007000a01bc2c088711e9e046c031804700a2019c438804b000a008457c803d00fe11c2006c001004e15cc20c86210b5a136c6594007801200140008021000e007c0068063007a0bcc04182c900be18442cf8068801b001c0028067003e046c023805100423d3c43882c90b0201a2003c047000a00340148019000e230200cc047003224ba003c029001a011c49782c50d3a19e44cc863d03220bec0b5895705e2001c4dd4029801a0014000802900560164490402b801a00a400282c50d3a1b8c0158001004e18f45ad84fe8057012c2c08001004200d41648ccb12b100a600285730052012c2318581124e353c4c740298052004400680050056249c45c8671131100ae01085730056007445782c50d3618fc16488c51542074c461401d8022011c2b9822f055200bc4998003003a16044e0402f85e2168c124839080572484008802111660b2400e858112b100a600680050002006400589328033000401082c9010624dc11389c0801b))) (q (q (ReplayFast.packedGroup 3 0x14010800b0b02003c10a82ab09222b8a007c0050b023194486801308c60f04007401380aa00140108ae315e602241aa828c801f0154002802115c20aac6328af88017011c002802108e2006c007400380aa001c0028a31131a022c2c080250061000602380050042000c2c0800b00260004238801b15f221c44dd40018006004c2d380050002257401a8ee08027001400382130016000400b86c1069a211c00e400b8002002a001c0050002000c005c0110016267a001c0070426001400080030026007400b88c50f322642009c005000e084c001801306aa2114089801f05e2005c46280010ae6020c29986110df6) (ReplayFast.packedGroup 2 0x1fc01f811b033a3d3c1558c64801b002c010800f00fe00b40258871001a01f400a8af8801f011c109800f1182211c1a689bb0d8228c2007c573009621c40068f4f05f6046c38b88ac8017004403f89508007002400c800100aa011c00380050006002c38a808d130e266c23185810061002e02a8047000e)) (q (ReplayFast.packedGroup 1 0xc48280091242005c49940038002001412c8055001202044948021008e24bc0398ae2800300640048047000e00140008003001600342c0882f0072) (ReplayFast.packedGroup 0 0x382130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21741 : (runProg 6 (evenMask 217) (s21741,get4 s21741 0) p21741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h61 h64 h80 h84 h90 h91 h106 h107 h120 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s21741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4563 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5372 u63 63) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z7027,Z1931,Z1931⟩,(R u124 (R Z3120 u122 122) 124)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4839 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R Z5713 u53 53) u106 106),Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),Z7223,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3501⟩,⟨⟨(R u65 Z418 65),(R Z5031 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1582,(R Z6721 u28 28),Z1582,Z1582⟩,⟨(R (R Z2479 u16 16) u64 64),Z7561,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3828⟩,⟨⟨Z644,(R (R Z5133 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1813 u107 107),Z6865,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u124 Z2706 124),(R Z7767 u28 28),(R u124 Z2706 124),(R u124 Z2706 124)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4650,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z5432 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z7100,Z1963,Z1963⟩,(R Z3260 u125 125)⟩,⟨⟨Z290,(R (R Z4879 u45 45) u53 53),Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5824 u45 45) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,Z7266,Z2246,Z2246⟩,Z3574⟩,⟨⟨(R Z487 u90 90),(R (R (R (R Z5074 u20 20) u29 29) u84 84) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u80 Z1640 80),(R Z6754 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z7623,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3974⟩,⟨⟨Z686,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u106 106),Z686,Z686⟩,⟨Z1829,Z6901,Z1829,Z1829⟩,⟨(R u126 Z2806 126),Z7819,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4745,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R (R (R Z5558 u29 29) u63 63) u107 107),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z7132 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337⟩,⟨⟨(R u71 Z321 71),(R (R Z4914 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R u61 Z6139 61),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z7332,Z2336,Z2336⟩,Z3670⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1698 65),Z6814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z7705,Z2602,Z2602⟩,(R Z4019 u45 45)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5179 u20 20) u53 53) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1856,Z6964,Z1856,Z1856⟩,(R Z2874 u120 120),(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4767 u20 20) u63 63) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5659 u53 53),Z1088,Z1088⟩,⟨(R u56 Z2042 56),Z7155,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3424⟩,⟨⟨(R u7 Z340 7),(R (R Z4969 u29 29) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,(R u61 Z6515 61),Z1487,Z1487⟩,⟨Z2430,Z7383,Z2430,Z2430⟩,Z3756⟩,⟨⟨Z588,(R (R Z5115 u20 20) u84 84),Z588,Z588⟩,⟨Z1754,(R Z6842 u28 28),Z1754,Z1754⟩,⟨Z2652,(R Z7746 u28 28),Z2652,Z2652⟩,(R Z4087 u107 107)⟩,⟨⟨(R u80 Z798 80),(R (R Z5288 u45 45) u53 53),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1899,(R Z6995 u28 28),Z1899,Z1899⟩,(R u121 Z2963 121),(R Z4476 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4587 u63 63) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5378 u53 53) u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7043 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4848 u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7241,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5059 u20 20) u29 29) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1594,Z6726,Z1594,Z1594⟩,⟨(R u80 Z2487 80),(R Z7590 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3832⟩,⟨⟨Z651,(R (R (R Z5139 u20 20) u84 84) u107 107),Z651,Z651⟩,⟨(R Z1817 u107 107),Z6870,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2749,Z7778,Z2749,Z2749⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4660 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5463 u63 63) u91 91),Z935,Z935⟩,⟨Z1971,Z7107,Z1971,Z1971⟩,(R u126 Z3293 126)⟩,⟨⟨Z294,(R Z4897 u63 63),Z294,Z294⟩,⟨Z1182,(R Z5843 u53 53),Z1182,Z1182⟩,⟨Z2253,Z7273,Z2253,Z2253⟩,Z3616⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u80 Z1644 80),Z6761,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2548 121),(R Z7650 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3982⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1834,Z6909,Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z7825,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4751 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R Z5588 u106 106),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z7136 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u71 Z326 71),(R Z4921 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u61 Z6247 61),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z7342,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3679⟩,⟨⟨Z550,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u91 91),Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z6819 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u122 122),Z7715,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4046 u63 63)⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5189 u20 20) u53 53) u63 63) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1861,Z6971,Z1861,Z1861⟩,(R u56 Z2885 56),(R (R Z4382 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4784 u90 90) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5667 u106 106),Z1105,Z1105⟩,⟨Z2057,Z7163,Z2057,Z2057⟩,Z3430⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4992 u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1497 u125 125),(R u61 (R Z6567 u28 28) 61),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2443,Z7494,Z2443,Z2443⟩,Z3760⟩,⟨⟨Z596,(R (R (R Z5119 u20 20) u45 45) u84 84),Z596,Z596⟩,⟨Z1761,(R Z6846 u28 28),Z1761,Z1761⟩,⟨Z2661,(R Z7751 u28 28),Z2661,Z2661⟩,(R Z4119 u63 63)⟩,⟨⟨(R u80 Z802 80),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1905,(R Z7000 u28 28),Z1905,Z1905⟩,(R u121 Z3055 121),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4595 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5391 u45 45) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,Z7062,Z1953,Z1953⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨Z247,(R Z4861 u106 106),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5763 u45 45) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z7251 u28 28),Z2198,Z2198⟩,Z3545⟩,⟨⟨Z436,(R (R (R Z5064 u20 20) u84 84) u107 107),Z436,Z436⟩,⟨(R Z1604 u91 91),(R Z6738 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u80 Z2493 80),(R Z7595 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3868⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5144 u20 20) u53 53) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1821,Z6878,Z1821,Z1821⟩,⟨Z2761,Z7798,Z2761,Z2761⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4706 u63 63),Z35,Z35⟩,⟨Z956,(R (R (R Z5505 u53 53) u63 63) u91 91),Z956,Z956⟩,⟨Z1975,Z7119,Z1975,Z1975⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R u61 Z5987 61),Z1222,Z1222⟩,⟨(R u124 Z2285 124),Z7283,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3620⟩,⟨⟨Z503,(R (R (R Z5083 u20 20) u84 84) u90 90),Z503,Z503⟩,⟨(R u80 Z1652 80),Z6794,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2560,(R Z7688 u28 28),Z2560,Z2560⟩,Z3998⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5166 u20 20) u45 45) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1838,Z6913,Z1838,Z1838⟩,⟨Z2863,Z7837,Z2863,Z2863⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4757 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z5617 u45 45) u107 107),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z7141,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3380⟩,⟨⟨(R u71 Z330 71),(R Z4939 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R u61 (R Z6363 u28 28) 61),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z7349,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3708⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u106 106),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1724,(R Z6829 u28 28),Z1724,Z1724⟩,⟨Z2620,(R Z7734 u28 28),Z2620,Z2620⟩,(R Z4058 u90 90)⟩,⟨⟨(R u80 Z787 80),(R (R Z5225 u29 29) u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1865,Z6978,Z1865,Z1865⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4794 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1115,(R Z5675 u107 107),Z1115,Z1115⟩,⟨(R Z2077 u120 120),(R Z7178 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3441⟩,⟨⟨(R u71 Z367 71),Z4997,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1535 126),(R u61 Z6611 61),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2451,Z7518,Z2451,Z2451⟩,Z3764⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z5123 u20 20) u53 53) u84 84),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,⟨Z2665,(R Z7757 u28 28),Z2665,Z2665⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u80 Z806 80),(R Z5340 u90 90),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1919,Z7018,Z1919,Z1919⟩,(R u124 Z3106 124),(R Z4519 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4619 u63 63) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5407 u63 63) u90 90),Z897,Z897⟩,⟨Z1957,Z7090,Z1957,Z1957⟩,Z3255⟩,⟨⟨Z270,(R (R Z4867 u63 63) u106 106),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R (R Z5792 u45 45) u53 53) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z7255 u28 28),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3566⟩,⟨⟨Z456,(R (R Z5068 u20 20) u84 84),Z456,Z456⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6743,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),Z7608,(R u80 Z2500 80),(R u80 Z2500 80)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1825,Z6889,Z1825,Z1825⟩,⟨(R Z2769 u125 125),Z7808,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R (R Z4188 u20 20) u63 63) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4736 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5545 u29 29) u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z7124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3321⟩,⟨⟨(R u7 Z317 7),(R (R Z4910 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),(R u61 Z6079 61),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2323,Z7288,Z2323,Z2323⟩,Z3651⟩,⟨⟨Z515,(R (R (R Z5091 u20 20) u84 84) u91 91),Z515,Z515⟩,⟨(R u65 Z1689 65),Z6802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7695 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z5172 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1849,Z6927,Z1849,Z1849⟩,⟨Z2868,Z7849,Z2868,Z2868⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4761 u20 20) u84 84),Z88,Z88⟩,⟨Z1076,(R Z5653 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z7147,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨Z334,(R Z4947 u90 90),Z334,Z334⟩,⟨Z1479,(R u61 Z6443 61),Z1479,Z1479⟩,⟨(R u126 Z2394 126),Z7370,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3715⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5109 u20 20) u29 29) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1741,Z6836,Z1741,Z1741⟩,⟨Z2644,(R Z7740 u28 28),Z2644,Z2644⟩,Z4079⟩,⟨⟨(R u80 Z794 80),Z5251,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1870,(R Z6982 u28 28),Z1870,Z1870⟩,(R u121 Z2956 121),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4803 u91 91) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,Z5687,Z1123,Z1123⟩,⟨(R Z2081 u120 120),Z7204,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3456⟩,⟨⟨(R u1 Z389 1),(R (R Z5017 u53 53) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R u61 Z6675 61),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z7532,Z2459,Z2459⟩,Z3782⟩,⟨⟨Z631,(R (R (R Z5129 u20 20) u84 84) u107 107),Z631,Z631⟩,⟨Z1782,Z6860,Z1782,Z1782⟩,⟨(R u56 Z2678 56),(R Z7762 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u80 Z810 80),(R (R Z5354 u90 90) u107 107),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1923,Z7023,Z1923,Z1923⟩,(R u124 Z3116 124),(R Z4551 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4567 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5374 u45 45) u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z7031,Z1937,Z1937⟩,(R u124 (R Z3123 u122 122) 124)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4840 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z5716 u63 63) u106 106),Z1128,Z1128⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z7227,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u65 Z421 65),(R Z5038 u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1583,Z6723,Z1583,Z1583⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7578 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3829⟩,⟨⟨Z646,(R (R (R Z5134 u20 20) u53 53) u84 84),Z646,Z646⟩,⟨Z1814,Z6866,Z1814,Z1814⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7768 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5433 u91 91) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z7102,Z1966,Z1966⟩,(R Z3261 u125 125)⟩,⟨⟨Z291,(R (R Z4882 u45 45) u63 63),Z291,Z291⟩,⟨(R u71 Z1172 71),(R (R Z5827 u45 45) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,Z7267,Z2247,Z2247⟩,Z3609⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1641,Z6757,Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z7627,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3975⟩,⟨⟨Z687,(R (R (R (R Z5157 u20 20) u45 45) u84 84) u107 107),Z687,Z687⟩,⟨Z1830,Z6903,Z1830,Z1830⟩,⟨(R u126 Z2807 126),Z7821,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4746,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R Z5560 u29 29) u45 45),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z7133 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351⟩,⟨⟨(R u71 Z322 71),(R (R Z4915 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u61 Z6143 61),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2339,Z7336,Z2339,Z2339⟩,Z3674⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1700 65),Z6815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),Z7708,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z4022⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5182 u20 20) u63 63) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1858,Z6965,Z1858,Z1858⟩,(R Z2875 u120 120),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5663 u106 106) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z7156,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3425⟩,⟨⟨(R u7 Z341 7),Z4979,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R u61 Z6519 61),Z1490,Z1490⟩,⟨Z2435,Z7387,Z2435,Z2435⟩,Z3757⟩,⟨⟨(R u80 Z589 80),(R (R Z5116 u20 20) u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1757,(R Z6843 u28 28),Z1757,Z1757⟩,⟨Z2657,(R Z7747 u28 28),Z2657,Z2657⟩,(R Z4091 u45 45)⟩,⟨⟨(R u80 Z799 80),(R Z5294 u53 53),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1900,(R Z6996 u28 28),Z1900,Z1900⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4590 u45 45) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7046,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4858 u63 63),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5757 u53 53) u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7244,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z5060 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1595,Z6727,Z1595,Z1595⟩,⟨Z2488,(R Z7591 u28 28),Z2488,Z2488⟩,Z3854⟩,⟨⟨Z652,(R (R (R Z5140 u20 20) u45 45) u84 84),Z652,Z652⟩,⟨Z1818,Z6874,Z1818,Z1818⟩,⟨Z2755,Z7780,Z2755,Z2755⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4671 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5469 u53 53) u91 91) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1972,(R Z7108 u28 28),Z1972,Z1972⟩,(R u126 Z3294 126)⟩,⟨⟨Z295,(R (R Z4900 u53 53) u63 63),Z295,Z295⟩,⟨(R u56 Z1197 56),(R (R Z5849 u53 53) u63 63),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2255,Z7274,Z2255,Z2255⟩,Z3617⟩,⟨⟨Z496,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z496,Z496⟩,⟨(R u80 Z1646 80),Z6762,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2550 121),(R Z7651 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3983⟩,⟨⟨(R u80 Z692 80),(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1835,Z6910,Z1835,Z1835⟩,⟨(R Z2821 u120 120),Z7827,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4251 u63 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R (R Z5608 u106 106) u107 107),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z7138,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372⟩,⟨⟨(R u71 Z327 71),Z4925,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R u61 Z6271 61),Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z7346,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3691⟩,⟨⟨Z555,(R (R (R Z5102 u20 20) u29 29) u84 84),Z555,Z555⟩,⟨Z1706,Z6824,Z1706,Z1706⟩,⟨(R Z2612 u122 122),Z7716,(R Z2612 u122 122),(R Z2612 u122 122)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5196 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1862,Z6975,Z1862,Z1862⟩,(R u56 Z2888 56),(R (R Z4383 u29 29) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4787 u90 90),Z141,Z141⟩,⟨Z1108,(R (R Z5668 u53 53) u106 106),Z1108,Z1108⟩,⟨Z2058,Z7164,Z2058,Z2058⟩,Z3433⟩,⟨⟨(R u71 Z363 71),(R Z4993 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1498 u125 125),(R u61 Z6587 61),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2448 u107 107),Z7505,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3761⟩,⟨⟨Z599,(R (R Z5120 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1762 u106 106),(R Z6847 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R Z7752 u28 28),Z2662,Z2662⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u80 Z803 80),(R (R Z5321 u90 90) u91 91),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1908,Z7005,Z1908,Z1908⟩,(R u124 Z3102 124),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4599 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5392 u45 45) u90 90),Z864,Z864⟩,⟨Z1954,Z7083,Z1954,Z1954⟩,Z3245⟩,⟨⟨Z267,(R Z4862 u106 106),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R (R Z5764 u45 45) u53 53) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z7252 u28 28),Z2207,Z2207⟩,Z3546⟩,⟨⟨Z440,(R (R (R Z5065 u20 20) u45 45) u84 84),Z440,Z440⟩,⟨(R Z1605 u91 91),Z6739,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u80 Z2495 80),(R Z7596 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3875⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z5147 u20 20) u63 63) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1822,Z6879,Z1822,Z1822⟩,⟨Z2764,Z7799,Z2764,Z2764⟩,(R (R (R Z4174 u20 20) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4719 u53 53) u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5532 u29 29) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1976,Z7121,Z1976,Z1976⟩,Z3317⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4907 u20 20) u29 29) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R u61 Z5999 61),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u124 Z2287 124),Z7284,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3642⟩,⟨⟨Z509,(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),Z509,Z509⟩,⟨Z1654,Z6795,Z1654,Z1654⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7689 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4002⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5167 u20 20) u45 45) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1839,Z6920,Z1839,Z1839⟩,⟨Z2864,Z7843,Z2864,Z2864⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1073,(R (R Z5628 u45 45) u53 53),Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z7143,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R Z4940 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1475,(R u61 Z6387 61),Z1475,Z1475⟩,⟨(R u126 Z2384 126),(R Z7355 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710⟩,⟨⟨(R u80 Z573 80),(R (R (R (R Z5106 u20 20) u29 29) u84 84) u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1726,Z6832,Z1726,Z1726⟩,⟨Z2623,(R Z7735 u28 28),Z2623,Z2623⟩,(R Z4059 u90 90)⟩,⟨⟨(R u80 Z788 80),(R Z5237 u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1866,Z6979,Z1866,Z1866⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4407 u29 29) u53 53)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4795 u53 53) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1118,(R (R Z5676 u53 53) u107 107),Z1118,Z1118⟩,⟨Z2078,Z7182,Z2078,Z2078⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5013 u45 45) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1536 126),(R u61 Z6615 61),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2452 u107 107),(R Z7524 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3776⟩,⟨⟨Z626,(R (R (R Z5126 u20 20) u63 63) u84 84),Z626,Z626⟩,⟨Z1771,Z6857,Z1771,Z1771⟩,⟨Z2666,(R Z7759 u28 28),Z2666,Z2666⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u80 Z807 80),(R (R Z5344 u45 45) u90 90),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1920,Z7019,Z1920,Z1920⟩,(R u124 Z3107 124),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4627 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R (R (R Z5414 u53 53) u63 63) u90 90),Z909,Z909⟩,⟨Z1960,Z7091,Z1960,Z1960⟩,Z3257⟩,⟨⟨Z287,(R Z4869 u107 107),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5801 u63 63) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z7256 u28 28),Z2242,Z2242⟩,Z3568⟩,⟨⟨Z459,(R (R (R Z5069 u20 20) u53 53) u84 84),Z459,Z459⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6744,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2501,Z7613,Z2501,Z2501⟩,(R Z3915 u91 91)⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1826,Z6893,Z1826,Z1826⟩,⟨(R Z2770 u125 125),Z7809,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R (R Z5546 u29 29) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z7126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u61 Z6103 61),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,Z7313,Z2325,Z2325⟩,Z3653⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1692 65),(R Z6808 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z7696 u28 28),Z2589,Z2589⟩,(R Z4014 u107 107)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5174 u20 20) u53 53) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1852,Z6929,Z1852,Z1852⟩,Z2869,(R (R Z4283 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4762 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5656,Z1077,Z1077⟩,⟨Z2030,Z7148,Z2030,Z2030⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R Z4948 u53 53) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1481,(R u61 Z6471 61),Z1481,Z1481⟩,⟨Z2401,Z7377,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5110 u20 20) u29 29) u84 84),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1744,(R Z6839 u28 28),Z1744,Z1744⟩,⟨Z2645,(R Z7741 u28 28),Z2645,Z2645⟩,(R Z4082 u106 106)⟩,⟨⟨(R u80 Z795 80),(R (R Z5269 u45 45) u106 106),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1871,Z6985,Z1871,Z1871⟩,(R u121 Z2957 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4812 u63 63) u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1124,(R Z5692 u63 63),Z1124,Z1124⟩,⟨(R Z2082 u120 120),Z7208,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3458⟩,⟨⟨(R u1 Z392 1),(R (R Z5020 u63 63) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z7547,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3783⟩,⟨⟨Z632,(R (R (R Z5130 u20 20) u45 45) u84 84),Z632,Z632⟩,⟨Z1787,Z6861,Z1787,Z1787⟩,⟨(R u124 Z2694 124),(R Z7763 u28 28),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5356 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7024,Z1924,Z1924⟩,(R u124 Z3117 124),(R (R Z4554 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4570 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5376 u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7036,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4842,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5724 u63 63) u107 107),Z1129,Z1129⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z7234,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,Z6724,Z1588,Z1588⟩,⟨Z2482,Z7581,Z2482,Z2482⟩,Z3830⟩,⟨⟨Z647,(R (R (R Z5137 u20 20) u63 63) u84 84),Z647,Z647⟩,⟨(R Z1815 u107 107),Z6867,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2746,Z7769,Z2746,Z2746⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5442 u63 63) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,Z7103,Z1968,Z1968⟩,(R Z3263 u125 125)⟩,⟨⟨Z292,(R Z4888 u63 63),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5831 u45 45) u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z7268,Z2249,Z2249⟩,Z3613⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u80 Z1642 80),Z6759,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2544 121),Z7636,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1831,Z6905,Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z7823,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4747 u53 53),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R (R Z5571 u29 29) u63 63),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z7134 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4917 u20 20) u53 53) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u61 Z6179 61),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z7337,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3675⟩,⟨⟨Z546,(R (R (R Z5097 u20 20) u84 84) u91 91),Z546,Z546⟩,⟨(R u65 Z1701 65),Z6816,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u122 122),Z7713,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z4023⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5183 u20 20) u53 53) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1859,Z6969,Z1859,Z1859⟩,(R Z2876 u120 120),(R (R Z4366 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4772,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5665 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z7158,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3427⟩,⟨⟨(R u7 Z344 7),(R Z4981 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1495 u125 125),(R u61 (R Z6543 u28 28) 61),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2437,Z7390,Z2437,Z2437⟩,Z3758⟩,⟨⟨(R u80 Z590 80),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1759 u106 106),(R Z6844 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2658,(R Z7749 u28 28),Z2658,Z2658⟩,Z4095⟩,⟨⟨(R u80 Z800 80),(R (R Z5309 u53 53) u63 63),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1902,(R Z6997 u28 28),Z1902,Z1902⟩,(R u124 (R u121 Z3045 121) 124),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4591 u45 45) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z7048,Z1951,Z1951⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4859 u106 106) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z7249 u28 28),Z2194,Z2194⟩,Z3533⟩,⟨⟨(R u65 Z430 65),(R (R Z5062 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u91 91),Z6729,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u80 Z2489 80),(R Z7592 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3861⟩,⟨⟨Z657,(R (R Z5141 u20 20) u84 84),Z657,Z657⟩,⟨Z1819,Z6875,Z1819,Z1819⟩,⟨Z2757,Z7787,Z2757,Z2757⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4679 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5472 u63 63) u91 91) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1973,Z7114,Z1973,Z1973⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z296,(R (R Z4904 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1203 u20 20),(R (R Z5859 u53 53) u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2257,Z7276,Z2257,Z2257⟩,Z3618⟩,⟨⟨Z499,(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),Z499,Z499⟩,⟨(R u80 Z1649 80),(R Z6769 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2551 121),Z7669,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1836,Z6911,Z1836,Z1836⟩,⟨Z2825,Z7828,Z2825,Z2825⟩,(R (R Z4258 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4754 u20 20) u29 29) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R Z5611 u106 106),Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z7139,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R Z4927 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 Z6279 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2347 u125 125),Z7347,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3696⟩,⟨⟨Z561,(R (R (R Z5103 u20 20) u29 29) u84 84),Z561,Z561⟩,⟨Z1712,Z6825,Z1712,Z1712⟩,⟨Z2613,Z7723,Z2613,Z2613⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z5198 u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1863,Z6976,Z1863,Z1863⟩,(R u56 Z2897 56),(R (R Z4387 u29 29) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4791 u45 45) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1112,(R (R Z5671 u63 63) u106 106),Z1112,Z1112⟩,⟨Z2067,Z7165,Z2067,Z2067⟩,Z3437⟩,⟨⟨(R u71 Z364 71),Z4995,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1499 u125 125),(R u61 Z6595 61),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z7508,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3762⟩,⟨⟨(R Z620 u29 29),(R (R Z5121 u20 20) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1763 u106 106),Z6852,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z7753 u28 28),Z2663,Z2663⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5326 u63 63) u90 90) u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1911,Z7016,Z1911,Z1911⟩,(R u124 Z3103 124),(R Z4499 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4607 u53 53) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R (R Z5393 u45 45) u53 53) u90 90),Z882,Z882⟩,⟨Z1955,Z7084,Z1955,Z1955⟩,Z3246⟩,⟨⟨Z268,(R Z4863 u106 106),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R (R Z5785 u53 53) u63 63) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7253 u28 28),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3547⟩,⟨⟨Z452,(R (R Z5066 u20 20) u84 84),Z452,Z452⟩,⟨Z1606,Z6740,Z1606,Z1606⟩,⟨(R u80 Z2498 80),Z7601,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3881⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1823,Z6880,Z1823,Z1823⟩,⟨(R Z2766 u125 125),Z7800,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R (R (R Z4175 u20 20) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4733 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5542 u29 29) u106 106) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z7122,Z1977,Z1977⟩,Z3318⟩,⟨⟨(R u7 Z309 7),(R (R Z4908 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u61 Z6003 61),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u124 Z2288 124),Z7285,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3644⟩,⟨⟨Z512,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90),Z512,Z512⟩,⟨(R u1 Z1663 1),(R Z6796 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z7690 u28 28),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z4007⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5168 u20 20) u45 45) u53 53) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1845,Z6925,Z1845,Z1845⟩,⟨Z2865,Z7844,Z2865,Z2865⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,(R Z5634 u53 53),Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z7145,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z4944 u45 45) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1476,(R u61 (R Z6411 u28 28) 61),Z1476,Z1476⟩,⟨(R u126 Z2388 126),(R Z7357 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨Z575,(R (R (R (R Z5107 u20 20) u29 29) u45 45) u84 84),Z575,Z575⟩,⟨Z1729,Z6834,Z1729,Z1729⟩,⟨Z2632,(R Z7736 u28 28),Z2632,Z2632⟩,Z4074⟩,⟨⟨(R u80 Z790 80),(R Z5248 u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1867,Z6980,Z1867,Z1867⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4419 u29 29) u63 63)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4798 u63 63) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1119,(R (R Z5679 u63 63) u107 107),Z1119,Z1119⟩,⟨(R Z2079 u120 120),Z7184,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5015 u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1541 126),(R u61 Z6639 61),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),(R Z7526 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3778⟩,⟨⟨Z628,(R (R Z5127 u20 20) u84 84),Z628,Z628⟩,⟨Z1773,Z6858,Z1773,Z1773⟩,⟨(R u56 Z2667 56),(R Z7760 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u80 Z808 80),(R Z5352 u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1921,Z7020,Z1921,Z1921⟩,(R u124 Z3114 124),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4635 u45 45) u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5418 u29 29) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1961,Z7093,Z1961,Z1961⟩,(R Z3258 u125 125)⟩,⟨⟨Z288,(R (R Z4875 u63 63) u107 107),Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z7261,Z2243,Z2243⟩,Z3569⟩,⟨⟨Z467,(R (R (R Z5072 u20 20) u63 63) u84 84),Z467,Z467⟩,⟨(R u80 Z1635 80),Z6745,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2535 121),Z7614,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3931⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1827,Z6895,Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7810,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5547 u29 29) u53 53) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),(R Z7129 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u61 Z6115 61),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,Z7320,Z2332,Z2332⟩,Z3656⟩,⟨⟨(R Z541 u107 107),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z7698,Z2596,Z2596⟩,(R Z4015 u107 107)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5177 u20 20) u63 63) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1853,Z6955,Z1853,Z1853⟩,(R Z2872 u120 120),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4763 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5657,Z1079,Z1079⟩,⟨Z2032,Z7153,Z2032,Z2032⟩,Z3390⟩,⟨⟨(R u7 Z337 7),(R (R Z4951 u63 63) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1484,(R u61 (R Z6495 u28 28) 61),Z1484,Z1484⟩,⟨(R Z2426 u63 63),Z7378,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3718⟩,⟨⟨(R u80 Z585 80),(R (R (R (R Z5111 u20 20) u29 29) u53 53) u84 84),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1750,(R Z6840 u28 28),Z1750,Z1750⟩,⟨Z2646,(R Z7743 u28 28),Z2646,Z2646⟩,(R Z4083 u106 106)⟩,⟨⟨(R u80 Z796 80),(R (R Z5273 u53 53) u106 106),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1893 u45 45),Z6988,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2961 121),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4822 u29 29) u53 53),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1125,Z5693,Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z7211,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R (R Z5025 u53 53) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u29 29),Z6719,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7548,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3823⟩,⟨⟨Z635,(R (R Z5131 u20 20) u84 84),Z635,Z635⟩,⟨Z1788,Z6863,Z1788,Z1788⟩,⟨Z2695,(R Z7764 u28 28),Z2695,Z2695⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5357 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z7025,Z1925,Z1925⟩,(R u124 (R Z3118 u122 122) 124),(R (R Z4559 u45 45) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4575 u53 53) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5377 u90 90) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7042,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4844,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5749 u53 53) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z7238 u28 28),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,Z6725,Z1589,Z1589⟩,⟨(R u80 Z2484 80),Z7584,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3831⟩,⟨⟨Z649,(R (R (R Z5138 u20 20) u84 84) u106 106),Z649,Z649⟩,⟨(R Z1816 u107 107),Z6869,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2748,Z7777,Z2748,Z2748⟩,(R (R (R Z4159 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4659 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z5444 u91 91) u106 106),Z932,Z932⟩,⟨Z1969,Z7105,Z1969,Z1969⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨Z293,(R Z4893 u63 63),Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,Z7270,Z2251,Z2251⟩,Z3615⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1643,Z6760,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z7639,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1833,Z6906,Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z7824,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4750 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,Z5587,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z7135 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4920 u20 20) u63 63) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 Z6227 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),Z7338,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3677⟩,⟨⟨Z548,(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),Z548,Z548⟩,⟨(R u65 Z1703 65),Z6818,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z7714,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z4030⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5186 u20 20) u63 63) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1860,Z6970,Z1860,Z1860⟩,(R u56 Z2884 56),(R Z4375 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4774 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5666 u106 106),Z1103,Z1103⟩,⟨Z2052,Z7159,Z2052,Z2052⟩,Z3428⟩,⟨⟨(R u71 Z361 71),Z4991,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1496 u125 125),(R u61 (R Z6551 u28 28) 61),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2441,Z7391,Z2441,Z2441⟩,Z3759⟩,⟨⟨(R u80 Z591 80),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1760 u106 106),(R Z6845 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R Z7750 u28 28),Z2660,Z2660⟩,(R Z4107 u53 53)⟩,⟨⟨(R u80 Z801 80),(R (R Z5314 u90 90) u91 91),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1903,(R Z6999 u28 28),Z1903,Z1903⟩,(R u124 (R u121 Z3046 121) 124),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4594 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5384 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,Z7049,Z1952,Z1952⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4860 u45 45) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5762 u45 45) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z7250 u28 28),Z2196,Z2196⟩,Z3534⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1603,Z6737,Z1603,Z1603⟩,⟨(R u80 Z2490 80),(R Z7594 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3866⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z5142 u20 20) u84 84),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1820,Z6876,Z1820,Z1820⟩,⟨Z2758,Z7791,Z2758,Z2758⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4691 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5484 u45 45) u53 53) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1974,(R Z7118 u28 28),Z1974,Z1974⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z297,(R (R (R Z4905 u20 20) u84 84) u90 90),Z297,Z297⟩,⟨Z1210,(R u61 Z5959 61),Z1210,Z1210⟩,⟨Z2260,Z7278,Z2260,Z2260⟩,Z3619⟩,⟨⟨Z500,(R (R (R Z5081 u20 20) u84 84) u90 90),Z500,Z500⟩,⟨(R u80 Z1651 80),Z6775,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2556,Z7673,Z2556,Z2556⟩,(R Z3994 u29 29)⟩,⟨⟨Z703,(R (R (R Z5165 u20 20) u45 45) u84 84),Z703,Z703⟩,⟨Z1837,Z6912,Z1837,Z1837⟩,⟨Z2862,Z7830,Z2862,Z2862⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4755 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5613 u53 53) u106 106),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z7140,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R (R Z4937 u90 90) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u124 Z1439 124),(R u61 Z6359 61),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u126 Z2377 126),Z7348,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5104 u20 20) u29 29) u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1723,Z6827,Z1723,Z1723⟩,⟨Z2619,Z7727,Z2619,Z2619⟩,Z4055⟩,⟨⟨(R u80 Z785 80),(R Z5210 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1864,Z6977,Z1864,Z1864⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z4391 u29 29) u45 45)⟩⟩,⟨⟨⟨Z163,(R Z4793 u90 90),Z163,Z163⟩,⟨Z1114,(R Z5673 u107 107),Z1114,Z1114⟩,⟨Z2071,Z7167,Z2071,Z2071⟩,Z3439⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4996,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 Z1530 126),(R u61 Z6603 61),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2450 u107 107),Z7515,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3763⟩,⟨⟨(R Z621 u45 45),(R (R Z5122 u20 20) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1764 u106 106),Z6853,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2664,(R Z7754 u28 28),Z2664,Z2664⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u80 Z805 80),(R (R (R Z5330 u29 29) u90 90) u106 106),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1914,Z7017,Z1914,Z1914⟩,(R u124 Z3104 124),(R Z4510 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4618 u63 63) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z5399 u53 53) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1956,(R Z7085 u28 28),Z1956,Z1956⟩,Z3247⟩,⟨⟨Z269,(R (R Z4864 u53 53) u106 106),Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5789 u45 45) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7254 u28 28),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3564⟩,⟨⟨Z453,(R (R Z5067 u20 20) u84 84),Z453,Z453⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6741,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),Z7605,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3895⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R (R Z5149 u20 20) u45 45) u84 84) u106 106),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1824,Z6881,Z1824,Z1824⟩,⟨(R Z2767 u125 125),Z7801,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R (R Z4186 u20 20) u63 63) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4734,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5543 u29 29) u45 45) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z7123,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319⟩,⟨⟨(R u7 Z310 7),(R (R Z4909 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u61 Z6031 61),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2290 u106 106) u107 107),Z7287,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3649⟩,⟨⟨Z514,(R (R (R Z5090 u20 20) u84 84) u91 91),Z514,Z514⟩,⟨(R u1 Z1672 1),Z6799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7692 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5171 u20 20) u45 45) u63 63) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1846,Z6926,Z1846,Z1846⟩,⟨Z2866,Z7845,Z2866,Z2866⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4760 u20 20) u45 45) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,(R (R Z5649 u53 53) u63 63),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z7146,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨(R u71 Z333 71),(R Z4946 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1478,(R u61 Z6435 61),Z1478,Z1478⟩,⟨(R u126 Z2390 126),(R Z7359 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨(R u80 Z579 80),(R (R (R Z5108 u20 20) u29 29) u84 84),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1739,Z6835,Z1739,Z1739⟩,⟨Z2640,(R Z7739 u28 28),Z2640,Z2640⟩,Z4076⟩,⟨⟨(R u80 Z791 80),(R Z5249 u107 107),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1869,Z6981,Z1869,Z1869⟩,(R u121 Z2955 121),(R Z4430 u106 106)⟩⟩,⟨⟨⟨Z189,(R Z4800 u91 91),Z189,Z189⟩,⟨Z1121,(R (R Z5683 u45 45) u53 53),Z1121,Z1121⟩,⟨(R Z2080 u120 120),Z7203,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3455⟩,⟨⟨(R u71 Z370 71),(R Z5016 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),(R u61 Z6659 61),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z7529 u28 28),Z2454,Z2454⟩,Z3780⟩,⟨⟨Z629,(R (R (R Z5128 u20 20) u84 84) u106 106),Z629,Z629⟩,⟨Z1779,Z6859,Z1779,Z1779⟩,⟨(R u56 Z2672 56),(R Z7761 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R (R Z4136 u20 20) u29 29) u84 84)⟩,⟨⟨(R u80 Z809 80),(R (R Z5353 u90 90) u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1922,Z7021,Z1922,Z1922⟩,(R u124 Z3115 124),(R Z4539 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4647 u45 45) u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5430 u29 29) u63 63) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1962,Z7096,Z1962,Z1962⟩,(R Z3259 u125 125)⟩,⟨⟨Z289,(R Z4876 u45 45),Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5819 u45 45) u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z7265,Z2244,Z2244⟩,Z3570⟩,⟨⟨Z477,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z477,Z477⟩,⟨(R u80 Z1638 80),Z6746,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2538 121),Z7616,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1828,Z6896,Z1828,Z1828⟩,⟨(R u126 Z2803 126),Z7812,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4743 u45 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5550 u29 29) u63 63) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R Z7130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4913 u20 20) u45 45) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R u61 (R Z6131 u28 28) 61),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z7326,Z2334,Z2334⟩,Z3661⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R (R (R Z5094 u20 20) u45 45) u84 84) u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u65 Z1695 65),Z6813,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z7701,Z2598,Z2598⟩,(R Z4018 u45 45)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5178 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1855,Z6959,Z1855,Z1855⟩,(R Z2873 u120 120),(R (R Z4311 u63 63) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4764 u20 20) u53 53) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5658,Z1082,Z1082⟩,⟨(R u56 Z2038 56),Z7154,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3422⟩,⟨⟨(R u7 Z338 7),(R (R Z4956 u91 91) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,(R u61 Z6503 61),Z1485,Z1485⟩,⟨Z2429,Z7379,Z2429,Z2429⟩,Z3719⟩,⟨⟨Z587,(R (R (R (R Z5114 u20 20) u29 29) u63 63) u84 84),Z587,Z587⟩,⟨Z1751,(R Z6841 u28 28),Z1751,Z1751⟩,⟨Z2651,(R Z7744 u28 28),Z2651,Z2651⟩,(R Z4086 u107 107)⟩,⟨⟨(R u80 Z797 80),(R Z5285 u45 45),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6994 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,(R u121 Z2962 121),(R Z4475 u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4828 u106 106),Z194,Z194⟩,⟨Z1126,(R (R Z5704 u53 53) u63 63),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z7220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5029 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1581,Z6720,Z1581,Z1581⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7557,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3827⟩,⟨⟨Z641,(R (R Z5132 u20 20) u84 84),Z641,Z641⟩,⟨Z1792,Z6864,Z1792,Z1792⟩,⟨(R u124 Z2700 124),(R Z7766 u28 28),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5358 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z7026,Z1928,Z1928⟩,(R u124 (R Z3119 u122 122) 124),(R Z4562 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21741 ok21741)
