import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25282 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 134702926594110) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 891803992664358950) (lf 14295916739) (lf 14295916739)) (lf 974951)) (node (node (lf 5435957261) (lf 8412670160794827784246) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 855775192826560520) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625000986) (lf 8781650087062056714310) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244303)) (node (node (lf 118759605059732) (lf 9371972926716181774420) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557105825) (lf 7010483400919983849484) (lf 106115557105825) (lf 106115557105825)) (lf 123709890961617) (lf 3178833)) (node (node (lf 10805829789) (lf 134702523662358) (lf 10805829789) (lf 10805829789)) (node (lf 48933166948361) (lf 891795196571336726) (lf 48933166948361) (lf 48933166948361)) (lf 1621361843598295112) (lf 100066027552796))) (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 1103500669115629636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 7969885249331675054128) (lf 121510599237829) (lf 121510599237829)) (lf 136905708437720)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 12348882952) (lf 136902151184567) (lf 136902151184567)) (lf 6241869853) (lf 3211553)) (node (node (lf 119857371898002) (lf 134701314785288) (lf 119857371898002) (lf 119857371898002)) (node (lf 14161600707) (lf 891813890684928012) (lf 14161600707) (lf 14161600707)) (lf 15504007363) (lf 3277151)) (node (node (lf 8265006124671624773776) (lf 1103489671180615706) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 855785094605422618) (lf 1663051) (lf 1663051)) (lf 1648386740299874350) (lf 9371765730346996776988))) (node (node (node (lf 145136608681988) (lf 139653412798566) (lf 145136608681988) (lf 145136608681988)) (node (lf 16040468655) (lf 134706147213416) (lf 16040468655) (lf 16040468655)) (node (lf 5570617367) (lf 999907981276201030) (lf 5570617367) (lf 5570617367)) (lf 1720444884026638398)) (node (node (lf 1946329093) (lf 8265096218100487585864) (lf 1946329093) (lf 1946329093)) (node (lf 8523358271) (lf 114356189265928) (lf 8523358271) (lf 8523358271)) (lf 6510338079) (lf 3244337)) (node (node (lf 8117414155484147122316) (lf 1103472078054785036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 954873085387358340) (lf 7969687075554907602964) (lf 954873085387358340) (lf 954873085387358340)) (lf 13134568224772871192612) (lf 3285391)) (node (node (lf 6778298403) (lf 1103500666699710496) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 999900283084193824) (lf 7449862223) (lf 7449862223)) (lf 16040730801) (lf 8265096193911231774748))) (node (node (node (lf 647185) (lf 7379562420672666271798) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 972859988789870600) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 972881980096708670) (lf 66526963769417) (lf 66526963769417)) (lf 3318163)) (node (node (lf 12282159251) (lf 126458467762266) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656622) (lf 7969660049559096819724) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1144037465621381278) (lf 3350935)) (node (node (lf 14966595743) (lf 1103478675661520916) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250626) (lf 7969687076654419230742) (lf 126457663250626) (lf 126457663250626)) (lf 135805726941351) (lf 3187075)) (node (node (lf 1324114369164197927) (lf 1103490771497566246) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1513262256791027728) (lf 882795693897973796) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2023603) (lf 136350985551916)))) (node (node (node (node (lf 548883) (lf 125357748158536) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 134704134553680) (lf 59926672416781) (lf 59926672416781)) (node (lf 981901281160872082) (lf 8781650069469870669862) (lf 981901281160872082) (lf 981901281160872082)) (lf 16712130791)) (node (node (lf 3288604689) (lf 9371954895824997842998) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 855777391849848840) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 1071978764487688286) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 6107144219) (lf 9371972930014716657754) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305052832) (lf 7969732107153134878732) (lf 869299194305052832) (lf 869299194305052832)) (lf 1013431976714764448) (lf 3375445)) (node (node (lf 15100813471) (lf 1103492969447112726) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874249) (lf 6125039693076896153626) (lf 57729796874249) (lf 57729796874249)) (lf 15235375275) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 123159932829786) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1103496271203270726) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 999895881279586352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 893021)) (node (node (lf 10403094675) (lf 9371900858127027437632) (lf 10403094675) (lf 10403094675)) (node (lf 4228210715) (lf 999903577189629960) (lf 4228210715) (lf 4228210715)) (lf 15101305051) (lf 3227941)) (node (node (lf 15944730714125) (lf 134703328296968) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 7969849200743446724620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930430972003) (lf 3490145)) (node (node (lf 2886000675) (lf 1103503964831989786) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 855768598575562778) (lf 14698504387) (lf 14698504387)) (lf 2089199) (lf 8412580074508629049372))) (node (node (node (lf 145140366835721) (lf 8412535047308448284716) (lf 145140366835721) (lf 145140366835721)) (node (lf 12819226791) (lf 720652908340805640) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315781190) (lf 1071975470918910040) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 140203773386943)) (node (node (lf 10537312403) (lf 9371900862525073948744) (lf 10537312403) (lf 10537312403)) (node (lf 4228309039) (lf 5682263784414951669772) (lf 4228309039) (lf 4228309039)) (lf 105785658228184424664121374) (lf 3424565)) (node (node (lf 2214846487) (lf 1103492968776024076) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404100) (lf 7305631310497920057364) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1099004218327990436) (lf 3359091)) (node (node (lf 125905692565637) (lf 1103475378200330276) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 855771897110446112) (lf 16040730831) (lf 16040730831)) (lf 15973613744) (lf 9371954881531346681884))) (node (node (node (lf 1216014783430770704) (lf 8412580088802280210486) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12282388627) (lf 792718200033984520) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 891820485338775620) (lf 15101272277) (lf 15101272277)) (lf 3383707)) (node (node (lf 10805764245) (lf 136354475212896) (lf 10805764245) (lf 10805764245)) (node (lf 1144019320927797406) (lf 6493929530858903093260) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332690051105) (lf 3522881)) (node (node (lf 12819095703) (lf 1103490770289606676) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 7010510428015306260502) (lf 57729259987013) (lf 57729259987013)) (lf 1108016365720846502) (lf 3416479)) (node (node (lf 100067236438178) (lf 1103512761730449446) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101206729) (lf 8191327236412815376420) (lf 15101206729) (lf 15101206729)) (lf 1108019663920054450) (lf 1490998)))) (node (node (node (node (lf 1335429) (lf 1736788) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 134706147819630) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 855777394668585002) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 101166881308680) (lf 135802505322647) (lf 135802505322647)) (lf 999920078253867210) (lf 3277079)) (node (node (lf 87421711769747) (lf 9371981940512506298464) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 7969741114352389636108) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3539285)) (node (node (lf 15100813469) (lf 134700241584150) (lf 15100813469) (lf 15100813469)) (node (lf 119310502125765) (lf 7674566195271317061658) (lf 119310502125765) (lf 119310502125765)) (lf 15168258218) (lf 136349911810076))) (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 1103512763877933126) (lf 4228243499) (lf 4228243499)) (node (lf 5973368903) (lf 972881985465417790) (lf 5973368903) (lf 5973368903)) (lf 1810621)) (node (node (lf 12013723795) (lf 9371972915721065496640) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 972885277557686280) (lf 12953559213) (lf 12953559213)) (lf 15101304989) (lf 3260711)) (node (node (lf 88521223397517) (lf 134704670638088) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853827) (lf 936825695286984716) (lf 117111478853827) (lf 117111478853827)) (lf 59930162520101) (lf 3424613)) (node (node (lf 12013838499) (lf 1103475377931894816) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 936833391868379162) (lf 5436465223) (lf 5436465223)) (lf 16040911055) (lf 8486403079600620503068))) (node (node (node (lf 1206988891270283277) (lf 116559775957036) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11215908654132681342992) (lf 891789696731021320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 8191246185913173721150) (lf 6510288981) (lf 6510288981)) (lf 140203706269886)) (node (node (lf 14295474325) (lf 119860995244116) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372719) (lf 6272559594774731063308) (lf 106115691372719) (lf 106115691372719)) (lf 140202833862863) (lf 3408183)) (node (node (lf 4228112411) (lf 134699570495500) (lf 4228112411) (lf 4228112411)) (node (lf 6912794691) (lf 8191120062033862934548) (lf 6912794691) (lf 6912794691)) (lf 61029942616103) (lf 3252619)) (node (node (lf 125355399856260) (lf 1103490771363348516) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 972865487422292000) (lf 14966972615) (lf 14966972615)) (lf 811091) (lf 105564659515436))) (node (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (node (lf 20669825044) (lf 972862187813158920) (lf 20669825044) (lf 20669825044)) (node (lf 15101272265) (lf 8191327254005001420868) (lf 15101272265) (lf 15101272265)) (lf 3260681)) (node (node (lf 14563942551) (lf 136354877866086) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028256) (lf 828747003226963980) (lf 175926223028256) (lf 175926223028256)) (lf 53332287299617) (lf 3227975)) (node (node (lf 1318945) (lf 134700107366420) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7305703369191469744150) (lf 44535120453641) (lf 44535120453641)) (lf 9076870067985174806694) (lf 3539325)) (node (node (lf 1035927981531652258) (lf 1103500667370799146) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1008921229322158224) (lf 8191120071929467584550) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023543) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 1884262) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1103503967247908926) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 855785096081817648) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 206716307161192)) (node (node (lf 14027202705) (lf 119859653066816) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 108863999754248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 999919527894007962) (lf 3195163)) (node (node (lf 86871888846994) (lf 134700240912392) (lf 86871888846994) (lf 86871888846994)) (node (lf 13624713411) (lf 7010555458514021908492) (lf 13624713411) (lf 13624713411)) (lf 1876195) (lf 3490135)) (node (node (lf 12953329809) (lf 1103473178505953306) (lf 12953329809) (lf 12953329809)) (node (lf 114362699792580) (lf 7010510430214329516058) (lf 114362699792580) (lf 114362699792580)) (lf 69826438291535) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 134704133898320) (lf 7449600047) (lf 7449600047)) (node (lf 6376071191) (lf 999906881764573252) (lf 6376071191) (lf 6376071191)) (lf 69826438225983)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 972886377069330440) (lf 1564735) (lf 1564735)) (lf 6510338139) (lf 3244331)) (node (node (lf 6936696433977169445004) (lf 1103463281961631756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853765) (lf 828747003763834900) (lf 117111478853765) (lf 117111478853765)) (lf 59930162274341) (lf 3342697)) (node (node (lf 15235080355) (lf 1103489671583268896) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 8191102054232423186464) (lf 6375989323) (lf 6375989323)) (lf 17114718439) (lf 125354795368476))) (node (node (node (lf 94567664820356) (lf 136350985551916) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879702701) (lf 720657306387382280) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 7969930293024530235454) (lf 8120967257) (lf 8120967257)) (lf 3227907)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 7231790286609372577804) (lf 140200686117023) (lf 140200686117023)) (lf 1144037465621479630) (lf 3391803)) (node (node (lf 6375858207) (lf 1103469879568367636) (lf 6375858207) (lf 6375858207)) (node (lf 113263121064130) (lf 882786897804951572) (lf 113263121064130) (lf 113263121064130)) (lf 131407143526599) (lf 3449251)) (node (node (lf 56628540203047) (lf 1103503965503078436) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 882806693040783396) (lf 53331750412361) (lf 53331750412361)) (lf 2007251) (lf 119858310889516))) (node (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (node (lf 1396180759832092694) (lf 972865486348091400) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1794139) (lf 936857581124190278) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 14564139157) (lf 8412724220483030745172) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389105) (lf 7969687071156861091852) (lf 106115691389105) (lf 106115691389105)) (lf 123710025212113) (lf 3457353)) (node (node (lf 10625612834976808796176) (lf 1103472078725873686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 7305766419586253045782) (lf 48933703852101) (lf 48933703852101)) (lf 66527500738633) (lf 3441023)) (node (node (lf 11611234467) (lf 1103489672657010736) (lf 11611234467) (lf 11611234467)) (node (lf 745555) (lf 7969849215037097885734) (lf 745555) (lf 745555)) (lf 8121147447) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 139650862661696) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 134703329247300) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 936839988938145830) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 2214731785) (lf 8486457137089800208438) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 936839987327189000) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 972888577166475338) (lf 122610379350219) (lf 122610379350219)) (lf 3260687)) (node (node (lf 118759605141654) (lf 9371981933915436531796) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115288670369) (lf 7305631306099873546252) (lf 106115288670369) (lf 106115288670369)) (lf 123709890896033) (lf 3211601)) (node (node (lf 106113677910173) (lf 1103486372377247766) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 936831192845123606) (lf 57729259970569) (lf 57729259970569)) (lf 16040878283) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 1103503967650562116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307415701) (lf 8191246178216592326704) (lf 119311307415701) (lf 119311307415701)) (lf 136905708437688)) (node (node (lf 1812127763) (lf 139650862661696) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 891817184522125320) (lf 16711622839) (lf 16711622839)) (lf 6510321749) (lf 3244321)) (node (node (lf 1286173) (lf 134701583253512) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 936849886958714892) (lf 15235342531) (lf 15235342531)) (lf 1859779) (lf 3318163)) (node (node (lf 1335331) (lf 1103490770692259866) (lf 1335331) (lf 1335331)) (node (lf 181424653688898) (lf 999900282681540634) (lf 181424653688898) (lf 181424653688898)) (lf 13503584176538181550126) (lf 105563585773596))) (node (node (node (lf 1188989885118226436) (lf 139654620758136) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11745452199) (lf 666609712007053320) (lf 11745452199) (lf 11745452199)) (node (lf 6375923735) (lf 108864000032838) (lf 6375923735) (lf 6375923735)) (lf 14093884494345342271550)) (node (node (lf 5704491029) (lf 8412670170690432434248) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211743) (lf 999917870841004040) (lf 35738356211743) (lf 35738356211743)) (lf 69825498701855) (lf 3309873)) (node (node (lf 8117414157133615890572) (lf 134702523580428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026930679425286276) (lf 6125039689778361270292) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13134568226422339960868) (lf 3309935)) (node (node (lf 6778363941) (lf 1103503965234642976) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 7674701306558673305632) (lf 14027448523) (lf 14027448523)) (lf 1949904) (lf 9150539909450900865052))) (node (node (node (lf 385055) (lf 105565330604086) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 82470351585288) (lf 12953460881) (lf 12953460881)) (node (lf 12691900407449987481672) (lf 999903577860980798) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3449251)) (node (node (lf 12282224791) (lf 139652607492186) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 8191020978444014092300) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1144036915530023070) (lf 3375425)) (node (node (lf 10671579287) (lf 134702523645972) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 8191048005539336503318) (lf 1646665) (lf 1646665)) (lf 131407143297191) (lf 3219847)) (node (node (lf 10847144912193109418018) (lf 1103500667102363686) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 123709085573321) (lf 8191246171619522560036) (lf 123709085573321) (lf 123709085573321)) (lf 1859795) (lf 139649520484396)))) (node (node (node (node (lf 548899) (lf 126457259802696) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 134704671424600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 7969786166841337839658) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 5436088337) (lf 9371972910223507357750) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 891806189405683720) (lf 100617327796375) (lf 100617327796375)) (lf 122610245066907) (lf 3162391)) (node (node (lf 6107160603) (lf 8486529217773582450784) (lf 6107160603) (lf 6107160603)) (node (lf 869299194036617376) (lf 6494001588452941152268) (lf 869299194036617376) (lf 869299194036617376)) (lf 1013431976714698912) (lf 3391829)) (node (node (lf 123708011454623) (lf 1103496267982045206) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745161) (lf 828750302701420570) (lf 57730333745161) (lf 57730333745161)) (lf 15973761226) (lf 123155772080156))) (node (node (node (lf 4630618117) (lf 125358956118106) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1103500669249847366) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 882809992917844030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 25502253148)) (node (node (lf 12013707411) (lf 8412697187890150195264) (lf 12013707411) (lf 12013707411)) (node (lf 21072691242) (lf 104460584468488) (lf 21072691242) (lf 21072691242)) (lf 14832853205) (lf 3162407)) (node (node (lf 18143888187405) (lf 134703462531080) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 855760901994168332) (lf 1613893) (lf 1613893)) (lf 57731139264581) (lf 3514795)) (node (node (lf 6644097059) (lf 134700510019610) (lf 6644097059) (lf 6644097059)) (node (lf 119860593516738) (lf 882790196339834906) (lf 119860593516738) (lf 119860593516738)) (lf 1958095) (lf 9150449837458353291292))) (node (node (node (lf 9887652997286160605188) (lf 105564659515436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 792710503452475400) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781142) (lf 7969876249829001691198) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 140204243271902)) (node (node (lf 14295408787) (lf 9150593976835685220424) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 5903624713299868942348) (lf 8523341879) (lf 8523341879)) (lf 123710025195727) (lf 3473717)) (node (node (lf 4228128799) (lf 1103496267310956556) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 7674566191972782178324) (lf 1630279) (lf 1630279)) (lf 134155788124324) (lf 3391859)) (node (node (lf 94569074278532) (lf 134702523777060) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 882793494874718240) (lf 13893198023) (lf 13893198023)) (lf 1704112) (lf 8486529180390187106332))) (node (node (node (lf 1302673) (lf 8486367065097252634678) (lf 1302673) (lf 1302673)) (node (lf 100067571941522) (lf 891797393312530440) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762026697) (lf 7969930296323065118788) (lf 136903762026697) (lf 136903762026697)) (lf 3178761)) (node (node (lf 12416376981) (lf 139653010145376) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 7305586270103599759372) (lf 1581121) (lf 1581121)) (lf 53332690018385) (lf 3547567)) (node (node (lf 14966579351) (lf 1103492969312894996) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 7305658333195195957270) (lf 40136939708425) (lf 40136939708425)) (lf 1071983720075411622) (lf 3441021)) (node (node (lf 126455515504802) (lf 134702523826218) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085524113) (lf 972867686445547556) (lf 123709085524113) (lf 123709085524113)) (lf 2040053) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 1785946) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 1103489673596534846) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995510293) (lf 7674737340853250474026) (lf 51132995510293) (lf 51132995510293)) (lf 1144050661371723958)) (node (node (lf 14026940557) (lf 8412616123096857378880) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 855780690384781320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 999920078253867162) (lf 3293463)) (node (node (lf 120407194837147) (lf 9371981942711529554020) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 8191102043237306908684) (lf 5033730115) (lf 5033730115)) (lf 6913040483) (lf 3359063)) (node (node (lf 106113677893777) (lf 1103512760656707606) (lf 106113677893777) (lf 106113677893777)) (node (lf 119311039013063) (lf 7969714100451206758426) (lf 119311039013063) (lf 119311039013063)) (lf 130857051963562) (lf 139648446742556))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 1103500669518282826) (lf 7449468971) (lf 7449468971)) (node (lf 5973368855) (lf 999903583229689918) (lf 5973368855) (lf 5973368855)) (lf 16376365244)) (node (node (lf 14161207443) (lf 9150620994035402981440) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 999906875724562440) (lf 12953559197) (lf 12953559197)) (lf 14832803997) (lf 3309863)) (node (node (lf 86322065875085) (lf 134705073340424) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 972854492306014220) (lf 125907571876035) (lf 125907571876035)) (lf 55531981545509) (lf 3457381)) (node (node (lf 15235063971) (lf 1103478676466827296) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 972862188887408666) (lf 6376005711) (lf 6376005711)) (lf 16040911023) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 119858310889516) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 972854491231649800) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973385289) (lf 891817186803892286) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 14295408773) (lf 123159530176596) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372703) (lf 6493920523659648335884) (lf 106115691372703) (lf 106115691372703)) (lf 140202833862815) (lf 3424567)) (node (node (lf 6375596059) (lf 1103512759985618956) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347394) (lf 8191147083631627206676) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 57731273252903) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 1103492970386636836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 999887085186564128) (lf 16040714439) (lf 16040714439)) (lf 203417570787410) (lf 109962706092076))) (node (node (node (lf 1695903) (lf 9371846809433940754486) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 84669374873608) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 972885278631592004) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 14564139159) (lf 139653412798566) (lf 14564139159) (lf 14564139159)) (node (lf 175926222913568) (lf 7010456379322219577356) (lf 175926222913568) (lf 175926222913568)) (lf 12986944728738600517712) (lf 3260743)) (node (node (lf 53328528777233) (lf 1103512760522489876) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745223) (lf 7969786155846221561878) (lf 57730333745223) (lf 57730333745223)) (lf 66527500755045) (lf 3359103)) (node (node (lf 1400875) (lf 134701583761450) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 828759099599880230) (lf 1728595) (lf 1728595)) (lf 8523817079) (lf 139650191573046)))) (node (node (node (node (lf 106663500726404) (lf 2031736) (lf 106663500726404) (lf 106663500726404)) (node (lf 846773498580123812) (lf 1103490773510832196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12544200348022960848916) (lf 891813893100847152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716307161176)) (node (node (lf 936845490254913676) (lf 123158187999296) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076653869361651826838) (lf 114361557975048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810525) (lf 3277083)) (node (node (lf 981871590655615122) (lf 134700509380616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161584323) (lf 7969786150348663422988) (lf 14161584323) (lf 14161584323)) (lf 15369789635) (lf 3342681)) (node (node (lf 15100813457) (lf 1103475377529241626) (lf 15100813457) (lf 15100813457)) (node (lf 118760746303684) (lf 7969741122048971030554) (lf 118760746303684) (lf 118760746303684)) (lf 69826438291503) (lf 7822239228152575868956))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 1103503968992739416) (lf 11879702699) (lf 11879702699)) (node (lf 5973270551) (lf 107764488405060) (lf 5973270551) (lf 5973270551)) (lf 1720444884563640414)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 108858631045128) (lf 4362592311) (lf 4362592311)) (lf 69825498701915) (lf 3260715)) (node (node (lf 8117288054694580748428) (lf 1103464381473275916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571875973) (lf 7010456383720266088468) (lf 125907571875973) (lf 125907571875973)) (lf 13134568226422340206660) (lf 3162479)) (node (node (lf 12013887651) (lf 1103490771094913056) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 828755800662294560) (lf 7449731147) (lf 7449731147)) (lf 16040911055) (lf 126454307012636))) (node (node (node (lf 94568470151309) (lf 139649520484396) (lf 94568470151309) (lf 94568470151309)) (node (lf 12953460911) (lf 720658405899026440) (lf 12953460911) (lf 12953460911)) (node (lf 8120901705) (lf 8191291221909447508030) (lf 8120901705) (lf 8120901705)) (lf 3252619)) (node (node (lf 3691241495) (lf 139652204838996) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833775) (lf 7305577262904345001996) (lf 140200551833775) (lf 140200551833775)) (lf 1008928926708908190) (lf 3440955)) (node (node (lf 10805829787) (lf 1103472078591655956) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177416278210) (lf 972858890352525332) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 131407143526567) (lf 3473785)) (node (node (lf 1324087980348203042) (lf 134701181108260) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12396644407632502259728) (lf 7453340379872779288612) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007219) (lf 123156845821996))) (node (node (node (lf 1140957193) (lf 125356540198966) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 999887084514967560) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 8191327255104513048646) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 14564139169) (lf 9150593983432754987092) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389089) (lf 6125039685380314759180) (lf 106115691389089) (lf 106115691389089)) (lf 123710025179345) (lf 3162443)) (node (node (lf 10625756950164884652048) (lf 1103473178237517846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874309) (lf 7969849206241004863510) (lf 57729796874309) (lf 57729796874309)) (lf 13282196222757368004680) (lf 3506559)) (node (node (lf 95669055742114) (lf 1103490772168654896) (lf 95669055742114) (lf 95669055742114)) (node (lf 680003) (lf 8191210143922015158310) (lf 680003) (lf 680003)) (lf 8523800679) (lf 123158187999296))))) (node (node (node (node (node (lf 548869) (lf 1638472) (lf 548869) (lf 548869)) (node (lf 59926403964965) (lf 134703463465030) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569923) (lf 972868785957175334) (lf 14698569923) (lf 14698569923)) (lf 974903)) (node (node (lf 3288473609) (lf 9371900852629469298742) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 999890383049900040) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 972891875701358672) (lf 121510733439179) (lf 121510733439179)) (lf 3293455)) (node (node (lf 118759605141652) (lf 9372062998708729348180) (lf 118759605141652) (lf 118759605141652)) (node (lf 869299194305118384) (lf 7674566187574735667212) (lf 869299194305118384) (lf 869299194305118384)) (lf 123709622460577) (lf 3244369)) (node (node (lf 123705863954589) (lf 1103489670912180246) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333810761) (lf 972859989864153110) (lf 57730333810761) (lf 57730333810761)) (lf 16040878251) (lf 109961632350236))) (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 134703328591940) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 891809490222497840) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521802424)) (node (node (lf 5570224147) (lf 8265096213702441074752) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 936853181466918920) (lf 16711688377) (lf 16711688377)) (lf 6510321693) (lf 3277089)) (node (node (lf 18143888236565) (lf 16443179016) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 999900281742016524) (lf 14161633475) (lf 14161633475)) (lf 1859747) (lf 3408225)) (node (node (lf 2617548835) (lf 1103496268250480666) (lf 2617548835) (lf 2617548835)) (node (lf 1486237360290619458) (lf 7969849208440028119066) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 13503584176538181550126) (lf 7822284264148849655836))) (node (node (node (lf 1188989885118226436) (lf 100067101294636) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819226795) (lf 675616911396012040) (lf 12819226795) (lf 12819226795)) (node (lf 7986733079) (lf 999917876880851032) (lf 7986733079) (lf 7986733079)) (lf 140204310388959)) (node (node (lf 5704425477) (lf 8486457146985404858440) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956087) (lf 118754235842568) (lf 69823350956087) (lf 69823350956087)) (lf 8523604059) (lf 3375413)) (node (node (lf 1302559) (lf 1103486371706159116) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 828750302298767380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 134155788370116) (lf 3342703)) (node (node (lf 10773348923200854310916) (lf 134700912672800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 7969849211738563002400) (lf 14027448519) (lf 14027448519)) (lf 1949872) (lf 8412724189696705167388))) (node (node (node (lf 647199) (lf 7822284278442500816950) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 720660604922314760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622493385) (lf 7674737355146901635140) (lf 123709622493385) (lf 123709622493385)) (lf 3514795)) (node (node (lf 100615985488019) (lf 125359358771296) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019871287591070) (lf 666609717644263436) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1843297) (lf 3408193)) (node (node (lf 12819095707) (lf 1103486372243030036) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 6493974572352735019030) (lf 44535120453701) (lf 44535120453701)) (lf 135805189808295) (lf 3375485)) (node (node (lf 127005875298467) (lf 1103503965637296166) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448521) (lf 891802893152731172) (lf 14027448521) (lf 14027448521)) (lf 1859763) (lf 105565330604086)))) (node (node (node (node (lf 1161964990027153412) (lf 136352864600136) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292645) (lf 134705074077790) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 855785095679164458) (lf 51132995625029) (lf 51132995625029)) (lf 17114783975)) (node (node (lf 5436219409) (lf 9371981917422762115126) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 972870983906312200) (lf 105015642742935) (lf 105015642742935)) (lf 122610245001371) (lf 3211543)) (node (node (lf 6107127827) (lf 9150612004428334268512) (lf 6107127827) (lf 6107127827)) (node (lf 869298094524989600) (lf 828753600296828940) (lf 869298094524989600) (lf 869298094524989600)) (lf 1013431976446263456) (lf 3424597)) (node (node (lf 10805813393) (lf 1103500666028621846) (lf 10805813393) (lf 10805813393)) (node (lf 99135754527527676485877828) (lf 7010483408616565243930) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15973761194) (lf 125354795368476))) (node (node (node (lf 2483200005) (lf 126458467762266) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 1103503967784779846) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 891817192172601406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007261)) (node (node (lf 14161191059) (lf 8412724209487914467392) (lf 14161191059) (lf 14161191059)) (node (lf 21072691226) (lf 891820483057057800) (lf 21072691226) (lf 21072691226)) (lf 14832853149) (lf 3211559)) (node (node (lf 51129505521685) (lf 134703730999304) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 882782499758440460) (lf 55531042054213) (lf 55531042054213)) (lf 57731139264549) (lf 3375461)) (node (node (lf 11208532131) (lf 1103472079396962336) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7674737332057157451802) (lf 1695823) (lf 1695823)) (lf 1958063) (lf 9371810766343270563868))) (node (node (node (lf 1206980094371930116) (lf 109962706092076) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16040583343) (lf 101164465094664) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422855913029654) (lf 7674737351848366751806) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 140204243271870)) (node (node (lf 117108525670547) (lf 9150611991234194735176) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341855) (lf 6051198665889813790732) (lf 8523341855) (lf 8523341855)) (lf 140202833862875) (lf 3522869)) (node (node (lf 6375612447) (lf 1103500665357533196) (lf 6375612447) (lf 6375612447)) (node (lf 4899528771) (lf 7969714097152671875092) (lf 4899528771) (lf 4899528771)) (lf 1892455) (lf 3424627)) (node (node (lf 125355869642914) (lf 1103486373316771876) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 891800694129475616) (lf 14966972619) (lf 14966972619)) (lf 974947) (lf 9371972895929856196636))) (node (node (node (lf 1433745) (lf 9150449851752004452406) (lf 1433745) (lf 1433745)) (node (lf 2523172) (lf 909811792090447880) (lf 2523172) (lf 2523172)) (node (lf 14564368585) (lf 8191291225207982391364) (lf 14564368585) (lf 14564368585)) (lf 3211529)) (node (node (lf 14563860629) (lf 136354743648356) (lf 14563860629) (lf 14563860629)) (node (lf 35738356162593) (lf 7969669056758351577100) (lf 35738356162593) (lf 35738356162593)) (lf 53332690018337) (lf 3195205)) (node (node (lf 14966841503) (lf 1103496267847827476) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 7969741119849947774998) (lf 48933703852103) (lf 48933703852103)) (lf 1108012517094375590) (lf 3473789)) (node (node (lf 126456052375714) (lf 1103489672254357546) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399313) (lf 999889284209819684) (lf 14027399313) (lf 14027399313)) (lf 2007269) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1103490773108179006) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731908) (lf 891806191687614506) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2039929)) (node (node (lf 11879587985) (lf 9371846814931498893376) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 96764002959368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 999920078253801626) (lf 3326231)) (node (node (lf 120407060603027) (lf 134699569741832) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 7010528436916257636364) (lf 5033746499) (lf 5033746499)) (lf 6778806339) (lf 3408215)) (node (node (lf 123705863938193) (lf 1103469879971020826) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013061) (lf 7010501423015074758682) (lf 119311039013061) (lf 119311039013061)) (lf 7315693613) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 136354475212896) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 1103500669920936016) (lf 4228243495) (lf 4228243495)) (node (lf 6376071239) (lf 104465953521726) (lf 6376071239) (lf 6376071239)) (lf 2089087)) (node (node (lf 12013756563) (lf 9371981922920320254016) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 107759119400968) (lf 12684992669) (lf 12684992669)) (lf 1008927827197329564) (lf 3326247)) (node (node (lf 103914386186389) (lf 16442523656) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 999876090070286348) (lf 125908377182403) (lf 125908377182403)) (lf 59930430971973) (lf 3539301)) (node (node (lf 11476983971) (lf 134702523744288) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 6494001599448057430048) (lf 7449747535) (lf 7449747535)) (lf 17114718415) (lf 119857237147676))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474381430800) (lf 76972793364488) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120901717) (lf 7969903271426765963326) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117047) (lf 828743704692031500) (lf 140200686117047) (lf 140200686117047)) (lf 140202699612367) (lf 3522871)) (node (node (lf 4228112407) (lf 1103464382010146836) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 855785094202769428) (lf 127007486189767) (lf 127007486189767)) (lf 61029808365607) (lf 3408249)) (node (node (lf 125355869642884) (lf 1103496268921569316) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 7969759141945038684196) (lf 16040845519) (lf 16040845519)) (lf 2023669) (lf 1409068))) (node (node (node (lf 1695919) (lf 116560447045686) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 792721498568917000) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 8781623064364780814404) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 12416458901) (lf 139654620758136) (lf 12416458901) (lf 12416458901)) (node (lf 106115691421873) (lf 7305604284502109274124) (lf 106115691421873) (lf 106115691421873)) (lf 12986944728738600517664) (lf 3293511)) (node (node (lf 53330676293661) (lf 1103466581167652886) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 8191147084731138834454) (lf 48933166964745) (lf 48933166964745)) (lf 57731273498697) (lf 3383707)) (node (node (lf 1342097980676988962) (lf 1103512761998884906) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 696403) (lf 855785095410728998) (lf 696403) (lf 696403)) (lf 8121147495) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 2080894) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1103492972534120516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544200349672429617172) (lf 7969849220534656024624) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 206716307046488)) (node (node (lf 1204243) (lf 125357211287616) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 118759604551688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321755) (lf 3326235)) (node (node (lf 119857371906203) (lf 134700912082952) (lf 119857371906203) (lf 119857371906203)) (node (lf 15235326147) (lf 792710507210866700) (lf 15235326147) (lf 15235326147)) (lf 15369789603) (lf 3391835)) (node (node (lf 15101075617) (lf 134702523695130) (lf 15101075617) (lf 15101075617)) (node (lf 118761216090310) (lf 7305703371390492999706) (lf 118761216090310) (lf 118761216090310)) (lf 1648386740300070958) (lf 8264961085922410414108))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 134704670769240) (lf 11879702695) (lf 11879702695)) (node (lf 6376022087) (lf 1071964475802632260) (lf 6376022087) (lf 6376022087)) (lf 1720444884563640382)) (node (node (lf 1946329107) (lf 126457259802696) (lf 1946329107) (lf 1946329107)) (node (lf 4362592303) (lf 972891874627551240) (lf 4362592303) (lf 4362592303)) (lf 6510338127) (lf 3178801)) (node (node (lf 8117414157133615939732) (lf 1103466580496564236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182341) (lf 7305604288900155785236) (lf 125908377182341) (lf 125908377182341)) (lf 13134568226422340206628) (lf 3244399)) (node (node (lf 15235113123) (lf 1103492970118201376) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 7010555469509138186272) (lf 6375989319) (lf 6375989319)) (lf 16040911023) (lf 136349911810076))) (node (node (node (lf 253969) (lf 8412670155297269645356) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 891795194289242120) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 936853183077679166) (lf 66526963769429) (lf 66526963769429)) (lf 3285391)) (node (node (lf 1252030385236402194) (lf 123159932829786) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 140200551833759) (lf 7453151215494289850380) (lf 140200551833759) (lf 140200551833759)) (lf 1144037465621479582) (lf 3522875)) (node (node (lf 10805829783) (lf 1103473178103300116) (lf 10805829783) (lf 10805829783)) (node (lf 126457260597442) (lf 999880488116797460) (lf 126457260597442) (lf 126457260597442)) (lf 127008828350631) (lf 3506553)) (node (node (lf 1324114368627269666) (lf 1103512761596231716) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1513254010252492816) (lf 8191210142822503530532) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023651) (lf 125355869110316))) (node (node (node (lf 2214731789) (lf 126456051843126) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 87967909806088) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 972886378143219782) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 101165808402580) (lf 9371954912317672259668) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691323553) (lf 6493974566855176880140) (lf 106115691323553) (lf 106115691323553)) (lf 123710025179297) (lf 3195211)) (node (node (lf 10625756967207516225552) (lf 1103475377260806166) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 8191210135125922136086) (lf 44535120437257) (lf 44535120437257)) (lf 1621353597059760200) (lf 3539327)) (node (node (lf 1417261) (lf 1103500667773452336) (lf 1417261) (lf 1417261)) (node (lf 679955) (lf 7969885243834116915238) (lf 679955) (lf 679955)) (lf 1040503) (lf 125357211287616))))) (node (node (node (node (node (lf 286739) (lf 116561655005256) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 134703731900490) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 999890383721447462) (lf 14698569875) (lf 14698569875)) (lf 17114800375)) (node (node (lf 5435957257) (lf 8412724203990356328502) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 91266444738568) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 999917871512141912) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 1269787) (lf 8412724223781565628506) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 7969714092754625363980) (lf 869299194305118368) (lf 869299194305118368)) (lf 1013431976714764496) (lf 3342673)) (node (node (lf 12953329823) (lf 1103490770423824406) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852041) (lf 999881587628425238) (lf 48933703852041) (lf 48933703852041)) (lf 16040681643) (lf 1277980))) (node (node (node (lf 1409392645) (lf 139652204838996) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 1103512763743715396) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 972874283515314224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905573990584)) (node (node (lf 10134659219) (lf 9150539929242110165056) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 972881979022753800) (lf 136352328261814) (lf 136352328261814)) (lf 6241820701) (lf 3195173)) (node (node (lf 18143888236557) (lf 134702925594632) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7305766414088694906892) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3440993)) (node (node (lf 2885984291) (lf 1103500666297057306) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 8191210137324945391642) (lf 14698537163) (lf 14698537163)) (lf 1958119) (lf 8265006121918684200988))) (node (node (node (lf 145140366778372) (lf 7822239236948668891180) (lf 145140366778372) (lf 145140366778372)) (node (lf 16040452267) (lf 693631310173929480) (lf 16040452267) (lf 16040452267)) (node (lf 7986536471) (lf 118759604682840) (lf 7986536471) (lf 7986536471)) (lf 140204310388927)) (node (node (lf 10182981046450943836164) (lf 9150539933640156676168) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956063) (lf 5534689831825006821388) (lf 69823350956063) (lf 69823350956063)) (lf 8523604047) (lf 3391797)) (node (node (lf 2214846491) (lf 1103489670241091596) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 7010483405318030360596) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 134155788370084) (lf 3482023)) (node (node (lf 125905692565667) (lf 1103473179177041956) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 8191210140623480274976) (lf 14966989007) (lf 14966989007)) (lf 15973613744) (lf 9150593952646429409308))) (node (node (node (lf 647215) (lf 8265006136212335362102) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 747682203089190920) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 7969885260326791331908) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 100066162565266) (lf 126458870415456) (lf 100066162565266) (lf 100066162565266)) (node (lf 9371810785588483047582) (lf 8781316788803793485836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 53332690051161) (lf 3440961)) (node (node (lf 14966579355) (lf 1103489670777962516) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 7010501420816051503126) (lf 48933166964805) (lf 48933166964805)) (lf 1108016365720846534) (lf 3391869)) (node (node (lf 127005875364007) (lf 134701315325990) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206735) (lf 936838889426518052) (lf 15101206735) (lf 15101206735)) (lf 1728691) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 16443179112) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995624981) (lf 891813892698193962) (lf 51132995624981) (lf 51132995624981)) (lf 17114783927)) (node (node (lf 10805715085) (lf 9372062982216054931510) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 93465468026888) (lf 135802505322663) (lf 135802505322663)) (lf 120410684874907) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 9371972933313251541088) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1597507) (lf 7010510422517748121612) (lf 1597507) (lf 1597507)) (lf 1013430876934635680) (lf 3490133)) (node (node (lf 12953329821) (lf 1103503964563554326) (lf 12953329821) (lf 12953329821)) (node (lf 114912455614661) (lf 7305631313796454940698) (lf 114912455614661) (lf 114912455614661)) (lf 15973564586) (lf 126454307012636))) (node (node (node (lf 4630683653) (lf 139652607492186) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 134703462809670) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 936853188446388286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007229)) (node (node (lf 10403111059) (lf 9371954901322555981888) (lf 10403111059) (lf 10403111059)) (node (lf 21072527386) (lf 936856480001851400) (lf 21072527386) (lf 21072527386)) (lf 15101305045) (lf 3227943)) (node (node (lf 88521223397525) (lf 134704133701640) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 891789699013197836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 59930162520133) (lf 3391845)) (node (node (lf 11476967587) (lf 1103473178908606496) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 891797395594592282) (lf 5436465227) (lf 5436465227)) (lf 17114718439) (lf 109961632350236))) (node (node (node (lf 1206988890464952324) (lf 7822320301741961707564) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1450033) (lf 855760899175186440) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7969885257028256448574) (lf 1777753) (lf 1777753)) (lf 140204243140798)) (node (node (lf 10537312389) (lf 9371972920119112007752) (lf 10537312389) (lf 10537312389)) (node (lf 96114251527134608588390430) (lf 6124985642184786214924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123710025195679) (lf 3359031)) (node (node (lf 2080595991) (lf 1103503963892465676) (lf 2080595991) (lf 2080595991)) (node (lf 6912811079) (lf 8191102047635353419796) (lf 6912811079) (lf 6912811079)) (lf 61029942616135) (lf 3506547)) (node (node (lf 1026915284114751620) (lf 1103489671851704356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 936836690403262496) (lf 16040714443) (lf 16040714443)) (lf 974931) (lf 100067101294636))) (node (node (node (lf 1695889) (lf 9371810780636921724982) (lf 1695889) (lf 1695889)) (node (lf 2523156) (lf 936833390257324040) (lf 2523156) (lf 2523156)) (node (lf 16711885013) (lf 936856481612562500) (lf 16711885013) (lf 16711885013)) (lf 3227913)) (node (node (lf 12416458903) (lf 139653278580836) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028272) (lf 6125012663782550487052) (lf 175926223028272) (lf 175926223028272)) (lf 53332689952801) (lf 3162439)) (node (node (lf 8191210140627843104918) (lf 1103503964429336596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 7969759134248457289750) (lf 57729796874311) (lf 57729796874311)) (lf 1108016365720617126) (lf 3506557)) (node (node (lf 126456052433063) (lf 1103490771766001706) (lf 126456052433063) (lf 126456052433063)) (node (lf 15101206673) (lf 828755801064947750) (lf 15101206673) (lf 15101206673)) (lf 2007253) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 1867876) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1103500668712976446) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429731860) (lf 972870984980430890) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1693419988264484952)) (node (node (lf 14027071633) (lf 116561118134336) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 104465953177608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 990912328639266970) (lf 3162395)) (node (node (lf 120407194820755) (lf 134700106678280) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 7969759128750899150860) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3424599)) (node (node (lf 123708011454621) (lf 1103472078994309146) (lf 123708011454621) (lf 123708011454621)) (node (lf 972891882211819716) (lf 6494001596149522546714) (lf 972891882211819716) (lf 972891882211819716)) (lf 1957999) (lf 7084369465202851627036))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1103503968455868496) (lf 7449468967) (lf 7449468967)) (node (lf 7986733145) (lf 972885284000301124) (lf 7986733145) (lf 7986733145)) (lf 69826975227999)) (node (node (lf 14161240211) (lf 9372062987713613070400) (lf 14161240211) (lf 14161240211)) (node (lf 105565801250972) (lf 936857579513495560) (lf 105565801250972) (lf 105565801250972)) (lf 1826911) (lf 3195179)) (node (node (lf 88521223348365) (lf 134706147213320) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377215173) (lf 6125012668180596998164) (lf 125908377215173) (lf 125908377215173)) (lf 57731139018789) (lf 3309929)) (node (node (lf 12013854883) (lf 1103486373048336416) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 7010510433512864399392) (lf 5302214727) (lf 5302214727)) (lf 17114718383) (lf 123155772080156))) (node (node (node (lf 85771571798148) (lf 126455380754476) (lf 85771571798148) (lf 85771571798148)) (node (lf 106114751783085) (lf 693635708220506120) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288969) (lf 909831585313407038) (lf 6510288969) (lf 6510288969)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 126458065109076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 7010429357724455305228) (lf 140200686117039) (lf 140200686117039)) (lf 140202699612319) (lf 3359035)) (node (node (lf 6375596055) (lf 1103466581033435156) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 7969849205141493235732) (lf 127007486173379) (lf 127007486173379)) (lf 61029808136231) (lf 3424633)) (node (node (lf 56628540137507) (lf 1103500666968145956) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 7969786163542802956324) (lf 1712209) (lf 1712209)) (lf 2007267) (lf 116559775957036))) (node (node (node (lf 113261375897744) (lf 119858981978166) (lf 113261375897744) (lf 113261375897744)) (node (lf 1396180759832092710) (lf 891800691847462920) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1117015867454554312) (lf 7969930297422576746566) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178765)) (node (node (lf 14563942549) (lf 8265123246295321624660) (lf 14563942549) (lf 14563942549)) (node (lf 106115691421857) (lf 7674539165976971395084) (lf 106115691421857) (lf 106115691421857)) (lf 12986944727638820388896) (lf 3342663)) (node (node (lf 53330676293649) (lf 1103469879702585366) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 7231979443291280621590) (lf 57729259986953) (lf 57729259986953)) (lf 66527500755017) (lf 3408255)) (node (node (lf 11745468587) (lf 134702523875376) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 999900283486847014) (lf 6107603027) (lf 6107603027)) (lf 991351) (lf 1572928)))) (node (node (node (node (lf 872488965) (lf 123159530176596) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 1103496271069052996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530437) (lf 855780693203468336) (lf 119311307530437) (lf 119311307530437)) (lf 136905775325369)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 122058139484168) (lf 12953526455) (lf 12953526455)) (lf 6241869909) (lf 3178785)) (node (node (lf 119857237680274) (lf 134701180551176) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624729795) (lf 855785093665898508) (lf 13624729795) (lf 13624729795)) (lf 1892579) (lf 3440987)) (node (node (lf 123708011454609) (lf 1103486372645683226) (lf 123708011454609) (lf 123708011454609)) (node (lf 118761216090308) (lf 7453277323980437848090) (lf 118761216090308) (lf 118761216090308)) (lf 1648378493358686254) (lf 8412535038512355262492))) (node (node (node (lf 882795696851353733) (lf 136354877866086) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819243183) (lf 134705073422430) (lf 12819243183) (lf 12819243183)) (node (lf 6376022039) (lf 972886383511928902) (lf 6376022039) (lf 6376022039)) (lf 1720444884563509310)) (node (node (lf 5704425491) (lf 139651399532616) (lf 5704425491) (lf 5704425491)) (node (lf 4362592287) (lf 999913472794427400) (lf 4362592287) (lf 4362592287)) (lf 8523620447) (lf 3211569)) (node (node (lf 8117414157133615939724) (lf 1103469879031496716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276696404162) (lf 7674539170375017906196) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13134550210374361710628) (lf 3260783)) (node (node (lf 1351717) (lf 1103496268653133856) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 792721502327144480) (lf 7449731143) (lf 7449731143)) (lf 17114718415) (lf 139648446742556))) (node (node (node (lf 385041) (lf 8486457131592242069548) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 936831191234035720) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 8191327250706466537534) (lf 66526426865737) (lf 66526426865737)) (lf 3293443)) (node (node (lf 10671546515) (lf 125358956118106) (lf 10671546515) (lf 10671546515)) (node (lf 864796144030826654) (lf 7674512144379207122956) (lf 864796144030826654) (lf 864796144030826654)) (lf 9371954918371161129118) (lf 3309887)) (node (node (lf 12819112095) (lf 1103475377126588436) (lf 12819112095) (lf 12819112095)) (node (lf 126457663258823) (lf 7010456384819777716246) (lf 126457663258823) (lf 126457663258823)) (lf 135805726941383) (lf 3539321)) (node (node (lf 1324114369164140578) (lf 134702523793446) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12396644407632502259728) (lf 855774096133701668) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023635) (lf 126455380754476))) (node (node (node (lf 3288473613) (lf 139650191573046) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 999889283538255880) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625001034) (lf 999907975907491910) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383)) (node (node (lf 118757994446996) (lf 9150611997831264501844) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115557171377) (lf 828750301761896460) (lf 106115557171377) (lf 106115557171377)) (lf 123710025113761) (lf 3342667)) (node (node (lf 10625756967207516209168) (lf 1103478675795738646) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57730333745221) (lf 855766399552307222) (lf 57730333745221) (lf 57730333745221)) (lf 13282196222757368004680) (lf 94568469331996)) (node (node (lf 26941055131685) (lf 1103503966308384816) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 8191246172719034187814) (lf 14698586323) (lf 14698586323)) (lf 8523800631) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p25282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18aa3b5c76f0c551d9e3b3862a8e9f1db431547498ed618aa2e9c74f0ba5197e3a485d2801b197c00646598cb2003232bc6570019194e329800c9b17020c6c54d33814634ca6f9c6090c41151e2f68546885317bc214454b8bda152a2a4c5ed0a9110be2f7842e885717bc21544278bde109a216c5ef0859188e2f586228c4b17ac3124df18c1233a2661c31f198537be1268d549b17362c0204ded8a46006a09dc2b1043504e609d8631027137ae115808905da09426c1c15104ea360a6f4c4fd1adf058427046bb8b52194234dc6bb0d351b7e6a387230dbd1bfe37086fe8d2f1d8434b46b3801a35bc3594de7813e03726f2c017068d378e0b38dd087b713c41ed4de18152006a6efc15d00ed377600c83469bb706b40e84dd981c202e26ebc06b00de138a341c3c70b8d01a634180689bab02646e9c3c500ed374604c868f878e01da340c0690d021d443478dad01b9373e377866a9af335e40be4dcd862a0e92330c66100d134761178d1c8dfb1d8c37e4dcb847601da33fc0690cfe1d843358045000607526e4c26100ed371e11e80769b8b09d40034dc38a4e073a6e0c01f009d36fe33786b89b7b02141db8da89b770ebc18a8db986e20d4a6dbc085077a154c6d44db58126088a6d9c66f00891a1e34380689b630bac1324daf857605e26d6c27303d132d62778cb49b5719bc3824da986ee196a6d3c67f00d107560ea81dc8e971da43a585d29b4b13941ef4da3804601026d0c25f0611367e33786c09b3b020c11480069b3700946ccc3830085365e17682549b2b13bc1ef4d278c72168a003cd470e461acc0ed80070006349a6a3c6730d26351a330c66103c1364e0d7821e8def1b8437b4d91835e072a65ac06907be32d433f4d8f8482170a6c6cd7105e5362e6a981789a6b06b469a4d8980f6012c6c3c0431b0b19bc33d4d83814603726c0c49d07f212e42404d7f8972243a6bec2c105dd1b663b486d89af7020c0a4817901ba35e66a086a28d771d0435d4d77878a35d618b83589ae7024410c82649ae31d5c3734d6f8e46197a6b6c23d03d135ae30c8d698c561d543b487669a2f01a468b80428ccb19943874d67847a344a393c72709e935962f986189ac71ddc38ec7690e3935862cb85c48eaf1d643ab46858d0a01a26afc3e90a1d340e38c872b0ef51c2e3b4870a8daf0bbc68186d69abb17f425f863e9ab705941744d5985960ab23b9c7750ee634326abc2ad0dae1dd43a986189aab0f2403b46af8ea21aba6a9c6a30cdf1d443374d5185d609526a7c26d19ea0ab26a6c7750dad34fe03982e89a4309b435fcd0b0c3119e635f86788d6f1adc35fc6bf04a534663b1867899473464129472d8ba618ac65187488cd319a431f46f58ba6348439646ab835235240fa86ad0ec61ada330cd3f0d5d195635586b30caa198433586f51a791bc634080688cb701a433f86810caa196c33586f11a7b34f40224d4b8ea21bc26a4c1a903b9351e020800101b9351602582510cf21afe3b186be9a870f0c03b465d8cba01a26a0c7510d1d34fe3a886808cbb197434146c38cc21b0a69ec00506a51a2e3b0868a9a77008c0418d39808234de0348d179a2e19aa69ac24904fe07a2348c7410d35197632e869101b9348e69186aa9a67053c06e4d318ec21aaa34cc7630d311bbe3b086ee85fb0bf41724d2f8d3e05ea696c2e9047e0c32695c06b04c934a634887410d61349e06e80411a4b1a2c691c7610cd51a2635087630d1134863ba87489a3f198435941d58d6601a43308684839b073400881d49a3b06a40ed4d1b84a2346603486bd1a2f1d8433f4d1580d601b41744d13835a07a2688c31706b9326e00987658032072a334c7730cd21d9431542e38be6326a170c2e300e20b8236ac5af0c99199e33386d499eb33d436b4d0f836e06e42f446218bd611ac31046658cca1d72686c5f30c7d33b667686d69a171d54363c7690d8d198e3ab86630dce0bba684c0970341341e1eb85c69a0b06cc00d4d038cd21b8a680c1af006a073a67fc5ff0c7d33f637186cf8eea1b3a67dc47519d133e60ba82f08d931b2417886630dcd33de3b98cf58eea1b12679c26f198b18ac66286c899e30f5c2e1474d8e9a174a386c7590e1933be303864c99db1dd43a94ceb812a0992674c5eb0c41339e33186d304f1339622487090e271dd43894ce38eb21b22670c26304b601da66fc2b30c65337612281fa99b713cc393c7570eb21c9a2a2c5ed0a8933662ff82c504ed335e2298cd587ea1052669c00f002e0d02668c1af042607ea659c31f1965333e6678abd06de2ae2667c36d15820dcc55b4ccd80d601bc26d4ccb856218ca1b6c38506da2aea664c6f3198f1d0434847318c561cc4662c7590ed506ce0d881b30bd1330e1e583589983181c26c4cbf8c4218241b04cbd8b86172c1208cbb87aa01da65cc16109b532de00b80d68c4f17ac3134cb58ec21c02659c3cb075532c62818632995f13e43194cad863232a2655c3c5071e137618b835a89b3137403984d899530f0c1d54ca78c560bbc3b387690dc9329615a863299471dd43b24ca1836a07ea64fc7550e5f1da43974c9d8ac632321f1c3e307d601da64dc619193318f464bc753192b1dd43b94c93816e046a648c5f90c35100e20084030035323e15d82aa991b06d412181f09917127425c83f908fd) (q (ReplayFast.packedGroup 6 0x1632199c3330676006a6f2c00f1bc93c8616282f09e3f11a4754462588de189236ac60d0da938860a38e209e3b182431145d38ba61c3c20a4f1b8b2e18f25a2c5a70b892ce65a28b39024e2b5278cc7550d8e09ba78bc6cd0ebe186a78ac7330d953c4e39186849e230b2c1714cc5998a09b2787c7551e171b1c1364f07882e09bc737c6cd0e212e3673382208e9f1d3c399853a96af0edc7374b0184f23c2c30c4af396022bca5a3cb5702522ca2580cf07168e04a45804af395e62e32786c2791e17199c3af4f09974a2f140938b289b0b007c0218d851b812cee0c7830695ef04ac0928af68ed71dac20a4af3967604ac5794f07824a049c56b4ba182522c1a5aacba1163e04a45aa4f05848606d40f54f0387063c0629b88089dff366c77ecd2501b93bee11e8ef6837706ec0de85e89df3089c3424ef7835a07aa77acd97056a015a329c1a50ca53bce04a830304c93bc61dc872a9ddf08d40ac86f09ddb01fc0448a489dd7059408c4ee98bf618f2773c0951dcb057c03b4ee3812a058403b4ee187a60d7a76fc23b1dbd370e0fe8dc29dbf083476ec1af03f51dce3b98752993f327c30c4edb8bf2185a6b1cd69192112066b184809db30eac2c9471b8e3619d2047c097011e2b7a76bc23f04c936ae6d583dc9dab091403b4ed3813e028c5644ed1807a006a767c6110bd13b361df854f06a53b2e0b180af01cd0d261e583489d93059412282de9d8f024402c4ec599c61b9a761c5130a793b061fa8451082d3afe25f8d5d09ea3af6394877a8e1b1c343bc4ebb895e18ca75cc4af084d3ade30586229d6b0ffc2134eb3848e33421a4c31f06b50cfe19f801306913ac618c83409d5f1c44366826c8ed71c3c3b54ead82e21422755c49d09e93aa625583ff08511746385872f0a76174420a4ea787fe10b2752c0950a0e058465e4ea3858a09e218dc5e30a8e151401e831b06813a8636d8ce304dd3a7e22a8e99082d3a7628c858a9d370cdc2a24e998e1e3a5e3ae861a9d2b17cc30d4e93848a0b92748c7550c353a3e06a842c9d1b147428d801a9b9309646e441858b6e16d403b818507de142a745c5b700ed06566b882f0830b06540c280769d1303442144e878a32151a742cd690c2d3a0e12f85c69d0316a43264e7f9ad2186a73ec7570c3539ee1e383ef00ed356e1228d5a9cf3352c3784e7787761caa73ac08f00ed39ce00781ca9ce30c5c1c8835896c700dc02b4b5f96be053c7384b5f96c62d7c0ab8ba696c705540a8815916c538c604b8e309ce3054c0a88b7c9cdf0c541bb8dcf86a6373c0224c9387a2056c649848b032a136a736c161012e1a3a735c02700fa39a43a3868b0ced39a6095804a9ccf17b40e84d99804a02146cc4e658a3e162a731c4b1028539860b180af0231324e2458c929cbf153c2cf4e5d88e21432350c04b0d4205ea72dc5e90366006c28d81d29aaf0bb40a58d8a825f055413a80dc8103021411781a91aad013e054815b025e0462015c0810056013a08ec119023a02dc2484e598cd6011272bc03700b137b62928dec8abf0f1c27045598ab2157c2f44e55896618ca729c60f0c950c8e19183210bd139461bb8553008e348c0ee4d2984ea360c69481da86030c043194e4f878a0d6a726c55306a5392e1c9835e8e3f0e4c1ac447f8e821c7c23f4e4987ee11fa723c4b902f539160d28da31a46076a721c16900ed390617f86329c7f0e1c02186750e0e0f7a71ec03300b138ee2df864a9c730be416f4e378a32151271ac5a90b1d150628985409c6701d41f84e3189fe0682717c16d05bd38ae04880351c5538b611f816d1ba138ae10c8058997705b465d46a9834e07d435481c49c5316ac03b4e27814e039a712c03d068137be0b48dee809b05ec02686a19a321a82711cd450689388600f81271b15387e1e883609c3b08a42a8859e9977093465d4e1b87a20d7a70cc5190b21385e6a9817a9c2b0c5c1e883589c270f141ac4e1189e205ea707c3c507e1383618b83409c1700641a14e098bd618ca697c72b1a5d381e04686b69c0b0c5c1b04d578402007c6ab4e038d860952700c03500ad13761e984dc9bff197c3624dfd86220d4a6fdc3c506c137e609b80569bef0fa42e54df584021ada6f3c24d1b7f0f4c03b4db98c9213826dbc649049a0b9a35bc2270d6d369e04980569b3b0bac16f4d97812601626cac3170689355e0fa8dbf00811ae611386b89a8b0c7418d85e89a770104693cd251a6532fe1da83dc996f1b3c3624775844e07fc35cc1a70d6f1adc0fa46a98d521ae23b8c07f0052081c6a2476f812e0fc233cc67900950a6e68e86b1198e34ca149c2930bc20a6a3b6c3c11a4d1da62fc8d568ecf00ec65b4763845236da3b0c1491a751d661d98d948ea308ac6cb474d8bd632fa3a3c1491bcd1d160a48d9c8e870ec46dc46ab845e1aaa1b6c38706d91d063ac874c8e2f1d6438b46d38eb21b4a39dc7690ecd19663a886588d531d44354472b8ec2369a329c7610ca51bee3b0873a8dd71d8437d46e98dd61ba236ec6eb0db91b3637586cc8e531cac39447198e561c62387c72b0e1d1be63a386f88e671d1c399465f8eea197a370c6e10e891ce637087388e371b8438d47078dc21c1a391c7230e851cde39187368e431d0439046a58e821a9232bc7630cad1bb63b186ec8d4f1d8c353462b8ee2) (ReplayFast.packedGroup 6 0x408e31d902309e514ae295872c9e5b06447964e918e963a4246ec49f09462372364c1750d91412e2ea85d70acd41262218ae2a08f0fa472e4d8f897e18ea301c6030cbd31de6c785ca8e331ca438c870f0bfa31da334c4bf0cd131de1fa84bf18ed3c1e1fa8f069d6f0a8c75b50459e1e3242821cf0f0c354106303864aa07f165c2e1501f8bea407a81ec3d70b2e171a81dc5972073093c2e45037838609b281acf630ad617246678d66864f00640098326a0670264132503187d2170a683c24f1a0d40be2ec84929f130f3c03b4327864e0c647c4502d88ba030c78b502ba0561ecc25288d2a057128c25387b6a053093c2e25027849e086a812c3c30a0d3c5e2e78f168d930b1436450238b2e33c27f8c0c30b9e3fc2810c1bf04d93fa61e18fe8a03f15cc30c501d8c1e193a80dc45d11c92436228890c91f3116447c47318e6214f280cc57710713fc67f8861aa02f3af42794de1884e10a418c8de09cfb17cc73e501585763f82809c2c51fc10abe08482ae9ee717dc7b9501182ca0b92807c0bb04dd36366c6861aa01b17fc162863ca017060403b50099b92171a803c0c31a1533d667a82aaa00b0b046b28ced0555342e1378d0b1ac9400e3068570a0030c9c18c85449fff06f40d785469fbf3f7c3bc4ffd9bfe09ba7fdccf70c793fe6787861c8d931b241374ff78eaa18727fac6090acd3fce0c382a5060d3fc62b7875498ef1054224836509e50db663b836c9fdf0bcc6b886189d3f0fd474f4fed802607427f5c5d50c653fa61e785c69fcf1dcc30d4fe581863b0274fc0c30bee3a7a7f1cf1919213f860ca8c909fbf1d5c6b24fdd92de259431c89729fb7056c03b4fd98e761d546b24d4f8582353a7ebc41d1fab39bc1384fd382b606827e8c9c5147e13bc51c4fcf811a328a7e6c5f31cfd35a66b4861c9f970a9c5054f7388b239fa70bc0831c2d1a8603e86a087b7021c1ed4f318ae63cc2026c07d00993dbe041817a9cbf0efc72f4d29846a34a279dc0951e753d9e1eb8f6e9dcf0ddc7b34c679ee6319a734c23f1dcd009e0138e688eb3022c3ac475181121d427dac3b71b99362600f8d88836f06dc7da4fa982ce3ea27c6c1671f193bb60428eec9f930b1467f4db782da36da760c4a31d813bd60498ef49c6305847184dc180f63702245c167091533461228cd09943090c6504fc78aae19527e2cdb30eb13f0e12380769f830f447384fbf87fe3ef6068842c9f77119428342d585aa3cfa7dcc23d03dd3ede00a800f03a13ed613d81ec9e770c0c0d04d259a4a010a6abc0211aad37ae049805a9b9f07fc6f546559b9e195226fc3d502da192426f4ba183523cea5c9c03901ad1ed624f84a70f692d1e5a38ba495f32be45d08b929f6712bc2144f6f86e23192667c6110a2e159a63bcc77199d0db663b8ac106da2b1263bcf6f18ed3ec61968804891702dc24543db870e0f6a7d7c63103f208827d6c3ff09253eae018837b0a6e0cba729c2e51ca60b7a7d4c3cd091a137a3bfc77f03861e327d3c4b119493e96010808500813e8e433845110c93e860d681f09f3f08f40f54f318bea144c79886189e97155c7a54f9d845234e27cdc66b00813e6624f83f708293e5e31d8c970c350136013804c9e9f06947a74f958cc618727c9cd1f03b93e462d3856a9f1f083c1324f8d891a046a7c5c5010c653e260e585489f0f17bc2f584769efb168c17c8f7c95f304ac0928af89f0b177c6744c698bbe179c14e4c6598ca0df41c18c7898cb31941c48c689f07055478a4f818706286a74bc5f708921c6474b4f7f8352195a7bec63505cd0136095804c9ecf0dbc7b34f7b84ea1d1270bce1700813de62fb861a9eef0dcc1bf8aac98cf3ddc633838b18d13dde1c0838318f93dd67b98a2b0702286a7b9c36b06ee0dd46394f71835207527b7c37506ee0dc46424d49845e35227b6c7731ac90d9e55d836715691afe35f826e9e2f3c5c1374f6b9c2e368a63bcc77070e0e2463e4c7798ee0e2c63c4f698eaa1c2c20e46658cca185a7b3c369155d3d9631a84e09ec7145c2a34f618dfa1ab27afc5130a753c5611a8dc48adf1b1c138456b8ade17742b54b8f86ea310a581c21703952bd657a8b8f02522c0a57ac12b024a2bd2686c68b01b929962f6863294b317cc31d4a5785823432524cf190c39291e5238a591486049c52b4a47948e29240948a64948f04ac0928a469b9f002c0018dce99130ac412f830c8543182c150862283b3368c33581d90e55320678a826c98ff367c1294c0985720a72603c60719d12ffe63f8c0717fe153c6044c7f991231fc2a88c809913154c2ab8c889ebb0b1467f8f5b85de3d66374877c9eaf18cc25983409eab08341324f53895a18ca7a8c5170ad92e363178b8c8b13161c2c485669e9f08a40ea46558caa07727a6c1a51e9708dc0ee4f498966109a6d9cdb30e093d1e0098019080610aa7a2c5bb1e87147c2b34f4186320eaa79fc60f0c99122e24581209e7b12346594f3b845e078a79cc0b301cd3cde35a86e10b3d3c4e789859e9e6b065430e4f338d8a1b3432f875f0a56185a798c7550e5e14ea797c5af0c1a192a6fdc39b1bf60e7a2e7c5cf1e0d3cb6258850a9e57183c16a864e9e53057c76a4f278be6185a71ece3d02793ace28c8e191d66162a792c5170a893ac62a38545007a3ac2791c51903ee))) (q (ReplayFast.packedGroup 6 0xc9e19e83269817302c28c8549210e30e687c8c389817421c61e833d0a32302a193c3271d0d30f643287f698733efc87a4c0b8a8e36442c68597058222ca5ebc1f305552f5646c84a311d12c5e6388c4a961330ac61c86391879081e1038c0b1636080c5eb4207961207fc1038b1696132c241008bd4a20b0b041564c75894613da638cc710c7231d2881c577108142ee08a90baa16f01d485b5101847609042c650ff8a323d8c2d390fd9dbe163287dc23b03f543e62599086a12301ac84850e18a3243842a350f780e234aa843d0871d0d0c9e6c88326a1eb0c9c6c890b98a3243c285bc06f04c921962f682b321720acc2f68e55056617b44328632a12b17940d8909490cb063c43290b70566097c10f8309048a322414f82e900d63262843c519210d43ce0b28120a16f3a1c85b80cf0396006428e83410a8942de2568e8710ca04e4739812102c642da739c0151ce518f62f98e950ea632546b0863ca1e300f42a250ef8632006a876c3191fd20eaa875c07b1e290c9e28c858d0b2216ac19383aaa1d3097c11150dd856629927d1c3250755311628c8fa2852b0a54079829c90cb43744328c45006a072c28e8544a1cf0a74153474597a22b146138b850e8a3012872c111027a057405c4ea38bfe3a8a447c2bb111d438e16082f0a1c33a742c881af21a52f165fc8c1d154e2f143a28b7aa1bb17b415a90b900a6219486e854a98930da455c4c4590ca152a618cc31188a18e46244cb784da32dc75150df8226124a86ec21919313c362f98f0d1d29436e071816e90db18447cb85e88e1b0b04436441d8e1a1072482cfd7120943663f982bb1005435e16582c10fc9229e16088a6a1ab0a64763c0b30bd1219601b88651d8e219485e85caa1a716442d681faa1a311a42874f9784ce3e5a85ec0371b2d42661558ced0c393e8e85e858c9f2f09a400d486590ca086402982b50bda42e464ccc990b953da612581ea99330fc41e485c4916717cc64c46418c7619042fd82c111653d5e2f98f9690db0b2c43648f7897e23da641c3410a36151a432c037056a17b42a3851b1ead01462d590bd03f207dc28c80510a8e3b7c10a85450666219403b83ed2131219608880c9030204e2028c5ed056a42e42d590bd03f207cc2cb851900a23824743849b096606fc76f82150a8a0c6c2e5832b19a60fc40358097024204e405d8eb704d617a42f88c831ed209c443290d11f4521961388fd721a22192641cc83100543463628c95059618f27b4cf690ade1dda7b4c2c10c79320e13886c51a9a323c43f40518bda0ad472a85ed056a42e42d585a7217a161c28c81fd0a8a151c10a84771182237401e8341062e0c3c76f81bf19a60cac0f9812300a2320c2e583f100d6025c090813901763da485f88a09ed317cc7b44c839086231c7578f99105d01465998c2718fa01446414f698c363da446350cf81c603fa866c18102dd432e2f38294a1930b0415548f7898a23da863c26b1a8943161658864a1871b4c3bc500b89623822055c0ab015a17a20c6c18d201543060af82e48cef059c2704141827e03dc0a04051876e01fc1d1867700a142fe13682c119e942f615a85190bda16441e7854506323d4c1d54cf799ee403285dc407092542e625886329fbf3f7c52c50b788ee03fa85ac4b11995213e22a845b109d41be0e1906ea16701b403582e690ef127c43b50b1847e0b9a857c2c505dd42b62388d5ea1571de48064dff87f237fa681c5fd1a0618ea7f3cf590c79061625881850c95320625188d48a7b320429e4f338bf23cca681cd03089539f62f98fe69abb357473e87789bff070c6ff50a98bfe1d02853c08d07b942962d78f2f0b8a1bae71685c28cef1bac33b4f338cbe174c799875304da14dc30b50a38ae620ca748c5f91d2139be3aa8f78883739bc20d44818bfa0fe426284810c7d37fe3028dff04d942860e187e2a13f18143a04b3b854a2cea84ecfc919ef33dc136509b81a211bc2144ec59d8a09ba84cc18d0135425e1918360a12b151401e81caa12711d46034c999932186a848c07307e1423e306864ca047325478d47258e4a1ddc2fe84bf2045423623a906aa1170ccc2a250898a8e421e2a2803d0ecb1d941a050858546188a828c06f09c1335e39d87770c7519962fb866519ad237646e9050a107041c09c4ecf99b6186a47dc01100320d02465c5ed0a2e3b3a463c8230aee201a460c8c108a2116446348c19182115446548c191f6116c46048cb88a6232a463c457118d2f0e2f985f90bea2232275c4eb18b613c45e344eb89da13ac5e14c59978a31642778c5ea10308d4722507f8c7633dc1375017897e116480b8a58a0fb12cc068846d085d41ee227842ea01f0fcc80750798bbe107c6744f5b9eb618f283bc4c514b141d62b6856907a60d62839d00d058a3d6a807d00f085941c60df8d20a0df3c3c6b2506d88de41ae1528626a0d3165483447db83861f6a834c1c319893ef62598fbc9ac7358c44550679136127444c50658af21fd23ecc1c30fb13fbe0ba8feea0c712ac1ff84271d520c6401d8342a0c317cc2fa88f2a0bf330c2b5505d88da10a282dc8e5094a1ee282cc89b094a1e8a82bc8eb094a1efa82ac1751e41414e25583ff007a00e42165051a0a22342331c6630c31414624e88d2a09f165439d47d183861f42826c49f11bd) (q (ReplayFast.packedGroup 6 0x382433b8a8aa393438419f4a8b94d647142c38a8b09c205b41548aa2a38f3ac419f51c5892e13842ef85e300d6188c2c882a51f1d2c0e2e585eb18ca2c0c3198e2388422eb419f8c4d9d0e304e76f8e18975b120c8b94b038b8616ac1c48c6519de18c42398b03083e138426c816d02ce313424b8bad0b0e0aa46094b03867e3a1c01e88fb0b962c0c74341b79df63a1c0db81f1002200641a241b78bd6182c31181eb036e004471148d7894e235a8e1c4b1032242b28e0c6e91af946fe1fa8455082d2cf66488ced191d2be657c8b3c88cb11946af4b4996923f228dec2310cb945f60f485688e7317842f285668b03007c2c0917d0e7219d28ddc3e908e20e728dcc37718c92cde03d8d8495f704a457d4af595ea2cda8dbc7390d6946d6566853715b146ce27084a9092d3f9e048805688c70b047f390e2817b02f4137417f88c605fa8d8c93514720dc451750e7891a32e26cfcd9f04a90c0e04a85d50bb617ac73483031b8e439a8d7c1a504d9077e0d281dea35b17e469051ab854e283a3edc7db1061463e2f7881e8deb16548c7453b8dea14ea0cac5f90329465e1f791969b2b17b42f78d94a35301cc1e38cbca34f063403b8167230546963168ea4a347441c2e14ea587d237dc7528d5ea343030c3c5519f81861e128cec3ed0b95466e316919987d6465e0cd850ea32b184414e51938a3e1632677c5a90b8633bc2e25191a2b23ee42e250278576323c17781f3204d39562f782b51ca9463e0e1853c8ae317a42b88d0f231d382e0088e0aa31f092414481e8a20f0f54883518d87aa0f34732518b8c1a16e42b4477185da08ac3b8425184a2368a820c5ef095618ca677d0411c5a33ba8c4c4bb14b1461e351817aa30300ec2134ce587ea3392625c2cb05552e2e28f8c4a95e346045c58af0a30b169c73251838c5e18b409e518182562bc2577c12b024a2bba8bfc23503c1432e2ef90ca916b154c73c486b916a0b2c4354fc7877e3f1a8bec07b00893d661e2835e8daf323c15d86d6969b43e43274b499eb23c825a1c46719d12d065a08995025624f25a0c129024a24fa59bcb3715b52bfe57f8ace967b2b845a0812716992cde5a4812716792bfe59b812716852bc657f812515e12e2e0948b8a8fc320ec0e187e0951f008c0214a8d951a2a2c1b98a8ea2f707bc0f582851a1d45de28c9176a2f3028c0875177a20237428bac2b3027d06ee0dd81faa2e70f347a0471b83763372128cd9f04a1118e6a9804080fb01f48b6871b08c545c62a98654a2df0e3c6bb516d803e010a8b5c4af08d2041428480ff08520a7c0b58f38a1a312bc8685167801e459a8b4c6c30ea1459e00b8342a18f2b5c564900b85522b426bcc019002e431a5bbc1491af203725b4c22704a92d9e5b48b7716fe2de45b385370aa620e2708c2b5201531660458e1089d713ac62c5165836a090c0f4516387960c7c1b051618aa23d3435a87390af939e673c8353001607528afc3c10b4945761fd8658a2b712a42668492a2b3092c0f7502589964094248453d9a42173429e4f178186129c78b4eab89723aaa8abc3af07b9455601e907503ca072a6aec4591ab93eee25783e91f75454e25b8f5ca2a30f341d5514f8a3e15a27f4cfe90b56162a185c18705a60c2a8a6c3a9092136861588da0a29700f4877514988aa446c74a4cb78bfe32da8a3c15b02310bf60af82fca28b008405081250106450e08786990085450612180769c2b0e3c70a513f8142051c08741bd83f606f42c54f6f89da05347b742f785ee18ca89ec5190b1944ee2d485c4a27316a42c6513789563eb289ac4ad1c1144ce04280449a4b020c3a380211a4944c6091811885e7023417943fd813e0ff42254e8989663a22897c6d9055944b60848d80a0bb12cc068905ca25712b466f512987ea1122893c36b18dd44962598cdea2470acc08c5121a01a430c66c4e598d8e197c39d849b201d194e01186531cb1447e15d8276a23b097c2e2511b8eaa44663858cd4a22f158c7b4509b8966426a013c07d004d42ee25690ba9d6b12ac75a476d84721db27b5c0831ed544561be80250085444e2798ebd0c7d095e12e825700ed321e2548c86a22314841ac510f87de43e2886c0c304dd442e04b8d54a213067c87c4fb388d23eca0cac1950c313a2e2da8e8a89a3134471d510784823b8a87cc2d905ae01da643c4cd0a1531ee0ba84a509e91dce3b98f26973712ec67f4b618b1a32842b84a7194e22e945cd8f1516c131266338ab118922b12561cc8718f60ddc561451b8bbe178405c43358a360cd42a24c839906152a34cc6990cd943d62b085e89cc70acc0cb8e62a10712dc2844ffb82da0b92193c3c307e1014602884b3064d22de28e81c70a8d223e0ad8120864f0c9c15a8a6490cb223c45b4051864e0ad45328e3710ca12b41938051064e0d040e48e8680a30c640288e9c9f7f03440c884690a1204e424584289d5b0b047fd826c864f0c9c7df9086987312dc75682f0864f30e48418327089e0344754508391820c9a344c4690a11031e34480c69f7f30e472dc0d11e3d31c668580bb1e3d30e628c90f50a8d302e0ff82ee8a9305c48414327a10e14641938c390a910c9e6059087067a0c9c47a83ff0a3217b42a381bf1ce6425472d85f120850c9e19390869897169c2c64c3d83fe0aaa605cc0b1035) (ReplayFast.packedGroup 6 0x34cc4d041d38fca0e2c12c85c10eca0d8c13081d31aee289a0e9c5d50c9a01ec6ea81450bda17bc1dd88a90d0e1b8419f8e0f1442284c27d8a230eda18e40e948a9847235dc50947e58eca0d8c2f685ef067e28923b2c67d0bae097c0fe88a907020e0c51e8a390fca17041398a5101e603e407d876512e22714735882f12a129464548a4b8706283a522c3c10ec123160718dd4915322a449a48bf854e2492454c369125619f41b185d7125e1704441ccc30b1521c62eb882f842216323f2c5eb23551f4e00c801317191f460398d748f6317b42f7833f13091dc6663867107160d8c2f585ef03fa1ec43b882190d42273c5108023008211dc041818913711ec63468d191b811dc62f685ef067e251a3b2c91907062642359c0131c2519f633e837b06fa24d2350c0371b2919f61b185ed0bde0cfc5128389125119ee2f685ef067d190e11985a08a1b1824233c5a7229d111e7dc916517150d3646280c30f610bfe0c4850c805333bc2f5804b005232bc1ec4207a12a07320e9c83d0aea203a014c04b005233a467784fb07b106de05a8118805300a402583c7096e33bc2ee85f10c12182c1ec84191c3613fc27d8e7b0c4e05ac0b68167099e06dc2c685910b2e17048b983ab1d62006400b801303e23bd407f82a501ae38440e982ff1892081c3e942ff85fe1fd43f3880f05820d348068b670eee1de436c86d30876323c88f8aa301022c9a17fcc67151a3ddc53982a9155506de0258cef07b213ec31385dd08320fbc0db82ff1f1d06de0db804b19de0f642ee84191cf605ac27d84ff01fd107e44282bb115106de2e285970c12012c67783d909f6386c2f88029096e02ec0db82131d0e0cfc83f880f104e114c62441b7809633bc1ec80bb0b8a161c2cb860b0c12177420c8e7b099e17c425b841e80fb1f443fe4029809633bc03e8029036d01f61e38ce9168642445974029809633bc1ec846719de012c1ec85dd083239ec267816702da051427f84e50c12386c30585f10bbe18c425b85eb084e32b42c585910b2e17040148ccb21c2382c8694029991a07cc3188427195a10a401d8ef50c4e03ac05d840b0c2a111c0fe82131d0e0d0c1878643005201f454a8a7d14e62aac52a81270ee101f633d8c27184a2efc58e837500f900a601480230cf61a8433e8e168d432bf45de8bb521d62d9233ec083008219ac377867d024e2c645748f15161519f65ce8b9f172e29c41ba83b71c9919ee0118eed1b4619cc3618253045608a45db8b990cf62c3a014c67d1dda1d9401487e50d661a823f2ca7914b610ec53b476594a2291421d8a528d67049c5338a6b14da154c1db8f4e8cfb292c53a8a69005219ee09386a08c87190c3f990bf0fc9190e32186c504e1190e64a8d4d0c86323c40146438596190a223c631084e10a405d8cad083f438483f88410fe620f4289882f1bfe1f8a20cd1010b5a17121ecc3c7212213820dbc5eb0c6641042578cc0809706dc31382a5036e33a42f8804b0b86165c2e5824f096e33bc44888bf069b18ec8e0877c836f06dc71b804b0b86169c2cb84b708de33bc45f8eb7117a17ec31d87791176144c45c83f5213e21c20dbc5c30b56172c67781b702ce2cbc6e4834d1f5247221a6c1b702ce170c2d58cef1c46138a0dbc5c30b5631dc2e58cef08e611bc270806b02da2a2c0db86311fe60cfc7438f551c3106de2e18cef239611bc54584730b5631dc2e591c51c11012e2e185a71c360db423785c30b4e386c1ec804b083e0dbc1bb836d036e187c54d41b78b86169c70d83d919de19ec0b6804b083e0ddc1b78aa50b9631dc1b68baf02ce29bc0db8a830aa609d41a684470882028c195844f0b2e12dc842888d110608d431d87770d8e1c2c8d78419018a1acc0f1467b98ee170c2d585a71c360db45d7807719de2f32025c67b0b86169c70d83d900960ddc1b78a5e809719ec2e185a71c360f64025837114c519ee2e185a71c360db45d785ab18ee33bc0b58bcd00ed107e2e185ab0b96169c70d83d906da2ebc025837119de107c5558cbb02da1d9220fc5c30b4e386c1ec804b06e22ebc2e5836d18ee19ec13a8a87083e2a8233dc5c30b4e386c1ec804b06e22a842e585c30b4e386c1ec836d0b5631dc5d78ee300960dc453e814901160ec420f8a87046a0d3c330404b8b8616ac63b85cb0b4e2ebc7718ac1179e020c6008cbd197605140b5816718ba2e0c5d8867d1a66331c338804b166200dc5818d731b462f9a025c0a30106007c093867b009607f46d88d7a8cfb09cc13a9191180519ee33d867d1a821a946d78d329803172c2e185a71c360db42d58baf19de01ac3b2c2610ec92f366eb8e2309c12ebe2e185a71c360f64773867718de0dac560467786e20d9455a43d98cee170c2d585cb06da2aec6328cef07b237243b2cb2f0eca00f4743833e965f119c2704765867e1d9474343d98cee31e455d808718ca0db42e185a718ee172c0b5816d02c2059c5c08c53175e310c20f8c01046a09d41ec8e45007a2f9220fc5eb036e107c8bd43d9810e05146298bcd014608d413a8c151b0619745978d4107b2049c8c34c1598a601ac58190f704220aa460a4b039b42016233bccef06da2c0c55b837b155a19dc8e5c47309b119de33b8e238b8616ac2e58467099e37248e48a8b8b06471a33bccef0b96170c63b85ab1c46)))) (q (q (ReplayFast.packedGroup 6 0x25e2015c1fd04be09644178a5b004a009c316862f0bde00ac4a5894106fa08343e980430cea1c1c3ac894f12a60f548ab8949075611e4246893d027e051c8a28b931271254e65f89528057009c0fe81d3004a00ac51b89d4805700942f780431b1219b4091812b1a322e4c015896c94b700944d689bf1ae60df449f8a379b0e00aa417c5d70b8220bc52d89ac905f074c2e085d70baa096451b85690ace0f146e48a690726175c4178a6b035a359c7338039219d29ae31781fd13ae08844a091651b12049c4cb80e31bc625e421c89d894d3175c4414a378b82175c51b8f050b19298e1f0880a946f17042eb8a3714b708342c64a3793b627744e38551103127864ee89d1138e08dc7e343458bda17bc0088ddc806308dc33f40278bda17ac130825f001e3edc0188027014e02a41a282a701ea032413989e112f2265c4d68d330106331c33881d322da015c4a049e18bda17bc6f280310046097c2f58345054e09cc01380c901ea02a4053800f04c2295451b89e094ab020c03d8057127d28de12f85eb068a0a9c139802701f203d405480a7006218b452a8a371abe1ec251bc5ed1e0628da52ac25f0bd60d141538273004e03e405480a70062269c0e9898d1a4e2a3a51bc381151e19ac34589ab932234cc4d549e1934234ec4c24345804e00c40078261068a020c03d89b51bf2250a1a2c027014e00c412f82610bda3edc4e5802313c2372451b83ad002e003c2f585ef020629545048a69068a280c531837d14d528de1d680c901ee0684505889389ca0f9c4498a0893c301cc01380a7015226742f68fb71396005412c865302da28340188259002a009c05385ed1f6e272c054899d0ca639a44da80831302027400b8a630ce2264c2218127140a250c1b082111715264e0a786910d4a391c0874653930217542ed8297140207a44ef81a51a51009e01885ed1f6e02742ed85eb0bb2097c329814501be02e40ad80fd054e09cc013895b12f226b401080dd1317020c4b1ccc70ce2074c021402784b2005432985db0bb2037c05c81650baa097c2f5803102b603f4153829d03d615341398167013a008c01385c103a6258c335804692c7051434586fb01ba264c4c1876d131d009e32985db0bb2037c05c825f0bd600c40ad80fd054e09cc0b3814513c2027431685ef14be142c23b8363004e010c77e898a8f13445c2e140278ca6176c2ec80df017200c40ad81670c5e18b4872826106c6009a329c9e10ca600c42f68fb70bd617bc51b80e101e203cc05789b5230626744e58963024a051c3c687891ed61e443c083f50c0a128c73f85311e6528de2f68fb7006227846e48a5514be0eb400b800f146e27544ad802114b60eb42f685eb0bde0d144e7837d14d6445251bc03113c2372452a8a5f075a17ac2f78023146e29a40e9804314d719d43838da508ed29a60188023075a296e1b18dab008528de4f08dc914aa09844c58a671452110c52d8a3694cf0f4c2e14a6383a62a3a52fc087010626fc07d8a0894ab17ac2f783e507ce11da4f0c653006217b47db809d04be275c01189e104e60384080898d13d228c606e8cc70ce2281e0e9804693d309cc031805d02aa391450b827f13c527862f58fca8ca7113c018826104b2194c46680770bb6176406f80b911f3056c07f48cd8bd617bc1f283e71181194e22785ed1f6e18b43d884e50a1e141c77183d1079a0eb432980ef117e256c4b68023112522fe0108893145210ec4c54893810e38fa329c44f0bda3edc04e8015020203840f48a091396281450389df010e0e1c18a86528f6317ac31b918f08aa20d231bc5eb0bde114422c88248af70f4c1b043e187c215442a98a3087c327a42a789e08063097c130800f0bda3edc04e8017002a17bc12c891f09e209cc0708919006224bc2e081d3126a24dc1f0891d029203743498d1f0e6e18dc1f48347125214dc2bd81eb124215447a6457b926a17b42eb85d50bde15342b3857b072624c433ed01b11f118de00781d3126a17b47db891f002e17bc1a28f0112510f862e08937126a13c42f68fb7123e003c00b85d50bd617bc12781711cda24cc32583e1068a24a429b88cf11262334461863708aa36321f0c0e10baa176c1f28e69031a0a5c07a8a54806317bc2f68de507c20f5c12f84f101c2246413985ed1f6e247c04e81fd125200c449a85c30a6e441c499815701ba1a3468c86a7005624541088923034e07121f0c67d123a097c2788273013a1ec405380a91232246c0a780dd0d2a1c1c1f044f18bd622fa1f0c08b07c213c449880f912491ec61eb825f04c2296c48b891d12661d643828d41124a17ac153827301c21d1c48c40278bda3edc01380230f61009e043800f03fa297c021866d0cea34643838a631386009c02b894e94c70ecc1ee4a5f810e25647e2896e94b7176c2ec8cbd02d6059c05c4a558bb61764528815d02b602e2528c1a1115311c48d247e58baa176c071829c8f6300844ad4765a33e201a0e9c76503a61ec45128a1b0fa30ddc49447b186c619ea3b8cf051df608820e9c76506c6175c2ea85eb04b2097c3b885c103a60a9c5018d95195600448be47718eca19f41b185ed0bde0cfc50f41d38bae1704417876506c6074c6bb892883a709cc3b283631aee330c4a38a1d03a61f9412c8dd5078a1d941b182611c8605943d887710fa2) (q (ReplayFast.packedGroup 6 0x22fc4c689e9142e28d404f8087237a27c2098c5d505fa1344734411b92be2554074914712ad03a61398d330d26347c154896504fe34744ae40578022097c07d803f042209843d889f100ae3cec7e9815f134e0aa450b4057842227c42eb82590262269c1548a1722720bf2008c03f01d20844130825904be27ac0088131032206044ce87b1141603c409f8981133a27ac2ea85db05be0b9413982990c6a34cc6e386931d160eb4391864314210046074802b0046098412c825f002203c46ef815d14160eb444981a0802317bc013803f01d204dc10889eb0056098412c825f0202046c28281a11fa6057c4ce86530022015a08dc9810202282452f811b03423f4c0af899d027f0aa4500411b89fa28341d9813f0cd6046a09fca0d02ae1cac2218231046628145008a1107a639a209bc13713ad046e2f685ef151e44541b1833f140503a64da8083005600fc10889eb034e008c130824f03fa010433686a7038a046c09180e9017604cc4ce82a9028e362c76282ee81d3008c4da8083008219d438380fd020a460c0b180e90bda17bc19f839506c628243ac8cbd1419046e5b180e9940614dc50740a1933625f44d880831a7500fe0158023004e098412f81d3007e0f5c04380430cd61a2c07489430bd60a9c08d82731272028407d80f3127e1d1c49d40a18c5a25343d8850f032217ac153827301de028449d8d331279046e31680f901ea2534076c50f0f6103a601f808703a60b22050ceeb02b63f4c050811a807f074c317802b037e088401385ef04c2096412f81fd007e03a407680d700762cdc2f685eb0bde252c4a389510a6e3c0c410883b0f1a0fa4253902d106103b6011862d0c5e048c09f8d89129624fc2e08083008619c435280ed128a052c0bd894309ca03e418140ed82ca378c72940e981ee03d4074821901da048c0c88d8906071ec44a642198baa176c14b91651302250c50089df00f609d484040ed82be3b540d083e7166e252a01fc1d3004e1754130825904be07f401f896d1272170403d8d8922da25cc091866b01da2564718864b12de0f0410c895702a61cac11c82fd12c908662ea8e310c963bac7e98fdd07d2203a076c123024e255c7758965029608e43958e77078225ac7c6896e807f074c31780270c5a17ac130825f03fa03b410c82a70606050c1a680e3219e1d94316862f02860d3413985c103a600ac01181bf0bae17541308395072600fc52a856700861dc433587e50d1605945a089ab07c21e3a1a6c5c103a618bc01581bf0442175c2ea826104b237542b38771069a0f946e5434d8bae17542b385ef14c60d345208a2f0aae279a181c25f0bd60a9c2e085d70baa18bc12c80fb01de0f746ea85670ee20c0c5318991147a10ec517430387ca0c0a1eec5c10c5a175c2ea862f0bb205840ad815f09261f943b8858b1966159a10cc9431b12048c09581290eca26d44ce815b14a103b64a58d89024604ac09489bf134a3bac0ad811b1fa62824050c62d0baa176c2f585d9054e03ec077829d204a371a015c1d301da021c050802b04b21a7410c8947222a19d438383dd075a0ecc771894e843302844a482188d3b03b40fe80871b0903b60e980ec859307f46c240ed8142086410685d7059203b44a542c983fa2cda10cc0a103fa250403d81d31b09028610c869d0e0602841b1837d0d42273a050c7030d3a1f4c10c802b04c209644178131026e265c4ad802101420f5c2e183d3220e010c73a8ddf1cd22764335814512f227341d9868b0e560b2406e482f8e061a743e982190422272401580270bde09644eb895b004220bc008895307a6441c88b8e7513b2271c0218145076608bc69b49538bae1632417c26100ad1c0e34e83d70fa6086401580270bde09844e883710e0620bc1cc89530eca256c4ebc03301ad1d962f7876492a708644e8825904c200ac3e9869d0e0620bc4e78311004a0dc410889c9026204dc4cb895b0142010c154866d139a3dfc0af82fd138e16d46e3482f86e208641a289d316c6048c0988137220e265c4ad89d90142008423e815322851c0e678869c868b00dc2f685ef06890e8e8ab87030dfa0e8a34ec2190422175c34e47d3843208442eb80870d3b2754076c5c10b1900ae12c825f0056020c03d89ad1ae624fa015c1d3005620bc2f685ef04b2097c07689d5143e35cc106803d0fa60d1a076c02b004e17bc0fe80ed0d3a25244dc89471b12048c0958b9312cd252610687d30bda17bc382c03d068d1a762f789ad139e25046c481230256256c26fc03b01ad03b601585ed0bde08644e7803701da0d1618c834681db00ac10c89cf006e08444e489ad004e18b42f685ef0bb209644e983af01da010c000802112b6035c0998123132e125c154833f068a0d1c0a389cd215a0c5c382869d0d0e043c119847d13ba137c4ec470593a21bdc3838dbb0eb215344ec81eb09be2782076c3af0cd619d437787070eb20f6c4ec89d71f820d144e88dbb13b615342a981eb138d00ae417825904be07f40128a5b005608644ea837d008619bc33a870501da455c4e940ed84322754108802704b21bdc383875913b20f34076894913b503b623c848d01da265a4a4c3ab1966006418789d1171607ac1d883530d2f154c4e340ed828e17bc02191450cd619c44ad86970d4a00cc06b812318b2043c4eb80a301da) (ReplayFast.packedGroup 6 0x1d962a98ae48e1b008c5ab470381ce2b1a380ccbb20911ace04380448d4f154c0ee46a386e2290a34ec1ff04a51a0e1418ad48ca7344c566463784fe2b522d9cd331591002e34381d50dfe002c1d2452d8aae0efc6a586af06a6002c7a5408d811a08dc1b88fc68a0b3cdc6a442e78aa208a470e859d078218d4571816d0a0a000c0d48ad1048a290c278804503c219cc13986c31aa20b9a282c551045207742788a4287c308a40ea8ca3034606a40fe8cdd15a100c62a8803085ef15340b083d10ac62b3c57282290b6639b403b8adf14860e241a282f715b90d161d7867e85ef2b9456f8a430712158c567854d02c224e41f08ad7068a2b1c17b827515b245fc6918d98868b15341a2827322fe13c669884458cd601221f0c16107a219240cd84e087bb01741a6c04914850bde49c8bad1e7a161c8638161049a192417b82e4868b039c79c80b10ab10c0e6e28ac68593086456a429b9e0a2b4214cc22d06de0ec472f86fb0e02429a14bcad5044303cc521837515c108660778acb028e3b2c56442119d420ab20f7c2b519b9077e15a80530285074e03b8e8b0d0638ea0e2c59510b5069e5788b38834321ac15d888c8303222c15d88b082f70b04165886882f30b04435413f8ac6456209bc70d10c904ce648888a82630b2c43340ed810605e202bc4ad21bd00fe0438db322ad009e044877480230044013891d00ae03ec0778931123210ec21c892b007e24ca02bc011124900fe0b083d11b91009e008825f004e09cc278402b86223b32013c1710022097c0fe802b01da015c278892f1232022c0a4802701fa245c13f8e6b013e249c48a8211124646f415483ad0766246c6e481671265009e12f801100ae2464076892f09e200fc01580270baa176c317826104b203e414b8133026e1dc40f5813100320eb41b0413783ca1e22099c5d50bb6015c12f801109e200fc07c8297123203b4497802704c224ac1d88131005618bc3b880ed023504c60a4808b0bde08444eb81331246048c48d80a31a6619746a082330d4624dc0bd8cbb09de24ca02bc03f0022015a076c02b0022175c2ea825904be170407681310ace07bc14189248263231427840ed83a6170401f802b002217b42ea85db04c2096412f81fd02620f141c980ed0c9a04fc09b8d9509e224d449b891f124e24a414b853701f2233c48b86390eca469c499413f9ae603a448c8915007239ac48b40ed8022097c076413787261aca076c0ed09e104c62e0803f005600442eb85d50bb618bc12c85671df61dc40f581ef034604c40768296826303e448c892b123e245c016809f0e8e1a3432b8311062a24a41a2892c81db09fc492403f81da00fa08dc5a70b8500fe0b8803f020503b601581710022009c31685eb04be0a9c141827f126203fc4938131023603b2098c5ef0422275c49181330552246a08dc0110b8205c4498862d0bae175431787710ace29a485687b081430f4c05040e98bda376a050d1170ac600641b0402b80222484008802b007e015e0798924807f00440b889310f6218b4287850907ce05ac6e4402b805600442ea85db0bd6098412f81fd007e0a9c14e8919122a39ac48b80f9014224c42e18cbb00ad02864988e2d00af10e4499403f802217542ed825f00ad00ae00885d50bb6097c015803f00af0a64278403f8bb6084400885d50bd6096412f82a7053a015c2e1803f1ba9015e008821107a6372401fc1651232248c14d891a8057074c108801110e224d42e08919124624bc4958149045e022c1d888b48023015c041801104be17ac15380a1050209fc139803f042200ac011802703fa074c547866b0cda1a2c69886a701d239140ef82370a9a069468e81c513e6154c29b89f513de27b41e98e0481d317bc4bd87471a6625744cc813313ad015e008825f0bd60a9c050827f00ae09cc01f82110056008c4d889af1a3a34c43358a068143015c12f85eb00220a9c139802b0046028407980f901d226dc4ac897702aa027c51840e98236004405080f301d2260c118814b010600ac0d3803f004607f40e98991151e19b468b86a7075a0aa40e28dc912ea14dc0b38985131e0d141dc898881d3020c015811b034e097c2f58011054e028407c8273004607f40a4813112ca03a4118895703a625c4547866b0cda1d8434586a7075a03740e28dc9014a09bc29681670d8a25bc222865e8263020c015825f0bd6004415382730046258c3a3411b84be17ac00882a7014203cc07c805704e600fc108802b004625f44af89b113161d1a050c05704be17ac00882a704e600fc108802b0046009c2f7811b026203fc4eb8133014200fc2f5825f0022015c0158211054e046c09880ff0bde009c4eb8133027e020c09b413f936e0aa44ca4137807e17ac12f801100ae00ac10882a7023604c407f85ef004e275c0998273004604dc4c18d3b133d04de01f805701fe17bc01389d7026604dc15489a6826f052c01f805701fe17bc01389d7024600ac01186371c2d04c613980eb050625644af896512ba020c1188e448237015c12f85eb00220a9c139803f042200ac31680bb01fe433c1418dc902361ec4466850e823727044f889e3010608bc722405784be17ac00882a704e600fc108802b004e18b42ea85db04c2096407a80fb01de015c27281890322046c098829d1b8e0eb41f3850707a2))) (q (ReplayFast.packedGroup 6 0x19c0dc8acf028a0f04571816b02da0c0c56b496b9a62019c0dc8acf12d615346a481e115a225b4563827515ae05b457183b908722b74661839315c125b60b58ae30772161c56e496b80c206e4567814512da2b5c4b58ae302d63c54563496d82da2b8c4b5c3b922c62b724afc085148525760b4816d20922b1a48ac22d04a91b7e0208047010e0e0c1bb8adf15b232ac56d45b382ba056c2d98ac68373290c36f81b902ba2b2c041816b15c605a456b814500e20104339866f0d8624540f49165035a2b445668dcf10e22b4c1e083b315ce170456f49158d0606e236fc1b900e224e40118025159a2b640d681eb03d2184414580e50fa50f6e31b8ad683732b1c36f83db03711db61548ad68dbf2b2c0af8ad702c22b8c0ad8ac900e21b7c0f581e912ba15341398ae71a661a4c391876c8dbf2b2c0af8ad702b62b240da900a87b72454573895d07b61b7a48aca43010605144ac891512be0004011865d159a08b41198ad312c73b7c568495f828a020c48a8d3b1a722b2411c816515ad06e6570843915c606e4572495da22e257456d41b982d605b40b081b9158d2576572807103d2038c563844315c605b40b081b983722b2a4acc3bf076a0eec56d8adf15ba254e1c98cc2922b09cc03881e922ca06b45688acd04661b7c48a8a428dbf2b940dcc6df03722b9c521808315ae05144a982731ace2b34011915922ca01042b18ad10cde2b6c43883bd15c6059c4abc2a91591254e0dc8ae71486020c0a2807312a62b340118d3b00822b24335866d02ce1a2c3768ae301ba110c21c800915b62b842b18ee11ce20e4c56c8fab15bd254e0dc8ae71486020c4a98adb06ee110c0248ae30cd6059c4aac68b0b651b7e0dc8ae71486020c56b814500e22b4c11582ed04a209cc7018d4684a3290c56b82ed0456020c6898acd004609440ff8ad1193a323456d854d0b0e2d5c56e41b99486020c56b814500e225540dc8ac902ce2b8c31c86df15a60b3c3a882730d82344c3378da315991b7e521808303722b240b3895515c60f044ab82731ace1b7a4abcad715c60f0404181451a8e1c8c3b6854d1df61b7e3b08acc859f020c17686df059d254e03885631ded1c062e08ad2837325540a28a4303722b6c2a783bf1b5106e60b880d9020e05bc4aa80730b2e290c49c8953003206e40d681b5159a0d842b287611a1e0eec3808adc92a7028c4aa80711486255c1da83bb15be2b744a9831f028a01cc0388a431a2609cc77f8ad9071e0d624abc0a3028a01c4340495580e2290c02f8233047208b45688ad715a606d40b48165158e2b2476f8953959a008c6d68d3a929f08dc2a8894d83aa24de39580031f35130e03b8ed5044a092411f8ad1159e2b4c0d4893703ba1ad43708e1c868b08dc1d683d1078a0f2c2d18ae315be2b741c48087068a130c1ef494b810e345a48ac15f02da2b2c5228ae28e03122476c43db836a2b440d68acd122a158c1ed870115b524560da8ad1035a2b3400c857b15b6110c21d8ae315c20f5465d864902da2454433cde910ce026a4a4c5630af5251e1198ae7044e2b4c1ed89148e1b1c342a69158928b05a4073470d80be25145698d670e1a2b324a2c2271281250e115823915a62b9c04c83c91b8d25068b28ad0927f10ec06e8ae1029203ec565493d812a377a204c28b0bd235140598403081124ee56691b522c10d6e1b1838306b60c5c56c49378aa6154456d8de715cd24b60a4814b158e0a3456b43db9486158c56d8ae500f2008c1bb80450cd619cc1ed86c315a62486113869c87b7026456f83db07620ed456d856315cd0f6e04a8acb01322b7c03c806f00d61a2c37780230a9a24e41ed8adb06e21d0c35980090ce21a944908063046208cc56b8ae70ab615844968ac70886037457182730c9236dc27082eb125f13940be492d851a039c0588ec692431d843958ac7028e052c5648ad7051a3b2a1edc0951596026456f806f00462b941c486b30a9a06fc33986750e6e1c1c57283890afa0f6c8da8e7115c1245604c8adf124201e4521809915be02545658915159e01b44978adb125a07aa497c0951596290c0a4809915be01e4037806b06e2110c5478ae30cd619d4337872b0e0e21c41198ad715ce19246d284e0925b0064037836092430ebc1d8891b95ba458c56d4915829208bc72287611e2a09cc1d983b515aa2b5c5718ae7119f0be46db48cd844e07fc6ce8250918b110c38148bf876632d245ad1b309c522c630882890aba17a2449cad51a6a2b32446c14b04561caa438c2310de120be434882f10d703bc56a42f780c201941d883af07660ed456d8add15c62b9c8b1910705ee2b4a434c0f315a9219e1e4864909f61382417c105050620bc567486580c20194047809507620ebc1d983b515a62b6c56e8ae315ce0bdc8b1482f948609cc03083ad15c224e4082828704fa0a0456b882f15be0ec41c38adb0092425c335854d10c920be56580e315c220bc036809915a60414176829f0546200422c845b0ff60f8c3fa482f81c609cc03083ad15c224e4521810505060a1c13e8acf105e2b6c84b83230a9a384c1c78ad915ca366c33588659a6245fa417c06100ce0eb41ba83bf15ce01dc1238ad1035213c40ed47e595aa0a0c56747d39a8a3b423c4c9391b460104566801d035a009400d8d4515b11dc656a8283158d) (q (ReplayFast.packedGroup 6 0x2c402f801712720e943488add0e4208640b985e90b0a0ba456882731a3a1ab435786fd0de2042c189421982be002c10c8ad68e4324e40af80b10166002c56b869115ba15342ac864715b51a462c182190bd1191e0af806900ee01e42ae8acf015e2b2402f83b70c8a051c565808f0d4619545214645852e39e22cfc1530993198413982e8874b057c034807700f2002c56b80af159202cc058805f002e24e432386490bd22b8c0a9858315ba0ee423e86870dfe0c4e28f84c885230a0456a42198c8e0a44174406980d2157405780b3010e043c56f83c707861264564808715be0f0c56e83c715c611f41e28ae70ad62b3c0438adf078a2b6c2ab882c80d3002c56b806915aa0a0410c4069875a157456780af1592017c34286870e461bfc0348ae706260f2c1d24313815e2b2402f83ad0aba2b3c34386ff00d22b7457383ad00be1a1c37f86f10cde1a143918e9d062611f457183d1074b2b6c2ab859e86270eb400b800f074a0c4c56c834306c60d32034c3ad07a60f541e78adb15c6191456e400b815e2b2402f815100d2043c00583ad07a60f541e7868715b62b8c56e86ff0c8b11f46e6400b80d2043c0578ac902a2157456780b30162017c0af89390d2215342ac8adb05522b44322858715c62b741de847d001519162c285870b7217a48d986448d2301a40578ac90e421a4456e4721802e01a4390857b15b6043c0578ac900be054405880b302be01dc0b986870dfe0c540af8939074a11e432285e90b0a402a322c64509c51c86034810f015e2b2402f8151002e057c03b81730d0e1bfc571872115ba11f4264c3a5062a1322390cac90d23161c805417382e62b8c1de84c98af62b6a0b9c15f0af62b6c1d88adf07de16a4270410f82be01e4043807707922b7a034c0af159205442ae8acf00be02740af8ae700d201e4043807715be0f141e38adb15c6155c31c843515c2043c39f915e821f021c56f83c715c60f0c56e847d00c21a44390810f099205cc0788aca80d32b9c03480af1592017c0a8855d159e16fc342872312362b8c4a4855115c9252631c805f22bd246e2df80171c3e2b6c56a855d159e155c0578ac900be0544378866f1a96088469e8a428b7f0efc1dd891a80d32b9c057801702be16fc3068069075a0f041da83bf15c62b7c56d84e107c6384a034c54d15ce2b240a8805f0d0a01a439186a50b4a18e4571918d02a2057c03b84e109ca066c56582c102f916fe05980b11272159628f85e88abb1a0c2df42fd8aba15942f4405f844a005402f82fd03d10f6e521837700910bf64a48ae707b62b6c02f815f127209a44ae85b90b760bf40598407158e138c824495d80be089400a81ea9293017c112801503d208e44ae8ad69287005c4a443db80be250c1ed805f002e08e44a48ae692bb18dc02f494380be08942dfc01503d1156e2218ac685fb156c87a405f959e08a4569815f044a017c11a8ad700ee08bc568823715ce005c00a893919ba097416f8e9304d219244a185b915c602cc2bd8ac708862b6a02fcacf0e022b7c1178ad104522b4c11a8ad7046e2b9c02f8225013a057c49c83d515c616fc17482fd05ca09cc1348acb05d60be42c284ef21aa0a445bb8ac68b7f08dc2df8ae68e0308dc3808ae69287191c2c285e8917f192c2ee858a8e07055c0a68ac7068b21ac56542338aa208dc0ee86b50e0e1b841a241e3802a057c38183b5010e153445f81e3159e06d456882331e25078e45f8237076a021c0d1815f0de21a14357872303c609d456a8ad7047e3df245fc157029205545718acb15ae0f447344871876a0efc56f8dd515b50b3e31a8acb029209cc569815f01362b5413f8ad712860b3a36fc149013a000476991311b1500260aa866f010e21c4568866b0dde00243958235159e290c782854d0ac61d0c56d429b82aa021c00286df0cd619bc377868b01ba00242d98ae701422b6c1d8874310e2153414d46df810e010c34ac38915c900160aa8087000a000401180dd159a1a546a08efb0dee15343a18adb0ac62b9c2d9c3b504721bc21a9c2411aa906e6041804282d31ad469886f70cd60d4c002804682bf290c0af85b315be05a456d8073070e0df44cc8ae082bf16cc56f815f02d22b6c1d78add063e0ed457385a70af5057e521815f159616cc56f808712ea2b8c02486750e0e1d620afc5b315be021c0dc8acf028a05740ad815f12ba2b1a043c087148505a62d98adf03722b3c0a286df158e05a40b5815d15ae2b8c56582350116290c1b888be8dbf16cc56f83b103722b3c0a286df1596022c2218ae302da059c4aecad71da608d44a7c2750cb91b7e0b090488b67290c57281b9159e253c0418acb02ba056c0af8ac715922b5c13a85b31a521a4c66380031a3e19c436f854d22fd253e4b581b9159e05144a78adb0aa60ddc73c823512ba2b5a4a7c96d15ba06e4567897515c625ac0a28073129e2b9c4c58ae1132a366c4ccce7115b126560dc8acf028a19ac3808ef0931706e4567897515c60e2c024866f1dde2b5c0b48439158d25b60dc8acf12d605146618363071e2b64012803115ce25b4380c2290e0125b60a28d3892d701844b68ae712ea2b8c1de83b915b62b744b583631313169c1a4496b92da2b9c030897515c60ef456d896b088925d60dc8acf028a05ac0b68ac712e73c5456b496d80c2) (ReplayFast.packedGroup 6 0x12347da8adc8ab314b402f823d15a6257c0058ac704922b5c0aa86870dfe01d41f08ae3021e2b240348adb08762b8427e821919722b7423c8fb48a5b002c56383e115c6054c02f809d002a1a040aa8ad7002a0f6a17bc3d50c9237a210cc3cd21cd05ce24683aa82a7057c03c808700ee0f1c56f41518a9a07aa087c17302a22b9c0a98acf00162b1c0a7806915b6017c04e815f0482043c10c807701322b7c1d88ad508861974571827304ea233c56b421982a22b9c0058ac700d22b6c1ea904882e7002c5638153159e086413a8ad704e605cc0a88ae702be0bdc57183e180d22b6c005855a85ef1924174421995a6086456b815115ce002c563806915b6057c221843b15c62b841ea8cbb0c92219a10cc17312be054c567821900d22b6c0058ac702be0eb41d88077011e290c7bd8aca82e70544573824d048e0f820a8c153159e002c563814f00d22b6c02f8557077e05cc0a88ad312be0bdc13a852d15ad05460a8817287c31db4568417382e601a456d83bf02a62b3c0058ac7029e017c3428d1f1e9624dc52142f780d20bdc56d417380d22b6c0058ac702be01e4043807715be0f1c8244153802a05cc0a9895f1f3e2b4a0a9c10702e60f8400a815304310f860348adb00162b1c00a815f075a0efc1de83b115ce2b8c56f824b221637440f8807704d202e45218407059e375a0b9c01502e609241edc63703d105ce0b98ae485ef0efc10cc00b158e053c05b4173820e01a456d800b158e057c0b9824b021e08641d683b100ee2b7c04783db01322b2c3358ad30d1634cc13982508433002c034810702e6092c0878ac7029e2b6c02f872b0cd60f6a0b9c51b0e72159c2f180b8825f0f1456f4069948604bc2a6806904e6002c563805f002e0bdc567827515ae2b540b9805d02ae05240a78ae315962b241e882fb1d922b440d481dd1a6219ac10c417385ee2b3c0058ac700d209d456b805f025e15340b9852d04e6057c56a83e11c722b4a1f0c95f02e604bc2a6800b158e01a413a83e115ad14b611f824515a62b444af8f7085ef05cc034827300162b1c00a8d6d22ca07a45698ad10492257c56b81551df20aec3618b6882e7290c0b98061075a005c10c4173875a01a4139800b158e19ac698855915be0ed41d982f715ce2b8c0b98acf04ea14b456b8ad5119e026a2acc017075a002c563835900d20e4c570843915c61324569855910ca03fa2acc6730d8619ac6988061075a04bc034815f00ee14b4567856304922b9c56b82bb122914b6097854d00d2002c563815f04ea352456b8ed515a113260058ac702be1322097c017025e0d82264ce2d01322b5c6e38275159d0e96012803f1e7a2b72097c3c515be021c0058ac7075a0f44571815700be1cac335801708720d74570839115b24454521406980d20f44571800b158e0eb40ab83c515be021c05bc09d00be1972034c01706b20d8c0348cc70ce2290c05b8acf025e2b4c4af804883db0e3c5728d9b15b105ce1da894315cd04be00a815f025e08f40b940b7948601a466386710d26347c1b1805f03da02dc5698061025d02de1b1805f016e01120f6d133016f000c0ed406986c6002c563801702be24e41d28ad70992017403281570292053c5718acb159202d405b81ed159e0d842968559011e01a4573452d80be005c0af893906c215342ac81e115ce1ad438386e107be168c2728f6483db09240f644c980162b1c04e80dc874b002c563809d02aa0372110c5630b9104be0058ac7013a0884120823d047e08ec5738acf15ae2b4457285511742347c349812e8443002c563805f013a057c03b8079012a2b2c0a4865c83db057c03b800b158e005449c81570292053c5718acb1592324c05a82fd03d505ce4388ae70ac607aa0a9c27303d902ce6cc8ae48017002c0598ae7048e2b441268ad7015e255a059c0af1592002c0598ad302a308fc56b823b201502ce0058075016602c400b893902a62b3c0a88adb05fa0d820a8c153159e257c52183bf15aa054402f8015050607b42a682210cb5054e4af817315c60f040a943138ea22b5a018c03115c90866024836306b105ce4af805f002e003c00a8173076a0efc2df8adf15b615347098e1506c62b645218ae51b3224ec33986c30e6e094c6e1857c82e7257c0a9ca4302a2017c378800b00ea005c0a98adb052e14b20a9c36106b215341b1867e82a3002c03a806d015e2b24032815302a22b8c56b8cbb15ce057c034c4c315c9002e0af806900ee05cc573800b1596025c49e903b15a5002e1898adb02e62b9c0af806900ee005c00583b515be0fb4709400b815e2b240a3821902e62b9c0af806900ee01e402f86850e46002c2d2421986262b6c10c83a515b9002e0578ac9028e0c4c56d821915ba18d400583a58a9a458a005c55d159e017c0af806900ee01e400584c915ad0c4e0b98ae702be01a403b80790aba2b3c0578ac900be155c1df8312843305cc573815f00d201dc03c855d159e02bc564805f0776086456d855706270c4c56581470c890c4e03c808f0d463f1c5214219843201a405980b1002e24e41b0860d0ac9086610c8adb02e62b9c1dd83a102be01a403b807900162b5c2ae8acf015e2b24059805f002e0d842a6859f116a2b8a10cc17315ce157456785570c8d05ce0af806900ee01e40058ad70aba2b3c0578ac90166))))) (q (q (q (ReplayFast.packedGroup 6 0x257c0af836302e600c457286c10e7a154426189150b460b1c56b40b7810e2b6c0238069159e08a4521895f02be0eb405b816915ae3b54568810f15be04bc0a98ae719562b6401280410cd62b9469885511a91043e0878ae3008e01a4567822912be290c05b816915ae0ed465d8ae682a7057c0438adb025e2b9c1dd8add075a011c0348acf0452257c52180b702d22b5c76a8ad10a9a35246618d310cd607b2097c10f15c6011c0348acf0452257c52180b702d232ec56b410f808e01a4567822912be290c05b816915ae057c1d983c107722b7c5738add049a350a05bc00b02be043a043c0b700ca021a087c82f01cd02de0348acf0eca290c023822912be054c5724087808e01a456782291486257c0438ae70aae0efc4a64087808e01a456782291486257c572855306ee36f456e858715a213c46a4406182aa0182034c0690496011c81c8069008e021c112824b15ce092456b836312be290c05b844512be1bec39582cd0b4102de1258ae704862b441248ad714860efc1dd83c115b62b74571838f15ca2b646cc86730d861d4456584ff05520864564408780d2090c568804712be021c3ba8acc810f01a41258ae715ca290c121800b035a021c8a58ad907062e2c1a4880b0a9e2b6a043c1ad008e290c03482430496089403a800b15ba02dc6cc8ad9007a006c18e859280d3057c0348adf1a862b74087808715b5043e0348adf02be374a043c06915be057c043868f15c5021e0348adf15ca011c521815f00ee0f24573854f045a1c0c6de4069808e093c0af807703d62b9402383d7049e01a41108ada80d315345218389008e257c14c8ae7079e0d4a023cad3008e2b92030c27305922b1a02ec23b1ea900fe1be803e808f290c005815f008e153402e8acf05ce018456d854f15ce0f541a64061847a290c167812e80bb011c0af85510aa62b9c56d82411b7d011e0348ae71486057c0308047159e15ac1198dcb00ee2b4402e823f1a922b5c3578d310cd60124521838307162b645708fc112b23bbc571404780c201a45738a4302be371c0f18adb0e720ddc0438adf07860f1c56e8ae3062a043c37b8675061e359c5668023008d0c3e5218315021e1bdc33a83770c220c7c023408794860ddc0058939010e0d6c5668d67035a18443e98ad90626009437b86750d65078e11e800b02be37541e5835715be2b74187801d003607940f1430f948608f40af8dd5061e2b7a030ca4302be0d1456782e7047a3bec566806106b62b6c6ea82cf15bd0d6e52180230016057c5ab8add079a0d3657184430ee223121a2c06915ce290c0af82370466372c03b8ad100ba3524698866b068a2b6c1df8152868b290c1ad834c846708dc52183ad00c2054c56d823303522b4476f81a51599054e1bb865480c3290c0a9806080d3290c0af806904822b7c1a2807686a72b746dd86f70cea0d321a2c3cf15ba0f4c56d8dbb0dee19d41c4808706990c7e521800b127200940118ad9159a359c0d687d30516156a189c3b106ca37f20f5cad312be07ac0d681b5159a1dd456842cf9df62b3401182cf07962b74572830f871200fa167c2cf02be01da181c3d106c20c0c5708387010e0c3c18f8add075e0e8a181cfc10d2a2b648b18025007e2b72173c15f059e371a16bc92d04e62b4c4af800b02be18dc56b82ed15aa0a0c142827b158e1e2436f8efc859f3ee404c8adf05372b54128c273050609fc563829b15ad0756005815f08762b1c14680e682e7257c337804882d32b1c0aa830282a7020c1a2406192be2b4c0438adf02be01746ea8adb01062b2c563843b15c203ec56a405d9486257c5698061048208f411d8ae7159e2b442a88d4900ba2b6c1bb816880bb290c0418acb10d62b1c4af8ad3047a2b3c11f8ad704ea0904573855104762b446a48d310cd61ac4663808715be017406e8001008e0d8c1c18d7715b1045611e83da821f0ddc76640b782be450456886730d8619ac37d80771b8e092c1248ad315ce2b5c4af83bb1cee24541638642808b0e3c56c802515ca0d8c1e283d702be01dc6ea8079011e2b4c0228acb0cd619cc37d86c305ce0c4a04ec05f15c60ef456d83b915ba0c7c1d6871f01b203fa034c09906a5017e0af805f0482374202fcacb14862b4c02f83ad02be01dc0348acf013a02dc1678e7b075a057c27040b79486017c1288ae4813b2b2c52183ad02be017c32484e102be39ea034c05f02be3dec56b8e7b0c920eb4270405f849609345678f7b15ad002e00b806915b6043c564800b075a0ef41db8ae302e62b72005c52d159e0f84571806915b6002c563815f08762b8402f808712be054c56f8ad300ea13ec26482410476136c5738ad10aae2e847b0855c80bf01a456d800b158e10ec570852d159e0f84571810f1592027402f814902aa036c5658ad709fa0bdc521821915ce2b742ab8315016e39b456f87430de6331c49f8ad4816f13f403680751bd232e416b81151fa5017e05b82730ab22b5c0348adb00be1bc433785650a5a2b3c0878ac900be00547b881d515a2069466e8ec9159a3b7c0fe82eb1a362b4a2b2c34f069915660058ac70a5a2b3c02f809d129d02de00580b7158d14b61f08ae30a5a017c11e8ad312be002c563824915ae055434386ff0aba1cac34f807502be156456582ed02aa24bc26d455d821e2b240348adb08f2) (q (ReplayFast.packedGroup 6 0x15842c48adc800b0114567803f158e290c0038001006201e4005815f000a2b4c113822b00062b4456b8adb15ca06d41bb8049008e25543354005808a2b3c000803f158e00c40028ad700122b444a38acd035a0452004c00515ae0114567803f158e290c003803100f2002c0af81b5008e2b2469d801d00462b3410681ca800b00c404c8adf008a2b3c01f8ac714860004033806300f208e40028ae7008219ac0048d0c808f3bac66e8121095a077a022ca43000e2b2c0188079008a2b346d186750e0e000411a8ad7046e2b9c3808adf00ce01bc0af8ae507121d641ef8ae309ca36e2022c00104522b4c1178962800f0004018809515a608ac56b822d15ce08a4567803f158e000c56d81d508862b8417b8ae2800700041158ad7044e2b441168ae704522b3c31b8c9c800300c400088650002017c018809b00062b74565804715b600fc563806d1486001c5678cc3008a02745734003807e2b1c1dd83b90005001e003803100da194c521805f15a6001c018807900da057c6d186730d8601845688dcf119a2b5a030c6730d8619ac37d805f15a6001c000804715b600c403c8c8d193a153457389150ea20bac56b90b30c6a167202fc0070002019401f8ac7006201e40368a4302be02644388adf15ce0ecc02f8ae3159e2b544678972800f0004032803f158e00c403c8a4304e601840038ace80c300c4521805f15be023c04c82d71595017e0238adb14860ecc1da8ae315ce158c1814047807e2b1c01883b1077e0ef456f808f00072b9c02f8ae2800300fc563800103c6000405b86730d8619ac377803f158e053c564806100062b3c0238ad3001601a4144828f011a2b6c0598acd01da2b440da8eeb19ba07bc11140ed806201e449040b38062023c036800b127206b40438ad902a20c4a046c031011e00fc563815715c6053c5648a4312720c0c64982fc80d300c4000803f158e053c564806100062b3c0238ad300f201b4521800b02be01a456888cd112501a677581931d9100060018acf007e2b1c0188079148634e400080230cba2b3413980b28007018401f8ac7148601a45668ad500060bec3b08aca8007290c0af8069159a0694018807900da0184001866b1a62076c139804715a6233456881dd007e2b1c76481d9029e2b22034c03100f2011c569806905d6367c001c0b7000501a60238ad300c200fc563803100da290c0af800302ae05245718acb011e02dc3358d3100d22b6c0468ae70c920b92034c031007e2b1c0a48acb011e055c571814f159201bc521800b00d203b41d28ad881db00f418b801b034607742a68e0480d300c401f8ac702922b2c047815715c6290c1be838700d22b6205bc031007e2b1c0a48acb011e055c5718079148644540248ad90d460e1c56d80699f822b82001c03100f201bc521872b0de234e433586af000601240ee8363069e15341af8ada808f00fc5638031012a2b2c0a4809915be01e40378a430e5634e433580250092011c56c837115c239c456d4061806201e4521803f158e2b5c0aa80611e2a2b3a030c061148601a40118acd016706b4018806d03d101a601f8ac715ae0554521803100f234e2030cad700c22b3c139803f158e0554018807914861cac378866b0d3e35040768069016e2b4c0598ad881db00fc56381550062290c005815f15be023c04c8acb15a634cc1768ac9226203b205bc03f158e0554521803100f2002c49c8ad504f60a140438acd00461a5468b4087835a1f4a034c29b1485018601f8ac715ae055401880791e2a290a023c387009100fe005815f01ce1f9401f8adb0eca011c5698229148600fc56d800b02be039c417803100f20a5c32a40478016057c073804705222b5a023c03f15b6002c0af80e7105e09cc0238acf0eca00c403c8235012a2b2c0a58660808f002c0af868301cd00fe434800b02be039c4178273006201e40378939007e2b7c047809915960414569828305020a1c13e8acf15ae425c1148046807f002c0af80e7105e09cc018807900de290c49c803f15a60254565810504a20a04143827d159e2b5c84b8235008f052c2a68660807f0f5c018824f10d6026a018c08715b602dc01883d10e062b8a018c08715b6011c0348acf016e00c4563815515ae057c76a8ad10452257c030866b0ce634c43618d4904a61a742a681fd159a326c1b0403180622b7c0438adb008e01a456782291486002c0af80e704e601843358d3103b60784001854d22c6381456e803f15b101860188adf010e2b6c521804712be01840248ad906c635d205bc03115be02dc0238069159e08a4521895f021e2b64012837d1a2d043e05b808715b6011c0348acf0452257c18b86f1021e021c56d835d0a9a04ba087ca43008e0d8c0b94061804a0df43594031816e021c56d804700d22b3c1148a4312be057c1e2803115ca01dc1238ad100c21bc47b8866f0a9a36646558ad880c300c40438adb078a057c03b824d15ae091c5688069159e043c03083631a3a348c1ee40318062021c56d815302d1078e0a48aca82d32b9c0438adb078a057c0188169021e3b545688069159e02dc02382290a0905a6097808715b600c40a9c54d1eb104be05b804700d22b3c1148a4312be2532087cad7078a057c0ac814b15c62b2c70d84ff0daa1382018cae7010e2b6c1e280b7008e01a456782291486) (ReplayFast.packedGroup 6 0x1bb616980768dc30fd40618fd5082d1b7e25f84591ead1ad625f86368d67403481d90ae8d271a4c45c46b185962e6c084912f0eed1ab622a88c28d4f115446446a389762d222ded16520bd078e0f981e28b7716f403b412f8d4604bc43043cb8b763d141e58e648d470aec160887284c316a41308e808d3317bc89245a58d3222ea141c459050508ce28985f5046515c62d485c284c315c4130448b865602ec83d412d949204b479a430389a6193a128d0f3000504f60909174812312cc181825101a211a40c885a50a1e142401b848b0279016e048805a850712e4141469f848a3a0234ec5a922391a4635d910f0d21061615984ad030a18ca34cc59510991a562d486bb0c96177c2ee860f09263b2489c4693894e1eba0c2c4cd0bb2175405b81848a5716a4266865d0cf21aec2ef860f22723b248ad45298a5614a429a85d28d230674643468f8a7214d47fc465b8a3e2d82268c4d11cf640222b8c245037a1a0438d42619c6a196c89c40e99e5e1b540b685af0c1a147c8c28b8b231a32cc34083ab1daa400c5b0857100260984074862f1b6a171a342c5a922761a142e1468d8ae6202a343c5a90b8644ec45f858b1c5a177474046858c1e3cfc341ce2d0c951a062ef8fa3091238ea33fc405229a006a33cc4a9099a178c2ee84910b06197233bc2b9096e1aea33ac519227119862378ce88a0f1334283865d899a192a32dc52322a1195630883608ca702646e3464987ae3b3a323c4a90c6519162558ea68c8717b465846418576302c647413d827a3bd409c457d8afa2df231bc459050514ae295876a8c4b15f45bd4465895e11922dfc80d107615d441f435586aa2b048938c788b67162c2c8824703750d567b3835515751696259842e8b47177474d412999864612093c5a30252049c5a545a38002049458245a19c26170a2cfcb8717a62cd47358b5c8813192c174428b8516158c204459d8bd2122624483cd1f45164e5e08b25024e2e8a045c08b0b6516267b48f9f0b890cbe34686ed065d161621d8439184515f62be84430872313a2becc510876317a2b2c0cb0855158e2f48405880e101400d40ad815a2e4a283c64f0a12001c28345619c3e0e5a151c2a30c1618922aec03503a10c561f785c683eb06a411781f480830c5434c804087230e441a4455b8a4a07e42c645599f9a0e147ec41b782ca06da2a7c08518fe3662296c4c5121d1416787861689ff324464b900c89fb12e41fc8d811d56112c083817101b205ba278c2010d55139e09c8143095a43ca020c02101060102113c2270de10f760e1817286670f7445b833289b710d421c8b7889ab23b42ca8858899316543ea44c38c6211c475244958c1e1334327426984d237620f5c1eb05e1114e2fc86be888b16e473243eb85820faa1ddc6310dca1ddc17883bb14ad035e06b80fe87d70bc46b88d6487bb0f742a243e183e6464a06bc0170026035a1efd0650ff90f7674681c90a950efe45b908a875f0ebc1df87ac87b7334c26f43bf85961e5a1ddc17121050ed615d82ac875f0b0415d87a0875b325477443a582ea118a1d1c8eb0f7e0bdc46d436f8f1a0bdc410423d847a3a52148c2911f9108c611a823117dd0d9664681f1049644f21afc12521c5060628c85471d623aca0bdc17b0301057e0af849681a70fe426284488197032c069801a800f025c003426788a6099a0a3c14722890456012811486b717f46c7435586de19da1a9c08500910d360ce916a868b429436a406787d6019a1a1c2151a010c7e28f918a8277097c09d431d88e2466a18ac125227d0c2e14f830a8627024c5b1430f94b21902182c4a71fe10c0e2588fbe85ef129c81642f58af24062173c58b0b220f4c7e142e5871e383a16bc0391a090b5611486a6859f00dc18c83428593059476a42c785ea18ca03fc07f0cf100ae1b4802a85370f942d883552069055679781550da907660ec8222853311bc7c2909a852f12fc12942919d7a31ea147d16f0ad50a26131919c85071c9c7bc428184be0764874409b80a6026a13ec39f1c0a0e72135c3ff20b9099e251871884a705d45a4425188d23a22124c2b92039001e1e48006848717bc75d423d9ae2438a030c2b100c108ce1198f308473104c79842338656407c3aa8e590ea5052e0a6814b0ee5047608e8494844b088403b84d71699088626a8e3a816302c41354219a346172a0f6ce73172507ae67e827683d33db427384e91e69078e28885cd1e3616320f0cf0f1d29077e22c8f7883bb338400141d9839a364c0e841d59bda16420dac5e504d2099c84541738ae605a62fa8d2082bf046408f81670921054e0a9881682af0c8c1ac4155849238ba0a9cfb1102105462d482d4825f0aec1658894822b0e047b78d530371043e1589040806700cc6d341058b2203b61e78f40816f133c02b40b3a1723a1a04ed185171632cc2c4408f84be172a046c5ad1c5101a615a813c80cf066c72e406584963e22031cf690b19018612f830480bf13448cb8076808f113c7444045980a09d45c2403fa2ca32cc2b5403184f210e467f401d8d8e40da005c16d09c100261d981590e55001e1268ee4800b337c132400385660c22000c00504e60114567803f158e000401880031ace2b344a38940800700141398045159e290c0008ad3045a089c0018ae715a22b6c5728c8d0e1a))) (q (ReplayFast.packedGroup 6 0x3f6a0a1c597205242ba065c56b109100ae342802a80bf019c30784af060611a402f4035806a00e40a1406785b616dc79f405d880a1242015c0670056066c02e80cb066640c400b857b2375019e015819b00ba032c1f48333206206d414d81e701ca0fa4033847102da15a41ce40cb8056066c02e83e91bee032c87b80e10a3211c417340e187d2046a065c02b033601741f48289019601cc1e540cb98ee01dc0c58e8721c2326c1d584a903c901760cd802b00ba12bc19a818101c222dc20180cb1f650796267850a8303003c19e818105150386015805d01c2152a0c0c3350bda15142f185dd0dfd038619a86111e4a3d8c28b915480bb18540158051062e079446386930be60174195841480bb1474015805d0daa07242e18597062e079445b85890a8a17942ee8e8d06ae22cc0708c0880bb066c30a802b00a217b41f7805d0b8a38dc1ed8181011a190c7c590ce882b0d5c20a405d83360fbc28e802b0b62170436a805d227916c614f8006862f00ac79285170b620c5c2d38cce8a3b00ac28e802b0a3216c2349c6930aee235c3c746fb87de0f9c721435788b60d5a28ec0190026072c64142e784fa0e7403782e680c73c14031433b8c361d543639020851b0a342518810851b0a3440f419b833600ac19d8337866e11b428e433b86761bce22a870286771b540df833b20c2410a36ace8700551a361f28653811a170a20ac3f508290b4e14f82d301c60a4a20ace99082918f622c88fc8b93116422a88a4867700ac0cd8f25036a18442f685170676172445b856301391726015819b1ec63c9419d8d91171516ee22a87c08b63151471285468b5f424468445659c02087a17cc2b905f218f228ec3350a8a178c28e85648337066c2a5c8050aee2062145c54b0a8e0cf4746427b89722442003cc89223a023c003806083cb440c407419b8c2a00ac0288f251ec600f428b861104f60cd483a81e5033509ee01e85170c2217b447d8341063611dc18b8f5111961d9c145827b02010c0e30782dd060515ae74a875f0dd21d5436c82c103c230f46be456788da3aa43798eb48a5b101424c42e7a2c60b9a294c45d10410f562b990a308ba208a0e7c0190026073a1e5c3e9033a112c1e58e5d07aa0f7a27ec00f00b10bf617e883c88970674856402b8056112c40b44978a5a241a225c57310310bf62b988408227060c15984ad02260d2a17ac2f50d1a0bd440441bd837a163a015c02b0c220bf21fed1a1103d0f2e67085ca869738f48ba415f87fe12ac0af80a9092d0bf65c585a708ce4474650428d89462052140c06b20a100de01b8142847b0ac414041fb85ba0b6c0c641578bde0ffc2f4402b8b4e170c3088f4302ae00ac2368611071e3ad404e41e79b92172a0cdc5ef080621b2015c1570e1a079c01581fb068a05b40c6819b00de32f20fdc5a702ae00ac0fd806f00e60f9465e41fb8b861b540ab802b05fe1c340f3819b02c205ac32984b70c22147c2b383930ad60bf20cdc4e109c601dc238819b07c506361f283ed00ed00ae0158f2f031a169c2dd85c8831b1c34015828d04fe079c0ab8f2f0c22430428f85a70ace0e4c08140dda2321dda015cf2f02ae00ac033870d03ca079c17f85f70c2208f428f83cb1716169c2b381fb0b920d2c1278dc901ba40ac1fe818d104d0ff6815861b0ebe1ba440883f50df63a5c25f8d7d115906362fb861b0eaa1c2c4018837031a335473f81750a6a1f3206ec0e301b908f6308809c831b3634401409b831a01dc6e4809a8057055c1f483e50e1a079c1f6807701c609cc17f83d7005603748158f2f0bee186c3ae8729047a200c413883707ea13dc0ba85290f9908f60ab85f705fe0fa430d875d0e520f9438681e707da01dc07182730c220f5c01580dd2056147c2d391850ace194c1c9838f162e30c413d85e9091e05bc0b884f71f9a14d411e88ac81bb044c866402b9e5e05142fb861b0eaa1d4c3ae871d0e261ca4015883709fa238a015c5f70c361d4c38987550e16237406e802b098a12fc41440dd8bee186c3a98c950b5e41dc36f83f50a52241a015c811237e0fd466a83fd0892112c06e8cc90055019e03385b10b851c3630884668b770ae42fb82ff0c361d7c374824f0b7640fc459470388b2207a2ddc2ef100516be47b8a5885ff1154408406787d211c403385c305fe16ea17ec34b05fa0fcc74b45a185b601da2b4c0a1232914863838de087bf13e42e141578b4e055c0948738864713840b3849682af18441e583230c223d0c2f7815686470c8c2cb87030b5e1c641ef88b286471c0c30886150b4211dc19185690a4209fc19f8153186d15ae13d81028ad315ac2b483d12221157610d855d043d168630883230e3e079c290816d1cf6170a290c703064612dc36a871907be39f21abc455100d0c8e308871f0b4214842b3832106ae194c45886110a42159c38f83570ca63cbc38c832304f61c322d0c6110b423d0a1efc2c107bd1c0e38188048e3f15ac2b485210b411c6638c880e8ca7170c2e286530e37004487b47198af220f2386c33f02a62c22383d18108511c0e2bc845f10411c062f9849d09763b3a37fc2d708591bf60b680768df717dc73f853522910a0e24e82828def12cc2f38f9706723a3a283c4a90a0d0f8e254850f0a12133c1f146f38662032a377c4a71d3d132e26583a70921) (q (ReplayFast.packedGroup 6 0x1f5a0bfc5431d8614a46b2875520de15bc208885e822700dc5e18e870c2e1d54363828d1012035e3f190371079000e0c7800280b71ce447240378c2a3a1c02d91c305ea048c0ce84e5006e0bac0a98be117962ad4011817e80b73a1c089803700b60cf40ee83e9033a411c22780d683bb185417a84d5107d016e089803700b60fa40ce904708e2035e06b83d1072d035e0ce904708e2138c0b580d70ac1016e30a8e87033a00dc17a805b068d044e1ef86151d0e12a422582f50836185474384a908960bd426e82db09520674089850b07de0f9c03b81dd19c209342e244dd856612a451e863287bf185474380370952112c17a805b07be106e161884f20de1a4a1efc6151d0e12a422582f5033a0d1e0a9834685b7386c27d82da868f30ec5f08bcb18e62cb43bf80f902562d6202dc05b1bd6172a01bc32b1d0e0f7c01b834705fa0f5420d43478de615a201bc3df1d0e0cac26e84ad02260acc6f2818f006e0d1c00c805d0e06138226ecbc309ba40ac2d08e851f9a0bf21efce87105a0f7a20dc8071d290f7e19f832b033a2f0c22591c3208e126c25b841b05fa0f7c2cb880b19ad106e20d87210b4217443aa8d651039106e5e1861710b21d542e8841a905b3a1c254844b067d15ee2bd8860900f1d5438588070ae620b47cc88228837105420d48619fb220f23e6c7670c3211743aa87db1e15174639785431fb2428220dcfd912121f3420d89008ad323745e186170eaa1cbc36388590ad23d7c2e8903710bd216630b87550e161d9c7cc88df0b2a214a26ecbc307aa327c81588590ece117426e88e490b3216422e8fd9104d21663ed85431fb2243a332c45f0cc90176877805c806f033c01b484d88b2239a344c5190b2203b489e44fd8d02162a09ec4fd02790d2e0cb84b105660d2a09ec19709621a2409e484990c6401443f40c9819203fa2e7c0c30b9e3c6430b483f9fb21a4a20dc3f70186106c886419f8316067a41dc2b9055504be097834f02f11aa611786a8905f059c03b482988be3e6240fc5951089202e2648816901335943aa87c1902e413c3ea403f8b4e2e2c01f91848b431f048a48766820b07e4082452385ba16821f1c5230b520f8c71a465187920f1c328480790423e6441548039fa603fa2b0c3e90ac239723cbc5f91601179648688fe8bc317942f0879703ee44e23e3c6f3106a114441247c38b5238d42c585dd0d3d1ebe07380fe8ee31f1c22887c2863f0b6408c42df8b72464c797908f03ee0b7a0aac155063d1676306851f1e5e1674222469f8d3e1e5a0c4c4710ee206223d0c5dd0bbe1e843d747978b52200c74047618ec2006a269c68704c21e5c2ee913885bf134c16f458f8b1a163c29183aa900738bc32547e5960e2c6c5298b1115da3dec59447d3811a16323b0c4050ec116960d48df489ab13542d247c1838a23ba3d7d0111ff6124a1f1d151075619440398e52831301dc0c483e28f430934122858c8f2f16a489d85c321f61e2600c8ca884c316a4130864a8ed715e4818880482631dac160813089bb165442a415fa0c6057a05bc0b700ed0d261a484dd0b151dce7708f590b8502e608b80b88ee311c431891988edb101424943298bbe1774194476b915e0aec44444d589aa117c3b3c8d50b2a21423b0c3a906511d6e3ad876111fd107e20f8765858243123b0c32d11d91d6e19688d88eb3304460f820116551d166bf89088e870cb44284739865a234a16dc33f05b50e161de86d486f30de439c838b06fe0e1455743679892319c7bb8366870f2ecc60b82a918c10de639c838707020de45604387956a0e1c63744e789ce0c2239cc7390e860dec1be8ac48e872af41c18c848b7b169c8c285bd17151cfe2d3865a808b318402287448e6f1cdc623473d895e332a03dc94b1a2e01ec59142db85b6201239ccc7318d60e24558419f833e3a2a1aacbcb17562cb47108ab48043008400f800082fb020c0be42db85b60d521b3cc6706cd1cde5c78aa08e4f01d469f472382da002c03a82e88a0f183c283449d91c21274473472188aa235238fc89909421e8a38cc60f0cb90d7e882835f04dd1c3622f8f168df321dc43a409b831a026a356c1bf204d16fe1fc86028587116c35640db8586036c13c443d85760ed40928194836f06dc2f4438d8eba1ca43ad86f909e610f41c6432186ba0c8421342f585ea16fa069c5fd01a506de2f081b68e0701bc8d440318bfa00c2052c0a522b90416082858c8dff02147ce40a38146264a0bfc08302fd1b561bb91708d4f022444645bb88b216ea0dbc5e7036e456a349c45b0d4d1a260cb84b11cc602a48ba406981a212cc034411380d6044a145c28b0f711a1625088128c7b36245534497897e125a088c11101be43322b2c2b10aca04ea0d0c4550c7905e60bc81a08c872bfc5778afb171116de82688d4882b105446a457b99022392294c90308ba24421eac3d50a52428c41845699f9a358a0c9c06d00d601bc0c982e903b9152e3cc84a510f114763df84a711b5145e44b84a70f4511a640a84a50f0d105625387b887970b146ae435788da3ad219ec811094e1e1a19ac19d08c9057e0af8ea8836f13340db864e862f0dcc55142e78126087a16dd1b91dce2ab41bd8ab6853730fc1bb8a9c851f056c344428b8942237a0f3cd790681079682287f283370a3c2e14181812e) (ReplayFast.packedGroup 6 0xf7c2b740c1837e3312045c5a92061017e01b8e87011622743dc805f11ca05d482d80c1005603a447784590c6e3cd425b824881d3030401580371d0e022c44e87b900be23940ba83ea81833a1c0458037113a1ee402f88e510f60304477817520b6116431b86771fc1030617b88d502ea1b241299013017612ec2278ea911bd017e0458e8700be105414580c1025a022c74380c1005600dc44e84dd0f7103060458e8700be0a2c01b889d01d221ea02fc0c11d0e022c0af88ef00561ee402f88d50e42173a060c15f1d0e022c3dc887b11de1bbc46a8615033e114c05d8fb31e3e16a4060415f806e3a1c045889d0f72057c43d802b09b9057e0a182c50176030c46a8f1f11be131424081251691050e13786c50d8e32543728143201904b6477860f036d03a6074852b11dd03a6743808b051610541628f1f01763f8c13780bd0d8903062f184fc817b32543678030811700dc11c812d0796022c01580bd018208cc23483bb1ad20c0c679832b089e12ac05d842b109a1a0422240c191d6415c7b940bd9aca3f643aa875f20b21b1c36c86e905820d7c0f487b68117022c01b8239025a0f2c05e80c102be12ac0e0860f03a6183c03380e91d020f8c15c81f305561b6c36c87570dca407c67c88e683a722640748e810212227c15c82ad19da407a0e0c8a311d6238c0ba828282bf04b42f783cb006e07040af860f00ce16a43198e8107c6192c16e820f199a074a0afc3cb025a183c0158e8700ce16a4740822105720b746e480770b8e024c0fd821d02be07cc2279098838300dc1e58629038216544758175055e0a0c47142af825a0f2c01585f702ea186435f8fef0eba1d7c05d87290dd23aa4178844f057e0af431b84f7097a3f3a0e0c02b1136228c30785a91d02192c15c84b70bee077c31b86bf0eaa049489740c1805600dc3d187b70f7e183c2d48e810c960ae425b86290bee11643318d071d9d02f615b81c50c1e132a045c595047204b41e5802b006e134c0158d650ebe1ba43aa871d0db21b1c045835f113644b444c408b805635943aa86c7017a1d7c3748753192a1b642f9862906be342c136889b01760304298853903823aa432f844f08da22446ae835b097e0fec1c682cd0c6e19640454239825a08e425783cb00561e1c157860f036e1a14181cd690776122c67942af855e207211cc3cb005617dc30c87550ea61b1c11c826e855f0f2c01582af1fb204b41818d650ebe1ba43aa86d90d8e00dc1af8c710e3d0c0e1e5802b006e1bd426942af825a0f2c0158d650eaa1b1c3a985f31a1608e613680bb0a62197c1f98fb2825b04b481583cb00560abc1dd823906050abe157812d20560f2c0158037081e0e8c30785a90c9612dc22e889711a605d431b445d88aa173a207c595205600ac3d187b70f7e1ecc22e860f0b523a0430e8ff90c960ae43aa875d038212dc7ca86d90e5213cc70382aa855f04b481584d4847333cc0f1c0c3102104b61e5802b006e0abc28b81e30a3a08e425084a711a2125428382b9089e04b211cc62900561ecc3da87190a0e16e422787bb047229220f1cd650ebe1ba43aa86d90d8e0d7c6b28753192a17cc3d98d0b03c6103c32f42af87963a1c26a802b055e17dc6b543038f6633cc2088d68855f165426884e306060aba271c6ef0ecd13463df87950607183c18184d089ab0f2c0158d650ebe1ba43aa86d90d8e3f642ca803709aa134a26ecd650ebe1ba43aa86d90d8e0d7a26ac35f200e225a269cd650ebe1ba43aa86c70f4635f4871900504da022435c41b78bde0ffc33c81b683c7401416081e289a316a403384d10c95132e2f7904104c111c62f0859d02e621f221ec47919650f2e01b87f70fd210f42b98579103220141a280e1103a0f2c40a443d8fd217e401b87f70c321d5436c8787087a1afa1f1c3e32271106e43c88630f3205d435a43df8f32030c43a43bb9ad617343a7419590fe228c3df85f9057606543b481250d7d0e5e0eb86b6848b01c412287d286df0cb433243578b4618821a3c2c107750cf612f856485f3129c37042d98e863cc201bc03704b71a1c89d85a904be096c13185c31a860b6432686bb0baa135c269419f8b520d1481882f4827744742da819f1b4243e41f7808e806f04ec17c80370ae644742d3881885f33a1c01b813b03ba0cf41a3800704be447434c80030b4e0f5417c43479d0e00dc09d833d00560d1c418878d0fde1ac4087882a868f3a1c19e836f10610cf609d80371d0e185419ac0d7223a169c17a413b82762072157c51d0f7e3a7c46d40b78962132c05b413b806e04ec12f818f066904ee01b813b03e635943aa86d9067a043c3c382af10250cf66b287550d8e20448868786866b368415c82db9ac20b8a0eec2fd0b4e44720cdc5ef0e79044e8c4903d0e01035e12f8df6806f00dc06b811300561bd43f1411381ae00dc015811282ff330c39f40d79d0e205a01bce87006e16f40bf80d701c21b3441b875f03bd05fe0bf85bd0b4e2e2c01f835722ca066a0bfc81702fe132414686f31f9905fe07085bc806f3a1c30a803702fe0bd434c833503ba11a4405906908d23dcc41841dd8fba15cc3ef417f9d0e05fc3f186f5107905fe40b8113a0de1f5201bce87006e044c17e83d51d2a1d5414687c0822700dc5e18e8702261f3464f857b02fe1f6c22e882720de)))) (q (q (ReplayFast.packedGroup 6 0x3a1c02283c31c6e3d0428c91c7026a17b41ff91370342182c18c815700a20d642f8810707e2026404980790ede42440df800101aa020422781cb229602bc149829f00fe00ac28241cb802a0462040c60b0be244dc25583ff0a42068c0408287041a08246218435188d03561e183f101320352000c3c307e2026400080d58b0e171203fc8431a9e2002000c157026a17b428c8e371d0e0f0c7a091c707fe011489b81a10c16014401e831904e60d642f883f10132024c03c876f037e44f42cb80d50846000403f81fd1b4239842cf802b10863ab4400407f83b6072c5fd8b1317e22ee4542822b003e04ac100807e839709cc0e981a30395076e614802b1035074e11481db0d5e34c4360866b04aa3e9455482ed14f500065a8800116a616945a740d5900a2b0c22d80d4826b38dc18c83c30bda14647438f41238e0ffc022913703420d647c883f10132024c03c84ab0ede42440ab8ecb0c2638242e2858703a611bc2908ea9002a04d4891857d043a084c41b82c50ff5084e10987f5101e094c3c2421d8fce1fb4109c4571585074e23791371d960206040821d0462084c0e98c2084632ae421c8a5c843b2ff421c8b6a8427084c5938f8315d5084e40a801f098212f437f4081886a110c3f28b6f16da29840408b72841308c41048a9f17ee3104592801f1ca10826118815904122a4460d838517e5082610983bd043a0824651421d961a1b54526420988d2080440a881b04122eec2768e7e8427303c6fa8b20841b30cc54b8c2d18322fd461a81dd877a07a20d0c5e9036602d48a540458a3201140ab855f083239ea022c3c31c6e3d042468e87007a06fc5d6832b0a32122425b81570bda149c038806b02c205ac26782e521220d8c1ca8e9b041a17142cb85a70b0e299477a81a11f42084c30a8ce90be201140ee81a9211a087441b87fb19ee1fb210ec451104e0e943fc41dda11a107c2288130835308745278b27161e2c6458a8b2b0aa607740d491b705a9087610e8aa315262aac5408a890aa613c210ecd890b021d62022c61506c601143f2821d02720acc05d82330b022a9a119c41f0262128c7eb421d8fca0d8c84682b703fa08740db8f08843b0ebc31e42138c2606cc8a580ab01fd06865328e9b00e217b40da85e90be2182c109830b1dee09cc0df82b7027202ec0d08045178a00ac5ea89050c76107445341a1834209c43628c95061e23d2109c5ed036a17a43058e9b038e36842c487c7042506860158fdf0341084e1398045178a00ac107c8010582210a106ce371d0e00f428c85ed0b8218cc2c6817f84263ffc0e541578d7616a41e68e370b8617147a084d722ed03564068457106902761db86f0807f00fc30885a7230a17bc04e83250752395406a409d8c22147c0bf86f702ae02720bfce550c2205fa01fc5bd04d600fa04ec09d0c2200fa0fdc3791c9e0d9a0fcc5a90d0e44ec2b88099078607e40fd91390bba1a0c74041fb8476372c26b8695095a3b7402f41f98d0e15c41e1913b0b5232a42c7801921f500be1fa85fb094612fc228835b01ba340c3bb87790ef61c2c38b87291d82112427a802f0e8e0d4419741f7838615020f4c08504521b520eec3770afd075624b874483a716145ba843516e1070626d857c836f435c86c419fa12204642af849880db01b47194127824e2e440938af7167d018e1448e870a32018c20c82d3032f063432941038846040a031c1ad00c5064e1f48192832b030c41241938326119206ac51f0b6632cc32d40cd8c8a03540668ded0ec1064e10c8fba831716540c540dd81ba0d6a0c5c1c30e61060e307826082ff05fc8c24105a0fa09ac82e83390bc60414201417387de091437d41698b7a0bd2074c5df0bc603a20afc5790de904f625690bb0cfd00d601a86150a4e04f419a813a827b00d405e85270276096c72a911d0326165c2d3808d0306368415c83d511660772090cd2d060d015600c8fec80a70d2c09e8120806b149c01a80398d3a04b201ac527017a04ec12f803700060ae401a8193193200e42cb82e3103900e67db82b304be3a0c2ad83e503a2157402a80391e52139a01acfb70566097c25881971f4e00d42ec85d71cce08f47f480190ab607e402985ad03aa02dc1d5413b8a4e04b60e6803681d31a7c89c40d78a26180a05ec527017903061968828817b017c0df80e901ae04b42b9813b04da1b14822815f068a05a405e84a501822e2c2d384c9041a171205ec89b11d60b1405e416988b21eda0afc05f037e2134822413b8a9621f420d834510fd04b602f81bf235a017c0df86f510f21e64431884505ee21d42f7817310fa2e2c0f98471200a0652074c0e90ae6017c09d881881d304b4074413b8b4e44740e6412d8bf241c402f40e981ae017c43c879901d22e2c8c285a7039a0d0c74182f7047a21d40099053195103a60df816910f9035e02f80e901ae06fc13686c50d8e325437287e90af215cc30a819f025a169c3b5412d913e22f447983e90d65035e074805f0af215cc0e6911d01ae169c45e40e981d2017c0df91ad00be06fc29e881f025a21f45c582df03e62122096c05f037e05ca074c05f01d22e2c8c285a7039a0d0c158825f02763a0c0fb823d062a350c009818b195236842548647099e356c81740e980be06fc29e805f037e46b402f81bf10fa207c80f819b0eaa) (q (ReplayFast.packedGroup 6 0x10642a28df7002a471c876806b02ca3eb2076c5190bda44046268103206215142d580ed0312191a081cc4d0a323a1c2a28015238e090c668913d0b56170473490d081ab035489e41018f9e070c3f740f7a14220f2072c7e1139502de3bf87db02ea01f2029c40900a6177c05b40e382ee0bcc63a40dd9086118c40040d9a16e43dc6e540b9858a3d6a058c4b100bd02be88d81de815b133432e824d0c9d02ae3a886a70d79029e19184d8810f11e46564081804a06e203fc479023d01ee4b8863280431d54363802104d901c60e0862480d70f1c37e406384fe323202bc47909b1012e0e687e113b501160df8e86808733d4137402f8bfe09dc8618cfe804306fc01b4005800a018200fc02b20dd00262378df0800b0a9c0cc8da0800300048008005075601bc0398652800b00042e590ff0012001424380010bda007c010808f2256390418081ed1cc203f2010c01f00120014247801502ae3ea480080010bda008485d8edf0086081c85b8519210e16342f48597005e184c23a827c805f17b42f485f106c606fc29382730c16011446c88f511e200bc474404580563482021c1c9038e006a010c009000a121c2f68021042e18ca010c009000a43dc7398118803f00240028487091e055c00085ed003e170c2c185451d3600848958e410602398408180fc8043085c15b909b00a1007e002848714c9002600085470b06170a002c5190a8e14642a280150002055c2f680090c62170c02283cf0b0e44dc2498eb10bbe179c203811b010e458c0028c69219603cc1ce40058b86165c63b82170c6238ac0df832b003e001403b8ce1012a0e7415b844f027202ec11940058bbe38ac195806b21ee00147208301015a188c0d3804300421e7416587c8804340ac01087be808716ec3b84021859603743cd401f8bce177c0438e2b0042051487b8e4106c6007a010c36319c2039c67d8b5f054e007a004c00102ae17b402583cf0c660114820848502363ac40048ce1004242340c3861302de02c42f4401f952e30cc6068bf5163e30bc117801f076601ea010c11b00c50026000804b079e046c77d90411d6217b431984851ea601142a28e2b02ae00240fe83bf1b92037c0df816f0042010c1d7826901ee09f2021c3631c0a0e7407d8a971b122c7a010c16f004238141ce80fb01ee2d52010c16f1c0a0e7422780fb05260be420f40098002012c80083cf02363bec8208eb10bda18cc2428f53002a40ac02282410b2e38ac2a2824f02ae099467590f700f239cc01e832b0bda006c26f81b300e2002407386550c160e74227805680132bcc0938a470c86008411a8363008619ac004827d01e6164a038c4df06c60cac5af80fd01fe187c227839100ae2bcc0938a470c862bd401082350762345a02bc05700e20b043df40718f4a1eb406e87a680af015c3d587ad1aba1e9a02bc2ef0dc61eec1d687be809700042e140458912120c743800102ae17b42e18a650b06085c2c38b8b1df601140b5804b1c820a4c10385e90c264234014404b89063a1c0008c7714ca085c6958045879a00540ab84e0802b00042e1858302ae0f3c2a28f41002a3ac42f684c30c8d00562e183cf18ee172c00a809504323f6c89b40158b96151c0c985c30bda191c10b84a9079e142c267804b19c2014415b40018786146471b80451e8200041f484a907de471c20c9137051e350a000ce371d0e0f0c7a080450a320004038807f0c2200548a58057014e02a420c818d02de03d42c4829280af177c28c81b50102063488080568103039405c405787da015c28d80e5011a171202bc3ed0a3238dc743803d022e063404687d31e46364200ac071078638dc7a080011d0e01141f680af00fe177c28c8e9b072a0f5c0ab8015035e44f43e9859700ae40ac26f80ab11f23a1c71b851900023a6c1e18f41008a0fb4038807f035e1f4c0a2913d0b8206b43058611072a0e3c0ab87c701020e1c0158063041d02ae305828702c605740d380d880ff38dc743803d0bda14640da83ed0bd2158c0d681af18d2038c3e94071878614647438e371e820c6401e807f015600041ca8ce907da3a6c1c7804502ae17b40808e27014e03ac038801b077e0b5c26f81ad090a437400281b70419040671b8e87007a14642f680b10ac606bc7658e371d0e02bc28c83d7227a1f4c2cb815d027240ac3e3813915f203663c88793202e1e2a058c1b1016102ae0008e37072a01fc6748e87008a0f0c7a083ed015e146474d803d0bda02ac20285630342124c06c8e870c6244f42e0821f040d03662c380d59dbe1712055ce371d0e02ac28c85ed036606bc24787d302de04040c382a6815700f418c85190bda02ac00d82d709be06bc24790cd0fa502be01e8e571c02071c09e408197f22a9c6278c5f18c21d8c60e407f80020fb428c8e9b1c6e0e541c78e87007a06fc1e18f41008a055c29385df00fe3e440408015035e071c89e87d300b216b42e0805709be02bc0ad816301fd02be2ef8057092618c404986130c2a0d8c84681b7035207045a3409381b2377c18481b715e61e0c3c98cb70f0102061c78f91072a0f0c7a0914b010210640c680df02de146c30980f50c4d020608b8419031901fe6b381ad168a0d92000ce371d0e0f0c7a080450a3217b48e3806d0ede0ffc89b81a1000206b48a580a9015e344c14280fc8003) (ReplayFast.packedGroup 6 0x1be2045c05d002a181c41288d50c1e17c404d861b0eaa017430685d5017a022c2588ca5100a1d9c00e82d910bd026e307805d0baa026c05e84b1194a022c427815f1009026e161808b8116017602e80930072026c307889701c605fc44085dd227207cc59e409b87ea0a3402e80930c1e038c04d80a902fe02d2076d02100bd02d630785dd227207cc59e887a815339bc01c85d50d8e1c2c20b80c302fe22ac3d484ad194a01f4136409b82fe17c430d87550e3a23942ee85a90b160e8464540938c0e206a02ec6070f8d010e0e7815a807305fc01c403799b61872014cfb7006d00160028029054a41b484680ed0c4500a6002817f1d6e0b840cc40058a3222dc00185ed0a8e151405980430c62085c00280930052017420280b50922158c30387a1000100a62e580290a8d024e00285470086085c2a285cb0c6202cc45b876d005332b475940058052151c02182170b9617142cb854522de000c0df8005116e0d5c1ca8df1180e33a42c485f10c160b84000811080873adc08c80930136000c2a385450206424c1708001024e000c2a2809b012604640818cfb0666424c17080010bbe00541ca83e507da02a424c84e102d6386428d81f3017606dc02140a99cc202a440141038166151c00a85ed02063ac466983411af2181c0cf81279826172a08cc0930136005425a8e088127024c7f58660812715142108df1180e026c2a38357084a058c45b858919d2182c00182e10002410400a86891dbe08542e585af036e024c402409b816615142f68eb702ee026c303909303cd026e00a854502ee3adc89a800309b20b84093809b034d044617081b70222114444b8ead104d044608c8c608137106403685ab0136044419941a780060b8400a84d9016615142a38cd31c1a311476f85cb2122039c0db8070824f001400a812682ef41e484d4005802a3adc00240dd8b8a1934375864a80d705dc06e40038b62000c00a806a8007005400141a1a01a3f241e082c50dd21b3433382ef05e209b466c8089029a3d3a0cecc6309da2f220ccc00121c1064e28f91850b4e37c47fa89530235062e76b8c988313118446941398bee04e20c2c1cd00bd04965c58e8705e9028e09280a282ff16a40364151878e20ba095c47320d5048e2ca8856820b007c3ea80bd1caa038e064880510220a3402340c9806a032407185c9051a17dc7bc8755020a00d444b83f5015e1d2c299852f1989041606480351135038e01a80c9017a007c72a884a8193038c082901f0ea61b3c3aa85730a2617d405e8123003e032472a884481931b6415d8c8f076a447c3a5879703ea0fe434d80c8820b038c05e801f007e041442b40e381c61bcc7bc87550e160a3439d85350255038e07186f30c3a1d54385828d10ea3354347873a81c71bcc30e87550ea61b3c3ae87290ebe1ba407180bd056a1b64363815081c7007c42a884510a217e459e80e30d56447a0a8c6ad04d9038e36c82bb223e323c071839705dd011e2bc836e803f05fc00f815107ba23cc01f8184803f007c01b81fd0a4e073200fc185031241a483383ff003e070c02381e0831341a40c2801f20de15cc0c4818b1d5200fc24e418b830a034400f4189889e15aa00fc01f01790616146906882a306140a88034830b07f40fc417f817a00ac37a411f85a21bb2049c0930232047a087c10f04be05fa0bac175106105fe447825082ef20043c88175106905ce1e8874c82df180430287f082c70d746888f4682bb0db4688837882b71c146fd415785662cea0a7c45b117504f6289818a827300ac30c4045808a09b209acbd70435049e237828d024e38dc743832b089e06fc67788271d5e3352095ccd51021049e75b846f024e17f4227828d0e4a1c2c095876507ea335419585450a221d2a095c44f0bfa12fc31f91130ef60f5c2e185cb0b2e093c09a8267025504d67ad87f8825711d4402412788ea0a942378623000e03b206dc59503ed02061c0808081ab127c72440c9829e45e2011c0231a71023e30280da80db03547434005800a146474381bf04da1b146a6806d0d0e16440988bd680db3a1c0df826d0d8a3534000812705c100160358003800e0a94002825f233a000a035d11d011e0f2403690910ede36842d482e880070324001806a81934474047800704be37bc17d8e37193201ac1998395019101ae047911d1d0e07241e488b705620cf412380770b0e061c5328da1096a01ac164852c800b447412f8337193200142d48d14824f16a433a8e9d03e620ec0ab411f96b6309c5628b3318c22f440958d56823b169c28684470b8902b6517836b1449014e29584cd0d2202b42668f2b095201d40378073033a321c1e186510792014c08e40ad899a12a408f8185024e12441d384a9099a047c0c2812709220ac431985d50c9e02b432e82252212161c12e82e7190d049e2ef8407063e193a08fc4a922b61764665411998aa30745538c4f17f20edc0f4411796fe314c21d8c6082070ffc18d40ed8bba4222059d0f10a8d023627d85ca802b02cc07685cb07de14642a28df7002a18c425884a9095e140428184f916c6045c1ed80ff02e60232049c10307160dd4629408d8a32106474385c5011a06fc89d8fe921b6024a08bc5190a8a334c08f40158a323a1c2f68633002a05fc2c84103862e2aaa00ac0ed0b8a172c1f7808d0a32))) (q (q (ReplayFast.packedGroup 6 0x1b0c3378085077a0774221897b12ee05343a882271306018c4be4081945e110c4c84049802227ec221897e808703641f485eb0bde1f1c024804306c6040c0088a3b13fa285c5158085045605641de872b0cd60d4a024c04301b20fb400885c51bde01244c68a3b088628aa024c11901b1010e08180d9071e01240218081130a288c21c8a2081030fa42f585ef010200442e2824d031a05140b2808313fe25fc21c89fc810718b42ec84931966009400885c51b3219ac3458119131a28ec51989a7077234cc37f8273027e278a021c0d907d217ac2f780430f8e285a021c0d9071e0fa42f585ef00861f1c510404381b20fa42f585ef008602063e38a3c808703641f480110bd617bc02187c713f9010e081802501b202040ac85d50c9e176400885c507d20d8c31685ed0bde0214115854f1a2e07f41dc85a70086458c4e984910a6e0752040c5ef07d217ac3e38a3a8093004406c85c5071e0fb404b81031bde01244ff8a23147e28646cc86730d861d4407789c280930364081809707da0fa400885c50092020407789b681030364081809707da0fa400885c50092020408180110b8a0d8c04b808301de26ca041c02502b202141158d170772169c0779163137902061c780ef137101261c783630022020c04089f91bde012450991690ce50206008808113fa28f46cc8def0ce645a450b4081802217bc2768081022a234c33880c30d4a02bc075896105da37bc4b2409781b2046c5068097136a04441f4811f0bde282c2f587c6823f0fb400889f70726171450283bd1bde02ac5004111820617b42f7811e812f0364081811b0bda17bc0788a0b0222025c2eb83e50832377a08dc11b1419048e19f8a228237260408180d90872110c5058a05072645bc08d411f867e046e4028a4b1405044619f88050702280a081c933020624640888439126104662f585ef07d21f1a088c9330206246406c81110726110c49541118bd617bc23b81110bde17ac23b83e70252392a088c5ed0bde0fa4402833f009624d2081c9251266036431685eb0bde03cc07780eb12622474284891709da234c21a8411118224ac1c7892881cb286c50f83711251036600885ca815f05340be4055802217b431781ad00a902b61bf8383126102861e288051aea01d204acecb030203fa02ac55d0399006602a83588023006400887d480f7012c05640198bda07f40e6801880eb0e2c1c08a24809b28841c18a3c8097012c7c0892a80970da43e84019809a012c00c8805014228e44a891b1126a1a84088404b83fa00642f5804b024a07f400c804d100a254485e8935144a0dac5178e130026365a025c019013217b42f580d90096170400c85d71106412a026c1fd003217b42f580750476013404a90330b82412c025c2f5025a012a026c1fd00ea028411d8019100a18b42f6862f0bde276c0258a390416017407b8a0f0ab23bcc146850f138a139422780f90296013403d40a1803217b42f5811b05e9025600c8cc3230a3d6203ac0190bda17bc19f80750032175c050809519861642050c019100a0dac4918203123d02564e8820313dd01d64e7820313d901ce33e85e480330d8c00c807300ea025404c839d04c6056c13980110bda17ac0e687e101ca247c4d680f901e6040a03ac073003217b42eb85d50bd6028403a8011039a1f8403789d1023e111c2b680ae80eb01cc03a40af8bd623c48c8869680eb0044025407380e601d4015812301431c6c2eb9101032d01d600c88a90bda0414418807506560e642f7805d0bee17b4082867d051a0f5c76784bf107901d62f7805d0bee17b4082867d0c361d54385828d00ea02bc48080a1097e1922057c5ef0bda041433e85f70c361d543858075051a02ba050c5ef00ba17b40828901207e1b7a039c5ed0bde017400c809501320c74140839d07320a34227832b00e617dc082861b0eaa1c2c03a80af104101d62f7828d19aa234a039c5ef051a00ac09c8fd10eaa446446940198bae440403a871b00e637542eb85d50bb6004408d85c3024e458c1b0827d0142164400c8cdd052901d6316844b0c5a17b42ea85eb0bb201d4008806f19c207343f0811f030e26b422384670232458c41a857113aa029c27789d8823f18bc14f80e504ba095c08f8187060d048e14f8a0e80eb17b4008812c80e71c6c03a812280df01cc037868c82bf17b42f5815f140103962f685eb039a03920afc137020a05ea0adc011024f1c6c2f582a70bda17bc0e689cb00fa040402e90b101ee0b14500404b8bda17ac02541239baa299a08cc5ed002207342f585c1025a23c43f089c713b615444ee411186fa2892081c9791a4a256a047c2c50da21b943bb8cd9011e0bbc7e4900d046e02242638d2e81c71cec31587770341035639d87770da217ec289872d1d4602d621f8fc8808b1d54363804480bb01742d480dc8153117c0c4409b803a2142049cf0f0271022e88f86410d522cf202ec09301161154049805d0be2175404d8fa70676017a04dc17f0126183c054809b208a21ea04dc60f00ba014c04980a9208a207c04d40a98bba16a42c5913902fe024c045805d00a6183c30685f10baa06fc0588633015206fc02f83a100a6186c3aa871d016a237c06a84b70d763cb43c481ee816b186c3a981c31cfe207c29881230b7e214a054c5b7093e1f6204dccc5208a) (ReplayFast.packedGroup 6 0x1a242558035058e345464c4035a1c2000400a90b30315009600c80150c2a000c72a82a70a3205fc71b8e870b7a2f0c0df834900da165c0258805089e013200cc035004a201400c80390053002c01440398af2011c02a845f0af200e47fb405580ba22148378846808f011c2bc85f90c321d7c3a98c950eaa017404d832d1e6200740d0885a808f15e42fc86190ea61b3c64a875f00ba07143b3845f00a900e600e8844805300e405e40258032041405e805b1cb60092006cf930019009640280190052225c196845f020a016c029805f0af2185c3aa886311461cbc02386291ebe009444f405f8be617e4437405b900a00642bc8029102600d402e889708be0304387875d1e4e3b6c43740399f4e041201ac019020a024405e40198052227443d85f90052006401a803901a2053c30d87550db21f0c0748fbd059e0aec80a8549055900d6402887b08b617e401a90451fc61d543a9875f005a1b6436786e9011500e60148805007200643cf870d110100e601c889c80ab3f8c822802d0dd2404c27f82c51cfa3c340d090af19b20f04116814d0aaa075c04486f1014a3a4201cc00b0072017402a844f08be02a4440890110ba12c40c8805b068e18ca02dc4b10d8e1b641368c8f03fe454c284405580ba00d43aa87530ebe1b1c36c86cf0dd209b4137802d00aa032c44540558bf2022a01cc05d056a05ec01c80350eaa1d7c36386d90dd209b417781bf049e04d201cc00b1f4e02a201ace95026500a60968035100a018c014805f037e00e4230888700aa46b201cc05f037e00e401a805b208a222a02dc05f037e0782014c03500ca2014031802900d202a402d4069831e043c034405b80c63a543a98c95006a016c4724063801642d40314065807223ba031c0350f72002c1588633016206fc0cd80350c2a2014031888102d246b2031c45f0609016e00582b304be044c7a9881280ab1854402802b0aee16f4419801505e9013639b829b06e60e2c54c404b836e01ac45981e4804b35943aa86d91e2200946254049858a1b143638c950dca30e47e44037806e02f2013c75f0dd21d5436c90e31afa009c8644037806e04e2021c0891945010606a80e2804b165c1f0401984e602f444e801900be16a406e913b0bba43f200cc0250032017c0df854d05fa46b2012c273017a006447782730032055413980bd122616a406e913b0bba093c89c81f30dad006601282c504e602f430a804100860124127801904a6012c6fb816880972d144854019804a0104024824f0b8a09cc05e82c5004a0104021801920aa012412786150b4e0bd46fb890a80330b142fc86e320460062024c5f9215e3d7405c8597003309cc1628043017a185402482f520620062024c2730b7a1b9c3ab8c910c6a09cc05e8615171640c40ea80730ace06bc02f4043817a1f2c2de80e11aba1f12020c025058a17e430c82e31eda1d7c37482ef045a0f04790814d01123c4a012c2c504e60094021824f00820b6a021c273004a0b142fc86630083153430a82f52062165c2bb8805058a17e47ad824f1bed009605e80250f1900de3aa86c701d9009602f81bf02ea008e7908f0b0dc9006614b890a802302240a68ca2801717540208e810bb618bc020802301b20fa400c83c7004a00442ea855f1ade05ac184829d006e002c49340418032008c06c83ed078e175c0b68ed50fa5009601180d907da0044024802500ca1712012c0410086004401180d907d20064317816d02c2249c1848025006d0126021802301b20fa400c83c70c5a176405340438bde0172020c5ef00ba009406c800b80460fa400c83c706c60044317855f09b235bc005816708f20c2401b89b7133e1ec40a38a1712ca03e40af40378bda17ac09b80c902f5009600885c5004a169c7824025803203641e3802307da00dc1258597096e00442f6862f0bd6015410d8025005605443f0899713920aa44e6402593b617b42f585ef0fc201740124037849a1bf2012cfdf01ed008e0208025100a00dc1c080228083009401b80a101b100de012844f100a19ec49480ad126900960128931003200440468f86804b03642f7805d0032009402083d10c5a176466184fb014d00964028019096e17b42f585ef067e012c7ba802306fa0dac3ad8a2909f60a3401b805a804720142f685ef067e3dd400c85eb01ca13ec23b40198bda17bc0818025100a0064011833f1ee901062f685ef067e010440240238032009440281030046010603a804c804745bc06c4019804a17b42f7833f01b2025c0128043020600642f785ed02a500662f585ef08ee012400c83c10772289c4c48a1c803303ec4dc804907ce0fbc00889f90032289c0558a13049a01dc0b289a112a6287423e804101f2259a00cc14d002227e404285ed045a008c00c89ce809301ec4024043804a040c51f88050bda17bc1c18122804b025c08180d9002217bc1b183ed07d20a340218393072a171402489ff144628b451f8085004a0c446cc866d0ce619bc36185a700c6263c07c80fb12de270c04f8d2502921d4432b82731432181422081a3049a07c40c689e502ca08a40d589a9013a11fc0a34063802227fc6f78a190ea203c44e14049802217141c9836301e603e407d8049010a02041a986710ce61b0c2d38063130e25a44dd8751142a09340c681650146268a031c3530ce6)) (q (ReplayFast.packedGroup 6 0x166c2fd807d002233647518555008612fc262843f10621d2c00b80511ffa02ec03881e280872d247ae80398292010a008c6670da61df4373863f05e20044177402f858a17ec0368277005e053436986e700860bba019c7ef191e013a00dc01b0006001e0038428801f03cc007402781d6003a00dc0f5001d005600b8048801f001400d80150066009c022803b00c6003c01c402780fa009c00a400f801e2a5a01cc039152d007e6618e1b003d00f61e8800306c2381420084268003000401e4067800204ba01bc193006d019608e803680c700040db406199f600da02fcce9006d0166304803680ab11ac01b404f80021ff2025c001112d00fe00087f680770004170403580021ffa019c475006d00a66f98036804f006419f4025806e014c0138427066237c40b9916300e500662378036802f11cc01b40138006344419040079f0a00da002ceb7006d000601b82a5006e0064095828d211a006c0228001000e208c4138005004a20843eb802b0279001e01b8001003204ac146908d000e005c0028012802f00dc00080170c0a423400d8045000e41ac22787090e221c4c366910d0f261e3c25f805f2251000601b801902560a34835844f0001005e01b801902560a34835844f005200060008016805300dc846801b008a001c835844f003200a43f587f30fe21e040b784bf00be33947f24029854200da009c03720d6113c00940179e0e234a000c001000e00641fe401399aa3f947d8878c800f00dc02282b30542055c0c7830d047e098c3938e43006e04ac01482a102ae0114159818f061a08fc003826305d2424400281cd00321c8c0a9833f20d60bac07e80cf00b2004c0a08355002e2f6402a84b90fb500a68468036804b00dc835844f191201840b882b91d7d006e78e8036803341b401b4017802e019c0328ab2802f2afc0318c6c802705940278120801f34447ac8c2b00d230ba001c037006633a42ef8017002610943188005001e189c30586092322014c2578c0700ae12cc835801b06260f94004808722de076412c85c1012a009400c80ff1f6e25140018028804b00dc603805720d603bc0124033806e33a42ef8017001e004c00284b3095e41ac70581d1007616bc00c401b806e33a43048032802f00dc00d8ce90c12014c25984af002e00ce2e1839d07a609f200bc03719d2182c8358c0705c200140e6803500ae0f94019843d0e9a005c03f803f036e2f7201fc2e1036e2e5423e8bda80670e6c0048beb17da10d45f2401b806e33a4305906b180e0b8400281cd00a612cc25780350c12015c2f8849b0ee6006c03a880b036e2f7c015804a80372f8c5f4806b14fd0066009800f00320c4c7f385ca803300dc151800500261094257801922ce03fc01d909101cd0066009833100de18c4111800f002610946e48faf0036037c07f4013884e3ae42158f49001e004c01b807d0066014c3188df103b2170404c8ce9007e177400c8f59064e0ca200cc39b087a162a00ac627006d004e01b8ce90c120e7c023400f806e004c0078df1067237ea007c00f003210aa007c0370e0e12cc257800f084a00ec00a909119d2182c3d7403b806e33a43048046803300dc009803b1be2006203ec005006d01ee236842680f317f431f84b7098a0072039c02700e5002e02a800a80eb131413d406d8bfe07aa01ccc2b00da30b201ac07d0fb603dc08080b70d45000603a80350256000401c4035896200d203ac0bb0699005683685ae801300dc004801480e7014c00f4015806e00540398075072a01dc40a8079052e0a643c34079a0d61fda03bc045103901d60398015008a01d401588331082017425f906d0ffe0a4414c878e80eb00140228831107a017403a906d0ff901d625f829105321e32039c2a30fd101c60138053085100561f48015103200ac40b406d86d62012035c375100901a61be880480cf0e24402406586f62012031c3831009017e1a7880480bb115c402405b8926204a02ac4ad1025014e255881280a30b14372808f05e10136630843b16fd012e41e8669106100f601e80051139011e0ae8804808b33bc01b403f9bf60062000c001032900f600088a0807300043de40378002206a015c575100900a65d48c6308fa315a013c3ff102500660fd88048003006440b8001004e0cdc02e802900563a1c0df81e103c900a6022861c804f009c2308805066e0bfa000ce87037e024c0004027804e006440b4027802a2052010c6451025006601b80191caa0064014805d103a008409c87550d8e09b401387f68043008409c40198276006200fc4911025007689b88128033011c01c801d003e012c00c813900a6013201cc01d003e006409c875f0dd200ac02686d90e5e01742d4860f00ce00f401f83ff1e7e08840de80390572148c8b1913900f2144429280cd065614fc42582ef0eea0aaa00ec01902720134028801d1096014e363826d004e216a028c053007900662938018809b149c3aa8139003300648e181048097007c42540478a4e061201ac2b30069002e0058ca4807b002c0c14039801606ea01ac00b0c6500961708071000704c40bc84b917fd000600c85190c2a000402e8805002a02a47438025007a0d048e38e9d230a165c5e18c9b037e014400a80030095009671b8018800300640128e87001605fc00a85191c6e438405980011b22) (ReplayFast.packedGroup 5 0x800300c2016440c400380fa00dc0008003008a00044798001107200140088009007e001400087f1028617fc839900d19ee448400780c5017e08a43bb800b000e0fdc28a874a801300fc0228005001a0022001c0031045003600285bc8013000c0008811103a1e3c3f880c302850006000807d102d00060018811000200143f4400180ee144c1fa803f000242a48554007834a0032001c045000a005c03180070026000c02a803b09ca015c0388027003a004c0018055005200f41ce40038026001c01d806300aa13ac001805f002a177c00484268027006402f8059008e017c02c80130006177c213800709ca00ec1ec8009002a019c02e8c7c802b0674630400780c600ec00a801b00aa000c00e8027000d007602a800300be177c213838f0012045a00dc01500760064001805f0bbe016421384290026002462980270099005600a80178032006a00ad0d10076102c00a8019002e007400f81090216043447584c500f2317c5e38c5b0eee1b1c136826f005a031c62c401f974a2e9c15684c5086e10e436d8ce7111100760018107042202ec0034017803a01c408380bb0421005602b84b7103a17f431f87770d8e09bc05d8016802301940008818801f00d43ef8595038640dc0208023213a126c27480151065000600287e9000200bc2a885570022003c314849b004200ac1f9854d003e0cac7af87350d9a09bc05d80190851007e1fc83f3201e10b421386c5004e015464a801f170209d421f8cfe8043126c31485130bf6035c3a5853b0d8a1c54195826f0176104c0258021085e113c069400f802200bc2ab85510002144c2fd854d006218e413a800f0e961c54226400f80560fcc01283f900a6007c5c08027001e01c2018c5fb00661b443bb8279006210fc31f40318022000401987770bf61b4428980d721521b14137826d017600c429c8748806333fc01884c50ba6005c0254033800200442fd85130e961b1c13780bb00560fe400bc01900e1004600b80010a2616642cd85fb058a0044751804300721b9421f874a805f005c2cc859b005e00fa012c3f907ea012c02a8071004a009c0198c7d08662e02019c44108622e12015c3f50095005e00090370b2a070c36586c519c61ccc36780d701b63b0c1f9832b0aa200ac66c87490936103403d804a8003000403e82730c6a00ec162801703fa17ec0e6804919b23a8c2aa8551009e00cc5ef404f8db61b743a0877d016900ce16282731ab2190401981070dca07fc102874b1eba329c1f9847b096e126c02d40498da21b4c36386d90dce19041364017802e000201cc2f100720bba00bc2c50b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25282 : (runProg 6 (evenMask 217) (s25282,get4 s25282 0) p25282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25282 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5125 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z6534 u28 28),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z7616 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z338 7),Z5467,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z6809 u68 68),Z1373,Z1373⟩,⟨(R Z2318 u61 61),Z7831,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3385⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5778,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1646,Z6937,Z1646,Z1646⟩,Z2491,Z3689⟩,⟨⟨(R u76 Z785 76),(R Z6194 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1833,(R Z7276 u116 116),Z1833,Z1833⟩,(R (R Z2692 u20 20) u56 56),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5151 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),Z6614,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,Z7714,Z2173,Z2173⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5606 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R (R (R Z6846 u28 28) u68 68) u116 116),Z1427,Z1427⟩,(R u62 Z2358 62),Z3470⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5978 u68 68),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z1700 65),(R Z6994 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2547 121),Z3754⟩,⟨⟨Z808,Z6262,Z808,Z808⟩,⟨Z1871,(R Z7353 u28 28),Z1871,Z1871⟩,(R (R Z2849 u53 53) u56 56),Z4965⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5186 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1165 71),(R Z6710 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2204 43),(R Z7751 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u26 Z457 26),Z5665,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u29 Z1557 29),(R (R Z6876 u68 68) u116 116),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u43 Z2408 43),Z3547⟩,⟨⟨Z703,Z6046,Z703,Z703⟩,⟨(R Z1760 u102 102),Z7064,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2585 u58 58),Z3823⟩,⟨⟨(R u26 Z873 26),Z6334,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1997 7),(R Z7450 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2914 120),Z5014⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5431,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R Z6760 u68 68),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,(R Z7792 u116 116),Z2259,Z2259⟩,Z3326⟩,⟨⟨(R u76 Z522 76),(R (R Z5727 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1601 u93 93),Z6897,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2452 u107 107),Z3613⟩,⟨⟨(R u71 Z740 71),Z6126,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7184,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2657,Z3866⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6422,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7544 u116 116),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u121 Z2957 121),(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5132 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1092,(R Z6550 u28 28),Z1092,Z1092⟩,⟨(R Z2131 u107 107),Z7631,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),Z5493,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R Z6820 u68 68),Z1378,Z1378⟩,⟨Z2332,(R Z7852 u116 116),Z2332,Z2332⟩,Z3413⟩,⟨⟨(R u29 Z609 29),Z5827,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1656 u128 128),Z6955,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R Z2503 u128 128),Z3707⟩,⟨⟨(R u76 Z791 76),Z6210,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1837,Z7294,Z1837,Z1837⟩,(R u117 Z2764 117),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5165 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z6634,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z7730 u116 116),Z2185,Z2185⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z418 65),Z5616,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1461 29),(R Z6853 u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u126 Z2377 126),Z3491⟩,⟨⟨Z657,(R Z5998 u68 68),Z657,Z657⟩,⟨Z1706,Z7005,Z1706,Z1706⟩,Z2561,Z3762⟩,⟨⟨(R u1 Z823 1),Z6282,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1914 117),(R Z7368 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R u117 Z2853 117) 120),Z4985⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5216,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1172 71),(R Z6716 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2210 43),(R Z7765 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3257⟩,⟨⟨(R u76 Z467 76),Z5671,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u29 Z1564 29),Z6885,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2425,Z3566⟩,⟨⟨(R u7 Z710 7),Z6078,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u102 102),Z7075,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R Z2611 u118 118),Z3833⟩,⟨⟨Z909,Z6354,Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z7459 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z5041⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5437,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1277 121),(R Z6768 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),(R Z7801 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3341⟩,⟨⟨(R u76 Z573 76),(R (R Z5736 u38 38) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1605 u93 93),Z6906,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2458,Z3619⟩,⟨⟨(R u71 Z748 71),Z6142,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z7218,Z1821,Z1821⟩,(R Z2661 u116 116),Z3875⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6446,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u120 Z2073 120),Z7561,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z6566 u28 28),Z1105,Z1105⟩,⟨Z2151,(R Z7658 u116 116),Z2151,Z2151⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5587 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R Z6829 u28 28) u68 68),Z1386,Z1386⟩,(R Z2342 u125 125),Z3427⟩,⟨⟨Z626,Z5846,Z626,Z626⟩,⟨(R u1 Z1663 1),Z6967,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3715⟩,⟨⟨(R u76 Z797 76),(R Z6226 u116 116),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1846,Z7302,Z1846,Z1846⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5172 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z6650,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2191 43),(R Z7737 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z427 65),Z5642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z6859 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2390 126),Z3503⟩,⟨⟨Z680,(R Z6014 u68 68),Z680,Z680⟩,⟨Z1740,(R Z7029 u116 116),Z1740,Z1740⟩,Z2567,Z3778⟩,⟨⟨(R u65 Z845 65),Z6302,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z7390 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2857 120),Z4997⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z5258 u38 38) u102 102),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R Z1203 u20 20),(R Z6724 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2243 43),Z7779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z479 76),(R (R Z5709 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1584,Z6889,Z1584,Z1584⟩,Z2435,Z3574⟩,⟨⟨(R u7 Z719 7),(R Z6094 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u43 Z1779 43),Z7115,(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2620,Z3854⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6374,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z7484 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5443 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6775 u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),Z7812,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3355⟩,⟨⟨(R u76 Z579 76),(R (R Z5745 u38 38) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6922 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2472,Z3645⟩,⟨⟨Z758,(R Z6162 u116 116),Z758,Z758⟩,⟨Z1825,Z7241,Z1825,Z1825⟩,Z2665,Z3879⟩,⟨⟨(R Z969 u67 67),Z6478,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2078 u102 102),Z7575,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3018,(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z6590,Z1114,Z1114⟩,⟨(R Z2160 u58 58),(R Z7688 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5600 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R (R Z6841 u28 28) u68 68),Z1391,Z1391⟩,(R Z2347 u125 125),Z3443⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5962 u68 68),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),Z6983,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3722⟩,⟨⟨(R u76 Z801 76),Z6242,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1867 u68 68) u116 116),Z7323,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,Z2842,(R (R Z4955 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5178 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z6682 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2196 43),(R Z7745 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3231⟩,⟨⟨Z436,(R (R Z5653 u38 38) u102 102),Z436,Z436⟩,⟨Z1553,(R Z6865 u68 68),Z1553,Z1553⟩,(R u43 Z2402 43),Z3521⟩,⟨⟨Z699,Z6030,Z699,Z699⟩,⟨Z1753,(R Z7058 u28 28),Z1753,Z1753⟩,Z2579,Z3800⟩,⟨⟨(R u65 Z853 65),Z6318,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z7420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2862 117),(R (R Z5006 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5266 u38 38) u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u120 Z1212 120),(R Z6733 u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2248 43),Z7787,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3321⟩,⟨⟨Z493,(R (R Z5715 u38 38) u102 102),Z493,Z493⟩,⟨Z1589,Z6893,Z1589,Z1589⟩,(R Z2448 u107 107),Z3591⟩,⟨⟨(R u7 Z725 7),Z6110,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7150 u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2651,Z3861⟩,⟨⟨Z935,Z6390,Z935,Z935⟩,⟨Z2035,(R Z7523 u28 28),Z2035,Z2035⟩,(R u121 Z2952 121),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,(R (R Z5457 u38 38) u102 102),Z334,Z334⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z6789 u68 68),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2295,(R Z7825 u116 116),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u76 Z588 76),Z5768,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1637,Z6928,Z1637,Z1637⟩,Z2482,Z3656⟩,⟨⟨(R Z779 u12 12),Z6178,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,Z7258,Z1829,Z1829⟩,Z2680,Z3883⟩,⟨⟨(R u117 Z1056 117),Z6502,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7601,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u57 Z3022 57),(R (R Z5117 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5126 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z6538 u28 28),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z7625 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z339 7),Z5468,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R Z6813 u68 68),Z1375,Z1375⟩,⟨Z2323,(R Z7838 u116 116),Z2323,Z2323⟩,Z3386⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5782,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1649,Z6939,Z1649,Z1649⟩,Z2495,Z3690⟩,⟨⟨Z787,Z6198,Z787,Z787⟩,⟨Z1834,(R Z7285 u116 116),Z1834,Z1834⟩,(R u117 Z2757 117),(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5152 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),Z6618,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2177,Z7715,Z2177,Z2177⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5607 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),(R Z6849 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u62 Z2360 62),Z3471⟩,⟨⟨Z652,(R Z5982 u68 68),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z6996 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3756⟩,⟨⟨Z811,Z6266,Z811,Z811⟩,⟨(R (R (R Z1894 u5 5) u38 38) u53 53),(R Z7359 u28 28),(R (R (R Z1894 u5 5) u38 38) u53 53),(R (R (R Z1894 u5 5) u38 38) u53 53)⟩,(R Z2850 u56 56),(R (R Z4980 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5192 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1167 71),(R Z6713 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2207 43),(R (R Z7752 u28 28) u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u26 Z459 26),Z5666,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1559,(R Z6878 u68 68),Z1559,Z1559⟩,Z2411,Z3550⟩,⟨⟨Z704,(R Z6062 u28 28),Z704,Z704⟩,⟨(R Z1761 u102 102),Z7069,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2586 u58 58),Z3824⟩,⟨⟨(R u26 Z882 26),Z6338,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),Z7456,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z5019⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5432 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1228 120),(R (R Z6762 u68 68) u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2268 u12 12),(R Z7794 u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3333⟩,⟨⟨(R u76 Z525 76),(R (R Z5731 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1602 u93 93),Z6898,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2453 u107 107),Z3614⟩,⟨⟨(R u71 Z742 71),(R Z6130 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z7185,Z1818,Z1818⟩,Z2658,Z3868⟩,⟨⟨(R Z943 u3 3),Z6434,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2061,Z7549,Z2061,Z2061⟩,(R u121 Z2961 121),(R (R Z5072 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5133 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,(R Z6554 u28 28),Z1095,Z1095⟩,⟨Z2136,Z7639,Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z343 7),Z5498,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z6822 u68 68),Z1381,Z1381⟩,Z2334,Z3422⟩,⟨⟨(R u29 Z615 29),Z5838,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1657 u128 128),Z6960,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2504 u128 128),Z3708⟩,⟨⟨Z794,Z6214,Z794,Z794⟩,⟨Z1838,(R Z7297 u28 28),Z1838,Z1838⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5166 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z6638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z7733 u28 28),Z2186,Z2186⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5626,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z6854 u68 68) u116 116),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u126 Z2380 126),Z3498⟩,⟨⟨Z663,(R Z6002 u68 68),Z663,Z663⟩,⟨Z1712,(R Z7007 u116 116),Z1712,Z1712⟩,Z2563,Z3763⟩,⟨⟨(R u1 Z827 1),(R Z6286 u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7375 u116 116),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u120 (R u117 Z2854 117) 120),Z4989⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5236 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1174 71),(R Z6720 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2212 43),Z7772,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z470 76),Z5691,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u29 Z1566 29),Z6886,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2429,Z3568⟩,⟨⟨(R u7 Z713 7),Z6082,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z7077,Z1765,Z1765⟩,(R (R Z2612 u116 116) u118 118),Z3835⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6362 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z7466 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z5042⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5438,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6772 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2282,Z7808,Z2282,Z2282⟩,Z3351⟩,⟨⟨(R u76 Z575 76),(R (R Z5737 u38 38) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,Z6910,Z1606,Z1606⟩,Z2459,Z3620⟩,⟨⟨(R u71 Z749 71),Z6146,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z7220,Z1822,Z1822⟩,(R Z2662 u116 116),Z3876⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6454 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2074,(R Z7562 u116 116),Z2074,Z2074⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5092 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,Z6570,Z1107,Z1107⟩,⟨Z2154,Z7668,Z2154,Z2154⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z364 71),Z5592,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R Z6830 u68 68),Z1388,Z1388⟩,(R Z2344 u125 125),Z3428⟩,⟨⟨Z629,Z5856,Z629,Z629⟩,⟨(R u1 Z1666 1),Z6968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2509 57),Z3716⟩,⟨⟨Z798,Z6230,Z798,Z798⟩,⟨Z1849,Z7303,Z1849,Z1849⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4920 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5173 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z6658,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2193 43),(R Z7738 u28 28),(R u43 Z2193 43),(R u43 Z2193 43)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5645,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R Z6860 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2393 126),Z3505⟩,⟨⟨Z683,(R Z6018 u68 68),Z683,Z683⟩,⟨Z1741,(R Z7032 u116 116),Z1741,Z1741⟩,Z2570,Z3780⟩,⟨⟨(R u65 Z847 65),Z6306,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z7393 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2858 120),(R (R Z5002 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,(R (R Z5260 u38 38) u102 102),Z287,Z287⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6727 u68 68),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u43 Z2244 43),(R Z7780 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3317⟩,⟨⟨(R u76 Z481 76),(R (R Z5710 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1585,Z6890,Z1585,Z1585⟩,Z2437,Z3575⟩,⟨⟨(R u7 Z720 7),Z6098,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u3 3),Z7125,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2623,Z3858⟩,⟨⟨(R Z915 u90 90),Z6378,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z7486 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5453,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z6777 u68 68) u116 116),Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z7813 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3357⟩,⟨⟨(R u76 Z582 76),(R (R Z5746 u38 38) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6923,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2475 u64 64),Z3647⟩,⟨⟨Z773,Z6166,Z773,Z773⟩,⟨Z1826,Z7244,Z1826,Z1826⟩,Z2668,Z3880⟩,⟨⟨Z1023,(R Z6486 u116 116),Z1023,Z1023⟩,⟨Z2083,(R Z7578 u28 28),Z2083,Z2083⟩,(R u57 Z3019 57),(R (R Z5101 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u118 118),Z6602,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2161 u58 58),(R Z7690 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z386 u68 68),(R (R Z5601 u38 38) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1392,(R (R Z6843 u28 28) u68 68),Z1392,Z1392⟩,Z2348,Z3446⟩,⟨⟨(R Z647 u69 69),(R Z5966 u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1694 65),Z6988,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2541 121),Z3732⟩,⟨⟨(R u76 Z802 76),Z6246,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1868 u68 68) u116 116),Z7328,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,Z2843,Z4956⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5181 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z6690,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2198 43),(R (R Z7746 u28 28) u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z440,(R (R Z5657 u38 38) u102 102),Z440,Z440⟩,⟨(R u29 Z1554 29),(R (R Z6867 u68 68) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2404,Z3522⟩,⟨⟨Z700,Z6034,Z700,Z700⟩,⟨Z1754,Z7059,Z1754,Z1754⟩,(R Z2581 u58 58),Z3818⟩,⟨⟨(R u65 Z854 65),Z6322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z7424 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2863 117),(R (R Z5007 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5267 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u120 Z1217 120),(R Z6749 u68 68),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2250 43),Z7788,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3322⟩,⟨⟨(R u43 Z512 43),(R (R Z5716 u38 38) u102 102),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1597,Z6894,Z1597,Z1597⟩,(R Z2449 u107 107),Z3593⟩,⟨⟨(R u71 Z733 71),Z6114,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u67 67),(R Z7168 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2652,Z3862⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6394 u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z2052 u38 38),Z7533,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2953 121),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5458 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z6790 u68 68),Z1369,Z1369⟩,⟨Z2308,Z7827,Z2308,Z2308⟩,Z3375⟩,⟨⟨(R u76 Z591 76),Z5772,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1638,Z6933,Z1638,Z1638⟩,Z2485,Z3661⟩,⟨⟨(R Z780 u12 12),Z6182,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1830,Z7261,Z1830,Z1830⟩,(R Z2687 u56 56),Z3885⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6506,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7602,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u57 Z3029 57),(R (R Z5120 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1083,(R Z6542 u28 28),Z1083,Z1083⟩,⟨(R u121 Z2126 121),(R Z7628 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u7 Z340 7),Z5472,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R Z6815 u68 68),Z1376,Z1376⟩,⟨Z2326,(R Z7844 u116 116),Z2326,Z2326⟩,Z3388⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5788,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1654 u128 128),Z6941,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2498,Z3691⟩,⟨⟨Z788,Z6202,Z788,Z788⟩,⟨Z1835,(R Z7288 u116 116),Z1835,Z1835⟩,(R u117 Z2758 117),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5155 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z6622 u116 116),Z1129,Z1129⟩,⟨Z2180,(R Z7716 u116 116),Z2180,Z2180⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z402 1),Z5610,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u76 Z1439 76),(R Z6851 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u62 Z2364 62),Z3472⟩,⟨⟨Z653,(R (R Z5990 u28 28) u68 68),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z6998 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3759⟩,⟨⟨(R u1 Z814 1),Z6274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1897 u5 5) u53 53),Z7366,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R Z2851 u53 53),Z4981⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5211 u38 38) u102 102),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1169 71),(R Z6714 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2208 43),(R Z7763 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3254⟩,⟨⟨(R u26 Z460 26),Z5667,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1560,(R (R Z6879 u68 68) u116 116),Z1560,Z1560⟩,(R u43 Z2413 43),Z3563⟩,⟨⟨Z705,Z6066,Z705,Z705⟩,⟨Z1762,(R Z7072 u28 28),Z1762,Z1762⟩,(R (R Z2607 u116 116) u118 118),Z3825⟩,⟨⟨(R Z887 u20 20),(R Z6342 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),Z7457,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z5036⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5433,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R Z6764 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2279,Z7798,Z2279,Z2279⟩,Z3337⟩,⟨⟨Z531,(R (R Z5732 u38 38) u102 102),Z531,Z531⟩,⟨(R Z1603 u93 93),(R Z6899 u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2454,Z3615⟩,⟨⟨(R u71 Z745 71),Z6134,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z7191,Z1819,Z1819⟩,Z2659,Z3873⟩,⟨⟨Z958,Z6438,Z958,Z958⟩,⟨(R u120 Z2062 120),(R Z7550 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2962 121),(R (R Z5089 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5136 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1103,(R Z6558 u28 28),Z1103,Z1103⟩,⟨Z2141,(R Z7643 u28 28),Z2141,Z2141⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z344 7),Z5502,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z6825 u68 68),Z1384,Z1384⟩,Z2336,Z3424⟩,⟨⟨(R u29 Z618 29),Z5841,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1658 u128 128),(R Z6961 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R Z2505 u128 128),Z3710⟩,⟨⟨(R u76 Z795 76),Z6218,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1839,Z7298,Z1839,Z1839⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5167 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z6642,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,(R Z7734 u28 28),Z2187,Z2187⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z422 65),Z5632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6856 u68 68),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u126 Z2384 126),Z3500⟩,⟨⟨Z665,(R Z6006 u68 68),Z665,Z665⟩,⟨Z1726,(R Z7014 u116 116),Z1726,Z1726⟩,Z2564,Z3775⟩,⟨⟨(R u65 Z840 65),Z6294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z7378,Z1977,Z1977⟩,(R u120 (R u117 Z2855 117) 120),Z4990⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5247 u38 38) u102 102),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u71 Z1175 71),(R (R Z6721 u28 28) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2215 43),Z7777,(R u43 Z2215 43),(R u43 Z2215 43)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z473,Z5696,Z473,Z473⟩,⟨(R u29 Z1569 29),Z6887,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2430,Z3570⟩,⟨⟨(R u7 Z714 7),Z6086,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u43 Z1767 43),Z7078,(R u43 Z1767 43),(R u43 Z1767 43)⟩,Z2613,Z3837⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6366,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z7472 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2939 57),Z5046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5441,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6773 u68 68),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2283 76),Z7809,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3352⟩,⟨⟨(R u76 Z576 76),(R (R Z5741 u38 38) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1614,Z6913,Z1614,Z1614⟩,Z2461,Z3633⟩,⟨⟨(R u71 Z751 71),Z6150,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z7223,Z1823,Z1823⟩,(R Z2663 u116 116),Z3877⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6462,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 Z2075 120),(R Z7564 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5095 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z6574,Z1108,Z1108⟩,⟨(R Z2157 u58 58),(R Z7671 u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3071⟩,⟨⟨(R u71 Z368 71),Z5597,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R (R Z6837 u68 68) u116 116),Z1389,Z1389⟩,(R Z2345 u125 125),Z3430⟩,⟨⟨Z632,(R Z5954 u68 68),Z632,Z632⟩,⟨(R u1 Z1672 1),Z6973,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2515 57),Z3718⟩,⟨⟨Z799,Z6234,Z799,Z799⟩,⟨Z1855,Z7311,Z1855,Z1855⟩,(R u62 Z2790 62),(R (R Z4926 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5176 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z6674,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2194 43),(R (R Z7739 u28 28) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3211⟩,⟨⟨(R u65 Z430 65),Z5646,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R (R Z6861 u68 68) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2396 u102 102),Z3506⟩,⟨⟨Z684,(R (R Z6022 u68 68) u116 116),Z684,Z684⟩,⟨Z1746,(R Z7034 u116 116),Z1746,Z1746⟩,Z2572,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z6310 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z7412,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2859 120),(R (R Z5004 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,(R (R Z5261 u38 38) u102 102),Z290,Z290⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z6729 u68 68) u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u43 Z2245 43),Z7783,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3318⟩,⟨⟨Z484,(R (R Z5711 u38 38) u102 102),Z484,Z484⟩,⟨Z1586,(R Z6891 u28 28),Z1586,Z1586⟩,Z2441,Z3579⟩,⟨⟨(R u7 Z722 7),Z6102,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,(R Z7128 u28 28),Z1797,Z1797⟩,Z2626,Z3859⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6382,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z7508,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2949 121),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5454 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z6782 u68 68),Z1358,Z1358⟩,⟨(R u76 Z2288 76),Z7814,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3359⟩,⟨⟨(R u76 Z584 76),(R (R Z5752 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1634,Z6925,Z1634,Z1634⟩,(R Z2477 u64 64),Z3649⟩,⟨⟨Z774,Z6170,Z774,Z774⟩,⟨Z1827,Z7245,Z1827,Z1827⟩,Z2669,Z3881⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z6490,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7588 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u57 Z3020 57),(R (R Z5115 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102),Z35,Z35⟩,⟨(R Z1125 u118 118),Z6606,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2162 u58 58),Z7701,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z387,(R (R Z5602 u38 38) u102 102),Z387,Z387⟩,⟨Z1393,(R (R Z6844 u28 28) u68 68),Z1393,Z1393⟩,(R u62 Z2351 62),Z3449⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5970 u68 68),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u65 Z1695 65),(R Z6990 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2542 121),Z3735⟩,⟨⟨(R u76 Z803 76),(R Z6254 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1869 u68 68) u116 116),Z7346,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,(R (R Z2847 u53 53) u56 56),Z4959⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5182 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z6694 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2200 43),(R Z7747 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u26 Z446 26),(R (R Z5658 u38 38) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u29 Z1555 29),(R Z6874 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u43 Z2406 43),Z3545⟩,⟨⟨Z701,Z6038,Z701,Z701⟩,⟨Z1758,Z7061,Z1758,Z1758⟩,(R Z2582 u58 58),Z3821⟩,⟨⟨(R u65 Z856 65),Z6326,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z7435,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2864 117),(R (R Z5010 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5271,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z6757 u68 68),Z1222,Z1222⟩,⟨Z2254,(R Z7789 u116 116),Z2254,Z2254⟩,Z3324⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5725 u38 38) u102 102),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1598,Z6895,Z1598,Z1598⟩,(R Z2450 u107 107),Z3596⟩,⟨⟨(R u71 Z736 71),Z6118,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7170 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2655,Z3863⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6398,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7536,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z2955 121),(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5459 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R (R Z6791 u68 68) u116 116),Z1370,Z1370⟩,⟨Z2310,(R Z7828 u116 116),Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5773,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1640,Z6935,Z1640,Z1640⟩,Z2487,Z3663⟩,⟨⟨(R Z783 u12 12),Z6186,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,Z7262,Z1831,Z1831⟩,(R (R Z2689 u20 20) u56 56),Z3886⟩,⟨⟨Z1076,Z6518,Z1076,Z1076⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7614,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5128 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z6546 u28 28),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z7630 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z341 7),Z5488,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,(R (R Z6816 u68 68) u116 116),Z1377,Z1377⟩,⟨Z2330,(R Z7849 u116 116),Z2330,Z2330⟩,Z3390⟩,⟨⟨Z599,Z5817,Z599,Z599⟩,⟨(R Z1655 u128 128),Z6942,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2501 u128 128),Z3696⟩,⟨⟨(R u76 Z790 76),Z6206,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1836,(R Z7290 u116 116),Z1836,Z1836⟩,(R u117 Z2761 117),(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5156 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z6626,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z7728 u116 116),Z2183,Z2183⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u65 Z415 65),Z5615,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6852 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 Z2367 62),Z3489⟩,⟨⟨Z654,(R Z5994 u68 68),Z654,Z654⟩,⟨(R u65 Z1704 65),Z7002,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3760⟩,⟨⟨(R u1 Z817 1),Z6278,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),Z7367,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 (R u117 Z2852 117) 120),Z4984⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5212,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1171 71),(R Z6715 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2209 43),(R (R Z7764 u28 28) u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3255⟩,⟨⟨(R Z462 u12 12),Z5670,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1563,Z6884,Z1563,Z1563⟩,(R u43 Z2418 43),Z3564⟩,⟨⟨(R u7 Z707 7),Z6070,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u102 102),Z7073,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2608 u116 116) u118 118),Z3830⟩,⟨⟨Z897,Z6350,Z897,Z897⟩,⟨(R u71 Z2012 71),Z7458,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5040⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5436,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z6766 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z7799,Z2280,Z2280⟩,Z3339⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5733 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1604,Z6900,Z1604,Z1604⟩,Z2455,Z3616⟩,⟨⟨(R u71 Z746 71),Z6138,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z7206,Z1820,Z1820⟩,(R Z2660 u116 116),Z3874⟩,⟨⟨Z961,(R Z6442 u116 116),Z961,Z961⟩,⟨(R u120 Z2064 120),(R Z7559 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2963 121),(R (R Z5090 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5137 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R (R Z6562 u28 28) u116 116),Z1104,Z1104⟩,⟨Z2143,(R Z7645 u28 28),Z2143,Z2143⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z362 71),Z5508,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,(R (R Z6827 u68 68) u116 116),Z1385,Z1385⟩,Z2339,Z3425⟩,⟨⟨(R Z621 u5 5),Z5842,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1659,Z6962,Z1659,Z1659⟩,(R Z2506 u128 128),Z3713⟩,⟨⟨(R u76 Z796 76),Z6222,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1845,Z7300,Z1845,Z1845⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5171 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R Z6646 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z7736 u28 28),Z2188,Z2188⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z424 65),Z5637,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6858 u68 68),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u126 Z2386 126),Z3501⟩,⟨⟨Z679,(R Z6010 u68 68),Z679,Z679⟩,⟨(R Z1735 u38 38),(R Z7020 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2566,Z3776⟩,⟨⟨(R u65 Z843 65),Z6298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z7381 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2856 120),(R (R Z4991 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5248,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1182,(R Z6722 u68 68),Z1182,Z1182⟩,⟨Z2242,Z7778,Z2242,Z2242⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z477 76),Z5697,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1578,Z6888,Z1578,Z1578⟩,Z2431,Z3572⟩,⟨⟨(R u7 Z716 7),Z6090,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z1773 43),Z7104,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2619,Z3840⟩,⟨⟨(R Z913 u84 84),Z6370,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7481 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2940 57),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5442,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6774 u68 68),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2284 76),(R Z7810 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3353⟩,⟨⟨(R u76 Z578 76),(R (R Z5742 u38 38) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6919,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2463,Z3642⟩,⟨⟨Z754,Z6158,Z754,Z754⟩,⟨Z1824,Z7234,Z1824,Z1824⟩,(R Z2664 u116 116),Z3878⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6466,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u120 Z2076 120),(R Z7568 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z6586,Z1113,Z1113⟩,⟨(R Z2159 u58 58),(R Z7683 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5598 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,(R (R Z6839 u28 28) u68 68),Z1390,Z1390⟩,(R Z2346 u125 125),Z3441⟩,⟨⟨Z638,(R Z5958 u68 68),Z638,Z638⟩,⟨(R u65 Z1689 65),Z6978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3719⟩,⟨⟨Z800,Z6238,Z800,Z800⟩,⟨(R Z1866 u68 68),Z7321,(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2825,Z4953⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5177 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z6678,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2195 43),(R Z7744 u28 28),(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3228⟩,⟨⟨(R u65 Z431 65),Z5652,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6864 u68 68),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2401,Z3519⟩,⟨⟨Z689,(R Z6026 u68 68),Z689,Z689⟩,⟨Z1752,Z7055,Z1752,Z1752⟩,Z2576,Z3799⟩,⟨⟨(R u65 Z851 65),Z6314,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z7414,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2860 120),(R (R Z5005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5263 u38 38) u102 102),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1210,(R Z6732 u68 68),Z1210,Z1210⟩,⟨(R u43 Z2247 43),(R Z7785 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3319⟩,⟨⟨(R Z491 u90 90),(R (R Z5712 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1588,Z6892,Z1588,Z1588⟩,Z2443,Z3589⟩,⟨⟨(R u7 Z723 7),Z6106,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,Z7141,Z1803,Z1803⟩,Z2632,Z3860⟩,⟨⟨Z932,Z6386,Z932,Z932⟩,⟨Z2030,Z7518,Z2030,Z2030⟩,(R u121 Z2951 121),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5456 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6786 u68 68),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2289 u107 107),Z7823,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3372⟩,⟨⟨(R u76 Z585 76),Z5761,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1635,Z6927,Z1635,Z1635⟩,(R Z2480 u64 64),Z3651⟩,⟨⟨Z778,Z6174,Z778,Z778⟩,⟨Z1828,Z7257,Z1828,Z1828⟩,Z2674,Z3882⟩,⟨⟨(R u117 Z1053 117),(R Z6494 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R Z7594 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5150 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),Z6610,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2164,(R Z7703 u116 116),Z2164,Z2164⟩,Z3107⟩,⟨⟨(R u1 Z389 1),(R (R Z5603 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),(R (R Z6845 u28 28) u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u62 Z2354 62),Z3469⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5974 u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1698 65),(R Z6992 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3737⟩,⟨⟨Z804,Z6258,Z804,Z804⟩,⟨(R (R Z1870 u68 68) u116 116),Z7347,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,(R (R Z2848 u53 53) u56 56),Z4960⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5185 u20 20) u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1163 71),(R Z6702 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2202 43),(R Z7750 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u26 Z450 26),(R (R Z5662 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u29 Z1556 29),(R Z6875 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u43 Z2407 43),Z3546⟩,⟨⟨Z702,Z6042,Z702,Z702⟩,⟨(R Z1759 u102 102),Z7063,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2584 u58 58),Z3822⟩,⟨⟨Z864,Z6330,Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z7442 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2865 117),(R (R Z5011 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5272,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),(R Z6759 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,Z7791,Z2256,Z2256⟩,Z3325⟩,⟨⟨(R u76 Z520 76),(R (R Z5726 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1600 u93 93),Z6896,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2451,Z3611⟩,⟨⟨(R u71 Z739 71),Z6122,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7179,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2656,Z3864⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6410 u28 28),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z2055 u56 56),(R Z7537 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2956 121),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5463 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z6803 u68 68),Z1372,Z1372⟩,⟨(R Z2316 u61 61),(R Z7830 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3382⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5777,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1643,(R Z6936 u28 28),Z1643,Z1643⟩,Z2489,Z3670⟩,⟨⟨(R Z784 u12 12),Z6190,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1832,(R Z7263 u116 116),Z1832,Z1832⟩,(R Z2690 u20 20),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1077,Z6522,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z7615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3031 57),(R (R Z5122 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25282 ok25282)
