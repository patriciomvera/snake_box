import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342687) (lf 7305793449980110340134) (lf 90117)) (node (lf 1017911383462019235) (lf 589864) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829979639883) (lf 981896875395989580) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 7010429357724455305228) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1138699) (lf 3489988619) (lf 7674737351848366751806) (lf 1138699)) (node (lf 130303739076749) (lf 918828890037256236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 125352379449440) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 126452897726560) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1144026463994478644) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 107764488560708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 7674638250666331865110) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 918820091528314908) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 1026920777310273590) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 828750301493461000) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 127555698163744) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3244399) (lf 111063023042602) (lf 1204359)) (node (lf 125355869642884) (lf 14630469672) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 128656551526476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 828750301761896460) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479126669) (lf 5637570571) (lf 1044957173300052048) (lf 112710479126669)) (node (lf 7449600047) (lf 1026915279752134700) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252525640) (lf 139653278580836) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17114783927) (lf 7674593213570546450452) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312403) (lf 1138808) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 125351037239348) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1103496271203270726) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 8191246163922941165590) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 10469769244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 12885491776) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 7305658325498614562824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 1044946174962384928) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7674728336952530599984) (lf 2483134469)) (node (lf 1035923583015338118) (lf 864785690750517292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 139646433230932) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 909804095509184524) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 100064618610742) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 918834384642424884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 134702523580428) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 7305793440084505690132) (lf 2105581) (lf 2105581))) (node (node (lf 10805764233) (lf 7527046286976412385308) (lf 10805764233) (lf 10805764233)) (node (lf 11732417495893667069982) (lf 7527136373262611120182) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701915) (lf 7453115184498247565320) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7453277323980437848090) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 94564442800168) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 936849886690279432) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 112159246352395) (lf 936857586492899398) (lf 1105927)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 14630518874) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 8781532961585907662860) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1053954470104891399) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 1144019866924613684) (lf 1466531) (lf 1466531)) (node (lf 1827015) (lf 134705745002532) (lf 1827015) (lf 1827015)) (node (lf 141304358756543) (lf 7305631311597431685142) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 828750302433935496) (lf 819740899725983772) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9371810785588483047582) (lf 918834387595395126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144036915530023070) (lf 6124994647185017716744) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 1044925284241145888) (lf 3277089) (lf 3277089))) (node (node (lf 12953329823) (lf 139646432870440) (lf 12953329823) (lf 12953329823)) (node (lf 12027628456416746422278) (lf 786504) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638249700) (lf 8191264170624869285896) (lf 15638249700) (lf 15638249700)) (node (lf 3342673) (lf 891803990382428198) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 7674737338654227218470) (lf 155659)) (node (lf 29140078370853) (lf 1026932871938015272) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 981896877006602316) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723322594) (lf 7674512144379207122956) (lf 130857723322594) (lf 130857723322594))) (node (node (lf 614411) (lf 9060483112) (lf 1044946176975650878) (lf 614411)) (node (lf 129753983254668) (lf 1026915279752036396) (lf 129753983254668) (lf 129753983254668)) (node (lf 14966972619) (lf 126451891093600) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 7231844334202947633172) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 8053850119) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 126450682986548) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 134704134553680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 8633995046589074866204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027619828400288) (lf 1144014369366736950) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 7453205256490795139080) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 7674701306558673305632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3482023) (lf 909835981346619434) (lf 1335435)) (node (lf 56628003282983) (lf 128649974775848) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 125351036878859) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1144008871808598060) (lf 12819226791) (lf 12819226791)) (node (lf 114912791199888) (lf 139653681234026) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 7010555462912068419604) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 85765396955164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12752142490) (lf 1053967664244621364) (lf 12752142490) (lf 12752142490)) (node (lf 6241869853) (lf 127557308473424) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 126454307012636) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 112163071557696) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 891787497708011528) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 1071984266475061296) (lf 4630814725)) (node (lf 26940786663461) (lf 94564442865708) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1144039658134208596) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452495) (lf 7305703363693911605260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 1026920777309929524) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995625029) (lf 101165002874900) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941725) (lf 7453376399873705295892) (lf 1941725) (lf 1941725))) (node (node (lf 1237129) (lf 8412490002516081475612) (lf 1237129) (lf 1237129)) (node (lf 12953575599) (lf 981884780365283382) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451407) (lf 5903624711100845686792) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 999900282681540634) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 94566053412904) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 139650862661696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 7231979435594699227144) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 7305766427282834440228) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 819740897712504843) (lf 936859785516154954) (lf 581639)) (node (lf 59926403964941) (lf 864785692092792876) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 125351037141003) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 6443040820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1630359) (lf 101166210834470) (lf 1630359) (lf 1630359)) (node (lf 140203773386943) (lf 7305649325995941199894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404368998033204142090) (lf 100066027552796) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 175926223028256) (lf 1026920777310175286) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457348640) (lf 7453160220494521352200) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 7674593220167616217120) (lf 3211559) (lf 3211559))) (node (node (lf 12953329809) (lf 1053942375476805672) (lf 12953329809) (lf 12953329809)) (node (lf 13893165251) (lf 15704342600) (lf 13893165251) (lf 13893165251)) (node (lf 1908964) (lf 1044949471886704648) (lf 1908964) (lf 1908964)) (node (lf 3424597) (lf 7453277330577507614758) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 8781559997477323096102) (lf 548883)) (node (lf 55528894275589) (lf 6443139112) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206375243971) (lf 13690994764) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 918828887084204043) (lf 7674755369545411149892) (lf 1155085)) (node (lf 3288719399) (lf 94566053740588) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 983136) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 8781370836397368541204) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509587) (lf 1053967664244621319) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 139646433132596) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 16443572408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 85768350105628) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 126456051843126) (lf 5570601027) (lf 5570601027)) (node (lf 59930162274341) (lf 8781370829800298774536) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 8781532972581023940640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3252619) (lf 127556905418794) (lf 1597603)) (node (lf 56628540203047) (lf 15301640232) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 1053962166686400596) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833839) (lf 7453223273088327909388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046280383705464964) (lf 128652189450292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 9371972904725949218860) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027423888) (lf 1103478674856214536) (lf 14027423888) (lf 14027423888)) (node (lf 1040507) (lf 7674638249566820237332) (lf 1040507) (lf 1040507))) (node (node (lf 1237139) (lf 981870486713860124) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 1053968763756265524) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 5460866824533992112136) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 7305631313796454940698) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 139648446742556) (lf 4228112411) (lf 4228112411)) (node (lf 42336097181763) (lf 12885590080) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1044926384021225508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 936853188446388286) (lf 13221568645)) (node (lf 1333091880732508196) (lf 94566053478444) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510062301381) (lf 15704342612) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696787118) (lf 891813890684928012) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1695879) (lf 1138760) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 100063611633716) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 1103490770423824406) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093884496544902529118) (lf 7674755343157132083220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319061) (lf 918820090991247388) (lf 1319061) (lf 1319061)) (node (lf 140200686117039) (lf 100063611781174) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357382577569822) (lf 828743704423596040) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 7453367395972985421850) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 112155286732840) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 6443139144) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941383) (lf 7674728314962298044424) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375437) (lf 7453376408669798318116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 981870486713761803) (lf 999913478834339920) (lf 1630343)) (node (lf 59926403915789) (lf 864785694508711980) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 128657491050586) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 1044949472155140108) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 139646433132555) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 139646433034292) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 134705745018918) (lf 16577716423) (lf 16577716423)) (node (lf 1148553160883421374) (lf 828753600967917590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 100063611879478) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 5903651732698609958920) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 7231916398394055458848) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 105558753935400) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 139646433427528) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930565173323) (lf 5534689831825006821388) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 909823886718533674) (lf 1138821)) (node (lf 94569074278532) (lf 688168) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 125358016593996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 7231817308207136849932) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270128132100) (lf 1053936877918584843) (lf 8191291226307494019142) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 8634058105779951190060) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 128658162139236) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 1044925283435839508) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1053962166686400564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 1103492972534120516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 7453367393773962166294) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 981870487116922908) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 9371999931821271629878) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 747672307753074696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 1044943975939096608) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 936849889374634032) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 128650914381864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 125351037239380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291503) (lf 7305658327697637818380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 100060390408199) (lf 647215) (lf 647215)) (node (lf 11215908654132681343016) (lf 11543707692) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5704933395) (lf 1103492968507588616) (lf 5704933395) (lf 5704933395)) (node (lf 1007709) (lf 936849887495585812) (lf 1007709) (lf 1007709))) (node (node (lf 10805764245) (lf 10469310492) (lf 10805764245) (lf 10805764245)) (node (lf 69823350956079) (lf 1144042956669141044) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853149) (lf 6493884492663606050824) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7305658335394219212826) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 864785690750451752) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 119859653066816) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 855785093397463048) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 828759099465662500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 936856486981271620) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 819749695819005996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 17046683732) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 7453340366678639755276) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581133446) (lf 112155823800331) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 105559559241780) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509764628) (lf 101165808181280) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304358953199) (lf 828747003898052630) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416458889) (lf 1026906483658752028) (lf 12416458889) (lf 12416458889)) (node (lf 17114325175) (lf 918834385984782390) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612367) (lf 7453151213295266594824) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 1044946174559731738) (lf 3522845) (lf 3522845))) (node (node (lf 1297071879269629980) (lf 125351036878888) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 125358017388676) (lf 119853210615880) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076870068535266394310) (lf 7674737322161552801800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 1044946175230820388) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205152082650513412) (lf 1053928084040663068) (lf 7305793463174249873470) (lf 9740205152082650513412)) (node (lf 11068532859376786243596) (lf 918828888426643500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 139652607492186) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1026932871938015284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278219) (lf 1103496269726875696) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 909809593067323414) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 85768350007324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744801) (lf 8634058111277509328950) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459523) (lf 1044919785072312328) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 882806692772347936) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 105561169854504) (lf 12013838499) (lf 12013838499)) (node (lf 1477224663142154248) (lf 1053954470104957004) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 58830516477995) (lf 6124985642184786214924) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 999900283486847014) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7453367402570055188518) (lf 155653)) (node (lf 1351717) (lf 112155823800360) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8412697194487219961932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245347) (lf 7231790286609372577804) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 106507) (lf 112159246352424) (lf 1044943977952362558) (lf 106507)) (node (lf 96768634421388) (lf 9371864818334892130348) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966989007) (lf 1144039658134208608) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7453178241490100633620) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 128651921014880) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 119852807913524) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 134703463465030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 8043699236229295472668) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 1053942375477149750) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 7010483398720960593928) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7231979448788838760480) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3285391) (lf 15570763818) (lf 1335431)) (node (lf 1368103) (lf 119854821228584) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1053954471044661324) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 7231844329804901122060) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552868493) (lf 119855827861556) (lf 1071984268622544976) (lf 112711552868493)) (node (lf 11879702695) (lf 1053936877919010860) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076940) (lf 128658296356966) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023655) (lf 8781397857995132813332) (lf 2023655) (lf 2023655))) (node (node (lf 10537312389) (lf 17046757502) (lf 10537312389) (lf 10537312389)) (node (lf 12886417590) (lf 786484) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 134705745281094) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 1044943975268007958) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 85769960816668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 918839882737614912) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 7453232278088559411208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277119) (lf 8781559994178788212768) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 7674737344151785357360) (lf 4630618117)) (node (lf 1035927981061849222) (lf 918828887084269612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 1053967664244621396) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411994799) (lf 127552744407052) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 100061195714612) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1103490769752735756) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 7453367392674450538516) (lf 2105565) (lf 2105565))) (node (node (lf 12416458903) (lf 774704903452196892) (lf 12416458903) (lf 12416458903)) (node (lf 96114251527134608588390430) (lf 8412580088802280210486) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034719) (lf 7674476113383164837896) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 891813891624452122) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1026915279751708712) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128261) (lf 9371972915721065496640) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407277777063) (lf 999900281473581064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 909828290805055524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 9060483083) (lf 999907981276201030) (lf 73735)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 119854821277786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007715) (lf 7453376395475658784780) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 1053954470104891403) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 112155286896692) (lf 1466515) (lf 1466515)) (node (lf 2023647) (lf 127554355683364) (lf 2023647) (lf 2023647)) (node (lf 140204310388959) (lf 7453205264187376533526) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9371864823832450269238) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 828744803935240200) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 10805813393) (lf 100061195714600) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 8053850184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249700) (lf 1044946173351772168) (lf 15638249700) (lf 15638249700)) (node (lf 3277139) (lf 909818389160345638) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 1044943976341749798) (lf 286731)) (node (lf 55528357437477) (lf 1053954470104891432) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 9371927886321861476428) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723322570) (lf 8191020978444014092300) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 1155211) (lf 9060679720) (lf 8191246189211708604484) (lf 1155211)) (node (lf 1062946280693858444) (lf 1035922479140995116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 15704342624) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 7305631310497920057364) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 9060679776) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 128649974677556) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 114361558327376) (lf 122610379350219) (lf 122610379350219)) (node (lf 3416479) (lf 999900282413105174) (lf 3416479) (lf 3416479))) (node (node (lf 10478164982626875768844) (lf 112160655638556) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 8634103147273783115830) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7674566185375712411656) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 7305793446681575456800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3359091) (lf 936857579513495594) (lf 1597579)) (node (lf 56628540153895) (lf 786472) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 1144026463994839116) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 8781370831999322030092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552966797) (lf 128649974415367) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8634103141776224976940) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 1144042956669255786) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 7231916391796985692180) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1252017190627065862) (lf 819740897712603164) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1556634) (lf 15301640244) (lf 1556634) (lf 1556634)) (node (lf 6510321749) (lf 134705745477726) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 1044949472826228758) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 128653330300956) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 9371864829330008408128) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 909801896485928968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 882809992917844030) (lf 9463472261)) (node (lf 22542605918217) (lf 1026915279751774252) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1053968763756265556) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 7453277316283856453644) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695883) (lf 9060384840) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 1035927976698888244) (lf 105564995960976) (lf 105564995960976)) (node (lf 51132995624981) (lf 134705744871444) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753864851676) (lf 7674737328758622568468) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1515671) (lf 8633850931400998748188) (lf 1515671) (lf 1515671)) (node (lf 12953575583) (lf 100062001168438) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451359) (lf 6124985639985762959368) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 127555698114586) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1144008871808172072) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 981896874993221704) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 7305766411889671651336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 7453340379872779288612) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 918820090991050763) (lf 999910180299456586) (lf 1122439)) (node (lf 26941055082509) (lf 864785692898099244) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9371972930014716657754) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7674755338759085572108) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 688135) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461588500) (lf 125351037042740) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023575) (lf 1103490771497566246) (lf 2023575) (lf 2023575)) (node (lf 1153061708850118878) (lf 7453223278585886048278) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10404368998033136959498) (lf 819740902141902876) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 1035927976699134006) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401323032608) (lf 7674521149379438624776) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227943) (lf 891800691847544864) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649808) (lf 12214255656) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503777987) (lf 128650914381896) (lf 15503777987) (lf 15503777987)) (node (lf 1925227) (lf 8781587002582412951560) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 7674638259462424887334) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 1044949473899970598) (lf 548899)) (node (lf 88255274378863047984037892) (lf 125351037141032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314784459) (lf 112158239883340) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 7453160222693544607756) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 94563637493771) (lf 8191291225207982391364) (lf 42334217805837)) (node (lf 4228259887) (lf 1144008871808499756) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 17046683744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 7305649324896429572116) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 1053967664244621323) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 119853210615860) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 15570763899) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7453340372176197894166) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 1026906483659014172) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644342851) (lf 9371981917422762115126) (lf 6644342851) (lf 6644342851)) (node (lf 13134604257418382426180) (lf 828752500516749320) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473717) (lf 7453376406470775062560) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 882806693846089776) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 125352379449384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 14630469716) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 7674584201973245181964) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 425991) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 128654404042796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 101164197519368) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 882806691967041556) (lf 1007723) (lf 1007723))) (node (node (lf 1302679) (lf 85768349745180) (lf 1302679) (lf 1302679)) (node (lf 35738356211759) (lf 15435874356) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 5682227753418909384712) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7453205266386399789082) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1144000075715772444) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 105561170018368) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 101166075953188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 127556101013566) (lf 10000375941)) (node (lf 1333088032240467976) (lf 1144008871808237612) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724033677) (lf 128650914381908) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712428351662) (lf 909828289194442764) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433759) (lf 8053653511) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 1144014369366392884) (lf 3557187619) (lf 3557187619)) (node (lf 12544308438262509879316) (lf 134705744887830) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529086) (lf 8191264177221939052564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416360585) (lf 85767544537116) (lf 12416360585) (lf 12416360585)) (node (lf 140200686117023) (lf 1144014369366540342) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 7010429355525432049672) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 7674728324857902694426) (lf 3391773) (lf 3391773))) (node (node (lf 35736342749213) (lf 5637570600) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026932878448541828) (lf 128649974677576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 8191237149027105013768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391821) (lf 7674737337554715590692) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 85768349646855) (lf 127557308973136) (lf 1122313)) (node (lf 11068262641749675245580) (lf 11543314476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1053962167626055770) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 8781587004781436207116) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 119855827910746) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 112155823800372) (lf 65424633159703) (lf 65424633159703)) (node (lf 14966907031) (lf 134703730999338) (lf 14966907031) (lf 14966907031)) (node (lf 17249067201) (lf 7305658333195195957270) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698127515) (lf 864776898415689756) (lf 14698127515) (lf 14698127515)) (node (lf 141300197744825) (lf 1144014369366638646) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806339) (lf 828747002958528520) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 7305703374689027883040) (lf 3457321) (lf 3457321))) (node (node (lf 6644080675) (lf 105559559241768) (lf 6644080675) (lf 6644080675)) (node (lf 40136939708425) (lf 981896874993287244) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 5682263784414951669772) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 127555160375338) (lf 1204357)) (node (lf 125355869642914) (lf 8053751848) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634004080183119200394) (lf 1026932873280389196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 7305604284502109274124) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121271134789642) (lf 11543085067) (lf 1044949476047454278) (lf 9887797121271134789642)) (node (lf 7449468971) (lf 119858310889516) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1053967665184194660) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 15704342539) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 14630469684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 1103496271069052996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 8634058096983858167836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 12214796342) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 6494001586253917896712) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408183) (lf 8781541979780278698016) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 127555698294832) (lf 2483101701)) (node (lf 127005338427555) (lf 983080) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 128649974775892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 7453232280287582666764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105864873558022) (lf 100060390408203) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1369121227842879528) (lf 139649520484396) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 893021) (lf 127555698065428) (lf 893021) (lf 893021))) (node (node (lf 10134659209) (lf 85769960357916) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956063) (lf 983092) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832738461) (lf 828739306377019400) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 7453232287984164061210) (lf 3195157) (lf 3195157))) (node (node (lf 10805829787) (lf 918828887084204072) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 12885688384) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 882806691161735176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 7305703376888051138596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 127556503666756) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8043600165833586163756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 139646433427540) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 981896874993221643) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 1026926274868150324) (lf 1499315) (lf 1499315)) (node (lf 1827027) (lf 1103490771094913056) (lf 1827027) (lf 1827027)) (node (lf 141304358953151) (lf 7305604289999667413014) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319049) (lf 10469408796) (lf 1319049) (lf 1319049)) (node (lf 17114325167) (lf 8412634131997808754742) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612319) (lf 7674512142180183867400) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7305649331493499338784) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455674396) (lf 128649974415400) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1630279) (lf 1053962166686400584) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 8191246156226359771144) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 1044949473765752868) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205152082650513412) (lf 10469212171) (lf 7453367415764194721854) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1144034160576233562) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 119854821228551) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 1053954470104891444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 134705745100848) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 7010555464011580047382) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1053928081825792028) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 119858981978166) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 6051252706886319079432) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 891813892027105312) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 112155286896680) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 13690896460) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 666609713483513868) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244383) (lf 127555698212902) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 7674728331454972461094) (lf 286725)) (node (lf 29140078338083) (lf 981896874993221672) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 8634058123372137234508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 9060384808) (lf 7674755366246876266558) (lf 221195)) (node (lf 129754184655012) (lf 981879282807242796) (lf 129754184655012) (lf 129754184655012)) (node (lf 16040730831) (lf 1053968763756265568) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 7674539170375017906196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 1106016) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 6443139124) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 134703731900490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 918820092333621276) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1153027620231119008) (lf 12214599734) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772475619) (lf 7231844327605877866504) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 7305766425083811184672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3309935) (lf 909831583300042794) (lf 1597575)) (node (lf 30239321546787) (lf 1144034160575987752) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 9371999943915899535436) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 7305631306099873546252) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 119852807651339) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 11543511084) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076936) (lf 15436021862) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16577781943) (lf 891794094777778196) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 17046683659) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259547) (lf 8053850164) (lf 12819259547) (lf 12819259547)) (node (lf 6241869909) (lf 134705745313866) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 8781541974282720559126) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 918839883542921280) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 7674593206973476683784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 1044949473497317408) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1044943977012838448) (lf 2483200005)) (node (lf 1035927981531652230) (lf 94563637559340) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 15301640276) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 7010555458514021908492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695889) (lf 12214255627) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 981884780365135924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 134705744805900) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 1319063) (lf 8043555121041219354652) (lf 1319063) (lf 1319063)) (node (lf 11732696719070564040734) (lf 105565330604086) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701903) (lf 5534689829625983565832) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 909828290133966874) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 1053936877918584872) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 128655746220096) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805324288199) (lf 127555697967112) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 936849888569327652) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 1105931) (lf 127556637884486) (lf 188423)) (node (lf 26941055131661) (lf 819749698234925100) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1144034160576036954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 7674737324360576057356) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 119852807913483) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 5637734452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826967) (lf 101166210785318) (lf 1826967) (lf 1826967)) (node (lf 140204310388927) (lf 7674566193072293806102) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404098780955983101962) (lf 819740900531290140) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 981884780365381686) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 7231799291609604079624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7305658338692754096160) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 1026920777309929512) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106405347334) (lf 15301640264) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638249700) (lf 8781559980984648679432) (lf 15638249700) (lf 15638249700)) (node (lf 3375445) (lf 828759099599880230) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7674755353052736733222) (lf 548875)) (node (lf 55528894308389) (lf 13690830888) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509478091) (lf 1026932871938179148) (lf 129206509478091) (lf 129206509478091)) (node (lf 129758144512202) (lf 1044916486805815308) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 1269899) (lf 94561490010123) (lf 1044943978355015748) (lf 1269899)) (node (lf 1433647) (lf 1053936877918912556) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 128650914381920) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 7453205263087864905748) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 8053850123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 688180) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 134705074077790) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 127555698081814) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 9371864809538799108124) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 8191075019440519381000) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 7674728328156437577760) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3391859) (lf 936859778536783914) (lf 1335443)) (node (lf 30239724199971) (lf 8053850152) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 119853210615892) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 128651921014836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 17046683768) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 7305703368091958116372) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1252030385236402182) (lf 918820090991149084) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1458330) (lf 125352379449396) (lf 1458330) (lf 1458330)) (node (lf 6510321741) (lf 127558247997534) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 828750302701420570) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 9371999917527620468764) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 981890277923520576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 936823494652805128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 7453232293481722200100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 891817192172601406) (lf 10000343173)) (node (lf 26940786663433) (lf 1053936877918650412) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 15435874388) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144045712696983726) (lf 1044931879968833548) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302663) (lf 128651921014856) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 1053942375476805684) (lf 105564995944592) (lf 105564995944592)) (node (lf 46734814781461) (lf 127553281941524) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 1044943975133790228) (lf 2089087) (lf 2089087))) (node (node (lf 10805747849) (lf 94568469331996) (lf 10805747849) (lf 10805747849)) (node (lf 17114341567) (lf 1053942375476953142) (lf 17114341567) (lf 17114341567)) (node (lf 12913153249393756454942) (lf 666607514460258312) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 7453340374375221149722) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 100059182432296) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 112156629106760) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 7453340364479616499720) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 1044939578160955428) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 85770967351324) (lf 127556906319946) (lf 1237127)) (node (lf 59926672416805) (lf 8412580083304722071596) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 126458467762266) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8191264172823892541452) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1106004) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 589876) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 909818392046288934) (lf 14967005383) (lf 14967005383)) (node (lf 1153061708850118846) (lf 7674584207470803320854) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671595675) (lf 7527136358968959959068) (lf 10671595675) (lf 10671595675)) (node (lf 1441187619047604256) (lf 1053942375477051446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 909815090625462304) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 100063611633704) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 983112) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084363) (lf 1044957168468213768) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490133) (lf 1044931881713664038) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 1071984265803972646) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 126450682986536) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 1144026463994642508) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 7674521151578461880332) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887652997285959254020) (lf 981879282806915083) (lf 1044949475913236548) (lf 9887652997285959254020)) (node (lf 7449485359) (lf 981879283209945132) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 139646433427552) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 15301640199) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 1026940568519524404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 134705745215550) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1053928081825890332) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 128655075131446) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 7453223270889304653832) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506485) (lf 7674737335355692335136) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3408249) (lf 891813893100847152) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1144039658134208552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 119854821228628) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1044925282898968588) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385055) (lf 425995) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 1053936878858616876) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 891813891221798932) (lf 1007707) (lf 1007707))) (node (node (lf 1499287) (lf 1026906483658653724) (lf 1499287) (lf 1499287)) (node (lf 35738356211743) (lf 15704342580) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 5903588682303826657288) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 94561490010152) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 1144019866924777536) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219142) (lf 7674638242969750470664) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 909817289648717860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 891820490707484740) (lf 11074117765)) (node (lf 1333091880732491784) (lf 819749695013699628) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301325) (lf 1144042956669141076) (lf 121510062301325) (lf 121510062301325)) (node (lf 9372022478413690945710) (lf 936849886958714892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695903) (lf 8053653515) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 918839882200645684) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 1103490770692259866) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 1044949472692011028) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220745) (lf 981870486713958428) (lf 1220745) (lf 1220745)) (node (lf 12819292335) (lf 918834385179476022) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 7231790284410349322248) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293663) (lf 119852807651368) (lf 53330676293663) (lf 53330676293663)) (node (lf 125357547602052) (lf 688200) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407143297191) (lf 1044942874816839688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 8191246171619522560036) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188972292462395396) (lf 85770967449628) (lf 127558248497246) (lf 1188972292462395396)) (node (lf 11068532859376786292772) (lf 94566053642284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 9371999951612480929882) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 981896874993221684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568218308758) (lf 16443572266) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249059008) (lf 7453232285785140805654) (lf 17249059008) (lf 17249059008))) (node (node (lf 14698143899) (lf 9371810766343270563868) (lf 14698143899) (lf 14698143899)) (node (lf 106115691323553) (lf 981884780768084022) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 7453178234893030866952) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 7453277327278972731424) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 1026926274868150312) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 112156629172300) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801067) (lf 5903624713299868942348) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 107764488110122) (lf 1335429)) (node (lf 1026915284114751620) (lf 139646433132584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 9371972922318135263308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315497005) (lf 7453178237092054122508) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 9060286516) (lf 1044957172628963398) (lf 95117487743109)) (node (lf 4228243495) (lf 981879284820557868) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9371999957110039068772) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182836931262867980292) (lf 1106040) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 119854821228596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 134705745264708) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 119857237147676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 139650191573046) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 828753600028393480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 7674755349754201849888) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 7453340386469849055280) (lf 4630585349)) (node (lf 127005875298467) (lf 17046683688) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 786516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538181550126) (lf 7674593209172499939340) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 100064618512438) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430828) (lf 1144008871808794668) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12470404363979179180050) (lf 134705744773128) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1711434936395595868) (lf 7305766418486741418004) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12416376981) (lf 774704901304713244) (lf 12416376981) (lf 12416376981)) (node (lf 69823216672815) (lf 17046683700) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 909811792090578970) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 94563637493800) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 105561170116672) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 891813890416492552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 7674638258362913259556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 100064618266635) (lf 1071964475802632260) (lf 13221798021)) (node (lf 10994736874783114616842) (lf 819749696624312364) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8707854109071898132676) (lf 1026940568519573594) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 7453367388276404027404) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1026932871938015239) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 12885426228) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 134705744969760) (lf 1728711) (lf 1728711)) (node (lf 141304358887647) (lf 7453178242589612261398) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1515681) (lf 1144000075715215388) (lf 1515681) (lf 1515681)) (node (lf 17114325151) (lf 8633995060882726027318) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1044916486537379848) (lf 17114587343) (lf 17114587343)) (node (lf 3211553) (lf 7453223284083444187168) (lf 3211553) (lf 3211553))) (node (node (lf 1297089473536073758) (lf 426024) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 56629748359235) (lf 14630469704) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 1044943974328483848) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 1071984265669754916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989886728839174) (lf 10470121500) (lf 7674728344649111994430) (lf 1188989886728839174)) (node (lf 130304007577765) (lf 8633995055385167888428) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1053967664244621408) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 119854821228555) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503480342) (lf 13690830900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 134702926594110) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 10469572636) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 981884782378696758) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 6125039683181291503624) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 909828290536620064) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 5637734440) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 112158239785036) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261609002) (lf 6493920523659648335884) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 1071957877524906022) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7453376409769309945894) (lf 548869)) (node (lf 55528894275619) (lf 112156629106728) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 119860458373196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690250) (lf 7453151215494289850380) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 352267) (lf 5637472267) (lf 8191264200311683235902) (lf 352267)) (node (lf 129754184654988) (lf 94564443127852) (lf 129754184654988) (lf 129754184654988)) (node (lf 13893198023) (lf 15435874400) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 828750302298767380) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 786443) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 125351037141044) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 111063023444042) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 909828289865531414) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 8412634117704157593628) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231053472) (lf 100063611977782) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007363) (lf 7305631303900850290696) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7453340377673756033056) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3342703) (lf 909834881834975274) (lf 1204363)) (node (lf 30239724216359) (lf 125351037239336) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 13691191372) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 125351036878855) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 94566053838892) (lf 16040468655) (lf 16040468655)) (node (lf 14027440332) (lf 15704457322) (lf 14027440332) (lf 14027440332)) (node (lf 2023607) (lf 909808493555695636) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 774704900767809564) (lf 1237015) (lf 1237015)) (node (lf 1556658) (lf 139646433230900) (lf 1556658) (lf 1556658)) (node (lf 6241869901) (lf 134705745363024) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 7674755344256643710998) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 9371972895929856196636) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 8412634137495366893632) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1044926382142177288) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 8781587015776552484896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1044949474571059248) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 981879282806980652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 125352379449428) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485231) (lf 7231916387398939181068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302667) (lf 105562176749632) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 100062001020980) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 134702523645972) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 8781532965983954173972) (lf 2007261) (lf 2007261))) (node (node (lf 12416376969) (lf 774704904257503260) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 864791192066850870) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701855) (lf 5682263782215928414216) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 936849887898239002) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 11543085096) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 12885884992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1071957875511640072) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 127555698196516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 1071965575314260038) (lf 319495)) (node (lf 24741897609229) (lf 9371765739143089799212) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 8634103167064992415834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007667) (lf 1044943974596919308) (lf 1007667) (lf 1007667))) (node (node (lf 14026940553) (lf 125351037140999) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703188) (lf 119852807815220) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023623) (lf 134702523793446) (lf 2023623) (lf 2023623)) (node (lf 140204310257855) (lf 1044923084546768918) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590831888008332066826) (lf 8412535038512355262492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 100062001266742) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 7453232291282698944544) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 1035927976698888232) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 15435874376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908966) (lf 8191291192222633558024) (lf 1908966) (lf 1908966)) (node (lf 3391829) (lf 7305703377987562766374) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 1044946175365038118) (lf 286739)) (node (lf 55528894341157) (lf 119852807913512) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1053954470105055308) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 8781316788803793485836) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1663115) (lf 819749693805658123) (lf 8781541999571487998020) (lf 1663115)) (node (lf 3288719403) (lf 11543412780) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1144042956669141088) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7674566191972782178324) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 139647037456480) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8053751860) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 122058139721822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 981870486714220572) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1044923083607244808) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8191237162221244547104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3424627) (lf 999910174259494954) (lf 1597587)) (node (lf 56628003266595) (lf 1053967664244621352) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132458688525) (lf 1026940568519524436) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438324327) (lf 7305649320498383061004) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 128649974415371) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1026915281094344748) (lf 1450033) (lf 1450033)) (node (lf 14027440272) (lf 16443572347) (lf 14027440272) (lf 14027440272)) (node (lf 25233924212) (lf 7453277320681902964756) (lf 25233924212) (lf 25233924212))) (node (node (lf 10256632915856606773254) (lf 85767544438812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12752142490) (lf 1144039658134208564) (lf 12752142490) (lf 12752142490)) (node (lf 6510321693) (lf 134706148212846) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 7231844337501482516506) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 10469965852) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 105559559405632) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 828759097586614280) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 7674593222366639472676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 909831590682116158) (lf 11074084997)) (node (lf 26940786647049) (lf 11543150636) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 1144040757645852756) (lf 130305886871693) (lf 130305886871693)) (node (lf 1076488969238724782) (lf 882806691430170636) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1103489670912180246) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438225983) (lf 8781541973183208931348) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458901) (lf 819740897712701468) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117047) (lf 12214403126) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357932668928030) (lf 6493920521460625080328) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 105557411659816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017388738) (lf 13690830920) (lf 125358017388738) (lf 125358017388738)) (node (lf 127008828350631) (lf 7674701293364533772296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 85767544340491) (lf 1071967774337515594) (lf 1368199)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 1035947769116541018) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 8781559983183671934988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252833928) (lf 688139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 8053653556) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967005335) (lf 909818392448942118) (lf 14967005335) (lf 14967005335)) (node (lf 1153061708849987774) (lf 1044925283570057238) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10537361555) (lf 864776896805077020) (lf 10537361555) (lf 10537361555)) (node (lf 175926222913568) (lf 12214501430) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1044917586049024008) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7010555469509138186272) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 918839882200645672) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 17046683720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084331) (lf 1071984263790706696) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539285) (lf 855785095410728998) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 891809487940616234) (lf 1106053)) (node (lf 125905692565637) (lf 128649974677544) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 8634103159368411021388) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 828747003226963980) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887797112474035109892) (lf 1053936877918584839) (lf 1044957172494745668) (lf 9887797112474035109892)) (node (lf 3154468903) (lf 8412697176895033917484) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 126459138850916) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190509573) (lf 15301640203) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 1035947767908483124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 1103490773510832196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 10469670940) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570617411) (lf 1053942376416755766) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 1044925282630533128) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522869) (lf 8191246169420499304480) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3424633) (lf 909828291610361904) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 15704342568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551661581) (lf 1144034160575987796) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 828753600296828940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 1138740) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 9371999926323713490988) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933443) (lf 101164197568520) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 909828289731313684) (lf 1007725) (lf 1007725))) (node (node (lf 100615985488019) (lf 1053928081825529884) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 128650914381876) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 981890278326222912) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 1044931879700398088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 127554355019812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 909834889216999492) (lf 13221601413)) (node (lf 25841543503907) (lf 7527091331768779194412) (lf 25841543503907) (lf 25841543503907)) (node (lf 130306155323533) (lf 983124) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 127555697999884) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 139647037456456) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 105558753935412) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 134702523744288) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544365527102) (lf 8781587009179482718228) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1515669) (lf 85768349843484) (lf 1515669) (lf 1515669)) (node (lf 12819292319) (lf 8043699250522946633782) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 7305577260705321746440) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 7674755346455666966554) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 6442876968) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 8053751880) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 7453376393276635529224) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 1044943976207532068) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188989884648439812) (lf 1026906483658555403) (lf 130857454469230) (lf 1188989884648439812)) (node (lf 11068532857727317475340) (lf 918828887621337132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 14630715482) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7453160227091591118868) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 14630838362) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 112156629106740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103490772168654896) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7674593214670058078230) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 918820090991411228) (lf 14698111123) (lf 14698111123)) (node (lf 141300197744817) (lf 8412697182392592056374) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 7674539163777948139528) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 7674638256163890004000) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 12885426216) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 1026932871938080844) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 936849888703545382) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 108863999754282) (lf 1597573)) (node (lf 125355399856260) (lf 119853210615848) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 126457528238156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726117) (lf 6493974566855176880140) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 112155286732811) (lf 8191291228506517274698) (lf 95118293082253)) (node (lf 7449468967) (lf 9371927868729675431980) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292552) (lf 15301804132) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2089207) (lf 7453232284685629177876) (lf 2089207) (lf 2089207))) (node (node (lf 10182981046450943836164) (lf 983051) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1144034160575987764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 127556503167044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084556) (lf 1026906483659112476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 1144014369366933558) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 7231871349203642138632) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162431) (lf 8191264183819008819232) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 7305793455477668479024) (lf 1409392645)) (node (lf 819750800901554310) (lf 819749693805723692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 8053850196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485287) (lf 101164465340428) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187975) (lf 100061195714571) (lf 1187975) (lf 1187975)) (node (lf 1369129474381430824) (lf 100060390408244) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794259) (lf 1103463281961631756) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 7453340371076686266388) (lf 2105589) (lf 2105589))) (node (node (lf 1237141) (lf 6715389547731715719196) (lf 1237141) (lf 1237141)) (node (lf 69823216672799) (lf 139646433427508) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 7305541231908302716936) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 7305703371390492999706) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 981879282806915112) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692805) (lf 8634103152771341254720) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726957799) (lf 909828288926007304) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 1044931881579446308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 105562176487435) (lf 909835988728627270) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 8412535047308448284716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8117504253868195217548) (lf 1053962166686449754) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 7674728317161321299980) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 105561169854516) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 134702523777060) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 7674539171474529533974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1515657) (lf 7527091322972686172188) (lf 1515657) (lf 1515657)) (node (lf 140200551833775) (lf 112162400469046) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587295) (lf 5903633718300100444168) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 7674584212968361459744) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 8053489704) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 119854821228616) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 7674755336560062316552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 101166210170918) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79174032212100) (lf 85770967646236) (lf 7453376422963449479230) (lf 79174032212100)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 15301640288) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 125353386082400) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 112158239719476) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 134703329247300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 7453277321781414592534) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 85769960620060) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 9371927874227233570870) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772459235) (lf 6493974564656153624584) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 936849888300892192) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 125351037042728) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1144026463994544204) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 828743704692031500) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 7453340380972290916390) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p35520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c20e4421811e108291bc06f0546036291ac3f7093d48b60d88085245948ce062923181ae0b22911c0bb0e6220c43df9222a45f0bc43b7522d81f248ae1789198a453108c250522784be003c0b252258be61c4a8c0c0bb0e6220c43df9180a44716cc1f35213a4261082910c03701311cd605d87350ffe209431e521f818a0b2a90ed19f0ef148662358063072a486290dc06324330fd41f1520fa41e02ea90bc7d90941485603183f507c9484e01280d8a423122c328520f8e62467c03c520d81aa030425747378e6e02ea905c779106248263a0812aa40f1b3c1a2520584c20b22095c0630255480e06080d305914806176823ea1ab159486a51ffa33e1f728fec72d017547ee13082ba8443088411a482d909220b433751f987360f428fbc063049600ec03a51f5a33e1e228add15b0e2947ce12682910edd45fe1b282bea28f1594252476f80c645c43ff876f0466003c0029146a2e3018c38e874522fd08de8b88236a3e3018c09651ef8d9e0d0a3d1c8230f4547b606080d3059547ae1b191e984c20b128f3d1750e99454e00a80bb22a61bea8f2c7ff0ef91ee641887b88f8b1e9c3e251e386e20b2a8b6d16d0175478639780baa1ab02ec25290d50e5946868d081d8a2c307dc8b051df80b246a28eec063012a01dc8edd19f0e49476607c8128a26301bc8984259810e09628ddc6872375475e15b836ea3ab0adc5e251d380c606a40ec812923a345d43af51cf90461dea8e6c0e905951cae3f087a70e55472e3be87ff0e51472606f827b0589471e15182ca857b098415e51c58116037c13d9194a38720dc3d647058e0a1f828e0c27b059146fe151823e8d571aac8dec6bd106a2124423477390521dca387c70f0fd944c61519130a3771a4435551b984b645268a48778a36f215c3f9c8490fe546d68ba8778906f20e441b51b38e6a02ea3f3c8490fcd1c2e38586bca3631214328485390aa214c88f51af890a03628d6c4910ac146ae06d8766a35307dc10c51a784b6469605d91530eed1dd64208774a34720c43b551a18ebe467e4188718a33b05f40ec513980ce093489c519b80ca04aa8ccc06522dd465e34682e5223a1aaa8bdc77722f60aea89cc03900e91c8e4218722a17344e415d47138cde1af485c882a8dab1c4c36a519580aa02b28c9c08700ce07d48c1825b23231da48c7c8430eed45c68b8876aa31b019c8c1518b834e05fc05d809722db1cb442087208ecf022c02580ac8e131f14382c0bb0e121cda37cc7670ede1be438287150f8645b28c4c731017545b68b68078a30f0e3405d83e30e62461641887bea30707d411a51818b660e541f3517f80ea000c094517d809e43628bdc8430f0d45e6047917788fe03628b9d173017545d64188740a2e71d048b8c8310e6145be05d87310dff1bfc3a0812e8f171c143c5516d800e0f8a8b5c055043144d60458195226945a6420873ca2cf0834527514d80ca45328b2c0650076458e03a9137817644dc38a5161855201bc181823ea2bf208c3a75143a2861d9a8aec1af0251456e37c873d025545664208766a2af210c3a547bb90821eea8aac0bb0e621bfc3df83e0a2a7210c39751518eb6076a8a7c1d9017644dc3ad514d81f2452e05d873122931bfc3a0812a8e871d0c411876ca28f04a403a91458e7a450e42087148e77210c39d51418e0a1dba89fc8571033212440c42218ede02ec38287348437086c00e8220a27b07d4119513b857244e605d8785226f2104396513580a602b2899c06f055244c60fb823ea25f1a4436990ada15a1aa2896c01f00620862895c051218d44a634b86d30e27214c3898845908a1af23cec0e505911c46388879ca24f07f40ff8684a20b14ec882470f8e1e20f2892c1350635448e0508466a2431a4c354511f8d22444288ec8350f1f21243c7470d906e1c343d68366a2370abc1b35119a1ce00ca88bc6990da944561b482f90f521e6642a8798a227075c1b451118d621b523c8c79106d21c343d6510f85ce43a635e90e90f214436168822b05ed20be417866e8fd320e43f447e58fca1fc642a87f0a21719bc3fa8839105d44263aa910790721e42882c1e70142067a881c6210a6e104c22e51018ace12c641b88391009129e25380c5096143fe34c833705ed43f60fc832ca1f70d3419444f389e613b408650d18746434287cc08f090e0e8c210479f90821e7a87bc6f30d9543d603886a307dd43ce3e090f190461d0a877c3ef0b76171434250ed8196034401950eb8d7a2034874c8391095439e0fc81fb0d09439624880d8a1c711ac25150e1817e03340f550df890612ba86ec2cb21b7034c0f5407f80d6039403f50d980d601fa86bc0e906f60b2a86ac8410fb1434e1538652a1a3023c2438418a19f120c25780c10ac1430e047839d2185433624090cb80e20e6c1f750c9890212ba863c06b01ce01fa862c1c109061582861c44108fe1062852c6bd06ce211c42487aa8e17212c3868791108e1c2c41a90a4a18314ec36550bf8a4e1ad41ff8615217b140485dc6bd0fe242e642a8844a16f1a1c3558595216b20d4405c849101509d613a86bd0f0620a442650b38d6a152428484770da142c635a852707fe141a857c5230a0542b641990ab90aa214a854c10b02f11abe34386ae8d5b1a1c34a86aca14f1a1c852c6ad0cc20b92354c6870d51) (ReplayFast.packedGroup 6 0x1cb4397884110861c5437d807907ba005238cc77910621c6489c47839ab206046a0477d810e38ec74f826501ea060412e91cf02c91bfe0ca86ff1e823fa480c808503620a740fa825f0efa1ffc3a8903702863dd43a5813d1d5d1d2e04280f502fa059237fc6ff032a1d2c79e8fe31b5606c43c18f6d06ca1e1c753813d20411e262c580328f0f05f48d091388f07050c81047778dea1b2a15fc71910621e2415f476b90521e0a3a5c6ff032a1d2c789876b1aea3ccc83d8e83027a3d123b5c1f5010e0a4c036876b04be1ddc42187871f9604f47be926b22fd3f2e1498fca9e270a4c79d8f6703620d947898e9f027a3fd283dc24d052644e438c88310f1245fa3b5c293010e07d412f877710861cbc3bc88310ed61c6437e81b100ce03d439e817d1b12093401c80bb2306005403c84690b620e2c1ee83ef1f253f2e6ac8e8d049a45fa789c17d057b0af40ec474b810e0a4c37f81950e9607d40a181391e2620c43bc825e9e271c646df91391d6d1d2e0ca81431fe91bfe0ca86ff028e40da37fc1950dfe1d2c0a390209cb318a4142474b82821d2a3b3c76702fe05f470347679c4e0604746474185261d023a5c74b028e3d123a5c1f505261d2c39e80f5028e04ec75b474b828e04ec7be817d1d6d1d061b282b88e7b021c0d8927902c91bfe0a38ff4857b021c3b0875d1046210c3bd874b244d06560ca82bd1ffe40f47a690251e260a4404281f50dfe3e1c39e8e5904ca05fc12d877d0ffe1ca404a803f1d7e054c827473d9e9a03e40d780850e7a036c131917d1f951cf60fa829100ce46e237fc159209d0af615e8f411fd2406477f8085036203e4033829d03ea0bc493d42bd857a1bfc39e8f3d1df239048428f6d06ca05fc0d8874f23a2076239ec293010e07d439e8edd1c2606c4132825f0efa1ffc39487511e0e0564771817f012a000c0b2473d83ea021c14981b505e21cf470e826504b61d043bc473d85e206d40fa808700ce0a4c93e46ff85263f8c79d8ef51c76021c0d880f904ca09743be87ff0ea205940bf81811ece053474f42bd8dfe41ec79e8ef90362036c149874f0e7a21043ad8785210a3db41b281d902f60af43b3508582b2408283dd07b1dba0bc40da81f5052642147998365226a1d0641887411e8944d604380db0ebe1de40ec825b02f609843b3474180ce1d04931908982a63a0a842c1591e8941ee0fa80870526097c3bc87771062210c3a0875d03621d3c78381591dc60d940ec817d02a639da3a7c1b100ce0bc48ec46ff8dfe3cea398c06522911bfe77a80f900ca06c47f180db05261bfc0bd916a8dff3bd407c80650362021c0b2874d0e9620c442187410eba4764934815924863d9a0cac6ff0e9e3ffc81e8f4d204a373478980f9035e07d4042824d0522019c9048ebf032a41ec3988f86a0f7037489a8261237106569048ebf00a606bc0fa8085049a0a44033817b032a3e1c90591f700ea01f48ca8fcb007a0384050907b210a0fd483f90890736494e2d283d2a41703e40d7871510821cf4095519580fa465412d877710861cbc3ae80bb03b611a424d84af2109465603a803d20f601f404582610162108c22990850ede0fd48ca9086a41303e48adc1af00ce456c89c4731a4de0a44033808b04c2098c7e58055015a02cc0708423210a1dbc843920910621cc405d846d232b138483f476fa4a611bc2b2872d10821f64251474f8dfe1dbc7f48fe31b463cec77a8087036203e43a78165232a3d9c0be8e9f2416014c043829304be09740f681f104c208647d6519582f6018c14980dd22d74524043808b04be09740f88261232a3eb23a7c08705261d3c411877b04be09740f681f104c245ac7d6412fa33204bc2a4874523231e941a2476f853a1dbc93482f11dba3bfc6b48ef9010a09340fa825f0ef21ddc41888430e321e1c8c8917f1dc546460a791391ced44f607084ae8edf0a7489e8d751e823b7412681b50edd1bfe93886ff24d246447f48fe31b463cec71d8293010e00dc132825d0efa1ffc394809502fe06047b3814f1d3d464617892731db91bfe938919124e202140d8913d1fd23f8c6d18ef51c760a4c03180f904ca1bfc12e513d83620214033829d227a406477f81f524fb03e493dc25f0dff1bfc3bc513d853a019c0d8808524f607d412f877910621d043b5913d049a47646b4527b853a06c477c8dab049a1dba938cfff207a3d348128dcd1cb20a440429270a3233cec6ba8f411c3a3cf4033829d049a020c8c85279a39e097a93bc56124eb12fc28e5191a27a09948c8825ca39f473c3a75273810a0a741788eff1ad23be47099271849a07d4132926fa2f6097a936c0eb09551e963ff87a4a4d740dc1268dbea4d33fd41788f068f9f1e9c3e7526790821d22932c08304d6010404a526381e604a2930c28924bf037c165525d86420b2a92dc08d038e492a92cc20d216d495e15182c8a4ab07dc10f51a583ee0872399c0bb0e66208c3fe854c89ff469412f44fb89fe13ec389525388de02ea928c7330175493e076924d89020362925c0ed2493120c06c5247a2da0262922c2a70595480603180bb00c61cc44188741240204a2921c36503b1490604391988f7f02ec39888310f7e485291fc7bb0e291c2603180890e12486291ec423095508de11b80baa4770a5c89e52398f7a1f2e42187ca883b)) (q (ReplayFast.packedGroup 6 0x57c9355281a336479c0b3526b9ab2490e0be913581ea3a323c1c77d03ea0a3c0a6824d24d6490c12681f5226a0a3c3c18e531d6e09940c0803f23411e0e147928104b6479439481590f054a0613281591a8149ae126926b1b1249fe06d927ea4d7057406e926b24ff012c86c527380ea00dc729526383ea498a8e7c6cb0c4a086a0a6d273029a055c7be4e8d82ca473c12f414da4e605343be81f5051e49c4746527d9f3a11c42378fa30dd23e7a939c14d24e61df293dc48f219549ce0a8815d03ea0a3c9395279a27201d401e8ec2a4e749c475b4e95851e098c8ec471983ea0a3c38c82631d2a49c689c926f8e2a498e3ba825e8e3307d414791d904b61c6474a524f871a0f8a0cbc623050905363be81f5051e065c0a692439c4e3624132825b23ca1ca4921923b9c4e1d9c91d8e8c829b07d4147814d1a82099412d877923ca45d43948783027235a4923c1af22cb03e48cd47839a821e0c91d8d58829b05340ac81411ca609940fa828f04b61de48ba9164a47700fc04a4197832e48ec6c4924382a63df291dc14d029e36fa0cbc77d03ea065c6c480db063a098c8be8f5ca45b08640fd860c832f065c0ae8dbea44f43c48cd51958c421b2a8bdc6e9055a0d82682c1f5063b0a3c8bd419780f21df48ca815904c246ac0f28141009603740588197037e3c1c18e82ed1a0a489c3108a36a44f1b2c8ae860b146d482615680d8a32b1df40fa828f04b61de48ba81591d6e03d40a08ef51e0d459675b8f0701ea3bd60d7919a8efb01e48b28f670efa3bd46d1518386e60c8a77acff5241246547fa80f502963bd49008ff5034e1d6c0ec83630646460c39f91570e9546567fa817d24111df67fa919502a61df2910d0dd0e411df614781a70ef9465606d9194a437467c03a520982ae3a7a900d169025547f61fa900f200e47ce2d291dd87360f528ecc1f10076096c90e8074a37f188c14351b9808207c48d0c0952396096a8cac1a7028e3bd407c919522fa3eb28cac28f04c607c4398825aa3271c948ba919aa3070bb41828f131de945ee8bd825a87431af43d88368873f0e841cf8684a2ff0154140845b016145ae03a91451e2545960ae8ff4a2bb0ab436f8360a29300e407a81af00ea451e38a9169233544d60a6814f24d51cf60c0873ca25f1f5c4235117a2ae0592877c71521bb499c0b250af8eda43c409450a98d4e0c7a843d17502511da63b4918f04bd1cf607a873c863b3d343b690f11e250c5618a867d063942160a78ff4a0ff01bc900412f837204ba83dc1b32299413e04192468443019c110423780ce08da36ac6b10da940f603890ee8e1311cc38446f980d21be27e5c1a922c91cf614c873c90ab11bc8a34851852645fa427c29d2459213604191dc909703a486e48498352498a421c071249d04ae0d4812a908306a48f9483988da486a418c083244120be14b91929057016410c48298d6244ba413c6b1222d01d6031807480f7018c03d407780c601da03ec06300f9180635986008bff1acc2ff45fd8d6617f22fdc6b30bf5142635a85088a0b1ad428245018d6a14022cbc6890b2d1666344859882cb02140b2423380ce08ca04cc0830131096e043825a82cf02140b3416b810a05aa1f1c06907c502560418094880b022420243e180d20f821f3c06907cd0f9603483e482d302140b4423980ce08e211ac067046904b6032812c8253019409444038112100a04bc083012d026e041809a85d31a3417442e78d1a0b9a175c68d05d5135634584d489b31a2c26c44d78d16135a269c68b09a50b9634682e484bf021c12f44078112101a368c6b10da1141e35a85068a071ad428148258d6a42ba268c68b09a11b4e35886d28daf1ac436b425d810e09722cdc6890b35164e34485928b2b1a242ca4823907220ba406c8391019207e424882a8fa721243e9477f90921dfa3a9c8490ea51bf641886fc901321048fe46f790821bda3e4c841103d1ece42087c88f631ecc3d847978f661e5a3acc7b30eb1201e40488068ff320243fc47ed90121fb23ebc8090fad1d5e4048756903b20a440e4815905220523eac8290fa91f1e41487c6901f20a4407466f90aa19ba40bc855102d1e9e3d3882690031e9c40047e18f4e1f823ffc7ff104912f641184bc8ffb208c3fe476190461d8237dc8430df51ede42187b68ecb210c3b246bd90a21af2423c84f0d7920ae42386bc8fc7213435e470790961af2337c82b0cdd12f63f184bc802b1c1c00a47038e060052380c70100291bf637e80148df71bec00a46f78dee0052396c0630e593e1e0d8829906813d36033923a9e2703e4032915c8e97069c3a54ebf80de46fa6e6c0e721911e1e07590de8833023c20c40b3811602ca058c08b016116ae34785aa847f01bc11f441b811e106a20fc08f083d091e0378246848701bc121424180de0902122c06f04890fbe03883ee815f022c05740ad811602b22d4c68f0b5116be34785ae8b5b1a3c2d646ff811a42a20bcc08d02f101fe027807e832b039c8be4079832a1bfc7ff903d00f23e1c7a687871b9a1d2475f813d209d1d260d391390e2a21043a4874a8f0f051c827407982723afc7a681411b9a40f481280790366139484340798072093407a81f5010a0a4403384e909ca41fc03c90868e5f1894365472da34201d205dc261043101e623c80bb0442) (q (ReplayFast.packedGroup 6 0x3ffe03c813906ea1cf615291cc857b0a6c8c441399e82368c8448e3b006e3f8c79d80791ffe0a648d08eaf20d63eb43908715012a025c03b826108461cf474f91b9201a04e40768f67057a0d8c16280d7095104e67a08da31fc63ffc14c90891c7646847578fad006e3cec835871500ee1c8404b809504c21cf474f91b9201a108c0d88063010a01e407491d501ae11a416292510f4604e28eac0e9095546e602c83f723fa400a39ed06b0e7203d439e811f03da0ee410c805d2005468679d90891c7642160bf81811ece421474f413986c60dec7c3813924d1460e37986eca2b70a948f18ff4a28f0a94872c3750595422603c80df1fea3dd4195506b8532499c3ba906b001e097a83dc375054a4722835c1b102c940de152827d1bc140661b08fe985b60cb27bac371054a0b2a7a0c15f1fe93c661a580d89d6f09f430681fb0afe087a74ac2a5039a492a725c1cd0639378632986511baf161430642bd834e0af26cac38d07c1049e311828880f301e409390369a0b076c04b87838e461d72093c079024e40823bec39f07a91d262488d94863b0ab4872414d8afe1832093c0791e8a1df40fa8291024e099412d91e50e521dec3b0808700ce01e43c181a702fe076c8d98e83013611a421184991b7e41a407384a8824f01e47a280791ca61e0c3be807924fe36fc0d38749024e0934783814d01c241a4943807d07ea13a482f414d849a014c0fa829100ce3414834831d0162114c82b803d02990c760fa8261063934160298087063a098405884230ede139483541278e92014c1268e951f86049c070906920da4a1c03a807d007a0fd482b91f320bd049e12681270e92014c0d38d051e320984058845324164a5482b4d05849a069c043829100ce41a468282610162108c905876f00fa41ac1fa84e120bd1d263a48eb69b2b1ba4935407980f237847f48f412032392c0ae8f751b2a0a5c0fa817f1bad3abe13391b89d0700dc8d04199806e06626f0c0790efa0a446f08eaf1e7a38740fa826504b61de48cf8e831aea0934769c03700e93a0e1488f3d1c3a07d48448183007e3a0a757ced31d5e390401b817f049a069c03a871524ce1d2c753813d1df203e40b24eaf852207d483d80371d5d41ee3a481571c0d3cce90080749dff10d404b4ed39da6057c6d54edd827a381a769c1f5034e021414880671da600d476e8f331dfe09940bf803f04b61dec8c791e50ec2478439481db013612640a990c71da13cce6a08d69007e04f46ac4eff828e384a76ec1f50522057c07c81a71a8205fc7464ed39d5e057c6a04eaf82fe3a0e13291a09bc31df403c8de11e7a387479981f504ca05646ba824d063937863be80790f0639047b681591b5609346f081431df1378601b907a8efb3cec3be8fe280f301e47f48f41203207d414b815d1eea069c6f08eff027a490c7574de1834e03e40ab8eaf02fa3a326cac1571d5d1c6624084a888af16942f44199852e05368ce807480f3057c03c814d1fc633cc79e8dab00ce0a4412684571d4e014c09e8ef9035e03e40a78f6d10820bb438c902d033232e47da903123060a0410d85a30d9532e68a391f68e3304f477c8f3d035e014c042871908da11bc81484e1205d1c664048fcb0e2a3ed403a807d007a0fd4813903123e640a222bcf3d08ae1d247b644579e7a03d40a1915b1df105360af8079051e4a140fa814d0e3209241268d95197235d402a87831bc2066422b8e8304b5115e02a819901c209840588457245a1b2c1b991d49d0735d409e8d6919721de48ba8f1305da460c769828185021b2a0ccc0e1033211540574de1851e35d46ac817d1baf069c89a4d19a3a2076238cc14d01c24a140af928b0e3235d49388e8300a604f476e81a91e32098405884531ea200f494380748e330534945928500f2378438c813d00a6069c0708e951e32098405680b10332114c22b8d191bae3baa68cc84105da4a3468c91830d953c6607081f500ce0a3c043825b0ef2463c8cf917523c201d42348003007a12ac229812b1e314a5601e8074a4f307d49474dd7a45a28da398c5b10bcd1c6638c805501c207d41478d0504c202c4229926f24f1053694281f502be375c06e814d049a35d46c481a7252a356409e8d6901f21cc294bc3730d951cc609e8d69051e1cc412f5295834e0a3c92152938dd2194a0a6d28503ea057c0a68d7524e23a0c74a831d1e6a0984769d0fd105505366eb80dd029a4a146f081571da54a3601e907ba41601d2769d271251a3b4c09392929da70a3c0438e7701f23b4c237907a9da73b4c94a9201a4021c5294ac07d07ea1384764529180620f4a944c8090e6e1c543e29288a33b498c38a414d829a3cca6ebd28503ea019c147808702be022c03c9291049a35d46ef8783034e375c40491b30eb647940ab825b1ab20adc8ce5291a50a057c9488d7524e2055c7415291a5164a146f0929100a6015438c529182ae07d418e8261015a05ec0fa81a7051e4a4489a9293829639da948c1f5034e0a3c947c0f91d194a363a48ed0a51705340ae8f32a4e307d41479270a51301ec00383e0a50f07d4147926ea3a347448cd52858efa3cea941c80922a1485e4049216a4d70ab43295209a1fa08626f2c17b024937863be878302ae49aa6ebc46908de11b42388de11bae37940e68071241149ae0d381f5051e) (ReplayFast.packedGroup 6 0x35d691f80769a83012c0574cf38aa633b625f8516997318a423245118a221bfa43cc0950f06076a426c0e50f13014486c475d836a0bc4094474f808610d404c414d8c3e053227fc58d0f11125e2e585d10d090e9e1d383a50d090666043829909fd053e15283710639051e1cf83d0827b0dfc365413989020fba07ec8230fea140204dd1b504bd01e607e8079013604e40a3813d2041050e25a8500827b0a9479e8371027a092c7da903123920c74720902d02863a9c02c814f1ad2409c2d2821f00620f520a1c13d04963ed48188371054a4724720831d205a3cf40c08d69204e169402e90fd043d04f679e81431d4e04f477c81af01f20664720803700ea1c54933814f02c90666753813d1df203e40d78371054a472465c8fb4828700e403a871524ce3cf48a48ef902861d2c7b641478136408404d8f3d204a06c407e829d02720214679806700f2051c1258fb520620664720875d029e125c3a7813d1df1125e01b873f21e21c8c38d9251012e01dc2348423092e41ac816414f82fe053c7b6475d99e63ed40cc8e411e7a06c414e80671d4e03d40c08ced0e9e3be442680e901da3db4816875d03b61594272902e909b3cf46798fb5033239047538181010a050c7b6884d04c221e43aec18101ea445c3ae484d806e213404a8721101211a473684af205933b601b873f21e21c8c39d871b012a025c08f807704c20ee410d85a5204d066606f8cec828f409414e8f3d036248bc77c8199028d33be0f791f7228608ca0ccc29d036248bc77c819901ea00e487780748333050c7b6817d028f04f47534139813636ac0af9020813703f403c81f5052e026c19582a50272051c70e80370332092c79a8f591e8a0dc418e8d7500ee1c543ba8e6a863b03b4165414782720a940a3824b1e6a3d141b891c8828f04e47a280df054a0dc48e48f35054a0a5c8f491d882730a940a381a702723df40acc0e921c904e60a381a7035e04e4125831d054a0a5c0fa837119de389c0ac8ee299df0dc40a381a7035e04e4125831d054a03a41628261028607d414b8e131a823a0c0c08e76863b38c47e1907b1ef904e609c8e631d6d04e673181470272397406f808b0366069c05b81a5054a0a5c6778f9f00da3a7c18e8e95091a3e8c7ce8f930b660fd437c918c9cc7051c0d781a7052e498c38a91f700ea00dc01c8e311dba384a718c371054a472477581431eb9051e14b81f5010e019c7318147049638c47298fc320da00dc73780c501d203b47be906902fe35a4741905704c201742d2821d00623c1c8c5842307a53c1e238846d20de3eb482f4e6f854a0b2c15283751efa05fc9028e829c6338c41b882a5010e46cc8f28e6b9cde096a718cf7501da03141b882a51c6239ac0bf8ee39d0639be13082c69cdb126c24b8d049cd703b407480c5054a3e847ce927d08e211b47d18f930b82194a718c2a51c6239ac163847108de39bc73686e9206d3b0e2378808828f398c0a34eb7852e498c38a92729cc70a5c8ce8e629d3f01b40e480d89cc7037c15291f724be0dc48e08fc29cbb41ec7e14d759eae0fdc22b8f5090570164415802d0249051e14b81f5028d35a601b83f7086a1d9e03b91db012d05663b381591c2605fc7714159827a05647294d41829e3c1a676d1c504f60154058853b239e0df4166487983b20d8c166414784be0a5c04380670ef2463c8cf91a323c201d403e918d08d200f401b83df0b6239748658e62827718843064139852e07d493791f6813703f403c832b013635d407282a505960dc47a2409b852e07d404d80e501be03a46a08d8902fe069c09c8d691b7e04f489a8d588273069c79d409b81363dd46df409b854a04e40489147013607240a38ced0276066c43c81a71ef921e614b8eaf00d607d404380671f86013c7be8e9f0eb607641b182c504c23adc12d8879231e036423491e09d3f1dd474f4ced828e05623bdd16922a1026e8a3806703ea0a5c677809b02b23d0224cc57f0b5105660bf8f7c81370244152808706e2054c162876704c2096c3bd918f23ca1d848f087292476025404d81db007e010c24c8ec322563b4209cc29703ea056409c8ced1c4e069c09d8767226a381a676c1c900d60a9414b81f5010e019c045814701b211a47be81a719da46cc928817b23ca1d840ec91eb04b504e614b81f519de04e47098e5301f2054c3b38e8c827333bc7ba81391e833c1c79dc29724f13a7e902825a82733dd4677829703ea04e4130825b0ef245d48b28f0699df069c0d78ee282b30504677817b1d3e05647834e9f852e07d40d7928e99df06fc15281591e0e0a5c0fa8067035e394c676c06b010e022c8d580d904c211a48d342698a461c1a0b4c2a7059104e60bd91ab015a3624029817d1ab103f603c8ced1e7633bc7f18f411b46422471d803702720a948428fff1ece069c8d08e9f0536404416580c501da40348018077109a1c5438b871b04d2499c391876102ca05a404b81db01fa149c2b290bca0070fdc1fa900f2006401c1cd8fad8b820fba74fc0791e763f8c7a08da3211238ec7ff8f67034e421401b8063010a3abc7d6915b01da403474f80770e2a1c5c38d88090e461d8404b849903b53a7e01b91b907ee0fd474f900f2006401c07a805d0b4a0e6c86e83d30e42108c04b515b80f2456c09c51a186e23fd2835c0ed0955)))) (q (q (ReplayFast.packedGroup 6 0xfd41fb9054a13b01c4035909d07ea37b29c3c6270d953fae8fb8715046220226d5c38d1b553eae038806f00d636847d5824f1fcd3ebe037806b1b4a3ebc1278feaa70b1e4c17250afa15e08e29c1c36326f136de1248db6a70314e40b9819ca6ff1e3c173537d81e6452a9bdc53b07a14de606780bf05954dde1a68386a6eb14e4365537385b60c7a9b8c06f00d637a4809824b1fb54dbe126824b1f714db6038806f26d715f42ee536980e201ac6de824d20694d9e00b8023043d4d9606880bf095d4d8e00e823ea6c31c6c3e083f507c24d7e00380769c8306ac720535da28a04b29adc29104414d6637c8234a22b06bc0d89114a6af19fc3418200a6ab0b6c19453538a72068a9a8c29f04694d3e3dc87cca69b43b41f7534b891e0fba9a4c5c925554d1e32085850bb14d1606280c326871ba432a534188964cfe1ce8418a67b03a41ba81eaa6771a843765339852a462299bd127047d481e0dc82a1240d472e14791caa66b01940db91b2a6671304998c3ab0d094cbe28990d0a65b0a5c11c532b836a04a2994c537081633ca940c1af01f205f4940481d9f261aba3fbc81d0fed4c9e037824100520362992c8351016164a991c69d0dd54c863538684a62b186498a531f8cd60ba298ec5710b254c6e09a86a726314b7632f866125b94b56350834f25a94c6625f8517262f0f6427a53158776164a2ccc3bd2111133633484cd0b314c4e0cf819d00a602c2988c41308c94c3e2d585a900ba4502986c7e30faa10fa985c5230a821402984c62901560a1a13cc61b04160adc13c5307866e0da2833c0570165375e0478dd6a0bb41746e383f320cd4c166ce8ff107e63fca981cfdf1fea17dc7fe530184563fea97fc70725fb441c17252fba046395c132903aa5f3082c2cd52f7872a454a97ac029047d4bce9248568a5e31fb426852ef8a76118a976c6530c1d3a1e31686d29cfb3a1c73e817f1bfd4bae8e881dca5d34ad41734fc3821e3f0a3c9c80f0f254b9e16882e6a5cb043c0d052e38ae216527e1c52b0d0e211c38387ed1f854b861ff85faa5bf12d426952dd89a64b6e17392d98f2e1fba96bc0190052086296ac6f30ddd4b4e2dc86849c63022c00c802921ee38c414452d18fc6203c2c952cf850e032405e82caa59b15f434252cb803200a410f52b58f2e4ad2964c39523f94b1e41e86aca58b12bc23152c38a82140a93ac08f011a49d2960c03700ee4afe8ed8830a57b1c3c26952bba22e134295cc6b5103d4ade34386a9106a202c40f86630b294ad641f86a8a567451409452b185464aaa957c057016127f65098a03077627f2138c68d0f1e207c13882eaa2531ac430b862f22514ab6043828f23654a4e2489292a55707dc120440788e60e541f39239080d1bde03381ef0ded4aa623b83950b660f9a953c5b307c94a9620d84210a6e3e7a951c08908ea2022950c29d0372462294fc6970da54a7607481bf01b14a6e074929983820362429c85310654a5685a86a8a51f15c42cc528d81b24a2e046832ca50f10a42128e02a50b1a1c93ed1bd0d5935d66ba83e0a4f3183c310841885fb03ac06e8e0885eb0bd433082fca4e700dc2148096a39709948e5527183ea472e04a91cb04b149be2ea8246a4d347fc2505263896a42fa924c807108d490e235914aa47743e4868922d8c42182290ec2a9047d482e07980f91be547f637d8716a29701948a551f3a43a09628f5c26523b307d412c51d580ba473e2d2821ea393017401951c18b0e1a9434251b9858618a40518286a36b16b431286270165469e14781f104c6096a8d0c0d7018a09048cec01d21b10f6624383d89cf739ec2708e74a2e706a48b9812c900b14ac2b38803100a1f9c7e1518b86620c9a8b2c65d0da10b361929018858f0b3406182c68f5b441c3d6515b868e454616d8326a29314ec05581a2a28f15bc2ca43d987460fba1e7c3cf003e0f628a1c057089645061ce83d0a26b0b443cb82e4a22f1fb442350ef85a20cdc1b390ff04920b92872c5410a4615a286ec83523753d5e3098f56a1131f9c40585930cd21342842c531078210f283dc537015605cc0d050378a6e1a442bf84130a2e40dc303506f826a41ae35384f4a06f18b429e86d085f30b4419b82f8a0631f8c40e85fea05f1a9c09a8318a05b15fc303502786620ca2812c5370826145a808c539202140863ab8846a02305cc28c500f8b0600ca806c5410a09400e3f6883d0d513ffe3f484d29fc720d4354472f8a6e1a3c3974fc3906e134c32f86a89f6b160c2c080329ea314bc7a84fad892a159a7d1c4d309a2043c1d781a308ce074424a856a9f4305cc7cfc4bf0a313cee2928f3a9f27470c1b44f7d823206227b6c33106d13d9e0ab819c9ebb15543774f598faa1fda7abc089010e3cf27a8c08501063d160eb81869e831fd441b86a89e7b15c42ff4f3b896a141a79ac0670f8646148a09189001608d2783c08908ee202277cc08b01ba0362775c01b04313b8e29d910501b2022c0cf4edd8a6e14723c1c1d90f06025275bc057015d3a9e02c821e9d2b03ac0f54e778e461ef2737c3e3247e01ea722c29505423912736c1c101d64922735c03f00ca39744248e63a2d21c8272ec183012939061498365068138c6347821e9c4f16143034e1d85260d948d987a50681384e2168043209d36ae01e83f307c6) (ReplayFast.packedGroup 6 0x35440a88d810aca01ac0a88d8100da358c0db8025002e0f44211886108f23f4483886cb00d601b46b18cb7196601bc6ce806112160bbc6ae8dc7105236e436f890e9ae720140388eb520c205447bd856500d601c46de8fc11ef523ce838880500e2009400b86c90d860f442288537088e4e746b993691d6a418482f8f4309fa054447985651ef535ce03586c9004a005c1e886c320e214dc9ce844708a237046a88dbf1ae613f40a888f30aca36029b4c025002e0f4429d845100420fd40928eb8a6cf1c3c268422781f2089a88ed11d05cd4cf612682911a4320248a58715000601d268bcd2107ee345a917c1f50441463614b918c99df092c6775223855e09347d5485390a646ea1efc29103de09ac827809907be1c948d18234a3c709249ad4d9980de01ac148828f1b31427695a92e6a0e3009400b868f07a9407e06780bf05913f5e0b993549fab149496f4fc1802e01c4037806d00420fd478290651fe606a46b78fc123ee1c6c3b08de503b53f46012801707aa18941e84f8d9f160fd47c64f218d4e4dca402c8051209354e33082e69a9f20d43c792e69a970934444422782fe089a1ccd20123ed0e5e035806f1a96033c05f829d0522354c8f18d4e85df16cc14f9189230a0f9c0088399072e466417982ef12071aa4337883291ff0ebc2b6859d0b0a23fc48186130b252016035885b100a3c847e7d3651ab53e5e3e0918521e24624004919a9e8f15c430985949e43201406880bf095e3c82798c57d0b5536de6db8da69e4301ac42d81571b813c462f485e70afa16b2442c0cf017e17a431382c8900b22140ab88049deb0a74917480590b6034405f88051dab12bc76a4ee98f1e0baa402c85b01a202fc0388805095e3b2a402c85b07e64d94762806f1d4235bc74b824b1009221642d80d1017e22142578eb8910b05444424ea5a0b60fcc8324e7ba0c2222e1f99058910b216c037806d004a005c73d83f326ca34248388ff71e123dfc82c907309c6136c0d483d51ade16747e2868523ee1c548b4812b025a03e41788f47064a4142402c88b100a221273dc0d1017e01c470dc4af20c1216e038806f00da01ac012801711da216c6818dbd1fe63c14831938920ca386c75a815107aa138c26d8f7b0b3a16940d486851f8247dc38a9169025604b407c82f11e860c948264e1b90b601c4476806b1b7a4e240368f0500de3fcc24d849d019a043c0798e1b0e2a1c5c38e91690e461e2c3ae904d1cf639447528161267a063c77a8f429d4b01b40388f0500d6043c0378ff3017e018400b903526d20a4415d8261016202b4225905f011220240d78161031e3d0a73dc06b00e236f401c80cd012e20c40bd81831ef64cf4717d01f04ca40d270dc06b00e236f4832806f1fe635e68fb8fc11adf16949b349238b4a09ec10e4227810600dc04b87250e42467c8ba880900ea089c094485d90ba3cc40c08e2490bb060c0be8e1a90b7248c1fb88ed09361274038806f00da009400b802302ae216c1ea938d1e2e40040ae80f31f1604ac39f90f10e461c6c8fb91391f9e40fc42e821c90b735bc012801710b60f426b7c3f700e201bc036801700464e3478b900102ba03cc7c5812b0e7e43c4391871b23ee44e47e7903f04322176130827b1062396a42dc07100de01b400b802310b6402c7918ecd02ba03cc7cc812b0e7e43c4391871b23ee44e47eb90450432098413d88311ccd216e312868f019e02fc038806f00da16940ae885b1de63d9474e803901e604ac39f90f122ae1c6c03a8fab24ba01c4037874b06463ce41be86cb0a6e4e7242dc15d0b4a1674347807100da217473d8ee11e423ba427184db049647dc342871524ce216c78883250e963b6a42dc06103560a7442d880890bb0574347858f00e201846b7885d04c235e48fb8fd51eb63a4c27184db01e644e4342812b1f761cfc39188311d4a38bc7e491431aba02247e84ea585fe0dc41914d7980e2018438a871722d21d948cd812d0012000c00780f310123a4c113821290bb033c05f80711af21c548fb8f5b1d2644e47dd82c506420dc442e8fc89af301c40309169233600240798809052e3a926b7c15d00e206d40d781a91f0a3cc47cb84e309b60c943424d6d8d221b426b0c4130c0d3576178829d22e5248e476806b00e2219424d815702ba355c6c3806b00e201b46b381a901e601bc6d0914b052e36a247bc6290156119a476c49b07ea0fc448e86af106a20cc41e87e72156201c6ae88ed0a5613442b4865f097212dc25a88f71ade2194037806d00d601846b68d610aaa248c88886d103560a749114d6f8352466c3a387c50e631cc41f34d5d923a1abc41a87e707ea01ac6e283f109361274476852b09a2357425a88f69abb0fd403581571aba35bc84e8d7902ba363a6bcc1a909ee03cc940919b1af21cfc28987cb1bc64e7e1ca8402a29b06bc8a6539d819a00848608178a72720f4403939290bb0184178829d10ba45ca9cdc83527331e3c1724d479a663524698817f1a8d34ce6998d35030235c2699c18302fa34ca430c06b010602244308d3b089636fa9cbd3891b794e560358dc4a72714ac2b44e6f802600147374d6f80da01ac6b74d8f80d6363a9c8c03d00ee0f1c3db8716a5f3186c97c538d80e24e349c7c3f507ee3b029c6c07100d635566ab83f11aa94e2e29186d4a713)) (q (ReplayFast.packedGroup 6 0x1b477080f300de3d9401c80cf017e1ca47c281b5053a0bc43ae87450f4a0d041b183b08e53033c05f807106e20ec67b591e900de01c47b281f5052e020c0308025002e09643bc91e5233e1bf439491f710623d6c21183b11f32494c7c54213844e01c4112806f1eca361c89c82910e2a1dd41098e2523d63daa109c2271b0e0894038821302f601bc7b291390e3a1e2c148824d017e005c8fd80ac842701c40368ee101e601bc7b291390e2e1d9439d87230072018408f82131f2a1cb47c583b31d2e3daa396c071004a005c1e8842308a6025c712421380de01c47b2824d004a005c24a83f71f1a3e646b783d51eb6163c0f7821304c63daa112c2271b0e01c4037806d26ca08943968cd1016e06a47798f1f1dfa0fdc75091391e2e1c7c3f08025002e0f4421184a299a3361c113807100de01b466890091e3e410c66ac0f31a2d33466c38227007201c403783f71d42076c3af919f00ea3ac46689139200235bc8054cd180e240fc6b790448e5b3b3466a8ea11b0e0fdc7088225044e018466881a90e5a0dc40ed875f22ea212417683228e5b089c6c3822519aa0fdc7088ceb19a203cc9c1872c99d701c40378025002e33ac8008e3920153346038806d004a005c6688f171e4638e69bd83968e5b00e403881a923a61cb4178824b20f2420c6b78fc899ab08949b28d8719aa089a708c22526ca361c1138ed519ab01c4037900919aa0a5c8154cd580da01c478f806f201200e400b8023198647dc7e9821904c209ec73292712055330e0799200844b4d946c38227017e01c4037801702f6060c11290091cca02b41308cc3238a3f4c81591f703de0a5c8f94cc380e201bc80490431db644e438a877523b240aa112c227030605ec6c38071017e01bc0368061002e0fdc1128cd11e0a3bcc7088f171e4602bc0568459089609841cb8f1d1dfa3b6c044846b2272093438a871d10121e2c0e982b8844b00840bd80cd044e361c1fb8cd502f2060c03880bf00de005c07981a9044a3fcc71c9001201602bc225807100de401c044876f19d60e5c7f38fe1051e490a112c22701e603340bd80211b0e0fdc66a8179030601c41128e511cb6399c661876f072e392468bd20122711dbe01280170a6e0f42112c0cd004205e49b28d8700d6089c08780bf00da005c05780ad0c5208940b085370ede41c46a4476f80e2345c6a442258ede3b6c05f8017015e0334010817907ee01c4225851321161594237886304491dbe76d80711e721dbc1124f39810e02248144edb80e20a4414b9016844b02fc00b80ad04c206a4079803900e2018440491e122de1c548c780752272089412c901699ab05f40bd8071017e01bc0368061002e335442e8f391e863b6c7a780af03521164225845b1eaa3524044846b1e7e44e414891369dab3a8443a4ecd844e043c036806b02c13b268ed91389d7b03cc0954eb1a44601c47d5824b1f7536a606780bf1a8a0b126c3c06b00e201b46b382271b7a05746c381a901e6466c8ba875f26ca376475081db02f6060c6d48d3e9d43159442d4da980d601c405f8017015a09846d4806b00e201b46b381a901e6466c39f918f00de368414b91d89d3b060c04b4e97810e07d437d4d05807e025a3b7c49b12090f7e0c18d04844f034405f84af07be089c038806b0ede36f46dd83f11b813a4e038806b1b0b36146c583f11b0d3a16038806b1bba37541f88de88edf0f7c11381570edd39e61f88da49ceb350c1f88d3c9ae736c41f88db49ab301b40358d651aaf0fc46b5476f80d64e346ad43dfa6ca1dbc1fb83df00e241840ab8eca996f0bc4420480584d602623b7c3df044e01c482a81571d811c1641d86ae87bf0fd411380d1017e01c41ef84af1cf50f7e11383f307ea055c9b28ec485df15344008746844f009400b83d105de055c1134397910a3522113c397100a1dbc23c82ef20e201bc0368705196e4d9473c8ea1036e089c70484590896116c7688d491d620224030933c844f41c49b2842307be3ac444282271a934de46a2c37d0d95089e0378ea100da39e421180cd00c2008429d853702ba05e474782271d090f7e01b806f1d42018400b8023049a0a441ef904f1d2e09842d2821c996f034405f8ed48e0b01ac7e74397900a1dbc23c82ef00d60fd41cb85651a910e5e0358cb7072e01b46a281b7084601843824d4982ba3522382c705094532de04180891a62112c6ac476f85de20140389365196e3b2c3b7856502ba3a2a3b7c07100d6355c7668ebd00da39d40db846f00de3a74030876f1ae646248cf85e90b4a417a3b7c07100d6355c7668ebd08de01b473a806f1d3a009400b8feb1d161dbc1e985a510c63a4c1258fca8edf01c40368e7500d6355c75e81b700de3a7403084230ede38142258ec925461c546b7905fa3ee3a4a3b7c07100da39d475e81b700c2020c3b74feb89ee01c475e806d1cea06dc23780610e6602fc0388017010602240428e051d923a040c7844b015d3af603780711d3a0a4414e8ead1d7a3f061b893789ae703440388083011238149a08ec8996f055c177470f8e1e1aba659c07100da19fc33c84f491e71e5c17542efa6ca01ac402806f00da01846b9847905de3ae46e08f091fee06dc8398d6f02a23f147bf803b049601d438a87bb22d204b4095800900223fac1f342ef900a35cc479806b07ea) (q (ReplayFast.packedGroup 6 0x362c6bf8d3508da363c17f81b7035e36346b88513034605e217fc03f00d601bc6be829100c2413c1358d6f1af509ee08f844b08460bcc05d822701e6084c037806b05fe350c69b8d3908da09ea1ccc51302f10bfe0d4822701e60bfa179c44105e50bfe0c191931a090a0633a867109e909fe079827b835209fa116c1a92295047e9b28213017601ac13d8d73027a057474981a9044e03cc08f8e75045a0a0475092ea85030e64148815d1d2603cc140875d05e21d143d28e40850301ac6e88047071a3a140ae8e9303520e640798dcf05fe0dcc2f485e70afa34640358cbb019a02fc010801702f605f405680af236a35dc140853702f10bfe0d480f300d6018442f82ff1b5a3a5c8f0422d80d602ec13d82131ae63a1409e815d1d260d8c1b2822d08da0bfc6e7422d80d602ec13d82131ae604f4113815d1d260e6414881a910ca4df208fc21301760e64035827b1ae60a4409e815d1d2606a4742822701e60184041803f030647440ed81d91d420d8c1b28dd11b9e0e3417f8809045a1ce41dc811e85ff01ac65d80cf019a11ec23c8deb1bce4a4c8bd85bf0b720bfc26d868484f702ec09e815d0426089c03593651d263a140d48885203e4de4788826106c609ec73a803f07bb060c3c1439980de01ac73c8d9e85e7034405f84a881774d9405d422f8106022471d40bb84260fd41f98227007204f40ae806f05e608bc37d80bb0732404c8028cc300ea0e5c6b78fae87330fcc1fa82f319aa0e641ee8cc323ee1ca21eec3f5007203cc9b88f32873333541f983f505e602fc1cc909522fe411c13d8da887330fcc1fa82f301e635bc1cb8d17208102ee1f983f5073202ec72f8d6f1ce102ee0c18039002e008c75e873f0e4602ec04a439987ea00e4079806f0732218480983dd1fb50e661fa806f1c7a0e64719486187e60fd4179803901e6218479983971f5d21861f983f505e600e407983dd198644e4394c3971f791bee1f983f505e600e4079807100de3e347b48fa50df638a46b783dd1ebd1bee37d8d6f1ebd1bee0378f69007201840f7872908b6112c6a48f9d1eee02241ca91fd22710f760f7824b010647dc38a916922b21bdc8cd83dd016a08d2117c227042604f41fa83f300720574079807100de01840128017045e3e347b48fa510b635bc1e88e291ebe111c04191f703de4b247ce422f84260fd411380f3045e216c0958025002e0f44211803900de1cfc87887230e363a7403a8e3d1ce2092c6b78e32845f148410983f507e6089c0668021045e14ec29b81791ea64a040be887f10da1abc25a93668dcf1f9c268422f84260fcc1fa806f200a06a42908227007203cc0688061004a1b9c29c84192122022423983950256452c39f87470df61f1411783e68dcf04f410983f307ea01bc80281a9044e02fc0308017015e397c041818310ea21fc357883d100e159c23c8d5d267a41f47e0904085e741c468d427f8522452a09ec213044e01b40358017004609fc6b180f326ca37041f8846d272a36ec17981b70dce36bc09e803f008a34ec4918d92827b2304211886100d609fc113806d1ac603cc9b28dc1042611b41f88dbb05e606dc3738daf11121cfc3918ecd272a01bc6ce8cb5019e02fc0308fd11ade364c0f786fb072a36fc223844b027a34ec8f48098918301ac13f93651b82084c1f887291b75218613f806b04264d946e083f11b76218421187288dcf01ac0368d6300de367401280170522452c430831588460f42179c27f00d6084c9b28dc107e236ec9ca806f1b3a01c40368dc311da242c17988c1062a0cc4429890f0dd21b9c6e3831b0b661a042ef890085e7242c0358dc300da358c0378d9d00e20bc41798db910a61aa448788350dd21b9c4058dc70b66240447f85de911309fc035821326ca37041f88dbb272a089c0368d6301e601bc6ce80710eba36e41b68dc311da242c429890f0dd21b9c6e385b31202177c34088ff0636203c460883b05e61aa2116c03f010603cc0d48e9d0e4a1c848ba86fd101208b409448838352464c74e485b804a005c22c83d084ff084c1fa807100de09fc9b28e7b1fee41cc8fb885a8ecb1104254427f84260fd4113803901a202fc038806f00da018438b827f1d4a3fec786907301e612a4220906d072a3a5c811427f8e2a45a438b821307ea089c037806d04fe1d949b28f091fee03cc3ae90511106089c10983f520e21c8c01c8025002e0f442118449088e112c72a809702f643841bc86ca9107089c10983f500da3c24079806f1fee1c5401c906901120e5437b885b9ade3f123b2d365044e01b438a916904260fd47bf8f090e5b06a41bac0f323350db60db919a84ff084c1f983f526ca4162109c0d1017e01c46c3827f04264e2470d421380e209fc832827f044e01b40388f0501e6084c83181b72336361c13f807100de3fcc878871b1af1084e13f8071042601b4782936520c201bc7f9853d10b6242c396836d06620bc418a88c086db01c481a81d1209a0dd4463836d23861aba396cd8700e209fc9b290610a7a216c0378d4b1fe51ca6012801707a10ec6135809484ff05741094225a11a0fdc84d42139b0e089c038806f044a3dec7b282131ee60ec480f827f04f63d6c12580bf00e2034444184a9111212747ca427fa03e09fc0388cdb1a92115422c8f8b07ee3e521d8c0711c4a) (ReplayFast.packedGroup 6 0x235a79fc3371c35233600a88cc9e7b3c442d74f399de61aba799c2d105d13cae3568b949def009477b4f2983a20da2793c2af06dd3c8e3098f3c9e3b19b41724f158d320cdc3694f0182da067a77bc0d1084119661ac86589de714ec41a883d0fce201c7d14eed8de61baa6e3c6a30bbd196635086f08caf1a742be85de8bff371c32b86590bfe1fdc2834dc7908a371c3f88cd09dcb42ec79d4ee18d3a177a76fc6911e8239e276dc1c3020e05e26c7c6a9106a1e3c3f38d8e9dab080c1d785ac9d9b03ac2574ec9a7361aba3c8c79125cd3a5e3588e969d7b20d43574d53903e1c1c41a91071aa61aa2758c1191d4b075c0c54ea182320baa74ed11709ad3a5e85d8e789047058c1988823059e0ca274ac9ab02323142749d10705d5321e3178c869d0b18bc6264e7b9dd220d273cc4b52615321608c8c849ceb00cc1718e7189861a123f2c4b50fca3cea733d30b0fcb1f94268499b8232266a72fd08910693976261810c9cb715044294c8583ae4b9c3d6836e97070dbc8e186a8966332145c193011451276e4ed8b3126022b3271ed1070fe938ee00f821e9c7319c43654e3385860a2a300c5770c5e1802714c05d08cd353e6a786ac9c4b44743564e1b9f261ab270ac3cd042e16b2708c9af0232315a6f5c6870d162c3a6f1c1bb01b1377e1e684669ba301948b94dc78d6640c244ec015113936fe34890b69b73046426c92d905d5232e00a88ca9b5b075c0c24da9820204926d3c1d7178d368e4d58d9b8c2626926ccccdd1a5615946934d918c2631126c5c6b30c26362a6c7c4d31b1b19b41734d8b8ae240c26c4c6b11b0f1a443554d83a37a1aba6bfd1bb1afb1ab45694d7b8d621acc59c4d799656184c59a4d7780ba494a6b9c621206d06660d881989ae3020c99c4d6f80ce4a8243fc61310fd089624a8224900b01044024d6b8a6e4c426b1c47b254d357e152929c9ab300fc72e4d4b8a4640326a0c29904b1333e29c8cce8e8b11ac3a2472985461ca237dc1c70df534e60e383989a6f00fc74e48f78a7623da69ac613251d34ce07292569a370aac9374d19866e209a68bc1cd22f5341629c8fa099d7070474a484980ca21224c1c6f31305336e30f902c872f16f41cb4511838e144266ac5b311d933463348506999f05cc28d4cc38d060cb265dc67d064d32d6107827693f707dc11f4983869e4cea4acc2a304892526016801b043d249e34f9182924707dc121490f801a0f82485c419029924162bf861f0b55240693c860891ff013c8d4474184c61d02476ce6f26b1231e24881cd0dd21582460c1f5265922262aa8f9e910b016409248658a4a2192441d06d20ee17dc811487f87824a3a43ac86d19321864610486d8c2a184c60c48658a6614c44c1422587ea08922ecc6a50afa1762431c0e5059521861e083bd13f5217e06d8d4090b71a141cf876f8b1200ca13dc69104f51d161c7842508051ce62e0934a8e53170c12246fb8912144c2b0464d8c9a1bec49e820d12911bee104820b12b119364938935041e24a2325c6a30bb1116e0e4836088ab192c06b864c888f07943798384872f19e4339867f224e0a8c1204227a3ce05aa109d18507c104f630c859280c30b4438940178b664d4200ac06d00d6005409e8213002e01840ae8d5e80c3034405f84af07ea01b40ae8ee4802f01b400a813d0426089c037874500720fcc1fa8739002e108c030844726ca3bdc7958e15072e3a747648f00888f1ce436486c30a6e4e749b2842300de01b437d8ef71e56385476f84471ade020c74e80f51e4e1ca47764061802e018442d84550df5018606880bf095e108c1f9873907ea01b406880cd00de018437d8ef708b6112c6a486cb1e4e3c040448473072a0a4489c87150f66202420181ab035a13dc78a8f290dc2158200bc0d1017e009400b84a907a21bea3aec53b03451d16035801500da4d946b58ea112090ec60c183b08e7301b48388cce8df701b46ac83f307ea3c6a13fc27f0d5d1b9e1f88de68b73063c05743df8a4a12d4268427f906a149425a86e684f742b4368411f807e0f7a05dc1ef23c5005611380f3027a084c037806b004a005c0ae80bb023e41c413d827f002a020c048803f0b721bec36486c30ede0f446b7939d084614ec6998ed5012e35f46c48d7b0e531c841ca86f68df7089c109813d017609ec08f827f002a024424a8025002e0f447e884628b7301ac6c78de308520bca00ac213044e04f405d811f04f609fc236907100de01ac00a8da31a6e369c044885b0b720e5c6cd45b980d601bc0ae8d7d035203cc6cc914a802b084c113813d0176047c13d827f08da05740798061002a06a4750919b10c6242c8ba8d5d22961d7c14881dd08931c343574015804a005c1e884231fa211b483880f301a2033c03580611b1234d46c78089072a216c6b78d491af635fc02281ef052200548a587c50f9e06dc0da92a907ce10146c68d831b2216c42f5934284ff05740358025002e09fc9b28d8b062a0bca17fd2490ad50bce01f80f3110509fe9b2907102ba01ac6c58d4310b609fc6da83971bd109fe0358ddf08e60224037827f1b4909ee08f8025002e0f4408f9071027a111c2248d49023e112c17980bb027a0574035827b0106350c69a8ea110c509ee08f844b088e108c17980bb027a05741098227021e0334035802104f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c019510f8d1a443a7e2cfc527654ed634682e7277a1e5c883865b107e1c1c95186ad27694ef634682e725d2441c951870727771ad43598c72a7731ad43598b78a76f1abc41b8ec90cce1c1a9dac52d0a462d5a7a9cf5308c94ece379834d0ddd19ee341867b06b20c629d8c3ff23854ebe34782e10b061a129d6d3ad0c2a185c54153ad956e187461253ab9952185c55d532da65a185430b8a7ea75312745ee529f8c5e462c94f53a798e2185c54d53a5994e185c55c4a81a74a185430b8a80a74b2ad430e8c22a7474cb430a8c06a743185c531539d83ce0e1a9cdc203065a4e5616782e4a71b058c194538384120b929bec485095d4dee17186848db334145478c590db230f430b868d07f6470c61953698d1e4b9631290c0a387148c35988450fe215046a5930b02c6197c80686d49d273f3c2d64e6782c6141a3c0ce930f011b6636c91c298eb1a349b44ab38d621ad463a46d98db2399c6458c511a0a2aca3b5c68d0e0e1f8c883876b05d209dc04892e495670fec2958ab2a687043c0e8819c95674bc43468c99156631c410786b50e0e211488387f11b163cec5ca81631e570b6c1ac83289d2f0b6c1ac83269ccf0fec36c92f11916341474b46d9a3861b641ce8e6719163cac9a153738412362a795c39d0c4a112c682842126a2122c32c8c5118e2329c79584b51de54dc634a8fae9ccf1b641d783fb1a0a322c9a88c51195231c425a8e66a2e71ad48b95369903e4d963d5836ea687341420f46d98db2470e8e18c8a8317075c966818aa387314429589ab1fce329a36cd3431a0a322c36c932d26c91b6634786250a761b2c9b48c510d1e329c63891c308420ea41d585ad04063b2416782d10db219645ca51c3a22e2f14559848b0cb22e54795883523861e3c1368d8aa6d3322c9b2d3510d1a329c63886b51b054d6641b86aea68734149a18ca69d2f1a349a88c5118e23a5c6545343a686322a9a8c52b0a4630c29a1c3fb18a231c476f8ca890b700cc170885aa66309ac175532d9842187455951178de6445a988c6910d2a2e62978cc990c362aca975cd530cb6199c97452dda3764b6e85b88350cd64e6284cc6612709424e3fc8619108d379e849909907e6379a966c68d0eaa1d6488386bd0cce0b9a6d6c52f1b594b26296852318054aee107820d13814a9e54e902916f94a8e95185270a46304a951cc630a5a30228bdc54122f54a86107900aa5271a64949529d841e4a5610689c8a5270cdc36a495592aa255c2948b1292ab148c29789549aa71a1c6a94c158d0e49f45c74c0b982a148c2968c0a982b30542938c64a51f12742b35281981a149c62e5279841e26fa938c6870d5549be0eb8b82a4af1a041935253a4b226da924c10f25cd490e1048a269e7f0b6c1aa83268ac70cdc3568f3f1066158c8558826a447488c296852f130d488e6068535133d48069008af70a6a255a900c52d0a5e2542813d11f02c6409a805c68d201544fe317901f227e4a7a8fec6150c262fda8fbcb650a462d9a8f9ca850a462a1a8c1c613230547ae346881ea3cf1a345b48f8b14b126468f385230a5226428f3cc2d0a5e263a386c70d0d51478e309929526394766157902aa3a7407c89f917aa3a3186c40f4811a5e220424dcc20f041a26e24ccc5331331448e29d9122a38b14942988af4a3870fec41a883f0fe61ec479d8367236b058c806470ba3521a2c63a8b39156e32ac35a861b041e1c2a8d4c5250a56317a8c9c3bd09a12666292852b1331460e2b8820d0b2945fe02e83d4a2f718bc34b86d0a2e712d481b490385a2240a8b7c3c12111451e10590b6899b133438951398a4a14ac5894c018a4a14c42958c00a26f14942958c648f23075c3c8513582c60caa7c5c20f1f1544762998fe69f4b05e47d2832aa23708245095117869a3e8a875d2db09b1438610689caa11b007475f50838412285a838c17506ba146433d86eea0d314ac4b24f6d83a23db2831c56f0d2642da82fc2d10d3619ba565c6931595403e2d785ab079a403a82cc3312235415635890518d223eba823c5150d09411635392cca06f1a2c95d4aa7970e40a45535031841e3dae7b586aca05b083c1689196899f1aa441a880b0f1e34d426782eaa05707441b75029841e362e16882e490ff0f0430a868b108e1c1c6c587d7101a10f4133887e91e723cc35e4a7b8c2629ea80fc5770c5e17ea80bc6170c2a290a809c6750d954036198832aa01744d435e500785b60d1c1944feb9fd6186c30c8a7c9fd72aac30e8c1694f7185c30a8a7a9fcf04646c74fe180da13d24c2c9851fc2260429689909fc314bc29a8bf4930b14c4295853313093f4e02a80ae9e8b204440987970fda3f4c1744d8fa5ba363a3c8c3370f210dae3ac87b103ae0cb4193816306623d141b58091055e0a1a7e9c66d09ad3f4630a86131819306e30a861318353f3e10182e49f9308348a34fc58cfa43ea7e0c47f08353ef63ca87970fda1af433284d69f770d6435086ee9b1b363426b4faf8d1a1aaa7d5c3a3090e106a7d2c17920313e8e65d86ee9f430b6c1ab83269f3b0cb47ccc327038a05e27c5c6b30ae2184c7bbd0eb0b293dae168939a9ed302a41434f658afa1a8c3424f5f88fe12ba7adce7b0d513d561678ec89ea7108423f84669e9f03541b046d989161b6499884209e871a7c34248d7802a) (ReplayFast.packedGroup 6 0x68406e80b0989f04d485442f795021a349dd88470ff20b6c196832702c60cc46188c0917be0bdc1dc88cd096640da618c7ef1e7630ac1ff8caa985b2a043468c35187e314c5fe83ff23863a5c62d4bdb896a42c25dbc01d00620f42559c023265a2acc600868d1d7a13563f3881f0d6a199435984d509a12cc635a86b318bd2ace996865714461a346c14a7989662332511ca230a5a148c5f94a2397ea149c61649db8cbe40da466c68f2089228e1ff8ede913b1acc55947ef896a4b0a3f2c7e50c2a185c53c47e5981e187455146d997ea185461d46518d1a4eda26acc0507722f6a1bcc5551a09008e3f28b3b0fca194429d802306f222249f593e70c4a4b149b486f30d1e1b641d783cb0656227419884d48db314ec011837911124fac9f386250db11f96328853b00460de444487ef274a4eec45183af0fc9228e29d93a50d1622249dd93e50e0e441c9f38625273616b23f7c6510a76008c1bc888927d63cac31293690de61fbc1d7832b0662233426a86651661135635784d526862eda3f7d3e70db348242d646518a76008c1bc88891e5619421bcc02326d205cc9f5837907961fbc36c489d896612d47a188a32779216e6288617151d1fbe34f867f0d0215f47f086e1064d1b66011817306f23a5c1d786510db24e949dd93e50fca45cc58e47e5a7ca1a2c3839107206e45cc3368a2327062a7236cc17300464da4379862527d60de474b865106460ebc0b1869f0d1e1b642d58203043244a40fb90e70dbe12cc2ed87ef13b644e43f288828fdf472c26887ef0fda1e5c41e90a68db3008c312853b258a05cc9f58379079605bc34f868f0bce216c89c83af113a1b6242dc53b0046179c31292c502e64fac1bc83cb1d2e0ebc0b7869f0d1e216c35988cd16631a2c1d786af106a20dc3c787e707be4e9c598852b0e0d2cc650f938315292336336866105a21aa441a87e711970f7c268852b16e9216e1d788cd23521b6642d86af09664d9a328cc570cae194458646578d6a1acc61846518ca21a1c76486af27c620d4841881e8ca30b445b7437982e6189429d80231dee05cc9f5862506f216a42d7858304310de60b993eb02da14ec9b486250bce3c4410c912900620b840fb835b0dbe3d4c32b80a107da4a32011d3e9004644149f3853b0c4a4da432884bf2652147425786ab24120cac2d683792286067a355c53b0c4a029c6ef46518c4a14ec9f492c500464f9c9b493eb241216b42d583af0796179c19586a306f20674087865109661aac9d293bb18ae1a2c71646ab8a76189401193e7258a4fac90485ad079616ac2f386a30ca212cc1d792110c4a008c9f393eb241216b41e586aa8ca31a3c9bd86508d574fac312853b258a232c9de832c80474fa4312817327d6008c65985a922b60ebc3558b3b27ae2c32355c62527d205cc9f58cb3004616a48ad85ab225244cc1a48b3106620ebc35593a52776315c9f282f7096a4f6a355c62527d205cc9f58cb3004616a48ad85ab225244cc1a48b3126d20dcc19883af0d561b62598c6a30bba176c87c90ac8d571a345c98b310a561aa441a87e707be13449d386650d552cc6598845520ee484464384b518c91b6636c8c4f0d4617742ed90ad87da3782627cb93189e42b49f64c4f96e628749808c4ea7db314474286d2a7d714ec312801f014e0f347a953d79afe20d43f3935787be2c6a011c023011a32cc9ab83cb075e05bc0b985e70d46194425993d7161a44e426887ed107a1abc59d53d782e632cc04683cb0d4605bc32884b3075e4f5c9d293bb18ae4f6e9f29036a7af32cc04683cb27ae1a8c0b7865109660ebc0b9921102e64f6c35788350f1e31643468b6f05a20b949f18d892107420c54753db8d06137c18f53578c4a16b4894c21918df0b8419342f78d1a31ec6398a9d225231ba011c02307960ebc9f48347196605bc0b9808d0bce1a8c32884b305ee2c3489c84d10fda20f46bf8b3a85ef008c1e5808d0bce1a8c659816f0ca20bdc25983af02e648449dd93e5274a40da908c6af106a1f9c26891cb8a563ece2928c609c5b4f9474e44d58e1e135217bc02326d24fa41bb837906e60d1c19886d9079602342f386a3196605bc32885a511964f040f69357044618940bd921108a644ac71682f71436082454842f78d5e20cc3cc8b6f05a21a5417b4e2d9f723ecc7168d93006e472a908c53b08c6064493f93da8db31bec36c4023804632ce0b7816d02e602342c1858121da32cc9e04023a7d20d1c1a4816d02e6023429d86250b5a0864899802300623d4c05080d92422179c1f68dc6a42318949be921108b94fa637a9368a7cf1a0419653e58a5614946314bb7906a20fc3f387b109a214ac2928369176d420e30b9082a7c747cc1048a0f0a4628429f0c2b706cd4f7e63184b5187d4f766318c3f0a4a135a9edc4df02c13f860b7808d275e4d347f093c0a58b022c04780bd01964b123f2c3af07f61f9458d53d98a5613629ebc06f27ab4ef419346518d1e4ebc42d90ed00de01c406786510bbd4f4e2918c34a24703ac8914ef7817e3bda5c9c6910d2a1a4c5c94ef781a23bdc257845ca7a32ce42a08b18a79f1a1c40f53c582c64f129e6c6b50d662c62659c56119654f2e3438d82a793187457d53c78a5a148c57a53c58a7a3f129e1c08d06554f069de8033277f05bc19653bd85c2)) (q (ReplayFast.packedGroup 6 0x400e30d861315193fae35490b525c53f869ce80d89f9f0f041de8bce9f870f041de8bcc9ecf0b4438391072706289a43fc6b310fd310689b8c409dab029c3ae4c93811e484a604c53902e6103c60493bc990f321c6494c63841e318a716c20d24f130de2958523186d31ee0b1819c98c743845294c53a2ca17f243fc3ff10fd1b562a08523064e0cb419881630daa30d632f88248daf1a2c2a08523103e211442b87f10dae46d43f74c31a5e2185c3098aac8ed7083c3b54c2f8a5647da616c52b23e51e06107878104ed302609180a703413006295888897e314ac2918c2e97c714ac2918b0296ff0ef45b74b5d961a2d5e1de83de8f27362c3c992e296a31ad43598a98969b083c9c292e296971ad43598c6696931ad43598c708b6f08ac2db4b1f9e761fdc2fd4b13841e4bfa517c209145d2bbe1ff843895d30de46024a7b94f63faa467c5a900ba086200ac015119d2b9e3438d88959b13043424abf87f63cea559c7f10a051fa63fa87e907bd2a4624e8bd49503319451cc057034123ee1678fce9113148c61947e582ba3d9a159c2b324a1066e47d8c3c80471f9459d819b02e614e44448022919714b42958af28047232c0cd817300461f946f585391a0a14f46bd932d161a28e46bd8b0d0a564bca465cb230fcb008c0cd81731196401c5118d050a7a1f9464888fd0d1a4cb40b98c570a56207c42b8cad173629d6806882694ab207c42b86d0947307447e1819c94470d3419548fb8a623042465c68d033605cc29c87e511962224011819b1a0a2f1c62b852b0a7a2a0446a88fa921b0d8419548fd8d621acc65548fb995a4a4c5cd48d582e63fa2469c81f10ae1b5a465c7e5192122ee244841a8fcb066c0b9853911121f9240bc6a925d220fc08787b1205606723f2c19b1a0a14f40b985390046205c3f2852b1b1e043c0ce81d127261aba45cc6b3103d1f9640b87e5182214c482a8c92902f2bd461e87eb20aa31623f5c52d17f51f5e6c48b1e8fab49f456746d9892a14f42b345ff9b122ce226ac2ab047d12de168910e88772ad416d83290662444433082e5041228e21fec1f10dfa1de412c43c38d1a4dc46c48b8885ef3004511419b8046066c77b82f707fa4f1c21d8aff15de2c3c58e83c3166d10ee0cd802305ee0ff477b93cd1bd610ec25b8ac5278e49f225bd3c71dee4f346f584b709aa49f455f44d5896a0ee417f83df07fe1fb49638acc896f3bdc93e8ac0887b14049e285068877066c01182f707fa4f1c77b93cd1bd646f43568ac287fb2bdc5748ac7164a2c142ff8b1283370bdc011819a878712d41ff82ff8772127426884390faa1faa0cdc17b087a066c21d8c010d9a1a341e18a812776207c42386bd10061f5c3f687970db22f7c5be8c7311f623f454e8c090772127481b84d905fe159c21c84b70972046c0d683fd0aa213543fd46d995021a3435e8797108e1fe43f6817b184e12d434684d322e6044c08d83b9076a2d4446a88d314ea2fac85f90b10a8605943a684d58dfa08146c543c398021a3436c83c32746135441a86ad0d1a4ee45a4884707721fb4465865f1f5d0f0e36c86b5102e12d435a868d09aa45cc42386bd26e220d41e183b9076a1fb43fc8797117622e45a68a5509a642c485f81130a8605943a690a7040a1bf236cc6d9274630145ab89098d664dc236cc6b50db2205e3088b5d0d2a2dfa36cc6b526e22d7a2ffc3b909f71a54484443b99222cc43f28b4a833713ec57a86d917ae2a445fe849d186a288c3468657108e2ff462983ff0fae10ec0488b7105a21af43cb82ff03a2362c9da8267021e17fc0b1819a8db32bd4511865726e22dba27dcaf51446195c3468c3f24fa2d9a21ec6d9180213ec21e46358a8e1e0a27dc89d0d1a243454088470d7a21143eb87ed100e1e5c40b84fb17be2df463988fb11fa2a746048c7b07721274168903709b24c342b384390cd212dc25c811b08ea151c172820504ce1bf42fe8635231113ee34688452156211c3fc8c3109f62acc5f88ae717d513ee3468c2318562d848e186990a820b4427d85f30da1243644e890d0c224eb49d1869116fe2d765ae861d0c2a29825bfc4b50d1a0b4435488350f1e1f9c41682e507be15b476a4b5d96ba185c52b490d913a1a349b8890d1b122dfa486c68d26e245cc48683b916a6228c5a6490d9b122d8a21ec6d902f61f9421e4909a0060f7a21ecc01113a1a3442387d70fda1fe47168b8718262f8c64a890d12124f7c6318c8d185a0b441dc8699217e1c4c1ff843d27ba06cc2bd8579007e044c7a1c16522be1c02716c89d1697300434688470fda4dc45ac8b4b16ea2c5e1dc83de8db322743468a230db22bd458b8c371b0e30d258bcaf5162d377e88086a8962f1a3458b8c5317fa4ec462d4b17913a1a3458b937116da4ec45b94b178d1a36245ff4af595ea187430a8a8c95eb2fe430b8a768db3288c44e868d187e2d9c36c927c85ef3a5c17b4a79a17632ca17bc2f700462c346ef8deb14f12b9e1ff8e7894f3471477b93cd05b6211c40f87f9106a2b9c53c8b1c95cf38b40b1832c94f3471457a8ae70772448481b8a79162d3bde80b93c9149938b63f78f3b16020ffc59c4ddfa38a2bdc5748b130fca2ace1dc917285ef008c5598e9705ed32ce25a8824985b304c9ef8c632162323217bcc2d25460bdc6484c65833a) (q (ReplayFast.packedGroup 6 0x2e643b58b788edf133416d82e908760754988853f0faa008c618876e8fab14ac5b6902d15191dbe34190110a7a05cc16d93110faa2adc3b786a88fab1a241078f6b1b122e6229fc4cd05b610ec17481d526220b3c344817b115e22ac59c8a4d161635ec30d852b0a7e2c649e884b51afe20d441987e70fe620b484490ab09a61fbc2b98575078a447c07a856383623d0a29fc4cd05d22c2c295843b03aa0b6c526861b115a22c434181730a7214746048afb205635fa174c1d50a7e0ba421d84cd05b60b3c3ea8c2d0ac61fda3eac6130d661a241078f6b185e4bfa29fc1d505d210ec26682db059e293c2b886b30d1214fc348887f13aa274c25a882d21b914fe569869510fe2782174c539099a49d41bc853f08761f540b985390c261acc16d82cf03ca067408782e91c4a1fde2b8861314ce1a4492942e982e614e4341851d05b60b3c344820f1ed60ba43cb86bd0a5614b445e8c0916a91f560b984cd1a0a14f41bc843b05b61f545298a3f0faf1dbc35647d5899a0de421d82db0faa2b4c348887f13991f5621d8695102d1dbe41990ab201a447a2b1c613121114fe26687d50876184c35982db03aa14fc3b785630a4641448548a928ac7158c54f476f8a7e075426687d50876184c35982db059e1a2410790170ac630dc562453f899a1f545f181d508760b6c30986b30d12361c359853e8a0b17ec3fb85048e1742642ca45ff8d461a142c3c5870edd133e198938d0a0513362ff84cd099e2a8c107861b08760754647869125b9133e26685ff0876075430986d70e16184c2b8869124b24aec50884cf20a91c2e3448aa91882400a334c69510fd17fe59184cd8bfe1c2c21d80230fae1334618876b0a821a4429186a9111219a492c89c48ed7148c344876a921b222435448fd896a222641a88330fe642ac813850290ff15c43099146902f15c4309914713b917fe385852308761a243eb8a4d0c3607542ff47d78c261c2c21d8689099a148c6c447058e0a16523b5c61b1b111c4e2958a0e8e1710ec0ea84cd0dae1c4c385861b0d221a246c493510a5615c492c8a0e8e271a245238be30c361f5a2b1c5630e172a6454286130a5641522b1cac50a56158a36ac6131fd5158e2918c2f0ac62eb2266c43b03aa1b5c44e84cd0e16184c854453f8d0e184c40f88351afa4dc48228a66899b30dc3438a9318aa3e2c588443b9112324455c8c5703aa10ec167852b0a7e1a2447e8b13167510ee21d8c570a5614fc34481d511fa1b5c38984cd18e6150440f884510ae1fc43f78163200e0ca45cb8331104d13368ad85710a7e1c4c295868911fa2cec10786bd108a1f8c3cb87f1101e1b545be82d10d32133417447138a561a2447e8b3f041e1af43cb8d8b22b62e7a36bc173065910ee62b852b0a7e1a240ea88fd102e10ec55e8a71153a150440f884510ae1fc468c87ef14ca058c7f4443b902e075462b852b0a7e1a2447e86bd0f2e10ec16782db121a420c2958b610d1221143f887ef02c612d435e87970ae221fc389853b23861b5c34c85f70ed62b42486cb3f20522e7a21dc53f0d12075447e8c570a5621143f886bd0f2e207c42b8817121a32ac59b8c73205215043f78b9702c610ea486cc570a7e075440b8cad0d1223f429588450fc6203c3f8832d02c61fbc58e820f1a6a0ef45ef487f96c221fc57f481782e60cb43eac53902e6075434182db2022147493a85530aae243406780c31812106c00f8c65016205440cf453f8c36184c55a43938a5615043f791b7104d07563ea802303aa2a9c61c8b2106f231741c98e9717010e4e0118c7d0d661a1c55086170a4a3d9a0eacaa70faa008c0ea8a2302c605cc5a583931d2e30c45f886870d3e4ecc29e853f0d2a29e45bb453f97e23d047d78b148727008c3ea81d5144605cc5f88b4b154e1a1c6218a890c2e2c1c38391071d2e2cc45b441d5954e1f540118fb30a5607545258c3115561acc9b88e9714bd075655380230faa3ecc5df83791696360c59489111226319c0ea8e971715075625a852b1b1e044c08d86870d2a1ab4168927d120620d441f8a7b0f1e1f9c3f987b10a76362c1ef826d040a0e4c1b78367102e1bf40ea833302c6462429f8cb29b072d2c29586870c2e360a5dfc52b15b62efc359861726e23a5c5a14fb39f660de45f84fb3960e3ecc74b8b689f671a1c62186b31512185c38391071663446c6c54aa78faa22260118c9e8fab2a9c44483790faa2cc43448fb31546292454a86130ae2149425a8e9714ba1a540304fb38faa2a9c44483791f662c8c822c6890c36400a5a8c72b093d2a9e3ea8c3c91130de43ea8b31187e4f946468b250c261a2438391071d2e2a9a3eac3790046222482287d516a230c4854c52b0d12360a853c4b512051f5644490450a561a2430d900306f24f3474b861b0a561a243ea4ac58c361a2480193cd24fa2b12822c8890a560de434493bb208a294455a86130e0e441c74b90a714c941161bc93bb111214ac344861b0e0e441c74b9044a14f4a546c55083966e40a45cb5045967640a45cd4b618c361a2458e90e9254d2bfe57f902916c11ece3d987208e0b203c382502ba2de20d27a0cf4119652b0e2ae86ea91130de40118a8f1112195c74b8ac2a007083c9db4ac3a00640ac56191e716d940ae3448707220e40a458649038d2a240a80bc52325fd) (ReplayFast.packedGroup 6 0x362607a81a702cd361e0838d389b0706dc0944d7f9a6e398c4244d7d81ce120a6bac57f0c1135ae2c28c649acb14ac6c74185a5ce44240c24d5d8a5a207a69ac173065132e61fd8606995704649734c9d87e6425264dc4bf0aaa13d2644d2bd0d5131ce92b8c658c4618221d8c03f0761266623693608feb02ac3fa45f98c2617e23b5c5390ed526464cc899098ab18a470a4c538c264c72620c6211ad5064e29c819295ff189c57f40618d1a0182097c065025d30de0338d5c985f069c88a4c1583563872230c0651f2d117e23086c908bd2f8e1fb803d00ed00163b6871b00ea001411a4bdfa6c20fd4878812b0022000c6ba4bbf810a45325d6c04f223109c65d6826f8d6e09bc1389364975b207c38387ab220e4cc41b74b9f8d1247425cbc2c3058203625bec5270e0d2de602d83d096ef0754195810902f12dd67c986a896c30a9c94d4b3986a60d4406c4b3783ae14bc2b44b31994e18546134b298a82209a58ec09f1c652c66045808f08c92c56046808f0a39235e27588d69627023406380c920324f0a585d1570e2d174e2e9868495ff160c10a85aa95f705c409081a095a700cc0b7832a959b0cdc3864ac58d4e2b323f4c7e91cf12af63518e70887310e461f852d17f910e6295853118250bfe24e852b05fe10e4332912e94f7023c53d4ab5839a0ca2559c52b0ad52aae2758aa6832705c40c94aa7897e4c82551d2770a352a7e1538608953b01742d44a9980863bfa467c68103f2233a54bc02d1dd529ee1ce803294f317dc12d4a718752106218fc68d1bd50c5e18b814b063d299e154824094cb12341f742f98d320be2526c40f08b9292e6da904107e6410a517c6a509d61a1244cc8991b264dbc7d44a2584120adc13949d3986e31024e2ca1d07be289246bc6a71ce113ae16e89c489bf13ac26f86849133235c44c49c585be00ca241c483095124761558240921b019c99e49098a5a12742b548d7849e09246ce48d5849a3fea45ec6a709860b7c34248b18a7a09ea457c6a7224922b605592ee91333f949b78dae820b040c0828684912f05440d047f58a7632e21d6c4c107591fae11590fe8337066c29587ea8bf728b41158c888727027c0cf4193898e1462012c57f0c46182444b802502e614e47cf832b055a1ba40e69018804b15fc31186090c1a122c45e8419073a16a4457868f0afe188c304860d091622f420c83a9073a16a445885ad0406009444c90d1112e023c1fd88d511ae190c2df8c770d0a0b3c65681930bf60cac0b1839318ae3cec97e87f487272b4456f8b0f164a0cdc1c941938326036419581331159235e329926b0186064c19548d5912e1a3c3118776917b225c2bf86230c1a023c30480ab0a763854984841105120a9c10a82cb017e03a4019816f033d22662bf86230c121834245868f08320ea444c88b185b63a5c8e0926b064d22b672584f49133188c2bf860d0c12122c20c839d0b5a225c2d482030752009486883fb113222b4457c63f0bcd1b963728684915b18b42fd832706560b3c0b188ad115e3b2459e48afa37609ec2a088350fe63cec61e48ad96f62ee463c83371051226644b857f0c461824306848b011e1a3c44c86f50d96064c196867d1159226632380d906ba2262456c68f0dea1b2c0c9832b055a392c22d84f4832705b40c980d9054e0a1a44bc57f0c461824306808f10fe225c0b985391f3e0cac72588ad1239225e44b857f0c461834304848b10fe023c20c8025073a22ac2d4832b02da036432185e6912f1a3c2bf86230c1a1824245887f112e19f404780ab0a7638549848411051243dc9de90d326da16942578466915b21fc316868f02e614e47cf832b21ee14f4725827b11ad22ae1a48f18913305b41954897811e0cb4193816d02e60d2406c802508324da41bb930890ff027c1618286902f496450c443b896a149421d47f78d46176a3ebcf1b1aca0fd478b47d58d221a545ce476f841e4b723b5c1730a3917ee06180c106c117e62b885fa8be70a941b045638d621acc62a453f866e0d9a266c72b094510ee559884487871f2c3ed42e986ba05b419441d586b60c9a011c2e903aa008c63f41d585d2008c1e181d50a56310a0eac02305d20f0c64d81d518863274348843b17160b6c46a8c67096a133221dc02305d20f0c64d8aab165228bc7b543c3878614ac174802318890f0e01183c318620b6c167843b05d2075429f85f90d66158c3b58541096a17ca2fcc02305d210ec0ea83c305b614fc682853d0d221aa40b988332156403488845f38d221a1c35986a91dbe20d44198819105a42ac2fc85f318a51dae583937116d1158e3598a970c2e2ddc9b88b148a7f1acc558861718290f0e1e182e900461b5c5f843c383aa10ec17480230dae0f0c30b8a8915622a5c25a8691099b150448643c38d661a1c6c38687165e2ac49db820914690ba61748c8b0876075417484cd05b614fc2b185710d661a243b5820f07863dac5b3852516e91dae5438a5d214e2a522b1c53f0876075417484cd05b61a0c0b990110a7a158c1078f6b1709158e52e87d715510f0e30986b3078514fe59182e9899a0b6c21d82e903aa4c44344817b0a7e1f543b7889d0ed62a6455b8899112e2a3453084b50a82240c35485730aea20d441987e70fe642ac1ef84d30fde447c1e281130ac51dae44e861b2542)))) (q (q (ReplayFast.packedGroup 6 0x11b42378e052622382a77ac08703520a5c1258cef1f963bd4176846f08e237fc7008e0b1c1e0dc468b50b1851e098c12c4141836e06b46f88df5028242c469850d588de43529e3cdff22c237da9e2c00f04694eee2e491a107dd4ede03580e501b14ed6043829923114ec614b8dfaa75b092c6ff83091bf147261cf91c8a74701bc65f901700ea37dc01a81f7007a00cc1cf8e02a1634e6c6fe824f007601ec38e878b0e2a1eec7e08e0f0916364c7034fc19bfa093c14a82bb0e53098c6fd423b81c60bf4698939b049e00ec03d4159847607f40fb8283064e05640fb82890c4618a436481fd065a0a0c11d823d006200b403781a302f21ca470480ed1f8233cc82a472983ee0a24313862904c237ec2d881ed08da1ca4707829b27460fc48588e028e5307dc141823d0e5238329d3c3711bfd4e8e12c933d0ef107fe65f81ff03fa4c729cec37b1bfd4e6e1fa815b1a6120869b78df903ee20848c287ff08f601a49c985b1255637ec15492ad1c0206d46f8824327330c246ff539387ea11ec1f25363a6c64362846d08d21b14e364fd8df6a70b0c0c6ff522f810e48ba9bdc4e51be10926124824d1bee34c49b781951c114dbe66a936d9a624d9e0af8dfe99ab0a7c12683f519a94d9628990f8a6c311ec23e93559c0a4d462708e0aa057021c6fd47c9a2fa34c222dc46d08b620843e491850fb20f8c250838d084640ac701445b8912023c03781a5052a11b431e86cd0df637cc0d881a7035e38046fa8df105520c4406c81e908b540ae81585131be606bc9a7d3371be14d0e1278df6a67b46141f25337829637fa998cdf30366139470553218b660e3423d83e6a5a716fc96947ada7c21eb49c14e7d8c3618645414e179c2e39f298ec4e709ba1a12988c4ed09e2449a986c6ad171d2b7e5d9897302322b7a980c53b08b93b469808ed1085a3822980c435084a381a97fc72525fb45d439652558d1e495297bc01f07dd4bd60799198a5e7014c09252f180b60492913c1af244d4bb639584a0a5c74ac414452dd8646344296dd14b08c24b1e00883e0a58b3f1c7fd824b1b894b0e19681c5064d4af6295852f125d27d62b08aa301b1273e4e789b913e909de30e8276a44303e49104dd587ea0fc46ea52bb8a623eba870c11921c14ade04591be9547032c063808f011a2a8a953c08b0d820a22951c6231bad4a8631490c0a52b024c21f4de19bc2182a949c47325ed4a4639291851b254a2e31292c49c5f02347f44e219c5e394242ec85d1c4149f606580c9011e4bb293cc17f03b549ae0469354a01f18948074e7b841a39ec8dd525387b204e423152438c4a16a291fc6b30c2a14d440f5213854a0cb40e280d8a4231aec85649938a5e14ac4c9520f8afe00bc1718c65029a0cb42458177083147de047814ca3eb065c14480df015d479e297881ea3a30f0462951b7997a46dc69351cb89ca05828e2c2ad0c11470e245926aa26f0fd41fb9136a37b10343035137a26e348a8dbc3f51a4546a640593990cd6165a590c6190e1529264eb8b2104162922550d2bb24862a828bbc66b05c919360c1864ca2e71a3c2f4516582e6401a7f0cb971fc1453691f8d92a28f1114070847f095542ee30d90baa26f347402e910ea25f07bc148823497a32f4408c89788f6b1eec3da512988a63ada892c56f25a125fe08c897ea23f19dc94549a39346046461f511580a24772887c68f23b9141630a83ff0a4e1412884c5e90fed1a6e2c286088b6f1a6c2db51058b0a440631f8608a1c314cc88750dd8bbe136c85f830d0d0942fe1549336a177083c38550b5a1123f8a20fc5eb07fe107c84850b1803a4a42856c20d0e15260e31f8982a14f189c2d548d791ae00ca5b0c49116c1333e2098cce9fdb1a7c2af86ee956b071c55a4db78d3a18fc2ed4d979fda36dc6cb4fed9fda09341258fbe9fdb3ec41278feca133018c1479250a033405c12790188edf1a4430d876e9adb15046b6438f871e10149a783c694fb10b41338a7ca08f411c1964f2d8c460cac1938681021234e43064e17a1323cb470b45af8c4a16ba84cc1831c2d335623d8cd4a12b06ac39b508388aa193c24886ee9e5f3f1c81d82491ff530d62a090ab0fe230d43684e818de62ce43774e238d1614cc40f4e199c3206040be8e229c3338640c18f2e9c433814745817f1d01385e710817d1c2d3cb60c08f2c939328cc4ef820f13912cb6104820b165928fe51f8ac90412297a51fc20d041628fa82ad2f501b1405e01d9016a0a300ec03b4005849a0012822c03701293a9e8738ea6a08703e40b350418c861822816c4890a264cfa815c489267d409e27b8178a03347d415c5017849e01d2806c03700ed400e1fd8516808305fc02080969fd7013c10f82190c4e16a27d9c0e7095e49fc253847f08c93e5e07291c68443003400982209f270a9c90f90d291770e7445d4f8b88fa11c42b34d758c3e35d217dc06500ce0bea76ec4131db93d9e15582449e87146428e848911560caa385cf430cba1c2a7a1d2db0d51240e34689029e831a2495b865d0cb63dda78dc6930c5e1b4278cc67f0a3214741d588ba9e2f122420c4d73897e35ca77fc05d14f53bae2d990649dbf0a444764e33946e389630a8a0c984718646114e1d8376023407591769c2b018c9074deb8b92432a6dac1b706e9364e239839507c1) (ReplayFast.packedGroup 6 0x9042e685d290ab4ec46fc4851835a4352427c47108f611dc7048e051c0e023c42143438d9a37d40d482ed017a37f4155800900e603bc6ff83031c024fdc1b283431c1a1e842e1919f0f7f4aac9fd47b9836a467c03293b51bf51d060da873d27ae0e5e65f807707ea3814706839726391cf60da80650002001c001803b025237dc3a3917525621f142d888391c0a175470784710542462228fc0671bf6021c38a88091bfe118670081b5074b052c6f8432f89ee153212ec2a7235d08a611481b9035a38046fa93a70e7908a61fa847b00d20a6c043925110121cdc87887150f8a08a412e85b31bf24ac44ac8df705da00ec03d93f11be24b1c6c1425d810e0a6c23d80690f7d08a603487370f8a48520e5c3f1230d04de15182c904c2122409b8e0724321ef48c78dfb053617dc12e41c99bf607b40dfc29b14f104de2d881371bf20a8c16492e30c4e178a09bc5b108da01a400485b31c1e1244153864f21a61d242f586cd1c0204dc06c8dfb011a07d40cc8df2826f0a740368df1036a0bc49bc836306861e843d1917527da4942066c46107c100269b680cd241a38240e58e05001237e406a83f71c06383486584e10b6217042748e0b1c1e37c40ff829f215e2efc70081c51be503369068e09019a11bc70581cb025b138470240cda41a38240d281371bea033470081c9038a07346f8920b1c16466c3a387e110a9033606681cb1c0a04b40048df9037b0a7485741bb8b82179a09bc0091bf206940de81bb037e37c46f9920b1c02021414e922a819b16c40668d3102b637d40e58e05241a38240048df901aa0fbc1ec839b074a381c22f8089250e04cc6f88c371c0207140e68df30a3e382c27e8bca819b16c40e58e05241a38240048df900ce069406a80cd07de0f641c5839b1c0e380c0449287007a46243dc83c71c1a163c2f440cd801237e414e82310452380409b80cc839700246fc832f1be20724700829d034a070c6f98085241a38240de8df50396382c033884f1a620fd423692510ffa46248c2856501aa034c3a0854e909f0cbc0a48df08f0b0fc46ca474187ca358c36685b10ca6383a197d20d1c120cbc6fa846d17be4db2197d20d1c1211b40048df9037606fc6f9884f1c0107fe23c81ff1c090c3e878812a83ff11f423a8e0f1c0e0e8c39c4137a28a01f2096c4e91be103360e481c527fa37c2004c009019a34c49cc919c819b033400481bd1bea0724700812d0182034c03a87150e3a1dd43c58137047e07b40fb8dfb1bee1d046a092051bf904de9cc8008819b002406980cd018e32fc01d803d1bee380c0fb8241047e1a9418781372391002600481ff20fe38120ffd19d065e034c0ff824124ba1a942e78dfd1bfe383c14a815b1bea0bb409681a5197e0c0c1808e010d0a0d9442887850f3e0d0c36784ed1c1541fe8ce82ed02b637d41978e0f1be25004828d3851c013f2e0ff85c9048100266f88d3100123f2a197d3d126ce0cbc0048df09f9737d40df8e010382382c0dd8df3065e4f44707847d054241fa197cdf5037e06ec0fe832e801334c409680091c1e4f440fb8df71bf600ec03a87150e3a45a43c58fcb1c021d04a014fcb834a4142004cd3126c2002401d93ff1bed00260968fcb034a45ac03a8009256545ae031812d034a3f2c8b591631be60a840e28e00a33b034c11f80c1233904b69b3812ca0a3466c0e2920a8e6b11ec707412d834a034c698812d255609041228df7281237ec176824f275a383c043829b1bfa37c46ff940b06060c748288e091bea4f240dd920b233104b67068d3100c606942d885c30b92383c702847b025a37c40e481c3039638046f98e0b05421b3c0428734825b38342e18e0f0b92381423d812d1a620304069823f03ee37dc1278dfd0596502e6988dff049e37f41bd837120a237d2096ce051c1e16c40d282ed025a1d1c3e283e7001a00448cc829b1bf54f4606993d1048150266fb824f28073834a018dfca80b13a47024fcb85da37ec14d808701a608fc0fb8df7003a091406090d91a623f2c706847b0b923812828ce0d1a6238040d280d50182034c031940505da27ec1228df71bf617242e18e051c1e11ec9da919f20a20fd4a03c4af1c1150167068d311c02034c65f93ff1bee093c6fe94031c1e0a84a008e050b9209046fd9311010e382c23e8dd0a807035406080d30b8605a4093864ea8030a8423d902b1ba14ffe7068d3101a607dc9a492ab1c0a16c42e18e0f08f636ac8ea8e02a7fb3c4c6f953fba02e37da83fc0f9010a0694069907ea7f30bb411f4ef58536383c1478dfd27a23bd29fbc293054237f470780ed090a48da90ac5b124294fd62448e0aa7e71f04878812ca4bb0394151925d1bfd473e0fb91cea7e30a8c9588245275a37da9f7c2ab091e193a9f6c009025142be0da806505e2002c8c491992346003c11c400b8012002c857535b85524dbc6fc47c9810e07d405d935b1bee09343e453e79c1e030c238847d1c124f8e86f8e0aa7bf46cc3d282ed1c814f760d481ab27b737c41888e00a7a3170c70642bb851e098c15d4ef581ca34c40748df501da38240618ef51bf24f449e48240a7af45148f853d181ca34c40768e0901d237d477a8df901864f5c70293d104814f5e0748df501ca34c40768bdf1c114f460728d3101da38240748df51dea07fc6fc53c9997e)) (q (ReplayFast.packedGroup 6 0xa8c04d402781da0972010cdf51a6200840138dfd029e01c470284731c0e02e40378df91bfe033c05f8469197e0bc46778df7059209f46a4844309590086110800900420a9c9254221801600a400c802b011e381c70684731c0a17049a6402780de01c46fc8e05196e11cc7008e070dd21bec11040219bea34c46fe802108d2002406c80271bf20b7c1a0834305da37d46988021016e11a40048561049213dc9058df3044e47c21a0ce0106ca34c401080b913f637dc3949018849332fc12442df9bea34c40138df9004232fc374822104931bec70384731c0a17549888240804f00844208cb71bfe0bb47008d1706e6009c110d20b1be602dc46384f7044e04aa013c6e908d2002406c8cbf064a1bec70384731c0a231c27684f10a1a125c34286cb0c064d12010c2ab055a37e465b8e00801732fc017800b1c0a0b7c6f9810902160084234847b08f211cc7078e0b1c0e144c21086050d0a1b8c37d4021826237c42e980f10042009c00484011c16101c1108e0f2056124406c824905fa08b46fa4249868209246fa4341801638141a08df92736009c01082211c1e10047058b611bfa130c0ad8d311dbe16c40988df10ba601948159289036a1d2470044c38442383c1a08df90802382c0108027049237d40ad8b611a6209346fe4249a05604c46f885d301e208b2110c4011c16101c16f8df3001638140988df10ba603c40108027001208846fe925b1c1209246fa81a917be34c49db848902d6381a124c407044237f40988df1068237e42e9800b1c0a16cc2614221801638141a08df90b6610047058407026237c42e98021004e092411081a91bea056c7368d3119aa3822203c3411bf2002c70281311be2174c20384f31c1e16cc8578e01054a37f46fd824926b6463470487710f8a4aa49908e072186380a279c3411bf204c46f885d301e20ab47008dfb036a0bc49204407868237e42008e0b05be37cc0988df10ba603c42898e070112101c70782ad1c0206d4915440785be37cc2008e0b0a26381c27b83411bf2002c70285b3080e17dc6fd434189e637ec04385d3026237c41548e01036a0d02279c2df1be6042c017801b0042009c0168cbf047e090451785bd1c19053e0a78e00898742bc7008dff06e24732200c1311be206dc2e980f12056452a1a2c5b3049208821a0c0f12295088679a822107cd0b7e01380210262058c017801b277a39720b8d2191c0d026e9c2823e801704c46f88171026237c4005809b1bf237fc1788e0126ce34c41a082df0b620bb42e9802f003600840138009197e10041a28dfd06e20d8434e93bd1c1a16ec73843458ba60d0416f85b126ce0d146984401854a37f41a2cdfb049a48ba04dc00b05da00b411f8dfb0552026c700434185be00bc00d8021004e00b465f93611c1e17442e58e7485bf00bc1f781311be2174c0788469091a121c7058e07036e05ae044914a801704c46f885d301e2002c234848d090e382c70381b701124662005c01b001638240b590c71a6105ae0b58dfd005e130c1f781311be203c42708e0b036e04a487885b1026237c42e98cbf000a37e461b85d50212383c6f9847d177d05ae0058e090042009c004816b01da210c12e93e680174d4401783ef0b62130c0988df10ba603c465f81b708de4664042800b1be637e40848c36833337ac7064171836e4d420b5c1311be203c4017816b05460a946fc8e011bf60fbc2d8932b0e8623020b5c1311be2174c078802f0042009c0048cbf01b203a46fa81a9233202146f98109021640f4706409b810e04c46f885d301e200b400481b5013637f40b58df9054605c48cc884f1c1e17541204171854600b49fc416b826237c40da808700ca174c178816b08d2123424792511c16383c3d1920682d704c46f882f103ea026c6fe81b5010e01942e980f1210e1de43d0918904be0d142f586cd0c66383c15386550b82383204dc1311be206d404380650ba603c404d8df302d6381c0cc8df905e2421c3d0918906820d14720846b08ea0d8c3668df51c12382c67581712189066604d8df3021604240988df1036a01940168cbf186e066406b8469091a123c12392ad1c16383c17687a5240d066665f809b1be604240858c37005e0fba0b5c09b1be6042c084802f197e121c0b58df9186e0fba0b5c1311be206d42e980f103ea0bc484387790f4209641a082b71e9a1db4878932a813704c46f881b500ca03c401781630ea205ac27b82df1bf207d404d8e0721f217ac0cc84f30e72383204dc0f1026237c40da875102d6174c04384f705be37e417881f523323c4c200809a85bf021c2e981311be206d4032816305be494487892ad0ffe00b45e58e0f1a3616c42e7923b1c0e17dc31d4d1b826237c40da85d301e200b48cc82ed04852f2e15585d51a810b7e098802d09e6346c16f8e5c89e7383c23e84771c16381c91d868109e51d460988df1036a021c03285d30e9a457c8ba92510ea237e45e582ab27cd2f2e23481311be203c40108027005a002406c8d410baa383c2388e0905fa2f2c6fa812b1a61350612382ed1e251d463a887a523ca1d348d181f505e2350411982b71f0d053e0a78dfe986f173c2eb86849797008401380e72499174e42a828d005a08fc42a85d31c1e0a848284a7987ea4db22e9c027051a008442a802f003600b465f93bd0986) (q (ReplayFast.packedGroup 6 0x17dc0038df903ea005c14893671a6209343b4918c839301c47028141002e001c6fc8dfb07b216c43e481bf89d205c62708df1036e382a0a0c4690282382c2379406828301c409640cfa80a01c606780711be213940a282491c1501c606781a900e104de23f876481a307bc70740cf802e001c6fc8291019e383c23d8344819f033c0f78e08819f37ec0038df926ce34c400b824d052211b41fa88ed0b62335470783db0626033c70082ad01a204dc6f88e9f011a4cc209bc1b70e92382a068c0071bf2021c23693671a620fd400b8291049a018c94440cf800e37e4043846d26ce34c41fa8017052209340319289036a4d3a003c01726ce34c40318007051a0aac1548e0f1bf6380404380cf1c1211c409b8e0507ea03447068df703ee20841a185b10c7a18ec36785f71c16381c8ea845b0396380a09bc0cf1c12001c6fd82ab1c1e035c9b38d311c1a37ac2e48e0307b20e3c70340d18076093c03d871d0f160aea067c00701ae12ba038cdf500db05746ff400780de00240038e0922f2381c038806d1c0901c60038e0900de002424080d9005638342e4813880db001c70493e3000e382400b81ef1c1e01b414a839508e602249b38d3100c646248c283e7052a4d9c69880631e0e1c542d887be80db03446ff40079c1a005c9b38d31001232fc7e58e0508da01b42d885c30b8e16f4707829500e2001c1278df71bfe20848b089fb061218f431d8e01060237c42f586cf0d0a06d470587091c0e12242878c92800f4d9c69884f3006a001c01e803b1072380c6fb87c30b4a07dc3c591fb043901c69b38d310e2a1eec9c9406d9f96381400b82af26ce34c400492ab1bee00ec12784f30e3a1e2c7e0824102824c9a00bcdfd1c1a005c0368df905463f2a036c06d1c1237f400b80710012033c09b847108d6383c70382a7011e036209bc0cf1bfe37f400b8071001204dc70782a7248a03641b893c2826f37f42788dfb052e4d9c6988063026e021c8c491a31182033c6ff801700e200240b88e07011e03641528e0105e20e920b8cdfb052e4d9c6988063026e021c8d991e503ea05a62fb825e826f37fc6fe8f7508c1033e6fd81f5052e4d9c6988dff1bfa005c03180d708d21234243848f1c16381c70780cf01a3052c0db8df0819f021c8d991e5088501b66fe90c9002f01b400b84ae80db37ec70284f11c1201b40678df901a24d3a067c06d002e002403782a322b64152036c06d1c0e381470480cf238e37e2067c4f126ce34c490c87bd231e07d414b8709248a37fc7078461037e0a948f4406d9c0a382423693671a620fd4278806300da37ec1658dff054a3804230933d276901b600b8009011e48dc6fc8e0509e2033c70782a701b201b46f88dfb01a311b49b38d3100c637fc1b88e0108c20bc49da91a31181033e23693671a620fd42788063053e37fc1bd83711bea38040d58dfb0a3e4ed48c2935f07c5005e70280d7002e0b2c23484f1019e37e40688e0902d2383c248848b026e382c7039185011235bc9d38e0082d34d9c698829f1bfe0dc46fd846104521c2420340d1a6ce34c49ce8df508d2035c06880cb00c600240f7924b08fe4ec47078e0b1c0e06b40449180826f4d9c69881ef091605c470440cfa4621b2427884691c1a4b8c2e18e0f019e04dc7044159a2620a2209bd3671a6236ac7018451094d033e70693671a6204dc11040179c0a035c00b82c901ae4d9c6988009019e0b2c13e8dfb1bee092c6fc8dff21ae0dc46fa8e0103fe25640ac8ebe819f035c1658cbf0391005e2788e0526ce34c465f80cf1c12005c0b492450916381c90c87c50e3e13cc01d8df704fa072200bce0526ce34c40678e091c1e005c70384890443382c1148dfa839335146ff401788d2381427893671a62033c70483f51cde1be470780171bf238341fd81370925033e278846901ae0344065800903de492c23f8e0f0592382c7038261019e37e46fd85f7105d033e1ca93671a620f9c3de87c1231e43c43d181c905da088406791f11be107260e48ebe819f0884067831105423802279c3f500f50e3e2fb849508ee00f41fb8ed1071e163c2f244f18b620d0a261d1270481125e86c91a125ed110e1648261037d101e9fa8e06880311b41f8924e862738146fc829100d211a49b78e0f091612447038e0b01120e5453c9155035a37d40ad8d311b261f1438f807c849306b46fa4141855e383c2458e070922382c53c8395011201a423481f71bee37ec147814122a908860db81b927b507fe6ff81ff1bfa0a6404382ed061209246f88e091ba203b4151800908d2213c91b82211c1d07fe14c808727ba0bb4037806300160abc189824f1c1a37dc9ef81f708d21004221807703fe380c02e8406888711a4037800b006a00f4701840794f637ac70384731c09100638a83738f3e39020ffc3f303fe4d52189cdfd270a380493593dd05da002c16d8e410f421e948cf917127460c4c6f843419bfe0926176830906060c046f887411c0108d62bf85ac83df4df40738d31049237f470684851bfe0b7c1a08df9049a0a441a185b10b8238142f4837311da0fcc70185a51bee07bc11a91590e2a405a1b9c1ff1c1600849bd43438bce38321a0c0c30b8609143298309068637c216fc0eb26f909761cd8738849312140a7c0ed095d033e1768311063a38041b191ee8137) (ReplayFast.packedGroup 6 0x4b7c281810f18f51956298916e8c9318a436546338d1e4e1a1afc35f267517de652862f194d174e29b8625081e0f2c23245d1835a06ac42945cb976a04644ba45c78c3a479a2d9c05b07a9130e18c831b0552130a2c9c2a9048d153e31090c08a3f0b6c817450d869a0d061a093b2846b187c11a44f18aaa14dc98d44a18aaa124e25f9024891b11b425044618d1a1f8c35e880f0f2e1182234c61b041e202c3c78461a2ee165222dc56d0cba3a1c30444439d323d8471a8eef1fb23f6c2148d7e88773f3c5ea83bb17f5101e296928e87c711b45ef43a58d1e315455543978afe033a1c7c5c31ecd0d1632486ea86871a4c8cb43418de60e141c18b610dd90bf617e830b14110c4e0168031176e403c1ea430f95d62b8c1e08ae4861727f417e83b913fd0bf643089fc85e314cc6dc42bf8d3a1bba029c19f00a6067215dc05900aa0682155c089252509f6031824d0522458a12fc7070cc6164a124d20f004a3e7211dc10102f108e69d48c0684671834144848b268108a63108d6084431634067421d90161e3c98f859483ff40547ee824b1bdd07f61e0813c83e3198c85b41ef8cb64f2a0e5c08f09124a62007c00f1c9a38d41318e428393301c30c8c68837f2474304416981060a3c13290b880df01bc0b441718c4e16b20a0d0e926e504b6090914881a3188c30640cf882604ea05fc6210c52008a04dd3e527a630fa03ec0e1015901c635a868b087501b631488ac804311bc0dc8808801f003c80d82671f7d003e13582651f6d002e36181a280131154329848b0c19001e20686211c4d001622592ae8007001417680091bf24cdc6f88003000e002c8988df71dea37ea005d36700da000c0058006800b4d9c0368003000e0014005cdfd01de0a540684005801237e400193371be2001c0028e011bf63bd46fb81f70135001600380ed1c1200246fc8005266e37c49b38d31000602e439e87b900e900269d88002800b000c42a80030172001c05e93671a6200240028e0105264fdc6fe8e09068202fa002c0030172033a001c007001601f47028005000604b417e400582e237f49b38d31049a003c6fc400380164d9c0b8800701de00147038df500fa381499b8df11a6205046fc80030e2a45a48ac83d90b624f140954005a66e37c49b3847708ea0082001cdf5028237e499b8df126ce34c40b8800701de37f4005807d1c0a01d403880031c0643342d8830f000905060df800701864e349b38d3102e237f480b87150eea05046fd400f82e237f400593671a62003c9a141718016001c07681711c1106fe00582ed037e37e40b893371be2001c9b38d311c120bf40768df5108237f20dfc2ed016e4cdc6f8800726ce34c40078df702e238240768dfd26ba405a0b8c07d1c0a04b6237935080fb4cdc6f8800726ce11b423d84791c120bf4010ce0f0042382a007c1f7000e030c1208e0d2692170c39a8e048017002c0078df900fa033e9c293371be2001c06193671a6209148998df7049e37f470680ed01d217247048df517be381203ec12d00fa1c543ba800b001e37e481580cf1bfa37ec9e3814183e242c2096c00f1bf240ac99b8df126ce34c40319163000600ec8cc8df705da0722007c00f028237f40968363057e003c9b38d3100ea01f40008170825b05046fe800f00164cdc6f8800726ce34c48158171036e06a47058df505fa01f438a9159037e381466a8e0f1a2e0bb47a68dfa80fb001c99b8df1035237d417e81b71c164d9c698807d273604b20b8c1411bfa4cdc6f89367121a34c20a0c00f2056033e99b8df1000e03a46fa81a926ce34c40318d20801f4cdc6f8800726ce34c4031824d049637f47068df701da03a47048df5035240ac4048715001e000c8a5400fa6ce34c45f180771c060fd42d2805d23ba3812005d3371be2001c06293671a62018c70081b5001e37f40768e09001637e417880ce8017003c6fe800b1c0202fe9b38d31226237dc01d8007266e37c40768e09036a018c75f81fd1bf64ed48cf8396801f002c9b38d31001e093c12680bf1bee07dc6fc400fa6ce34c403193371be238040da902b2312468c8ba81711bf20bc40a0800f265505c600593671a6205c401d8df7039307dc0038199818608fa0b8d3371be238040da93671a62018c815916280e34d9c698803d00e105061788232817f001c06193671a62093411f8df880e34d9c03a8d30801738040388df920560bb499b8df1036a001c06193671a62018c40491890e2a461405f8141001637f470181cb049e38346fb9349255638142d88400817f001c9b38d3100c6382417e80ed1bea30546fe400ba66e37c40da93671a62018c00388090e2a031405f80bd001632fc24a81411bfa03bc6ff8301061605a46fb823b033238120b4c1f7239105069b383411a61033e81588092312466438a91a30006003c5f180770472380c1fa85b121963812038d33704463c8200bc5650a9d001e00380711c0a033c0b840079bf60724704814100e2381400b80071bf20a449b38d31049a018c04381f5245e4ab48c485b123ca467c0e58e0307360f649a58e0702d2383a0e5c03d07ee01ea0e4c1ef00e238149b38d31002e001c6fc824d039616c48668e03007a072490d87cc839301c47028481039616c41f7838b0392381c7078dfb0bee050491e8404839707247038e0f1bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a6238847d08ee427a035c0510736125c066806b02520f1c1f780cb01ae0c4c12343c780a2125c066839b07aa0f443128f308253014486c839b00a2443c03580bd018a13ac1f7823d0b9e37aa066c06b009e07dc92a90d9033202f406192ab019a125c2e78db70736235a066c04f03ee49540cc90d901864aac06685c31b6e1a9409482db028d04a6035804f03ee49540cc90d9017a030c95580cd0b9a087c2e18db70796235a066c155019a49fc094815f1ca104a609480cd118223fc02790d901864aac03580bd03ee06642ec85bd05da19ac92a8083078e3a2c7cd80f308e246640da8dfb1f090f1e09480cd11820194027927f03ee066486c80c3255617648e788ff05da06a41e38ecf1d8211c421a80431b12413a1e3c1a9010603cc6bf919908e237d2094c0cd1182013c86c81f703320bb4073866b24fe39947ca81551d96362473540cd82be013c86c80c3255607dc0cc85d924fe039c8e780cd1caa013c86c80c3255601ac05e81f70332176492a866b01ce0bb42de88ff239e23040668155010604a47478fa701e611ec8cc8dfb1bed04a6041866b03ee013c0cc82ed21b2039c93f812908f636246ff4129835246640798eb8819b230447f804f21b2030c95581f7033216c4176807f0cd649fc37d83c70f6a0fc420080cd0f821f0c87887ff02aa16c4176800301e621240948e2b036a18f44298bec8f6b0f1c93f815f1c9d0f1e0fb804f033219ac86c80c3255616c447f88c108da17642de86a505da495404183c702aa057c3da8e8901e646640da81b71f0643747c747b588da06a48cc80f31d650f1e20083c70f7a163c39191a504c21d3a37dc04f02aa0bb410f858f0f6a000c70f8e470df621223dac46d01060f1c7b88eab03524bd21e3c43500860fc41c684010f6a0f1a460c04f21b2057c46080e71e1234c402790d901864aac0fb81990bb2087c2d2815f11821a941018dab06320b3c6fc83f11e0537e65f68ec915d936ae035804f21b2030c95580bd03ee06642ec85bd24aa37ea698c8c102be3c1247fc04f03ee0664176807f0cd649fc69888ff04c236ac0a48df89b5736ac14a8e691f3639ac0aa8ece9b573dcc72481551b5537e679282951df934c647f80b5009e436406192ab03ee06642ec85b105da039c335927f04c237e46fe8dff1a62055410f8e910b4a03cc7c886fb025134c693f866b009e436407381f703320bb41308dff01864aac2d8815505da087c2d28d311cd6212473086fb8df61d1a698c0031d8e34c42004dff9f4e39cc0aa8e6b1dad37f66fc806b009e436406192ab017a07dc0cc85d904c216f4176807f0cd649fc92a8dfb052a0a847228f6f1cd605547544df99bf20a8414a8149009e436406192ab00d602f40fb81990bb216f403f92551df637ee1868dea9bf305240af8f0e9183013c0fb8135033103360db93f31181003696d800d019937de0d481b51f11143e287848914e137d684784351cd137ce55d82b7179118f623882950c7937c615b8ab88e5711ac214849f0e5602626f5cac511ad36e634284c7898e13140194db7809e087c2be8fea9b5739ac7564da7935618544c545d983ee176410f4d8984c223fa6c1c31d01ae053a442c88525e216b26b7c0d1091631926b1c055043d35866568b3d223a31626a4cba112fa075c5f04b0b901e2c2c03a4d418c46163430448f38d1a14cc08c88f2990f321c645410d82ee131c0864497a7761724018849701860902698ce770e9d1b6688186d9204929f68368e572046416c7e3888314f934860d681b71dcd06660cc90d898c7155c7cf4a5398c62784105820d14a5346e83b8eeb1ff533be06584150a361474725867f0c1d2d863768b610ddd33ae2c2931c80eb00e403a4cd5810e0a3c8c44cbf8bee32b265bc8432472364a65ac6f326ed324e6d6852f204131ee05586291ea530de30d861914fd302696c8fd4949b293441a4bff8cc24dfa5efc6ef100e14f459b4bcb8c7e389a335c0e322f916d633585b48e8718643a14bbf82322dba5dacc510c2a2fea387c70f10c12eb62f3890496ef15f40b84b4d8aee16da575c48b08312b9630a8afc95c710a4235904e94f316ec8654a4d8fce3f524ffc47d052a06b485c49fd8a5e4f2a4abc52b12ad130e34084c293f73ecc23348ed91da2cba14ec98d223a2ffa14cc29d05323f7a4bac57d0bcd24766488da7135d24364d28b2b188a3f9c64f48ed989244744d348c7834e49e232ac6190ca91cd62a78734918311e41f248ad835247c2430c52b232521560439098909f14cc7be484388e64e7a3c2c46d0f0921062ea93ee90730394846482f8b0a36da410c589208101ee01b807a901f05f46c444998c3e1262406c0e122511fde1ad8b768fdf01ac5d642ff8d160bfa3f1c08f18111f2635a90a88f7f1a2c7de47b98c2e2d323c9c6130f251e9630d8cb48f03186c3c047a38a6e29323d0c5250fdd156e2ad90708f3f120493642ef85de0dd23bac0dd1d6d16e606e85b88ee3121c1ec84dd186e40f43fb474580b244621e1c475084a15943a283c324691db613290448ed30ddc3654765a72e4182122c2a904891d4629683c121691d0e343870724e2203432e93148e83159c280849507f64c0239ece5f0d5d1cd695080228e5318a47b493bc8e1349c4354866326491bee3e284008df308f410046e3896a) (ReplayFast.packedGroup 6 0x24cc95e8a109ca7394c1424e9d8a66046487544cb8996353a11fc0d7047d3a6606e82869d23071c6f44a499d0e2922747cb111ed62dca743c66509a124ce299852b126517fe25f85fe9beb14cc834486d85a21a5435986ad223a3dac974883f134a080c08787b11bea306443692ba985b0ee460c44cb8996240a54acc2d23e6149454a4e818796490a73bcae51669255e02a80590345254e4ab89530a5e2c1273acca30c2a307a676c55519d939ce16d929e9ce31ac43598ca89cdf2bf459a83ff163539b680f853d200539a65018535125d24b6298892c9ccf16846f14e65945614ac50c4a07940e2862730c6f50c9122f6347857f1179397e0e685609cbb075c4844e539fa60a1a467c681119e16aa0f5c0c501aa07aa726c10f1c87390c7eb4e4b8a6230e2503c52b0a62281a716ce2d13a9392606080c50ac1391e1578e44863705740a2831a853b0a74580435786aa0d5c06c4e45850a358c143498fa47e175c4c74ddf8d22148c2a08dde92af14cc4ab4e439eda4e02223c321088d39061ac8fd69b6f15046828c68869f12446db4341869e0d0271ac52d0a562fda010c293004138ae622890d1c4f264c299899e898313042ff4e1f8662116a5a9cb4f14fa2d4c41a878f17ca2bb416882e5041a280270ecbe90ae2383e92c8a00954314ec5504e0d84460942705c0ab0a76067a704c5412715381e08c92e892ff14ec4bf4b538d5246ec34a8b529c0b190432180d8979b19049a384871c4d0e9e1d3903c92f314bc93843418d420c841a0497792ee14d42978bcc92ef25e429689769c07030c86d4e018d3a18fc3784dff82da2e5a6fec55d01b137ee6fd8429084a393a6fdd057086a394a1a2c69f0aba0d126fcc2031be937de6c592e70406043c6fa497b882625ea6fad14923b2173a6f5d261050937a60bc82e3064d066623781b90526485a00ac015033136e600a8db8898f00542634401802a10026f1c0151bd50d1e00a83468e8b00543a24b61802a2d82677c01519dd0d0600a83408e53005439441cb802a072a189c0150625161e00a85868bff00542ff43a5802a0e926eec01522f1375600a91c89b9b005477f4027802a009a6e1c015242536de00a8fe0945f00545174dab802a3ed24fac01513e9362600a8e749abf00547404d49802a4f525cbc015172d2ce600a8b389a6300547a14d2d802a3872569c01515a534a600a93c094f7005453d4aab802a2aaa455c015115513ae00a84ea8fc700543f14d1f802a4ef2689c015201d333600a929a999300549464c9d802a357a649c0151df1322600a8ee297b300547364bd7802a392a5e9c0152495036600a80d8806700540194bcb82c6324a53ecbd517da2f5c1bc8a7d0a4a14ac5ec4a7d97da2f9453e80bf06f22f845ee84b50f922f4c5e54a7d97ca29f45f64beb89fe31925ebc97d223a2bb25e9c0ab1de63a5c3568b4e97a3184c5f44bcb8c3629ca5bec62921ed2a8600a80ab229223dc3fa8e1d034129f65e7813d17c1292681b865f24e120462aa92d4827b14c41e085cd0cba197c408813c8cab19547f149e78b223b224bfc0ab0fea06841fd8e6692f718845e549018c5202ac14448c18c264f2a3a4c6551d7904c692b80d0816702cc833805504690436171813102191ae624892768bc3188420980cf0c1616143a4430f8d622fbc480830f0d662f4c1bc897b166a046435c430f92020c3c2aa89e6861f0c3c2bf861f120212fc34f85550942230437786c30bc1230648085550d3e12fc187857f0c3e29f4306814b262d178628b85e7261d0c3e4808555061e2a84361869f02ae29f4377430f920215545be86c31f7623044808537079e14e425385e11a5a333468f8d290d3e1bbc1988a49061e2d3c5e8897f0aca386a5bec9010aaa2a864808aa113cf1a7431f89e70de12a862f0869f2632052c68944ff802a13fa35cc6b90d661adc59a92eb17d5279e4f38359064629f6576890106f2292419889e70cce29f408782e70f1e1eac6a4836894fb24041bc8cc917aa04644be497f92fe2f5a524c9e7174128e631f8d6a93cf1ad447f8bdc92031ad45ee48ff8aaa445a46bc5372329230631f9322888f0d3c22348498c461b2a3e1c6b521791f061f990048f7f196c3328c888f6b080c7b547718c2a4b823a8cd811b8615946e046e38a56150437146fb87e63e5231ec46d07c1176627b84188baf1ad45be45cf815618a414545cd8c321d4228fc1ad03b5143631f8ee0892f08a433f90248727079c1c9445f80b628e2221c623065a0cac33b868105b60734365915d18c910061a693c30a1908961128de9193a426a1e3c6930d2a279a112c2251baa37721c4c7bf05ce199c3368e9c868f1a3c9d78e74861b160c0fb85aa850710a44184247954229220ccc08d1bc5003e0af85d7001e06647cb8149068e0b6c18c419982b60554007819924fe057c24b80cd1b9a0c442ea830d05da173c123903b1cae3aec7868f8104d639aa123cce10ee2110a0ccc15f0a3e003a035ce5703063e02007c15f0bae20e4007815b09ba0e0485f86bf0711003e41c927f092e03340af800f00d6066411f8035009a0aa481d8e571d76414c0a4815b09c23c347c09075036e0d941ee406b892e0334035815f048e4b742ea883924fe0a0c2e785d7003a449c86c84bf01ce48ec480845f14f9091e06b80c526c5)) (q (ReplayFast.packedGroup 6 0x18641e0853104bd044602281110d2a1aa441a878f18a62e2c59a86191222244c35b852d0d2a1aa441e8807106a1fcc3c78f6b25ce044c08d8ed10e0612d427d8903076a10cc21581f30e022acc79d915f0e950cce938865706f2158a088c52d008a1a5435488350f1e314c41e8807066617340888faf16690cce34a86a9106a1e3c6298b350d2a4dc402f83790cad0b5e29c81731e31061e607852b182e1a54354883d100e1f2408bced10e0504467688b4a80bf1aa441e88071f5e2b9c44e8ed1191d01265e2804580be011434a86b31d3e012430b8ea9149d017e022802280933a7c938404589f2012402284c9030e1a54354883f0f6220f440388350fce1d4c41984230d661a1c483805f164622cc4ad8b3703ae4c1c1b48ab3066a0ccc2378737242e20042a884b51faa13ec08b81110766454c2bd82d70cdd017e34786290d2a1aa441a878f1ed64b9c6558203021e21f436b899d0a6e017c73046d7896a13ec48183af0ada16b202fc69f0c5212fc29b810d19da4ebc207803301520f344fd805e830f18a434a86a9107e1ec441a87531d3e30f44cb8b0d03ae3dac889926f04060cc4157828b012244d40c344c989f2011436b84c88dab2c347ea8b1a89931a54354883f0f6220d43c78df709922c322bccfd507be043c4bf44c98c522c8c2bc8b1a8093012436a86950d5220d43c784c91b3632ac6bc44c98d2a1aa441a86b31c4649c477086950d5220cc35984c905a2256a024c6d50d663644024928491bb022c144486da4fe3672024c9530092264a27cc86d09f21acc34a86a9106a1e3c46e8efb15b227c453548dd8d2a1aa441a878f09f21acc53489f115ad21b643686950d5220d43c78efe90db011446e86d710d9237634a86a9106a1e3c56b8f0f1b1521b63148bbb0af22ee236ac695008a1b5443647e39e1e3d1a36bc4bf0ed61f8c36b4579896a317a25ec5770c5e16da1c8c615131d05961688e06808b01140b286b30d2a261457a8ef724e244745d78617128105960118045808a1acc34a898524e23cd457240458d661a5402288cb15ca49c2022c0450d5a20d43f388331ed6080c0b28baf072215f40b883af07be2ea460343918d661a540cd92711cea15dc77a8ba9096a301a0b2c6b3176a066c9424045897a1ab441a878f07222ebc62e86131fa22be41688f6b25ce011408781130c26237446f86bb02f61ab441e8807106a1fcc41986b30d2a1a1c7688c03096a19bc2bc857b0be21bf479d874d185e059262ecbaf0d661a549428efb119601246064baf8d663d321c8c6b323fa4a144658049072112f635986950d5220d45d784bd0d0e207c77d853117492ebe3598baf17461854296927097e3022c6944ba98c4e1a3c5d44af595ea49c22fcced717e2149462e43fd9eae17e4791829b07f93d3630a853125093d0e549937314393ce630b8a4e9d531acc7d786171d52253279ac6b31f5e18545da911d13153bde77b92849e6349fc426828a9e2313943774eff92e22b746558bb09c6b1acc77f45af8c4a3c442d749f18d2a4dcc4f84c6783a22aca62fc0ab1df9314e9248b3498871a54359927097172e2c62147a38c4a0f2c3d149f3841a362a483c9071ea221ea4f8c9f31df627c25d4c3790dea4dd253dc8f714f601b21c8ce351871012634a86a9106a202c7a38c531032184c41987990f1e1acc7d7902907220122520c6b3279526e64dc89cf04162902381cc5f18ce04f460244f98c2e29ba25ec61517510e4630986ad10661acc34a82d109923eba024c0491eae15c4359869505a24b9c103890305f60e4407b87030e02479425e84f90bf23c8c14d82589bfb157c6fe4f2587e63712790c61d0a620ee45244f138c2a2d7a36ac6d51e1f080c4804eff8c2e479a0f8c65b03e10c4e0148312802f11bc00b4d139a263a062c08e808e83148c3a04efd8a563ce2138c68d04e108ce119860884bf1a2412f4d3180c6458a20fc4f7083d2c5658a8d3086d714bc1b542ab80d20aaa77dc52b24e103e607c92269b87022c6e141b1836248823fbc0d30fed0bfe1dc82fe8617108c18541f18d6e07c2189c01d06253b0e0d68ec2802f06b400b4ef98c4647d277ac68d20bd35269e18d489de7416c83283f120e53bbe31285aa8f7f4f2c3df86569dd70fac1d64ee7a5924a02264c6870ae2478c264866e9dc72e142958b6e9dc3311471189a48bff49d42ff4b65989214ac641496396ca14cc292896296cb2d9429489609dbf2da42958b8094bb24fc2978a5c9daf2fc461c4cc986ba0d6c6644b39924e157459c497f875e25fa768d38103a215a429e8d049d9f3f54872874b0f4121b664c8bc1188a21b45954ec78d820a12760d0fb0a2314443424ead980e18546384eab8f2e4dca5f9c52917e53aa642d86170232353c53149959d52265429889889d5314cc29a8bf89d3f3a7c4cb852f18793a7e2958533134139a61688e9c9c972da45648fe712cd389e5678df5a23a25a20e2c1c522b92e2e30c8bf8956b05d45c5851b0d062ad25c5c1750a392b2e34a8aca96b314b45734b059c6a392c60648cb91962c142988af694c329845ac853116cd2986296852b16a9257e4af852f0a6a2d6252fcdf516ce14bc4b0496592ca297c3098a6092cb185c30d8b8a92bf257c296896497331ac43598b98925b39a4299892c9327264c7138c389267) (q (ReplayFast.packedGroup 6 0x31845ee8239080e044431a843e952330f46198a911bbd36be5da83df1d59369663c83df18b136860b28a811b3e2c5602285390c4e2c741bc92a702e63cf45db845f098e2c526cfc165004a2a060b2802302ca08d41d7866515021a543548a49106a1f9c5bcca8f07be2a6a540c53915ea05cc5bc8a8093434d5c58646658cca2cd457286b30d2a2bf4586853124e1199634a8b0d0d5220d43f388cb046a0ebc0b284d10cca009446593cb12ef293c30e8afc926f19949e54165830e26144bb816518a22ed462141658d2a25dc0b286a9106a1e3c6d38cab1ced05964bb89a1126e1a540b249a18d2a25dc4d589a10d663bea6a9c1191aa525de4bb81f3159e25de11a8d6712ee1a5435488350f1e36449b98d9b951e32ac4a64d91943232ac49c49778d2a25dc35488350fce2bb457e8a4f1e422c324bbcd670469257e35488350f1e4dcc9c1895f0cce49c22e3c6870d5e20d42e392010fa625dc9e586b3166a08d41d78b2312b6293c57e849d2529171e35b8b2312b6293c2e38afc9b0b189c1454937966a2c345918acf0d6624da612c6b31849360695f8ed29acf3be402b812692ef0c3c4bb93ca8daf1abc41a87e7141e1b5a6adc6a31b1129261048f6a8daf24b452486d69a8f351c53f4d5789a230fc5738c5896071ad45814d559d0e207a6a3c94d154a29bc72e8a72986f17048688cda94af186430d8a56938730dc4e14d438d221ac48dd9271106a270c5cf86191375270e4e1861d14110bbe0db82ee9a7f2a942958a8e98f731ec51d485d8c46217269ec0bd01920b2c95b4c3198624f2a647c63f1ae902b602a80ac8a2316142888e0098fb052c27a4c7b9be22f1a62fc3cb0b5d3176323864501b1314e6fe8d5e987f2fec30e8a8e9847308c5184c3b94c618745af46dd882614dc76e851b0cfe1b741144c398c322fea617c67f0c0d30b630c8b5e984718645064a0f938e18745064333866614a42998a0e97eb2fd455c4a4b987e0f04609488b8a7631ea264ca4b1116132260dcca70c26327a60bc9af0a5e3242601d33308c930061e685ac97ef1824305858b08312fd630e8c26932b0f7c5fd486598fe18646084335932a219441a8837066913ce01d84f2975f39f45d74945928a14cc2948a84928b250c292894497e73004630852518792f16537861b178115167c5854504f52eee60d8c22975f307430e8ab097531a2489246fb9b0a3e341fb86fa86c30c9c9618360971702a4019498f931e2ae2301c58d0c052e0632d8708969707ac7664b439ebe1192301c6030e052b0e6c08ac31ef12bd60b98539098a105c28e498188762602578c0d71e9d2ba662c8e8518a127ee5748c9e8ca7030c06286528c07115427f8603019227ea56cc0cd085529563588a5494ef2b6430c861b14ed2ba630c8c2695b32a2430e8bf695af17241c84ac387e63dea546c6891eed29ae34f86451585183e243860e94d306dc7a449fb8b161c0c876865293e3104409d49e78912182a1bfc6c306fe067a4c9cc37155a187460c498f8c36327a4c0cc2d188925fe61c83b9181925961dd83bd17e9252e208814c927f28442a08a0e90bb375c42e49378d2a3bea498c13f09e9161e35185870bbd24be2dd931c9227244c3e4c7c907e60fdc8404913a0fa37241fa907890bb161426047d7a63a1772001c85d1a8e0fcc70c80030fae05fc73f44c1957a13040194911a71e3b141f98eca920f11e42378dd891170fdc1fa903e90fb35546ad47d79d120fcc74547c99b960fc46e747c1871e35d23b2c7651b3912c63eb84b11aae359a3b2cff307ea3fda004c0090c111b9e6e986e71bb51c0e304860b011e13fa133cfa91c6e099c7ef45cda06a40cc1f98dae8af715ec2e646d795ce28722e6cda51b3e0fc46d0457b8af60fdc1fa90008af71f048044551807200dc00144f99a7a350c1f88d3e899336c41f88db289630fdc1f98f1e886741cc6e283f720b50e463b2839111163702215cdc520e60fd483243b5893a309a1c8d38907e236ea1bcc5390c650cd61c88bf313010cce4988525125d097e53e8af08223242425886ae808b01140888b94830f25a45b7911d159d045e85d893e822304440228ee2822301145c286b302224f2c02293a08223011456780450222061c5a2811703e737d45b741178d5e20fc3d888350f1e18945b78117159d061e08880450d661a1c3578835107e1e3c40f87b10c22184c4b28b4317022b247258b69022f317c6c7866d021e37e41724111808a298402286b31e264f2a024c9370232285a022c04500922cd434a86a9106a1e3c011811126e6045c0228049166a1a5435488350f1e04449b98936822f32ac50b411192964474546405f81164b3a024c049008a1a5459a82d11d2a4ba2024c0450d2a01243548835107e1e3c3d8805f1bee2cd202fc0450d2a1aa441a878f18a604443138117181e2fe42958b351ed6017c10186b70dae2ea4602405f8d2a4dc402f86b515d1045e08b86b70222189c0228b351ed6080c5da86d7175231c208bc045030e30ec2988116830f1a542968333022f1a5435488350fce011459a937114920ee41874111808a1a5435488350f1e314c0888bf9030e2cd4607852b182e1a54354883d100e0b444f384fb022d061e022811117f21a5435488350f1e314c0c34111808a1a543548835101620dc0888c7d1876) (ReplayFast.packedGroup 6 0xb041e384690d3e420a234c92702c90f1e1a889db0a210d4628880230cae059431f811106a215d41e386a9106a271c518846913b915d617b8111132615d48568b8d14922ab22bac99316562b2c2ba43518cae04440b285110de614e43ce862b26ea19d4338867311720d4437485171f56122c20d864f006248742f485dc91731bcc31593750ce23d723cec1650a22195c1a686470de6171c16480df03ce4d4c0ab83848caf05941a689268cab1a7c7764545848a178c2a2879d1e5d15162f186568a2305942a2851102ca04444af8935184624b4379834d102e195452089e88cab308c34a86a9106a24b434388b90ca924d608889d9126a4474509495f822205943798511069a205c43a895f215a04440b285110de60d3440b8b350d66480443a9285159d257e08886f3069a205c43a9223171a310c64c48e38c322bf240bcf2d1f45144608885111326205c85688e1a176271a40bd20113ba264c52787bf84163d022bacf4124e2082c35a8a468a2305942a285108ae7082455645459c5e0d02288c1110a221a545c6451194622cac4c9895f155908760ba832a82cb08740b28511078a42b451e43c58c3230a210ec165022232820b2c11102ca1efc4ed85110a8a21d48dd883d100e20d43f987e710161a440f28817141a083492c8f470b3608742b98575181e2fe447188e1078a043c08993810dfa272c3a68ece902f21d48dd88350d221ac44da89e10ae2205a4f0d1bb106a1ac44da8c508a8b0444582836302f646ec41e880718fe245c48a89e110a609ec2b48545054206ac8a749e18a7a36dc63f49db8c46065c0938b1d011602944bf88ab1ade1a049df84fe936b14c44da49cb980a460c50247bfa37620d43c785110222272c4eb87be883303446b784188f7f2b9c3df892c93af308c4f9915b1859272e08889a5137b447462249b58c3247aa4d6c69516e5261e1e08b108cab28a4505813d142d144657e86550a2125fe098832b18e6122c6ff48cb8c4631949618e050011204e198862d18e51b5e57e8655964604f4586451182222caa0b2c11102ca144432a8baf217642b44e54655967a14468dd88350d62059408885110ede19544e189b48cab1dbc4c9897e8a2314444de91bb106a202c4d645118d22290c32a8a44866b186453b8e7b023225020b2c1111942059408886b10d220cd44c9851124e10cd65568335119514468b28ee6866b46ec41a878f0d221ac4911927114ee187457c898704123a820b2c11102ca044419a89d70a22270436b8b6314922c0236bc3c1027a4be45938b891d56204a288caa9150604f45494335822214448dd88350f1e0cd48dd88350f1e144455689950dad26f64e186b1237620d446589b50ede27724dac9bb136a26f429891ea93af2cbc5c78a491561270685d8b10935b4be458683c115f9266e1e08b0c92ff42b45738a450a62290a4b2d211240105964e18687126e1ac48dd88cb106a25943b7816513ad25964e08b59137524de4e58a3521762782465ca27141214b46a147bf95ce42b490046d795f24dcc5ad4335866a2b9a32bc2452589171e0f283868a232c1490888ca866b186c52b861913e6290a125c96512fd08966708cf1049632f20f7c22502be3bca0b8c08d011e146a088c1ef0afa0cd40b8862702221a9434782db028e015c14444278a620ee432b4335884e008c19a4427846a07bc30f81110afa44041d7842703361abc41a87e7126e355a213c3af0d7630fc35788350fce134425982db11990cd60f7851102224cb42be868f084e0cd2288c1ef0222171c34786a505b60d642888f2a8b8f1994357883d100e20d43f3878f130a08d41d786d71aae171c33693831a8d07be0f78e97022107be33281ef175a1bd4011837905ee1abc41a87e7113a189c9e58daf075e3cf237cc62d1971195e3438657106a1aa432d89da8caf1f9c6aa41ef82222eb40f789850cae1efa0f7c657130a07ba32bc6bb0df1172e2e58ae0866b1a1c35783350cad1efe3df86570d86155498d47bf8cae15547dd46578f7e4f2c35a86b3279a266c32b41ef83de49c457386b31af6158c7f389ac898719fc26146f9976a39dc37c81191b4d1be65da8d8f1ced13d6082888485bb0b7437c44c1898200cc34183eb09e927462f390a68ccb456c088442785b62a9a0b2cd5d13a104460888165084e01145308a0715021994379837927724f2a332c111084e2a04530866495033c4c5ca4a0782ca109c011466597324f2a213c111046a0ebc332842709b22412286cb6f04fe2dea213ca6116de2d7c5c28b7b173a1fa46ef842715cd13663e085e70afe30dc286411182222a0426c86951692281a26cc4d902ca2a0458a4a07940e38cc9384a8182ca009426cc16509b2008a4cac61d15cd136633286950d5220dc0888687141e1362332c1650d1e14e42bf823523ee05cc57a845f1a3e330c80884e30d09136651085d7141912f64bb8b1b0bae2bf21a2c34518a504460b28d9f008a2a043328da116921a54354883505a21a1c08883af02e215b4340857d105a12f41a68326897b1a54354883b102a12f425a8c5915222fea25ecc7918e212f463641118d2a1aa441a87e706c609840bd84d902220d3431ad3c30de6445c7f681e50aba2e5c65a44d9932a301a088c6950d5220d43f38da51b5e0bdc41e88070fa62a4426c83df0236)))) (q (q (ReplayFast.packedGroup 6 0x178c19883490a8a3f1c49b824710a61504716418787fa18840c38dd724f9061e02483fd030e14ec0b687e50701061e02483fd045214ec0c3865701421d7408785fc830f0ff402482290a521abc41a87e70b1e086c2f1865b245a3d9c13d81871f023f1c83a8559048e3cbc2b289371bbe26fa13dc3fd04f6196e31080c3001109ee357804907fa048c114922d0c5a3d9c2c785e304360ff431080490a762d4c86c827b1b2e08946a2427b906a1f9c2c7893704f624fc5ab8a208caf38149164381a4060d2c1c0412382463b52315c4130ed517f602486af106a1f9c3f986d50c5642ec5478aa50dc62a6a2acc62121a6009c2069301075e2de20c3d0bb0c361abc41a87e704521884916862d1c0a15641c083311156470c414848513a627040c393008ab318848698027081a4c041d789a08a5318842b091ad237908a629d84130452333c0b98ab50d7112e689c8b0c87fb059410186af106a1e3c36b83fd0e15125e0188e3a87fb163c4eb436b90fe22aa17dc2030662116c2ca4259843605920c3c3af2111012632d8049008a09640c382fb1ed6080c1db86950d5220d43c790bb1b350cd610183b6830f0bec34a80490d5220fc41a82590cb60114344895b0942061c4aa92b91635061e3d886210b1e186c56e8a4f030e2c8a17dc049159e42ec12c80450cb625a417d870b04060dac1db8a5b0a520cd21dbc621024e02a405185750116347c6a492c319923174206860a866b42ec19a8a5a86d742ec02480450cb60dac2498a5c86d742ec97581190926296217dc049217625a402286bb14c628e45c89121106a1e3c3f3859116dd096602480450cb609641b582fb1ed6080c1a8865685f7196c024804504b20dac34a80490d5220cc3cc82d105f642ec41f87b1215620d43c780450cb63dac4f9820306a229bc44d8d190a7e3c544ff930686a3065c0938575011602a468f8d4915e20d421b5cb3d0d2a1aa441f87b1106642ac2c7836b15ba14fc78a82af0c5a065c8df8d411ac50dae34a86a9106642ac41a86b115ba293c68c8f15173e14f4316849712a909665ce8049159e42ec4b48b45008a46ec41a883f0f1e1ec45318bbf05ce0bac108c2cf040f080c374418783ae0dac1b782e11c8d045e35788350b324f2c35a8a848173163c5a940498092045c39480b90ae2184c35981870d2a49644999284830f184c3598b6713fa258205cc2610ae2184c359865b08461a240c3869505a21aa485b91e3106a20cc1088207076e206441687991eae12d425c82fb0dfa0ff43bc87cd080602e423b82590bf9061e2b886130d66297c6a981870e09045e02486130d66045c02486b30c2619a42ac869512a649c2334c049129e24f433489288e53012430986b312a64a144a7855993fa2b1a0c3c20d1255045e08b90bb030e1a54168897921c22a1a0c3d11d14b1045e30986b3022e1a5416887b9128e3bec4a140498ab21ca40c38b950d2a3dac84e820d0091061e3ce818718b244744d847298ab22cd4394879d8de60d3440b4729830e2cf232bd0bb157515662ac90bb0ab71ca43ce4559949e061c59a87bf0cb6254c30d8f410cae4f2c10583af0d6a27541a693c30de614dc2ad91172206310446b855901c219dc0ea80d88f7f186c4a9858f1622195c1de8b528f3b2a3c7f3894c830f46ec0c388350c261ac43448e9f103d061e0c38b35237620d43c78b9513e628da37ccd6d0df24c2a249c413092604c23a1c3271ade46e44554729954a14bc4a641878e5246ec41e8807106a1fcc3f3878f030e15a44f98d908ad326444ad8b1b161a2c8c7ea85410f4205f42b447298e52196c25f91bb106642ac34890250a7a4444409827a8e531ca474f91bb106a1e3c3588b9f1b36293a394d1bb106a1ac452f8b9f14c51c365ae8b1a8e1308a4812862d116119d66b5864306c1196e32d825f04063dac12f8203185a1c2a32dcafd0bc3178412f8203164108061708200866b1ad49e5430f85b61ba212fc25f0222488c486429d949a46ea12fc30f130a097c19a829d0d66230214ec29d13110cd64a88b3515ee1acc30989fc853b44745fc425f861e097c19a8e9705390cd64c2830f04be0594088869115ce46ec30d883f0f620b6c32d86750dd2270c19a8a428dd30c9c82c81968b23046417585911b1919d65d18ad5023239ec4f7465b82ca25b44a08327032e0cc4157870c861f097c74b830e8bc3480430c899b0cad0c3e187896512590c3e187861915ce42b432b83c114390eee2c28a2e861f18649008ae7130e195a12fc30f12ca0eec12f830f02ca011433a86950d5220d441f878f0f6227cc2f08127032e037c15792450cb60d9a2f0ca430bc21efa33acac1185a42b21ddc25f061e05945a0869515aa4ad44f9425f84be2594187425f8c320c3c32b83bb15ce42b4088825e861f283449686190cae0f041dd89e3061e4a1232dc33118e5195e34387090cba196c968464f8c321d0c1dd8b808c572aec8188b9c8bc3186c30c8a428b17046497545898b1e2eea100c58d04010b762c482dc8aeb162c4f845118a4a23f207ec6b501f9107e211841e84df1aec13744938bc2124a234c0c519dd111e046872886a3037c6e1416582ca0d44223851086a305941a68350878f1bcc535435182ca14441a886f30b8e0b0c16093c3078e37f415f43c782ca14441a886f30b8e) (ReplayFast.packedGroup 6 0x15d433e832b2372122c6af90d3088d10be3118c7302623cb488b848b0ca6434c72942b3841a23ca13ac1190b35095e2898f16840b1c9c217843108ea02246ac925103b2081412b82b304e91ece3d98096857b021c15e48d197361dbe0c38b8c8ed7079c06c46758cea27223a1c957043119d633a8b2d253a294233aca33165a2aba332cc5f0221131e34786f325c90d0e263834317de29f433a897d17da19940888e97169e011411a8229075e2f7427d8bd48ccb0d0c5f78aed17da080c7b58e97169d131e5f684c7169e0d0c5f78a7d0d1e19d44be86f325ca19941018f6b15d9131e1a18e9717dd0d0e33a897d17da0d0c4df8bcf17da19d44be8be10a5a131c012899514e5131e5f089bf179e1d0c5d08bed0ede19d44be8be90046085410b876b17ba14e4263476ba37620d43f9854107fe214c8da8d4a898f19d44be88d102e6131c808876b07261224455832a937f2bb45f691bb0ede080c33a897d0d2218945f089bf004602ac5ea8efd1eb612d4087907b17b926fe5f08625106a1e3c33a897d17da15fc1148bdd1e3a251a3b7cbed022219d44be8743174246ec41a87e70ede15fc4a5c90100451dbe33a897d17da04443128be10b5a2f541d793d907be043c5ee81e527011b3e1e6823527d5142631686cf19b60fec284474397da46ec41a883f0f6220cc3cc878f14022bb43a190ef169d1d0e41f87b117c220d43a18aed14020d8c36686f50f1e19d44be8bed0ede29cc1bc8bdd0a820b6c2888bd48edf4f849c18331059e0c9a3a1cbed0cea25f41a1c34316a519d65768bed223a2f521aac57f18aa1a3c2498c6501a2252c6a48d1f23860cb43a192c30cea1bfc1dd42338c4e15fc11a80250466359a1a1ca7d17de2f9457686910d5220d41aa8be70ade0d0c4e08bce86ab29f45f786910d5220d45f28aed0ede29cc46883550b0a270c5e780ab137e080c774810f22a235bc8df8c9d2291270e5f28a7d17de1dbc53986230d221aa441990ab1382387c8a849c18c32383a1aaca7d17de1a445f28aed17a238721a1cbe514fa2fbc576876f14e615bc1a18bd11e1e36fa1a1cbe50ade29f45f78aed0ede29cc40589bf04060d0c7748597059e043c1d7832706aa2a824dfc0ab024d26e63f3878f1c4616462998590902f009440b49a79d2e0d824cdceef022124ae4958bc093272a6c15b8a209313085c6a44987842e085401945518aa201da4bfc68521ce04246e6497980d2022423991888d731ae44e78adb041229b24b6ca8922362c1a4b2c18700892586045808f08c5257e348927092a31bcc1a68381102d253e5b8852b170d1b96196868101a10d8634784930afe35d462a85751a92347c156832d25860d8437f86e4928f20d441987f321561be2235c46b084a48d2246c3f10919250e8b487bb08f24b1c1b64941983a2d6c19b8ba6927f2a3c15b8bb081af035c90f493d9ca234ec1f98e4e926f018c0348dbc926b3ad46a883f31d6524ce7f984791ff124b675c8eb307e23ad2495ca31056e2ab2494c1d715651b9e3208d74825b3a0409689108b3b1b9c6f344eb8d1e0f2c1e6859d09d5160e5db858289d713ac6f1491195fe00cc10b8d128dcf1b9c1fa83f72115243610a82dc8b07189c2c182150b5923f674c8e528467124c11948c18afe002245cc05d006522c635886b518d521f60fb81be9027269c4098b2e905b0f2c1e684ea9027046462447e98bc63efa3f2c2c70fc9166e7a2859a8fcb17a47df47cd99221efe2958c568f7328b42958a1a8f3b23dc03683af07f61fa2389c7131422149450f47138a461c4a394c2b7149d082e1059167138d082e105820f13b91c365a184a68c1f161470280d90c1e177a382c91110f91bf664a852b18b51ba6592852b161d1b765d9852b17791b5e30d86d68247079409146d7841e2a3203ec05500f91b5661583c118b50ed664883b517d91ae62c789b88cb7022c143462ba4fe436402884668ab349fc8be80e708cd00ae00c802b07aa2c62286c53b014e38a2208c411006508a62fe8228822f012408b8187064614ec022858f0bd2344428692a1082633b437a450d830e1abc41a87e70f1e012408b80ab04c20c8c2118e570c5615646e292c10e1a27cc5bf850c8c5705540ad9148822f045c0c38045009217f431541178b1e045c5a9462b830e012402282298c5619fc11445598156098421186690cb5045e35788350fce156408b861b15362d5c54741178d5e20d42cc8117279642ec581466982ba055c8a445fd8c4214ec2fe90130c55196e6e28d811cad17f60b986dc8ab32a5485d84b8880312fc36c43fd8a7618843798e3908010e160b7812103390d3e310840d090a4c020eac4111dd5061e02483fd0a76061c37983850c522df47188e3903a90ba671886f31c722df40eac6770de60d3417481d527660d3c3764385809207941c245458a8a29a476c4545835e06cc785427b814209ea1c2c187069a061c379804907fa0e1c1c280a105920a9c493438580920ff40c386f3070a09ee0ab875c830f01240f2804907fa061c29d86290b1e09ec98483710ed214a62f48d1084f701241fe81870b1e09ea1c0c97f237d09ee055914904c20d8c0bd85e902ae3e048298e5702aa06ac3c180371b89061e0c380230091061e02481e50b1e086c1fe8621009214ec0c3867f0ce6161492b862b252e)) (q (ReplayFast.packedGroup 6 0x3f940718d9d03763fdc2378169018a108c21a8ff11fbe0e7420d85eb002613b43bc401384ca0a3c034825b234e07b40098fa91b9a084c66a81b3036e3cdc0838ef0865f020c03481bb1fee05a442884b9035a06ec7fb846f02d2031427987dd0ff6127c2118429086a3fd47f8832f267d13ce0b484eda33e4032174c0011fe60ba47fc43d39b3a22642798fa885d306ec7fb846f02d2129406e8f6300d206ec7fb846f02d21f743ec918505d2243c76142e981be0f4a000cff905d2000225ccd9d01ca0f4e1e98fe485d306ec7fb846f02d20ba43ee919f07a63f9406f80e5097238da266c8d500f500060dd8ff71ff211bc0e58e3701b603741748d9d1ec606ec7fb816900c61f743ec919f1d86000403b42e982d206ec2528ff6839706ec7fb8ff908de05a404184e91de201940db81ca845f367401b8fe503763fdc0b482b90e55072e40487330fb213dc24f84230852072a0e9ce9b05d23fd20b4c1691ff5072e8688ff482d313b40dd8ff7018a05a412e85c109d213840e583d91de23fe407280db01c637ec11780651fca38dc7b181d30e423b0c1e9c28f1fbd05a627681bb1fee03146738ffd0a263fe42668ff121960e6c53c85b1125e171427484dd1de201940db83d302d23f9406f80e91c6e3d8c2b285b31d36016c2c345b383061dec3964587817a347a0b4c0bd02d238dc02b8d1e82d306ec7fb8ffd052a0abc7fc81b700ca11c40628ce701064cd43ff863b0bd63f7c9818169254a25fc44c43d383763fdc23880e501b6038c7f28e371ec60a54041916d07a513362898ff903763fdc23883f71b3a036c0718e371ec610d40e985650999144e27084ed83763fdc3b28ff307e23fc422bc06903763fdc23680e31ec6036c71b83d30e4603947f280e31ec6036c71b80831fbe0a3c8f081a90873052477843d380a2074c1ccc423085245047fa41d39a6e055474d41bb81da03840738fe51c6e367401b8399202e01dc7698fa911aa06ec22b93048377074c7fe80ed1fca039c6ce80e11c6e0e6476981bb11a90e6607380e11c6e03b47f287170e46367401b84a7084610e2174c17b02fe3cdc080839883a7039c6ce80e11c6e00dc17484ed260a01dc2768ff308f60f4c7fc80ed1fca0a540738d9d00c6038471b808301d63d8c38a81d31012069c79b44ed87a613562708ff887a703b47f2829501ce367403180e11c6e00dc04180eb1ec611f40d691e110121c8c3ad8d3107a63a6c0c18d59056e07621e9c0eb1ec606b40708e370106039c6ce847d01da3f9414a82e91fe2018c6b8919f09724c141e980bd19ce01642748ef109ba139c11690e701e200cc1d18ff51c26098489644b9a01a36720e9c7170e461c541748ff101da3f9414a80e71b3a018c0708e37006e020c0758f6303a620240d48ef1087210b47fa8d8702f61db47ef443981320ae61328fde83a703b407380e11c6e03ac7b182e91fe2074c38b8723018a02f4673847b08ee3fcc7fa83a3265e4d9428984231a6e39241ec90f51d3613b441785bb020a1d120e9c71d0f161c5c391919f1fca0a546ce806311323ea41d8880524ca09ac74d842d02f605fc15c8ff51e6e074c0808d711a7211f47fc43d38106367401b88991a610ba60758f6305d206b40d48ff9061b139477842e985d23fcc23d80ed1fca0a5431680e71b3a018c0708e37006e020c8f087231a62039c6ce80e11c6e03ac7b180ed1fca02f446a88990b4a0174186802f0b0e1792186c3d30b66108c69b8e9a85d303b47f2829501ce36740708e37006e020c0758f63018a02f4673839b21ea138427484dd1ff23bc423e81ad1a6208b444c80f121ce22e20e5cd9d1fee1d941fb90cb1fe1066e18684d4825b332c365409b8336026c5f982610fea3a7a04dc1cb013610e474f819b1a7e04b425c85f88397072c21c91651d3d072e0e584391d3e066c69f812d0136061c2fc41cb833634fc31484391d3e148417484391d3e066c69f812d03962d940c386fc839710e42e781870f9901b60e58bd900d9173e21c8e9f033634fc09687b91dbe1a44354883321563a7c0b985cf0a7a29d22e7c5211f3d10e621c819a886305cc21844398b9e1efc21c45cf8872173c69f44b98d7612e22e7c70d0a561aec58690ad1cc910e669f870d0872045c4a786dd01361c3474f822902e641ec3748c8d1c16043c3c981d125ce080c3c785cf0f563c9a21ccd3f0e1a1c4c36e84390dd11c4e69f870d05b6222a25cc4b9215a1c4a445ce9f0d762404196820302e61c2c25c470d9d3e048438647b9988e14ac64044398872026c74f817320f63f5c705810f066207441b487ab0f1e0bac10687b88feb08a4011470d988a14ac63f459b814e0f3423244478a421aec7368f1a86a70d4c7f641e398ae2f1c59d8b9b135e321464841a19c222cea090c1212292382c080812d12024c2410b82151b0629ea090c025015614ec31381e311ee25841e58121034224040b789868243189c0f188f7079614ec4b08121088d078e0f1859b0a764a2c0558911024205bc0d0459b8a764a2c0f18901015614ec2d2898715f6222a0f1c1e3015614ec31383cb0e19111e4c38900825b240409685a50fea23dc23f9309058612ba096c12d011e02f406584af00d904b60f2812c86ab00941aa4443953e394a218c4431a090e26345838882630c9c63981311e5a) (q (ReplayFast.packedGroup 6 0xf8c2538ff680b701047f98d9d01323fdc02d81511ec5016e2298e3708823fd47fd8473072a1cc46ce80370846016c3de8723012e05ec0bf8da91e6d02660208ff302a23d8c1f1813f1de1010602d8ce723ba026479b804125e203c408180ff1de202d42be8abc816b06bc1cd83d914ca3fd47fc924709fa089a020c05b07360f448ee853b2516010402d91dd07360f4409080b50afe008a05acce709ce0412020c05b23ba0e6c0198dab00b647741cd83d10242026479b8ce709c2055409f81510a8a36747788f6301f201040fc931c80831c6c3938063010a108c0008fa90626010480b825d1c6e3f947fe845322860b24094828d24a1026602d91dd07360f44312800119ce02340808dab01323d8c27081551ff236740d6812502f614ec0c88e3724a600dc26e84e707da1d1413384af10f215947fb409982020634442409587ee05546ce407b84d63602021c423079d0086274876480274bb404b4001800238dc06d8d9d01be3f940218ff900263d8c0dd8ff702d23f7c0318087051e2142000c0431ff2004c7b181ad03763fdc2b2846f02d2008424f87df0ec2076c03d8e9b00263d8c00080c102f605fc0f6402183763fdc21a80211fe101ee0dd8ff700863fe40098f630aca11bc0b4803f0306096c7f8802116a2025a010c00103763fdc062842308524cfc7fa4013818a03040618c9301d238dc7f282b900261c9406080c3018a324c71b80e31b3a00dc00081bb1fee1d3c14180991fe23fd4211933e8027030406180c5192638dc07184f31b39000602180010d0606ec7fb84f70026008479b85190d9214dc03d8e3702fe06047b18e9b01c603a47f2809500b2016c44c8fa905163fc413584351375025600084f70026008479b807b1c6e060474d81031bc901ee00084f700423cdc009817b01ba3d8c0be8e9b02064bca010c1bb1fee010c7fc846f00020c947f781b91fbe008471b80db01be03746ce8fe51ec621542b283650ec20772010c001064a3fbc7ef80431ff206e40dd8ff708de00847f280e51b3a018c27993b4804300047ef8087064a3fbc14c80431ff206e40dd8ff7055e09940108d9d01c63d8c2b2823b06ca0772010c1bb1fee010c7fc846f00021a0433e868302d2339c0398063006e3854571904f11323fd421a897f1fe1004e0dd8ff700863fe4237816903a638dc04181ab1ec6038c0748d9d1fca018c01b80b500263fcc0d984e91de201ec8218f370572072c04a8fef00421c8203dc03700c6020c3a6915f233e1c9c928807b056202520e5c325000106ce02180131fe63fe40db84e91de102d60d58f6301d2038c0e98e3700863fe417480b5039608bc7f981b31fe90ba60dd8ff702d2010c7fc846f0a9a1ff43ef84a4835706ec7fb80431ff211bc0d5425b886a2d4454c423b80863fe40d681bb1fee1594041846f0eb60a640e5880900d23fca0e9c1bb1fee010c7fc846f01ba3d8c0d5c565035a1534400876303b5010e0dd8ff703563fc40218d9d17c61c543dd87850369010e0da81ab1fe2036c71b804303763fdc21a87850f7a1f2c39181d2835706ec7fb81ab08da06d62708ff2835700040dd8ff7035613842728ff31de206d46ce899921e2491c1928f36836b115c7f941ab9fde02f406280c303563d8c6668fe5052605a427084e51fe63bc40da800c83573fbc0b481ab047636740728fe5052613842728ff3001a3bc211dc1bb1fee138412d8ff283a7036c71b80e31ec634dc74d80c1012e074c0bd817f09ee07b611d8f36800306ec7fb81ed1fe60ba471b80011fe210d42464213899a127a000c21305d238dc0dd8ff700a20e6410980e51fca0ba471b81bb1fee07b47f9846d02d200047d492ed10090006109800119ce014427184db0d0a16843be421385d238dc0dd8ff703da3fcc236800102d2031406080c3017a36741d38f63199a3f941f2821307a613b47f8841b0b4a3fd453e856109ee32da25cc4b90e4913b60dd8ff7091b1234266c7dd097346143c243d39fca3ea41e991db1009106e1ce85a522fd0f9605e80c50002030c0f68ff305d20e9c7b18ccd1fca367471b816903763fdc2118429086a3fd47f8839d07ca467c2668d7707a50f96211800105d238dc0dd8ff708523fd421a8ff1073a095c79b88bb0a1e02f406280c303da3fcc1d38f63199a3f94236806919ce138c27286851de218140d78d711ff90e9e6ce81bb04b63fda197cf37205a3fd20e9c0c11a6e025c42181d285d306ec7fb800103da3fcc06d8d9d01ba3d8c12dc4e507c63bc20f6c4e1000306ec7fb80c50182030c6738ff908de00042b28f6301c6324c0748d9d1c6e3f940098ff303da084c27384dd074d084e0b481bb1fee49a426641ed8002004c7f980c1018603140dd8ff71ff215947b18c931c6e339c21184291fea3eac67583d88027030406180c503763fdc7fc85651ec6324c71b81ed1fea004c06080c3018a06ec7fb85651ec6324c71b80e91fca0ae406080c3018a06ec7fb85651ec6324c71b80e31b3a03a47f2846f02d220c43929185233e13341e9878507ca3fc42d885a50bc907b60dd8ff70aca3d8c0748fe50182030c0628c931c6e038c6ce816905724a4414140019ff200047f982e91c6e0cbc7b180e301d206cc1178ff48367038c6ce80e91fca06ec7fb846f02d2004c24f87db0e460ae4418401381d2) (ReplayFast.packedGroup 6 0x38dc0238ff100ca108c75b817b03b61d7c8ba806900ea03a2034c03f1fee011c7f88065001a3fd41cd80dc80cb0194778806909d201d601f8ff300ea05243b24075801a3fd41ca9185007e18f47fb4069807e00447fb8565001a3fd43ee90e280cb00f474d8011007e3fdc2b2800d1fea11d425192fd0fb9011e01f80171c6e00447fb8565001a3fd406d886c807f00f474d80691fe2011c0068ff5007e3bc40328d9d09d23fcc982809480cb10e401fc00d1fea00f474d872d00ea3674032803e80eb43c438d803d1d3601a47f88047000201cc03b90c9260901a600881ad007a3a6c03480b71de21cb48ba90f10ebe1c6c07c828d03b20d8c8958d9d013201d207cc011016e3bc401e8e9b01e600347fa8475035a05aa05bc00d1fea004423a81ad225602dc79b81c31ff613a47f9839501f225e48c2873081f7108c25340f9811a000414680d9090a03c67fe829b1fbd02de6ce803d1d36018c034800d1fea004423a81ad011213f4585880f22be499c928875b051a07641b18099856a0c747f24069807a3a6c0bd8183101a38da008cff909c200440348017007e1d92034cff90083000486f403fa4fe38da008c0111ff1005e01e8e9b030600fa008c4e11fe600347fa803d1d3613946c981011de10036006801709a900360068e3700823d8c01e8e9b030600fc0088ff1008e03e421180fb1b3a4c143b3401780823d8c0068e37007a3a6c0c1803f08fe0004010873f0e4603c4254400d80823d8c0348ff9035a02642228ff700823d8c0348ff90aca02dc0068ff3089e113467381dd06c600843a38801002e1b343bb4069836a00360208f63013211147fb842300223fc40068f37010a069c03481050206023c000828d01b2073414c8fee80d30fc42368069242d00360828103013211147fb80111fe20fc423680411ec6023c00081c701b20a342728ef103520032082c099088a3fdc0088ff107e211b40208f6308463fe42b28212820702642228ff700223fc41f8846d00823d8c211803d1d3612242058ff9016e06b42b281db093e05ec0be87d91e6e250c76d8ef0813303e47fb80411ec600447f8803d1d36026427084e51fe63bc423683f11b2a0406879872c813301047b180f91fee00447f88ff9035a159405b81db02f6217c6ce8be301321c5205bc0990eb5010600080411c6e02dc23f8445095902de05b8ff681ff13dc21040b780223fc404c871517c6056c6ce409980223fc43dd91690f0a03fc7f9404182b60244041803d1d36000402081811e6e026424383a309c213a400a8ff91de20a3407981b7229611f47fe87391ff502666ce80111fe200f474d8ff3260a154438a87bb22d2365405b893306ea0c32020cd9d007a3a6c0088ff1008e000401f847f00824c1491e8766808300fc01e8e9b00223fc4023879f09c2108c7fc8041012d00468a180111c6d02568a68076807f3fdc01e8e9b007e02546ce80991fea10a493987670e4a1d948ba80ff89c200847fc40998022026204ac0991fee00f474d815b1ec605247788095007e03fa04ccff71fe235a46ce810101323fca080c4b9153103fe214872d1cc6025a04cc03d1d3600fc2708ff900421cfc3918a99012e3fc4211805123f102560088ff480831c948ba8021807a3a6c27480e880230e7401e8e9b0022008427084e91ff23bc40db83750e7e43c4391871b201a3674028815b1ec60c5469b401180223fdc22080f88023004404c8d9c802301047f9846d007a3a6c01f839d00ee1c5438f87bb0fc20f8400880ff1de213947fc809502023d8a04ac03d1d36060c2b2809482030e747f98041007a3a6c01f80770e3e1f8423687150f760f8400880ff028a3bc207fc99921e211b4923836d1e6e3fe491482568133450c71b8041073a3fcc236805107a2108c01e8e9b02b605247b18ef11a6e06a404c872080830e7424a803d1d361d94028914302b60f4471b8f630292108c69b92ff1de1008627080011ff200843c480408043121c000802121a213dc07f81371fed03fe01e8e9b000211bc2748ef105de159424e80ff1ec638dc0c78eb68043121c00084230882112c7fb8e3708de03fc7788789004103fe041803d1d36000407981b722960dd4146873f002a1c8c69b8f628083367401e8e9b00723cdc07f84230882112c0108e371de20604020809681ff0e74000871907a20f3c7fb805d02220ed2032c1a9007a3a6c0798065030600fc044800119ca33a4396873f22ea43c4391873b0ebe34dc08e8423085a3fc402883d109060e2c7fc82050e0103ee01e8e9b088a03c471b87250e46020c8ba81011e6e03ec27480fe8203491c21c40fb807a3a6c07d84e501ff1cb477840fb9fe601a401e8e9b00023fe449981ad23c20dd41468ef10386377207cc47f000212a2078c03d1d36108c2228d371c6d03a66da8ef081bb108c21483d100ae38da06dcbe323fe11aa04ad00d012a1c6c7fc87610a3d02663dd916907c200448cd4095806e403438b871b0e461d8404b9273118e108c19740419cc6491a01ec0411fe205546ce803d02a23d8c09f8ef10136043c04a80770e2a1c5c8b487b7115a04ac00880fb0132163c9c883c90846134c25387ed1fee20f435683b4812b01047f88001012a4c1405ad0c91fed02662f48ffa80b7108c38c404180823fcc0aa8d9d00b6054409f8f631de2))))) (q (q (q (ReplayFast.packedGroup 6 0x7b451e81e30a761b8c0ce81731441078e0f189dc83db0bb40c38a3113ba131c0f1c7b50221077660492e6830347dc0c041db8a76166a0cdc38f0335070e33c81c28383149c0e041438a4a050a0e9c00d1675001e320800683971a8c26041c38ce6130a0e0c61515dd06fe2c2860283770ee41a141b58a5e09ac136818a83670b6c07c8248835f1a5456641ab85c239120d3c5fb170d066604d8fe7187906462bb8770826304c4217418f86ae4542032c7e70fe601920c6c121134d060e43f86c90725060607c823282ff305c48e817f178e31d459d417f8d6232b474b81e282d737cc51e41699e7e0c720b3c78f13e5054665e81419a460fcc68e413f98ba2faa09bd133050904ae54e85aa82532dac50a8b0926e62a2a092c945066625545248962823b18743834105a25a242a081c68f1ec9040651f89cd136e083c4f240b794a628d45588209165d025633b832680ef38146b5401f8a2a1bfa006c095166a040400f80b7012a2cd411989dd042a15fc068861f14723a5c59981bf159e08ac006832300eb0d343798816803f02dc00f868700ea040c357883700ee4da425e4077803e1a1c03b84bc8207025459a8101967a02dc2bf861f003e2c6c5868b2301ba46ea03ac95b016e025459a857f0c3e2c3400f8b1b0a4a12d43438b230d5e20d441b80dd0fe612f459e807700ea2b7421e83fb029901d634f8074812b04042f58b0d003e2c6c29284b50d6a02dc3478687116e1abc41a883b106620f43f387f3102a201c0818105012a15a459e86f3069a10f41a085ed0be22b3c4ee8b4d0d2a2ccc337857d0d3a0afc1678ec0820b007c58d8b0d0d5e20d429286b5279d040e2f586af106a1fcc0808b23161a007c58d8525096a2bf473788a3087a2cf2080cb0d003e2c6c29286b50d0e1abc41a881f0bd61abc41e8807106a1fcc3f3804515ba2c8c00f8ae5012a256c2b48b3d0d4201dc03a401f82022cd4359801f1cee2c3457e85312795040605b814d116e02dc00f811101f225dc5918b0d15fa0fec17f834281f315fc0688215042e483c20b8032803f007c1cb80b681e31a8c1a3401f966a14dc05b86250d1e1a1c45b80db12b603c43658b2300ee2cf48dd8835106638d48558a4f22b62b3c00f817518c5007e99485370c4a007c07d80f91f3e03645cb853d0146209c1458331131103ee1a4832a803f05dc34785370c4a007c07c8d49130e1da414240f98a6e1e8c20785d319e644f200fc01f18aa25d448840f1816e036c4a98b350d6614dc34793cb1e72192403b86f481b704843fa40b7964602dc06d8b2b161a04f457e80e9a2b6045a06dcb2b1666448441e8807106a1fcc3f38b0d027a2bf429580e901b62cf437a86b1173e293c07883af1342033c33988d681e32c3429580f1080215a206dcadd161a04f457e81170d4e2ccc89088350fe61f9c295807709422c6c4d086b5075e2e7c52780f100ea256a05bc0db161a2cac09e86af15fa20d43f380e90b0a03e41d789a1097e25ec05b40f981d22c3459586af107a201c41a87e7027a2bf429580f910c20ef425986d9134103e60748b0d16561abc41f87b1107a201c41a87f30fce04f457e8add0a5622cc45a803d01e2256c0eb8b37125220740cc836e81e301940558c41163503a6586852b01e1036e586852b1656061c09e86af15fa036c1d780e901e32cd46bc8a4081d320f44038b0d0a5618844c18585167a03742008b1a81bb12d44a340db961a2cac0c386af106a1f9c09e8afd0a561cf44d08d79097e20442c280b78e122cf205ad1e3166902668ad818680ef3af404c8b1b164601dc58684b50fe61b043f386870d6a026c032881f012a293c5cf8b2b1dfa029c2ba8d750dbe352204cc0770de602642fe80448133390403b4095966a35e40908f3880ef1b3436186f3164601dc4ad88b719da12842078b35008a1acc4fe8d791e720e942be84f080ef2b744ad81d7161a22cc45a8b1b00ee0bb4357881d107a20fc40387b112522cdc1b7846f0a860a4c8c891b280ef2b744ad81d7116e2b3c02281170d2a2cac5c183610e52277203ac1d7103a1abc1988bdf107901a6115800080cb12d42bc4047814a0a1a020c68d028100fe29c8430807b00e410d82c7007a24ac5568bc114622cac1048f6b0fd22e3435286af1d92112441d82cf06620c5c3b98e0c807b00e410d82c7041600f401f8a4f14de3dac53185e90fca3f1c0ae815f1ec2365c1b283031f9900fe01c803d0416086c01f8add0e521f9201fd0bb007100f647089dc807331ec10d86750fc900868248def049e3f7200bcb390ca900466388c8b0a8232a2000c0391ff2005c7f8803f1b3a0044000802121e21c6c5f180b4807313840084017807e36740318011001a3fd47fd825d1ffa11dc27084e91ff23bc401081b722ea0af47ef401180223d8c0a2803f1fe600347fa803d1d36367401c8095007a3a6c00b8ef101e600347fa8ff3072a11cc0088f6301121d9416f8ffd00823fe40db836d0e7e1d1c3e587c5080a0f9c318914a807f00440ad8f62802f3bc400b80fb1fed005e211800d1fea00447b18429084a38dc7f880570eea16e40bd8f37035e00f474d80f31fe600447b1800d1fea005c39f917522ae25e40b3828d09fa3fe40e08c93092203c200bc1af007a0dd474d4011807a3a6c0008011035a00fc7fb80170aca) (ReplayFast.packedGroup 6 0x45d40a4872d1e190076040927f1cae43648be804d1f8e3aec00e9075006a419423c82110e4a1d7c0a4815b1e1a34847c0806b01e60ec46ac81d9229640ec1308363051a0b1201ac01d20ea43640268ebb24fe395c0a4815b1e1a34847c0872d0b661cfc2b2872320e6016c69b401d806a49fc86c804d012e007468881b320e6056c6be800b0e69025e75d815b00d5007600e803589c2419200ed0d90f12416c01a801b24fe395c1c6801d1e96071c0bc8d3909ee41b4239842d0f66100a00ec08124fe395c86c801d0f12416c0268ebb036641cc0ad8f81071a45f47e3803501ea05246be8f0d084635fc04b82ed0e4206c437b9053243a0002108d175029236d478641b38f12416c1f8834281f31a8c9b540db869a1bcc4a88fa318e6027c19581c718b90226870821111e5021e032879d10063eb2040c91f1d7a247c04086ae810b1884206834f0c0d020e0c08248810320cc855835d010203e406d808311b2124c042818d11d1021604180f911b220cc85580db107e1ec447288a10fe61e3c48f8085011209e410182e50e1619b435d8506810720cc85580f901b620fc3d887f30f1e1d4c48f80850112020c0438f3b03660c3c101834904ee23d41b5884f05d6045c438810f1e7e02ac984914921ae38fa1a4c089010a1fcc79d875306ba0e0c1b1808311b6227c427803f10d50c3e04480850fe63cec1ae838306c6247c187825f007e236a187c089010a1fcc79d827711ea09e61ae891f07060c3c08b427789260d720d9c089010a1fcc79d80db0366163c1ae834911b506ce1ae80810319036e13b80db040609e40d982030efe0e0c041808706c209ca13cc77f0706020c043889304e60adc44342778efe0e0c041891704ee224c13c888684ef245c3bf83830106021c0d987a504f222020d9c891111a022404287f31e7622543a9835d0106213c114886681b71fcc3a9891f010a0224041811101b61dfc1c18083010e06cc4508a25110d06ce1ae891f02221fcc04280891e7606cc25088f88367249404480850fe63cec48f811106ba35cc47c40f9907e1ec448f8423071e0e5407c81b30222245a0d9c089010a1fcc79d878f0efe1d4c1c18083040609dc44a888d1b16213c175888f1c9a219a07cc089010a1fcc1ca8f3b084606cc10180f883670d741c18363123e044412f803f11e903e6211878f0ea60d740d980f91b160e2c01288c281f31fcc1ae8081115203e41b541b388460e641ae8081036622a21ccc395011202143f98f3b08461d4c1ae838306c6020c427839911ea00fc43b439986ba02040d9439588461e3c3bf835d123e02044748111040609dc44988a11b1606cc45f42778106021c13b438f923e02e43e98395071e3a5c478438f923e1f4c1ca8619107e1ec41ae838306c6020c043838f15ce14d4437803f1c86224c087878111410e3e48f8619106e1a1c2eb88e486bb0d7448f891b1eae4d6440d435d92360e3c48f835d103620dc8dd892486bb247c1c18363008a0e3c1cc8919010a022448b8925237620d43f982db119a12fc1ae43998112021c3008924871f0e3c41a891f07060d8c02286a1026a0b6c1ac8c4f0732155464d88410cb10e663f9808501120d761ae88f887070e0c1c7c6af123d0e0e4648383071d0e5604480830c3242121c7c91f0132245a1c1c8350f1e1d4c8ad8382871702140418869109e22fa1c1c91f116a23141c1889b26e6078a1c1c91f010a020c6c582030222048443d884f11dd0dae042808906d508be0c6822e81b72234449884f1e76219c06d889486d7228479d88a486c30adc0f6435d9e7623ba1a4c18111bd0d0619682e306560d7409f4167837e034209ec62306d502e608b858f013602e461e8fc310ca1cf205cc0b9027a163c5a980b9022e2594024818706821c3c25a8c07007e29fa05cc11701722d54356883516aa2bcc0b38a02817302e404d864e868f14ec310930108ce029c1774341a176074a199c08f0192032c6f0431b80320c6a197d117069a15542af855d27861fdc5cb8dfd03d232d218dc02923ee0bfa18bc2eb03a507ee311821f03f60ba218acd1f06590c3684b90a107ee37b217fc6c9043e2372177c08f08210ba63048aeb0c190b7e4fc893b03ae28b215fc68f105a399a15ec15f1c2d0ae634986a9106a20ec3c788150b6a0b9215acbc719223a944d742b18d860aea14cc2e503a50a3e60d8b3102424e9200bc3c70d3e357c00b86471bf90a0e66386ca83ff22ac194402183fe2564010426d92b20a12135c24512b20e0a133cc9d16c1096e0ad831b16962b5a12bccc9064d08ee15b8aa4845f15fc63288c10ca6110a0e2c16f0aea153c27f86211a92071430442278ade1b5a0c6c35500ea0632109c5230a82234a107c20d03d90816309895e83c7078c0878d4f13b907b651d89dd03c6043c5158d651431078e4ee8a19013628ec0f181ed13d601143568f6b106a080c1028a0d022228c4611916e840b27ac4ee911d1272045c1148a31144208d41d784fa83db026c4ee8a3b1432078c4fb8a2b223a24e434686af106a20f441f88370fce1fcc40387b105b6390c51086b5096a0f7c38383af0c2207b43a085411d2e28f20f6cc231c4a283c1248a3683c7078c8ad89ea83c7277451d8a19223a24e40f28a1914761a5435488350fe61f9c176818714622774515911d1272)) (q (ReplayFast.packedGroup 6 0x12bc0af8669236e0aec2708d98808700e4009868f0ce619dc89891090c5a462c4144039804e447c01c801305820b0c0218cad030e1a3c65040438ce21afc1a24039804e1a3c10d80390cea337c1b88cad004e004c493863f058900e634781b9030e2e3c05b8f6b165d009e04a80390086035c362805f23da0a949db831d24be05640134043a3da0c8c347821b19be19d435c8101037217cc05b833719f900e633b8039054a0a8c6274039a39a0bb4009831d24be218c013834322e6337469391b71a22175418183091a5e345466984710542096a013c68f007a09841a185e91a4e331465e83f7226e347411280431b01004e34785e3002634441b880948027447c33886bf01ae47b496e8d11026a334c009826719ba00e4153802710c608ba01cc2ed0ce21afc69786ed0dd60d7c1818bd319e2349c14f847104b5004e3478013007219cc7c98c6508aa32fc69740138ce606e400986c5153e0022009c1b908aa34bc5748caf223e33d40098ca30d1e325c0dc8ae90d5e20d440591d1183e0a6c07681d2853717bc2fa86af106a202c2ca8203129503b64dc89a8802733d40dc868f002618bc2f78ca1167a1abc41a880b1f9207b2009ccf5195e1a3c59a8c990d5e20d44da89b9135603b414d801318424ca4638852500ca008a14dcf3f12c9004e06c801301be3312076c6772585004e14d80d9276e03b465e8eaf1a4e00dc670913708e2004a117cd27197a0d0c8db927b07ee3472116ca9f237d021e2a0808681ef207c35e885701750296199822e80c31a2435e8797103e215c3cd86970ade018478a92e7066e0be41d080f70c7218dc116409f813e02948a882db06ae0cb46b7816f09fd0ac604d9284837306e474b8104837306e415842bb964606644cf41b985761abc41a878f03722eb4101800d0afe0b94167861f10fa0d061ac8c4e857704fc0dc8bad04060034108cf6b1bea00a20dcc2b1191e074c00b810505621abc41f87b1107a201c176813f01361b3415d8199223a2ec40eb8b3722260dbc2b581b9052623ac8c88210857726ac357883501361a1c359881f0c2e0d3c2ad42b19d2e04fc0248e2a8403207c35b86b30ca22cd20fdc08f0275076e29d80a12246067a0b6c2e10659029e053853b0c4205b4046805d0a1a255c23291231a5a31741ad9257245904fe74b813f020a005c34f803d0d1e47dc15d85fd0e6a07ec0e2853b0c3e076c36786ab12ae103476641fb820a17f400b803d03f6080415886ce8403005c01e81050f8247dc2bf868f241208043328d8885773a5c0828017027e00f48fb8111225a2a5c1a0853902e643f415d80328683005c74b813f007a041434f84d903f7187c8fb857f0d1e1264482812b119e053454b8703065a411c32281c5267d04fe08285eb02f6005c1308623004a00fc51c808b237e0a2495885e306464b7402f84972046395c000829703ea3a0c6e2804f03f6071418a408b8116027c052834102de05b409f436b831a020a1a9cf6b18761942082c017008900a67b58b6e802f0d349e186f3002e1a7c7f68029172e171c1974017802e0414263801885ff44741ef899c81f315f407c91f90b5109ee079822c820b1bcc34f801702220064011834d005223fc08240198d3e0d349d988ff1d22288a00bc6f306a60dac00c80170045079e04d8c30802f0dac37982ff0a76465488f83fd002e079c13d42ff84b200661b581e5069a0dac3798019070e2e5c65d80298dde12443764019811a00a400c808b05fe067a1b5c09906c326944de800c86bb0e7c60142df8c2e366c9d041eb95a208ac4ef41a7834e0b7a00ace0303d6005419641a7994a069c1158b4703ae25aa05dcf151a3211f419b82d10f621e5c388836706d2362c87f81ad017509a635a8268869f24342be82db1c5e1a3c1878de2842311bc10841c798020442037c06f038d0d265da911d1b4d0c6635788350d0e207c57386b518f10c4608e8c28861f085c62a8110858b445c511834d11fe008c2af8de8851b1a3c27a408181024a0a13ec08104f909e6040933884ef020484a426d8102454a05dc081017508b6040822c84cb020499a425b81023742129c081229504be040812e8493020439b423781024942108c0812365076604082368367020485c41b1810244ea037c6a522b60b6c8b985c9036217a4163834303b201bc0d941d98bd2170c0ec915b162617a40d881110b5e0f342de866522e608f46ad406f8b86172411e917304461a9416d8203152e4b5c8ef80cd00de086449a8055127a09241088d750b9224f48ad82c71c42172449a82ed04a62b0c0b08d5906221c841b9904c84a71a948ad82db04a508462e485c320ba1a948ad82db05da11ec1f982111aea407418882651e0639ac56182538046096a124c6af10761dcc12981ec8423020449b82ed0632412c0a28c15158506ce96b81b283b30b6c0ec88cc83630d0c55c82db22b606c40e941d98cb213bc33d41c785b622ba0d9ca97019a01bc2e641b198f600f434782c7124207b410481b11f72329454b81f7019a1a942be8dd5263a17320d8c5b10bce40ea098d05b1e4a419207ac92304d90396073912b095645f42d740e393262ee206dc0931d61025e619911d133901ae7b58b7a80b70d3406d8a39026100d61d183ab0bbd00760aa801d01c63e04072927f1cae3aec97d8d590e4a) (q (ReplayFast.packedGroup 6 0x149458b8065183a2d6c4a0845b120503ae2918541165235b48728407067e0cf47c58277046e1f3c8af874b1a96140c2f684bb080902de8dd930c806f03dc3b78695030e00dc35488350f1e311465589a4806f00dc07580f711a2005c0c380b703ca3dac4b691bb106a1fcc3f386b10a76079c12386e3020308a402f40b7971e02dc7b540eb84b200de01b818706c100de07b8187002e00dc5c786af106a03ac0f2809b1892382c03280ed82e6017a075c343002e320c357883d100e20d43f3878f02ca307410189091e660744087938101da312201bd1bb106a1f9c01b80ea81db2c5c02f40eb801e0f3c0f28165030e0d0c25385e901d610cc0f7815709c2139c26e830d21ce087c02a935300be15046068b17187900de0bd826106c602ac0f2914901da17a43348dc51cae3e0401b85d10f0503de0c38b2a81d7057c07540ed82a603ae2f4801c81cf017c1cb857f0c3e4c3c0a640e38c3e066c34d40d5868603e425391f915b102563119151013e0bec144404d8d621a34026407b813e049a035c2b70d1a462c852405f80d631c404a8c7700be01ec09086af106a1a1c3598c070c2a0bdc40f409598ee017c09f805f00f631dc03586af106a202c63c889d18e231a410287e305ed01ee04a806b81aa01ec0358c7717722dec07380e3035e017c09f8c7881cf009402f40d580f631dc0f68c69022e07248568b1a80f701ec634805f004a03540358bb881ab31dc03580e30d5e20fc3d88367012f0cc48a8407b80f607b41068b1a80f72c6c03d806b0b1e00f463b86af106a3ba4087806b00be34f4311858f18ee07b463690ad0b0a027c8df81c9045a47343ae407b80be01ac2c7803d18ee1abc41a880b0ade418c2cb81c9075e02ac47b8169237d01ae035809918ed01ae634807b153631dc58d81ed22b6082403540958046017a03dc05f004a31dc58d805f0242301c088820304c2005c63c869106c631c48dd8615106a20f43e9880718c214b46198f5b02360d0c11c840712120ee42a383dd087d019e0ef8f0080bf017c63b4061877a0d0a02fc097163501662c7803c80a3065c1db812706a23cfc92f404d80c203da024cd4105dd00b62c6802d05c205b40678f9880870bb40248bc1009a0bb40228f6b0406097c02183b70079010e1768d4f0092010c409404d85da010c02481b9165d010e021833705da011434a86a91052214c419883f0f321ec41b3829508fa0cdc2f59307035a18ec3d387ff0492099403382f4808706bc1768049066e1a540f189150d5220a4429822b106618dc5ba8799035a09e43f582f522ea0b641b64031906a20fc3c787b105d605f48eb4027801e4a8415d40138b0a48b2007c00f0292009a007c00f004e45cc018804300261b1435f80270d8e34bc6698cfb1a4e0a54238815b02aa337413d812c8063039c86f400f804e003c0738195004e49fc86c804d02be1b14009828b004e1b1c34786bf19be0a0c660815b19ae068c326400f8d1e17a402180270ce619c4140803107d6003c2ed403180620d0c36286c70d1e0f6468e845d1301010e013815f004e1b1c34786c5068634440218d0900a2340c12e85c119fe0f64270845d02b63434125856519ad0146684834300a20fc467f4051804e1b1c34786c500a20f3c1ea839d24fe118a021c0e726f900c6013868f2229009e0f680270d1e00c4009868f0bd233ea01dc3f7068500c604a824d0bd233c2013c0130d1e1b1401385e3197a33ec018804319c20a1412789c680631a3c130821b002633ec670826319e900ae0e981ed041615ca013c68f0056009c2f48030805700ac2e48cbd03da093c0218ce0806346dc1a1402b802633ec2e480131962009c67c8cf707ea0d0a013c34300b2009c00986c70d1e1b1402f809500c617a467d8ce1049e00ec03d81411a3a0bf418580310056405c2d88481002633ec38a871722b21c8c897880519e2331415485d501c2451c69780d91a4a0a540d28f06806312040098cfb09c20fbc1ec84e91a5600c46928d2114ce11d413e8cf080f7004c67d824f0d1e0f3c229842300f6331202fc14500bd016602c8095a2e632f202cc05922e634440098cfb1a2a0a4c34786bf02ba0e1c66e803d06ca098480c405f81d61e1c257848105010166013868f0bd23382013c059004d010e009868f0d8a07dc722821a804f0d0c8b98151008645cc009868f0d8a120465e8cfb00c6086c24b826107de16c427084e91a56334c0db80270baa33c4126805f08ea34948a3828680bf0a440ec81b105da0d8c1914027836e004c67d80630d8e19cc33886bf0d8a34bc2ed829508fa009c11b812d21e20dd202cc05d00261a3c362821b092e0f5c229828680871a3c2944039a01627b2013c05924a9004e8b98013004e0c84688401380261a3c339911f0072480c91980431a664edc1539108808700e4347821b2466009c0a783430bd234448db8ce106f613846cc82468073010c01382c3058200e436680130d1e0d0c2f48d1106f6017c2578d27076a025406a8cbd09c244dc6cc8ce1145a2c8c1068c8081ab1b1c362862a812b0d0c3398671012a177202fc343002619cc33886c501a9010e01382c100721b3488f80130d1e19cc33886c5030e010c0b283430bd2017c5cb80d587da2f342ee864b2362025641c91b680bf009c34785e91a220dec1a182c301aa) (ReplayFast.packedGroup 6 0x14405a810f0d623092087c09b00a2163c43a93ca816b1abc41a880b03fa197433180b481d306e404a80510e922eaa05ac6af106a0f044da80b4812b01445fd8051187206e4357883f0f6220cc8558835101620dc34380e9012a314462c8f471ce6080c62686a505ba061c16d8e2f0a7245940b98fd705ae054c5d883311e52014a04ac2db00b238bc61c81b90d5e20cc85588350fe6202c3118099065a01ec04a818302c6011c1018c0b00be0fec668859481d31784028c1b9013601441a1800d0d5e20d43f3878f0b1e1a1c074810f0c2606bc6d140e981d20164314853b03720572087c5990ac6207a028c00d022e1abc41a80590b1e01441018ee92352043c1d789490366016416d8e9701323cfc9618aa11f4906ce1108c410152087a028c05900a2003408b858f0bd20c841078fc6835f06bc6284059813201620d8c51700bd06be2c885330b1506b6247906a83531ac43e1922514a9062e0d282710315069635d826f1d4a1d543ab91070f5e0bac0da836e82df1ac429185411c12211432f87f11049011e0b7816701a2182c02385851f25068e3468844830705cc29c803f0656060c23488aa82e3022c09340a7814e05c200bcc4518a2005c3598c3d0136315c357834f03724f2c4198c5915d21bd45da90ab1ada1cbc02f401798ae0d3c00b85e708aa2ba4190907683373cfc6f54195852a0a7c12841878bae017a007c00f06b905f600787d682e3003c0e24169801e21220b2c00f0775057e007885c82bb003c3bb415b801e356a0acc00f0bfd0556007929682a7003c6dc4151801e378a0a4c00f0e69051e0078768828b003c9694141801e4c7209cc00f208d04de0078ea68263003c9504129801e1fba092c00f158904360078146820b003c5534101801e2aaa07bc00f218103c60078d4481d7003c8e040e7801e43da041c00f0d9501ce007868480bb188c7179151031e2f5c4f3402985b6020a00ec021005219ac0148021008601742d2801c80bb00a40a48029003a0084014927f0d5e20ec3e3883d100e01cc41a878f019a000403f820300860d0c07580e701e20fc42368f791e0640cc07981a900b903c681a8f7b1e0a394414880f30352094c24d85b281cf003c2cf820301e101ce039834307f20f6c0a4815501ce065449640e781360334000807f032a3dfc81c8f09052203cc0d4825324fe11e472a85670b6501761488252805300841018029001e0084101804300ba01142bf86af106a1e3c07380f1a72a4c72073c0430042017402280e70b4a0d0c1c880f10086008402e804501ce16942bf80f71696021476640f78086008402e804501ce169410186af106a03ac087878f0afe0d0c08080f681e3003c021802100ba011407385a5040615fc0788f55263903c61a184a70721039e02180f1021a0ebc13f80e680bb003c07880210406010c1a1809b0d5e20d43f380eb021e041408683af0b420174268827f0966017c094842b23f2138427484e7263a049429b81711f3e439c08481ca8253129c22884412652145c76691ca824b47e499490ca821b0d0c2d48433026216042be8138820b010c010859f0b4a1abc41a878f04060d0c087810101ee07941084101801e043c10181d102c24e5426f40f782c213a456140f18042010c1a186250b4e168c253843281d72ffc7ad402181d6010c08880210242008a075c10100be010c11a83af04fe2dbc0788043068608d41d7810100be09fc082883d100e20cc85588350fe6044401080f7187a0ac40e988eb01d6353a078c043046a0ebc080805f04fe03c2082c1b9237626b4354410180860444114802081ef1ad408040f183723162010c0430042074c0f981b90faa1aa441a87e7046a0ebc08880f1132e0e5c17f40f185a21e3c0dc91f70222447450c938306aa2a3a010c043022203dc3128f3d075e041433283cd00421abc41a87e707be017c29b809b1546134425980430afa03c207bc1ed16de003c0218343020a199408886251e7a0f3407b86b30d2a1aa441e8807106642ac41a87f30f1e01140e98c5911d60b449b982e7151e3cc461e82b101d6017c29b8d490ed24a5c09b889881ef2cd40868c508043041402185e71726266c2b68021166a1aa441d881501ee043688e89aa81ef2db450b8c4b15d216da010c0430bce266c2b6867f01ee010c08885e7008a189446e8d13020a2e4c35488350fce3cf4189824308aa0ebc0e981ed024a0a2c4268021258a055c574810d05fd049693f84591b2e4b141be863281ef04140e9855b0d662e4c35488350f1e0504343881f01ee265c265896881ef049441990ab106a20643c7853301ee04a42238f4282830b7c79c413f8a6e017a096c1b900be0f7c61e8d6d0236271454982091621046e0dc83df187a35b474740f7973a185c573853316dd02ee9388ae70d2a2dcc2138b62816f0adc53f4043817200de01b8343016e010c4b38ac9223a2da205bc1b901762ec456d80b7106642ac41a87e717861ac4022868701ee29b47908ba70452017c2928bc5103d02ee0bd81b90176229c5648b2f066e1ab470d8853105220fc29e81ad08fa1ec429f829501021504682805e817700f413081b9016e20d4419883f21561e643d880f716d2239c624869505a20be405d853f1e2a346419b90ff036e44341188637036503de3f38045007e22c402f8623096a)))) (q (q (ReplayFast.packedGroup 6 0xc740df850d17ed005e00980170085004e00680030022187c2bf8025008a179c4608d7502560ab46a4400d8006004400680b50372004a013d27f00fe0a1a009c6230149003600680b50ab607b410486af106a1e3c17582e505a60b54330866d107e1ec441990ab10761dcc3f9877f002600442bf861f0bd606e40138423019e017c4c88031136225c44a382b727c2475c12a83390676047c03182731d1a42ca018c1ed041220d43c782e505a60b5433682eb107e1ec43f980030022046408a8c4d176231649f0803106720cec283850905560ae2013c55b03da082435788350f1e0bac0dc82e50cce20dc343898506222b9c08e8c3f0232262a009d15b03da156c10482108007000c028803705b6004a00ec0731ade0344538813901a1004e0088013000e16140fd801d0182063a00ec011002600742c281050d4a01cc2598011006616140fd800701b2188402f81b90d5e20cc85588350fe6000c02891b90dea04c447686f9004d00ce2c281fb0186034c32b401d8006005e8ad803c802700442c28105024a106400182590079000e008861f23ee004c35285850006241424c812b002e0afc416823d02f9005e35280d5021a0c0407c40038022004c2c280810006044400b804f042e1694008861f0026161402f8c37094e0d0c1c886af106a1f9c00881ed03720c8416384c9127e05ac58b80dd016e2e9200bc0030222004430f80130b0a0d3c02280b905d1000e0088013117a1614001830f002e170448688bd23ee00cc27582ef0759005e0248cda8007004c037801123ee004c35788350f1e000c167882d046a080c14c40038022004c19080170b4a080c2c2810500be1a9403984b3026a000c04d81b906861abc41d877305da07b404a882b003a313c11185c9019a09443828913096205ac14980f3025e222200ec1b90d5e20fc3d8883b0ee620d43f3878f03da0cc400e8e5b10a620a461e8b23033221cc2a58549032a0a741ef83bf07660b9408982d304d900760b58c5906ce172c7ea40178026004430f80988007004430f801301320044009858500060b6c0a040038022004c0dc88bd000e053c25780e1002e0e5c867805f0b4a080c00e8ecd241a039424a83430d5e20ec3b981ed20de1a0c190815700ca088c128809502d605e46ef8003047625ba032c011002606e42c28dc70c5a1abc41f87b10642313c198882902d60d9c5e44045a25a199200ec011002622f4003814f095e03840378017a3ee16146c289870b4a0752009c013064600740e940138022038c30f8585002e04ac07c801109320ebc3578833215620d43f380130c5a01141cb812c808b0044010d1f70319005e00891f7002e063400880210b8235d2010c4a70022038c0108065008a005c10b82150b4a0d0c0dc86a302be1a0c03e839118fa060472f8f2c80fb49fc03f91be80cb16143208cdb090e371a022c017004a004200bc0110c3e00842d283430d5e20d43f9809b002e001c1cb805f008a0794091853b043215646ba814d03f220842e083fb028a12cc28085070a7a058c0cf8c89228e04cc0e7815507210116008801723ee161402281e103d2195a022c0110c3e00844158017072e017c0038423152e16941a181b90d5e20cc85588350fce080c07185b11aea053431686430b82046c02280c11c9205e4032807d057a000a03ec1b906560cb419882cf10523b244ae4065868607b403e91ab01be11341c8857b0b3a13240aa814b049a1f242588907037901161a181ed095e45f416483910e0a15ec37d84c90296093425882f3015a13e200bc011004244b454b85a501c647dc2c280171aea1b9c32185c10b7e011404b8065115608743074097952e14e44ab874303f20562032c14d094e0d0c30f91f7016604e43418129072203bc63e850b01e101160f081e90c1d005e010820303720d0c04d801700be1ad405d401786a625da008c1d300ca004407480210406026c3288f6b15022dbc0908e268023456c0dc80650dea03a43138011002e026c18c85370105005e313811104061abc41a868704021484041401181d201940dc81d30dea01143578833215601441a7801705b6004408080971ac226c204bc6f5008a1abc41990ab01d6321c04b882881d744741a489a90e5e03aa080c61502920de473a8c29182203ae8bd805e802332a488e89ab06f2017c008851081d303a40e9885b223a008c4a68617135503a6074809b15cd03a635788350f1e06e40f68687275603a404d881e81d3199c3598ab7270635ea05cc59f25ae44b4080408185b60412031c0630101019603280b580a20d82032c05100ca02d48dd88350fe6010c011900722ca058c02f8c7f0f42005a05ac1b900a23282032c03d016a02e402f80450d5e20d402880170a4a019205cc0450d5e20fc3d8805117820b6c69a817306623ca470540b5837201446508875008a014460c8ae70a62005a04cc57f23ee2eb433281c705ba056a04ace9727d10166075816480a302e404a8749016a06e402c86230666025404c86b100b2188c3578833215620d43f9880b00a20b6c8a8832d0662058c414845b0c5a182c1fd8f3b00be060c12f82030b2a238c4dc898a813302d40dc80590c460ccc04c80950d5e20fc3d888350fe601441e280e905b60cb40b1810f1c4626340c18047157e017a087c059040e07c205ac1b9012a) (ReplayFast.packedGroup 6 0x77c3b5400d801a00e2007c10f023604a2006ce970016008c00680990172033407b800f0dbe35d2007c32705c2003c1e583cd15a5003e17082e3098e008c2bf85ad068e029c011857f010a076c257400d801a0fec00586b501363a5c011814d001d0036005806d0d6a003404d831f1d2e008c2f586bd108e1e5c3fc850702c605b4195832d0b260b3c34080790c12191436f80f70bb2074c007839d1d25004e005803c801f03c401981d30416402a006c00b220a008a005c0131d2e009c2f5801300160d341ad800d0c5202ac29d81310db6011c07683252612003c06b831d0069011e006853b0156225c705403581fe4bba006c013001a009c01a803981da043409a403581e2026c35986890c26211c3f6843b07be0122005c0130c6a003407880270ae2184c009832b064e058c076867d00164c2401a86c1035500d637786ed0a7a18b4282807080170c9c33e832b01da058c00680f1004e15c4009800b0d8218a437786ed0a7a18b409c400b98de3afc00983270d0219f4341832b001a009c01a832324be37ac43191cd026e002c7888160806b17ac15386f10646442407085e311064d9468d402780260034130817b006e188c51c81711d2e022c07a85e32596016c19180012046395c14b81f51d06009c6e24025809a074a009c02501da004c31480ab02921bd41bf865b0069004e012810d01da019c01280ed065600340788039019e00940398331006e0434076832d0d0619f434082db0252017c1fd8fab0026345c89f82a90bbe038201cc025021a03b437281690656023c08f813d0de9009603986b1001a03c434480250072011c196832b0d020cc4632807b017618b41094047806e00e403f802500e601ec0238fe90065011e04083ff0a82003407885710d121a64037866d059e4c2c19487f9066221645944039804a052401c86f4804b01ec00680f10d1201cc0b1804703a6009401b85710a821ac401980490d320b4425a910b196501be04083ff01fa01b625a8048804b074c291807302c61ac40068025017601b4639862d00dd01b60068025017601cc0b180f10d120cc40b74047801a03c4043804700e61ac429186892125011e043816300e6352c03683fb006e188c8ad8046810f01cc04080490a46021a038c071012901be61a81a280db0ffc6a58bdb1879019e07d8393020a00fc02f403983ca382a01ac53b0156019c0768e0b01f60e4c03680d9024a04aa012c623015614ec0a493090dea051c056400d804a048401c800d00e6020401b804907fe034c01a854100f5004e196832b039a0b32006c039001a043437a8632801b00e400680ed021a004c07d8393007f044c08a89f4806b06ec0a18f59038100360908039004a003435180e1016a115401f400d8242160c8ad812101a600340708039004a00dc01a83af011900d606984a7006e020402483ff0376424401a823f025900fe25380d30b62179c851400d804a00e42d880b503a61a3401b8121007e020403983ff00de00348e9403587fe107c848812d091600d2046c08107fe07043e887f100e601ec73c80488073189c01c80e7021a1a7c0a793b2807300e4313808d01ae0a12046c6270072052c0a78deb01860d6c1428257054e19f4378403982960484012803703a600fc01c8f3f02a500e610b82150296053c04681d3004a00dc090803f007215f40a982db02a1054e101807f0d66402c0194039842a080c0a5812100fe009401b86b303a600fc120815502a600e20aac2db0681054e19180e100d200ca046c627011a02f4064865b1f8a0b2a0a7c53d03a61a340128037029e498c024414f824202020a5c0ed021a18cc00986e10655004e08680ed0256004c02f808f0cfe0ea43138315130e117c2d6412b81da04340954145a586409a0a0c98713a1029605284b6826735440998eb482731414040407f8a46149c03f4135820a018c02f413387e60d0a097c4f70ac104b627b841c80bf146402f412b8a36017a094c51d00bd0496205805e8247104c02f411f882a017a08ec17500bd046e20b805e822f103c02f41158aa6017a089c55700bd04460bb805e821f131402f410d8a72017a082c4bf00bd040634691e681bf47dc1b54077a54601da056d3c3070101be2bb86970d6206441ff84b510362c7c411913e80cb2f2c7f440638aaa017a028c31f01360cc416d832d0d7a42940b1875900a202b40c4404f80c601bc02780df00ca186413a40f983ae062a079c4b50a4a3ffa001c003134503c60018c9e8073000c01c40ef8006069a075c00303d503a600182b481cb000c0bf40e380060682070c0031949037e00186d481bb000c70840d58006292a069c0030769033e0018588819b000c5fa40bb800627ea05cc003131d02de001891c816b000c65f40b3800617da056c00315bd029600193a4813f000c60d40998006248204bc003178d02560018bfc8103000c613407f8006304a03ec003135d01ee0018c9080e7000c656406f800630aa032c00318b5018e0018b3e80a3000c4b9404f800626ca024c00318ad01160018b3080871fc485584cf104d00fe001828e806f000c653403380062e6a018c0031571005e1f484090759004e0c9805e800706e4001401184860914637400d8a8230f2001c00d00060044009804322b638bc00b8623007e01ec04f8f3f129246fc0048f9301ae)) (q (ReplayFast.packedGroup 6 0x1af43cb8001000a0264004820303a6038c79940018016098400080730d6200d40e98003000e456c00d400b809202042988007000201cc35880030062456c00b400383a6003c005807d012e3a7c00380dd259a000c03d80e501d236b4157809102c646fc79580370d660042002c0bf0009002e005800e800f001c0668007008a02ec01480070c22020402480330376074c1688e9d0029001e009800701e2184c02480b900c2074c013800d00fa39a40194013800e03c430980370c22074c02480b900c2004c00ac00500f9004e19a82f0801b456c001400783a60124009800f001a001c06e809700fa000c03d801502c63cac0ee8032802b36b407987548027003c006800701ba01f435d813f000602dc09a8163030a3a5c019400d801e001c197802122b600dc039807b000e038c0e9807d00920264308803305a21a64006857d0d460a346558e9d03ba1e343ca83af027e005485588071e7a156400981050d461aec00e8c7d0a7a1b442b385ef0076353200ec10507d613844c3810900bd004e0998d5109d200ec6338160801b01cc00380e30c22115405980e1006607b407a822b00d2055c75140078c220012000c00f000200dc0098e970016074c359801a8003000435a80130c4600340e9801f0d1a3a7c35e87b100fa025c04480488003188c00e80071d2e28e407a85e3003e0c8c00080ef1f02212c47e401f8c46016c18d80e6803b47dc2bf801c8027026405d8045019a15fc009801d81a228e4907811b0281004e066800b00261e543f68757009212d404080cd008a02ec35d80e309ae10dc03a80e880271a7c06680450176004c0e94009800600241a5811d06550026001800b00120b040cb915b1cb239c4022801b03a500260048681000600745cb8d6f0046007c022401d8012007c0cb8e71008a0072011c0091ce2007200fc0090d06000c09f801f022e06c48dc803e803f18a468f80a90511007616d81d30016006e74f803301c612da004c00303a6002c03986b1001200dc03e807b003603c400e80450202215c94f801501c10076313813f0c663b1c0a383268037074c005807d006e1ac43098049056607b200ac10502050026005862322b6037c1938197024e0b0c1b8814706ee01dc09f826b0bc6217c96281ec8007009400191bf00463cfc093820305b60cb4311802b01e2002c74f80d71bc2074c4a481450246013c05d86b108c1000e012802305b60cb479f8fa122a2188c199802b01e2002c048801d03a6002400d804b0152015c04e902701760d5c02e88cb1ca6047c33f82af0c1606c42428003002a01443a88d0f1a02336468583c31a0d002600580250046007416d832d1e7e188c199801f0216041c02c81c30011007e16d832d1e7e3e84311833309fe059c004801f00b10076012802305b60cb479f86230666002c00e801b005e044401680af018a00f2016c0250c460ccc011801d05b60cb40859151060a028c1ab805d081a06b4305401d8016007401685751715007616d9151060e188c00e84ff00aa066a012c02b013e39c40788689001601f404b802503a60374032807a804b00ac04f800b1d3e03c404b8073004a00ca015c1d3004645440158097001603740248e9f066200e405b8368807301cc3d587a90f1e1f9c855831705ce36341018661075e1b4c5bb80b480570084014802380e6074c005807d01ba025c019879100f5003e015800f004500ae02381d31d3e0374024803100fa00cc168802b012e4b9c3ca875700f602dc3c880f901b6069403986b5010204fc020402b80f6011c01981d301ba3a7c9739107009a00ac0e980470066037402481dd007100ae34684b704d21ac40158072809b011c01981d301ba3a7c1628e710149011e8ad81d301c600c40f6809704120bac3c787ab016e475a020c04902323a7c87092cd0d6a1acc0828063026a06c401b81630246213c0498080807302e40668123029900ae0319116802312dc019400f801e187c00240038022148461e800301aa0e22009c57f003a23ec11940118d9200160e98013005614ec002816300220124003800d006a01cc0f6803300f64dcc71e87a0802f00cc00b81ec805707b400580cd0022001c02485250d6a00d401980178082074a009c09703a600d4009801100660cdc16887ad03d9004e00680728023012401a8011002e074a008d15b012d003e009800b0046079400880ed021a003c0b6819f00a62fc2008c00b002200ac00586b50046161401a80f10c361a2429d80bf0276001402483fb02c6011a015c0d300710046005915b0022038404d802b043603c401a85e319c63ec411380ea808f1494772403d8bb2378201cc5e9094e00ac10d8fda806b002c018401785b6001c1b185250d6a005c03581ec802f003430e80810dea03da003c0ed00710016006800b004605b401c86b5008e001406281e500a64c4c00380e1070a34a404d84ff002e0f2c1d780f101722ea2002c32d001600340238023007a00d40cf8053009a451c0028039014217641d183a9018204bc0ce867d126100160b68005016207fc1718346809b00340058023007a3782023c333004500e6006810d0072023c05e80c70192032c4fa812a80730434041800d0016008c01e8039023e04ac0948491185d00f6196832b0d02471201cc10d0016008c007803900a60c5201cc6f5006b) (q (ReplayFast.packedGroup 1 0x26c003807b108a1fc4366800f001a00cc34c80090a8212d473c87a100860fec0b182cf0dca06a401b40098d9a003c00680330136012434580070d62) (ReplayFast.packedGroup 0 0x300020014003801900e5001e35880490d16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35520 : (runProg 6 (evenMask 217) (s35520,get4 s35520 0) p35520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h52 h56 h64 h76 h84 h85 h90 h93 h94 h107 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7605,(R u1 Z4 1)⟩,⟨(R Z859 u85 85),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1885,(R Z5725 u112 112),Z1885,Z1885⟩,⟨Z2745,Z6892,Z2745,Z2745⟩⟩,⟨⟨Z194,(R (R Z4127 u84 84) u90 90),Z7777,Z194⟩,⟨Z1121,(R Z5266 u124 124),Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R (R Z5841 u112 112) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4654 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5372 u90 90),Z1369,Z1369⟩,⟨Z2316,(R Z6539 u28 28),Z2316,Z2316⟩,⟨Z3323,Z7243,Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z5002 u106 106),Z657,Z657⟩,⟨(R Z1653 u94 94),(R Z5488 u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6783 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R (R Z7451 u28 28) u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R (R Z7646 u28 28) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5747 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u126 Z2806 126),(R Z6936 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z288,(R (R Z4275 u90 90) u106 106),(R Z7846 u52 52),Z288⟩,⟨(R u7 Z1149 7),(R Z5292 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5861 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z3057 121),Z7102,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4724 u56 56) u120 120) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),(R (R Z5397 u90 90) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6634,Z2348,Z2348⟩,⟨Z3372,Z7275,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5039 u56 56) u112 112) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6811,Z2596,Z2596⟩,⟨Z3609,(R Z7477 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7707,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5195 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R (R Z5773 u106 106) u112 112),Z1951,Z1951⟩,⟨Z2863,(R Z6976 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),(R Z4342 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5316 u90 90),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z7145,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4926,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1574 u29 29),Z5432,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨Z3425,Z7347,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5066 u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R Z5640 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2645,(R Z6843 u28 28),Z2645,Z2645⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R Z7749 u28 28),Z88⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨Z1973,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1973,Z1973⟩,⟨(R u57 Z2941 57),Z7015,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4537,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5351 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6394 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3247,Z7195,Z3247,Z3247⟩⟩,⟨⟨(R u76 Z593 76),(R Z4956 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1604,(R Z5462 u124 124),Z1604,Z1604⟩,⟨(R Z2451 u112 112),Z6751,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3472,(R Z7409 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5087 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1787 u43 43),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6871,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨Z3696,(R Z7571 u85 85),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7613,(R u1 Z12 1)⟩,⟨Z875,(R Z5142 u84 84),Z875,Z875⟩,⟨Z1898,(R Z5730 u124 124),Z1898,Z1898⟩,⟨(R (R Z2767 u85 85) u125 125),Z6896,(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4162 u84 84) u112 112),(R Z7785 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5271 u106 106),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5845 u112 112) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7074,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4665 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5377 u90 90) u106 106),Z1375,Z1375⟩,⟨Z2321,(R Z6550 u28 28),Z2321,Z2321⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z677 u30 30),Z5008,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1658 u94 94),(R Z5493 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2548 121),Z6787,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7456,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7667 u85 85),(R u65 Z29 65)⟩,⟨Z924,(R (R Z5174 u84 84) u112 112),Z924,Z924⟩,⟨Z1928,(R (R Z5751 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6941,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4291 u90 90),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5297 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5870 u56 56) u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7119,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4905 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5404 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u62 Z2358 62),(R Z6683 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5048 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5605 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z6822 u85 85),Z2607,Z2607⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z7732 u52 52),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5201 u90 90) u112 112),Z971,Z971⟩,⟨Z1956,(R Z5778 u106 106),Z1956,Z1956⟩,⟨Z2868,Z6985,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4459 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5321 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2141,(R Z6131 u28 28),Z2141,Z2141⟩,⟨(R u126 Z3207 126),Z7152,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4931,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u93 Z1581 93),(R Z5446 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2415,Z6733,Z2415,Z2415⟩,⟨Z3441,(R Z7359 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5071 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,(R (R Z5651 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2649,Z6848,Z2649,Z2649⟩,⟨Z3661,Z7532,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,(R Z5237 u106 106),Z1086,Z1086⟩,⟨Z1977,(R (R Z5825 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4567 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6411 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3257,Z7208,Z3257,Z3257⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4963 u56 56) u120 120),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5467 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6758,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3500,Z7418,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z801 76),(R Z5098 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1802 107),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z6876 u52 52),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3710,Z7582,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z7622,(R u1 Z16 1)⟩,⟨Z884,(R (R (R Z5150 u84 84) u106 106) u112 112),Z884,Z884⟩,⟨Z1903,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1903,Z1903⟩,⟨Z2772,Z6910,Z2772,Z2772⟩⟩,⟨⟨Z247,Z4211,Z7803,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5275 u106 106) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z7081,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z447,Z4677,Z447,Z447⟩,⟨Z1384,(R (R Z5381 u90 90) u106 106),Z1384,Z1384⟩,⟨Z2334,(R (R Z6562 u28 28) u52 52),Z2334,Z2334⟩,⟨Z3339,Z7258,Z3339,Z3339⟩⟩,⟨⟨Z683,(R (R Z5014 u106 106) u112 112),Z683,Z683⟩,⟨(R u1 Z1668 1),(R (R Z5500 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2579,Z6792,Z2579,Z2579⟩,⟨Z3566,Z7467,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z7676 u52 52) u85 85),(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z5180 u56 56) u84 84) u120 120),Z935,Z935⟩,⟨Z1934,(R Z5764 u106 106),Z1934,Z1934⟩,⟨Z2838,Z6953,Z2838,Z2838⟩⟩,⟨⟨Z296,(R Z4300 u90 90),Z296,Z296⟩,⟨Z1183,Z5302,Z1183,Z1183⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5986,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7123,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4913 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1553,(R Z5408 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z6713,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,Z7300,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5055 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1713,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1713,Z1713⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,⟨Z3619,(R Z7499 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7736 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5206 u90 90) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1961,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1961,Z1961⟩,⟨(R Z2875 u120 120),(R Z6994 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R Z5325 u90 90) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u44 44),Z6206,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3232 u64 64),Z7158,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4941 u90 90),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1588,(R (R Z5452 u100 100) u124 124),Z1588,Z1588⟩,⟨(R Z2427 u43 43),(R Z6738 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7371,Z3447,Z3447⟩⟩,⟨⟨Z758,(R (R Z5077 u84 84) u90 90),Z758,Z758⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5665 u100 100) u106 106) u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2656,Z6858,Z2656,Z2656⟩,⟨Z3671,Z7546,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R Z7760 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z5245 u124 124),Z1095,Z1095⟩,⟨(R u7 Z1987 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z7029 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4587 u106 106),Z387,Z387⟩,⟨Z1358,(R (R Z5362 u90 90) u100 100),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R Z6442 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3263 u125 125),(R Z7217 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z632,(R (R Z4988 u56 56) u120 120),Z632,Z632⟩,⟨Z1637,(R (R Z5471 u106 106) u124 124),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6764,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7436,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5117 u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z5707 u100 100) u124 124),Z1819,Z1819⟩,⟨Z2725,Z6884,Z2725,Z2725⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z7637 u85 85),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5740 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u62 Z2789 62),Z6924,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4239,Z7824,(R Z270 u8 8)⟩,⟨(R u7 Z1143 7),Z5288,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R (R Z5857 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u57 Z3031 57),(R Z7093 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R (R Z4699 u56 56) u120 120),Z459,Z459⟩,⟨Z1390,(R Z5393 u90 90),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z6606,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z5029 u112 112),Z696,Z696⟩,⟨(R u1 Z1675 1),Z5505,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,(R Z6806 u85 85),Z2585,Z2585⟩,⟨Z3572,(R Z7472 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7692 u28 28),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5188 u84 84) u124 124),Z943,Z943⟩,⟨Z1945,(R (R Z5768 u106 106) u112 112),Z1945,Z1945⟩,⟨Z2843,Z6964,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),(R Z4321 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u8 8),(R (R (R Z5310 u56 56) u120 120) u124 124),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u57 Z2093 57),Z6006,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3182 62),(R Z7132 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1562,(R Z5414 u90 90),Z1562,Z1562⟩,⟨(R u126 Z2384 126),Z6720,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7325,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R Z5060 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R (R Z5629 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2640,(R Z6839 u28 28),Z2640,Z2640⟩,⟨Z3635,(R Z7512 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7743 u28 28),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R Z5212 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1968,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1968,Z1968⟩,⟨(R u57 Z2936 57),Z7003,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4515 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),(R (R Z5345 u90 90) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2162 u44 44),(R Z6311 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3242,(R Z7178 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z589 76),(R Z4946 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1592 93),(R Z5457 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2441,Z6742,Z2441,Z2441⟩,⟨Z3458,(R Z7386 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5082 u84 84) u90 90),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5680 u100 100) u112 112),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2660,Z6864,Z2660,Z2660⟩,⟨Z3689,(R Z7555 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4108,Z7769,(R Z164 u8 8)⟩,⟨(R Z1102 u30 30),(R Z5261 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4639 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5367 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2300,Z6514,Z2300,Z2300⟩,⟨Z3318,(R Z7232 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z647,(R (R Z4995 u100 100) u112 112),Z647,Z647⟩,⟨Z1642,Z5484,Z1642,Z1642⟩,⟨(R u57 Z2524 57),(R Z6777 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,(R Z7445 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5125 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5713 u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2738,Z6888,Z2738,Z2738⟩,⟨Z3739,(R Z7594 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7606,(R u1 Z5 1)⟩,⟨Z864,(R (R Z5138 u84 84) u106 106),Z864,Z864⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨Z2746,Z6893,Z2746,Z2746⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4146 u84 84),(R Z7780 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5267,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u71 Z2012 71),(R Z5842 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7062,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4658 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R (R Z5374 u90 90) u106 106),Z1372,Z1372⟩,⟨Z2318,(R Z6542 u28 28),Z2318,Z2318⟩,⟨Z3325,(R Z7249 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z663,Z5004,Z663,Z663⟩,⟨(R Z1654 u94 94),(R Z5490 u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),Z6784,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7453,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R (R (R Z7650 u28 28) u52 52) u85 85),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5170 u84 84) u124 124),Z917,Z917⟩,⟨Z1924,(R Z5748 u124 124),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6938,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z289,(R Z4282 u90 90),(R Z7848 u52 52),Z289⟩,⟨(R u71 Z1161 71),(R Z5294 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5863 u56 56) u120 120),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7106,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4726 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2351 62),(R Z6646 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7276 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5040 u112 112) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5598 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z6812,Z2599,Z2599⟩,⟨Z3610,Z7478,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7713,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z5197 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,(R Z5775 u106 106),Z1952,Z1952⟩,⟨Z2864,(R (R Z6980 u52 52) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5317 u90 90) u106 106),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6074,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),Z7146,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4927 u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1578,Z5437,Z1578,Z1578⟩,⟨Z2405,Z6726,Z2405,Z2405⟩,⟨Z3427,(R Z7355 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z5067 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1730,Z5642,Z1730,Z1730⟩,⟨Z2646,(R Z6845 u28 28),Z2646,Z2646⟩,⟨Z3649,(R Z7525 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3947 u112 112),(R Z7751 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5219 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1974,(R (R Z5821 u112 112) u124 124),Z1974,Z1974⟩,⟨(R u57 Z2942 57),Z7016,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4539,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5352 u90 90) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6395 u52 52),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3254,Z7196,Z3254,Z3254⟩⟩,⟨⟨Z599,Z4958,Z599,Z599⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2458,(R Z6754 u28 28),Z2458,Z2458⟩,⟨Z3475,(R Z7413 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5092 u84 84) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1788,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1788,Z1788⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6872 u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3703,(R Z7572 u85 85),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7616 u52 52),(R u1 Z13 1)⟩,⟨Z877,(R Z5144 u84 84),Z877,Z877⟩,⟨Z1899,Z5731,Z1899,Z1899⟩,⟨(R (R Z2769 u85 85) u125 125),Z6898,(R (R Z2769 u85 85) u125 125),(R (R Z2769 u85 85) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4182 u84 84) u124 124),Z7800,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5272 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7075,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4666 u112 112) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R (R Z5378 u90 90) u106 106),Z1376,Z1376⟩,⟨Z2323,(R Z6551 u28 28),Z2323,Z2323⟩,⟨Z3331,(R Z7254 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5009 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6788,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,Z7461,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7668 u85 85),(R u65 Z30 65)⟩,⟨Z926,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z926,Z926⟩,⟨Z1930,(R Z5752 u124 124),Z1930,Z1930⟩,⟨(R Z2821 u120 120),Z6945,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z293,(R Z4297 u90 90),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5299,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5871 u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7120,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4906 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R u93 (R Z1497 u85 85) 93) u94 94) u125 125),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R (R u93 (R Z1497 u85 85) 93) u94 94) u125 125),(R (R (R u93 (R Z1497 u85 85) 93) u94 94) u125 125)⟩,⟨(R u62 Z2360 62),(R Z6702 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z7285 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5051 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5607,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,(R Z6823 u85 85),Z2608,Z2608⟩,⟨Z3615,Z7494,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R Z7733 u28 28),(R u65 Z62 65)⟩,⟨Z973,(R Z5202 u90 90),Z973,Z973⟩,⟨Z1957,(R Z5779 u106 106),Z1957,Z1957⟩,⟨(R Z2872 u120 120),Z6986,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4474 u100 100) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5322 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2143,(R Z6162 u52 52),Z2143,Z2143⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7153,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4933,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u93 Z1582 93),(R (R Z5447 u100 100) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2417,Z6735,Z2417,Z2417⟩,⟨Z3443,(R (R Z7360 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R Z5072 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5655 u100 100),Z1744,Z1744⟩,⟨Z2651,Z6849,Z2651,Z2651⟩,⟨Z3663,Z7533,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R Z7756 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5240 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5827,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7022,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4577 u56 56) u106 106) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5357 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6422,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3258 u125 125),Z7209,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4964 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5468 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6759,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3501,(R Z7427 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z5099 u56 56) u84 84) u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u107 Z1805 107),(R (R Z5703 u100 100) u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2719,Z6877,Z2719,Z2719⟩,⟨Z3712,Z7583,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7625 u52 52),(R u1 Z17 1)⟩,⟨Z887,(R (R Z5151 u84 84) u106 106),Z887,Z887⟩,⟨Z1905,(R (R Z5736 u112 112) u124 124),Z1905,Z1905⟩,⟨(R u62 Z2777 62),Z6911,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,(R Z4215 u106 106),Z7809,Z267⟩,⟨(R u7 Z1137 7),(R Z5276 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,(R (R (R Z5851 u56 56) u112 112) u120 120),Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z7088,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,Z4679,Z450,Z450⟩,⟨Z1387,(R (R Z5390 u90 90) u112 112),Z1387,Z1387⟩,⟨Z2336,(R (R Z6563 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩,⟨⟨Z687,(R Z5015 u106 106),Z687,Z687⟩,⟨(R u1 Z1669 1),Z5502,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2581 u52 52),(R Z6796 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3568,Z7468,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7689 u28 28),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5181 u84 84) u124 124),Z938,Z938⟩,⟨Z1936,(R (R (R Z5765 u56 56) u106 106) u120 120),Z1936,Z1936⟩,⟨Z2839,Z6954,Z2839,Z2839⟩⟩,⟨⟨Z298,(R (R (R Z4301 u56 56) u90 90) u120 120),Z298,Z298⟩,⟨Z1184,(R (R Z5307 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2083,(R Z5989 u28 28),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z4914 u84 84) u112 112),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1558,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1558,Z1558⟩,⟨(R u62 Z2367 62),Z6715,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7301,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z5056 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R (R Z5615 u106 106) u124 124),Z1714,Z1714⟩,⟨Z2632,Z6832,Z2632,Z2632⟩,⟨Z3620,(R (R Z7502 u28 28) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R (R Z7739 u28 28) u52 52),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5207 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1963,(R (R Z5784 u106 106) u124 124),Z1963,Z1963⟩,⟨(R Z2876 u120 120),(R Z6995 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4505 u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R Z5326 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2159 u44 44),(R Z6226 u52 52),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3233 u64 64),Z7160,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4942 u90 90) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1589,(R Z5453 u100 100),Z1589,Z1589⟩,⟨(R u107 Z2438 107),Z6739,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3452,Z7372,Z3452,Z3452⟩⟩,⟨⟨Z761,(R (R (R Z5078 u84 84) u90 90) u106 106),Z761,Z761⟩,⟨(R Z1761 u100 100),(R (R Z5668 u100 100) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2657,Z6860,Z2657,Z2657⟩,⟨Z3672,Z7547,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R Z4093 u112 112),(R (R Z7761 u28 28) u52 52),Z141⟩,⟨(R Z1097 u30 30),(R (R (R Z5255 u56 56) u100 100) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5833 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z7030,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4622 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R (R Z5363 u90 90) u106 106),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z6470 u85 85),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3294 126),Z7220,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4989 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1639,(R Z5472 u106 106),Z1639,Z1639⟩,⟨(R u57 Z2515 57),(R Z6769 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,Z7437,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5120 u84 84) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1822,(R Z5709 u106 106),Z1822,Z1822⟩,⟨Z2731,Z6885,Z2731,Z2731⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R (R Z7641 u52 52) u85 85),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5155 u84 84) u106 106) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1920,(R Z5741 u124 124),Z1920,Z1920⟩,⟨(R u62 Z2790 62),Z6925,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4243 u56 56) u120 120),(R Z7825 u52 52),(R Z271 u8 8)⟩,⟨(R u7 Z1145 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z5858 u124 124),Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R (R Z4711 u56 56) u120 120),Z460,Z460⟩,⟨Z1391,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z6610,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),Z5032,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z6807,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3574,Z7473,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R (R Z7695 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z956,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z956,Z956⟩,⟨Z1948,(R (R Z5770 u106 106) u112 112),Z1948,Z1948⟩,⟨(R Z2848 u56 56),Z6965,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4323 u100 100),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5311 u56 56) u120 120),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3191 62),(R (R Z7135 u28 28) u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4919 u84 84) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1563,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z1563,Z1563⟩,⟨(R u126 Z2394 126),(R Z6721 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z733 71),(R Z5062 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1724,Z1724⟩,⟨Z2642,(R Z6840 u28 28),Z2642,Z2642⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),(R (R Z7746 u28 28) u52 52),(R u65 Z70 65)⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨Z1969,(R (R Z5788 u106 106) u124 124),Z1969,Z1969⟩,⟨(R u57 Z2938 57),Z7009,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5346 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6322,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3244,Z7181,Z3244,Z3244⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u93 Z1594 93),Z5458,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2443,Z6743,Z2443,Z2443⟩,⟨Z3469,Z7404,Z3469,Z3469⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5084 u84 84) u90 90),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1765,(R Z5683 u100 100),Z1765,Z1765⟩,⟨Z2661,Z6866,Z2661,Z2661⟩,⟨Z3690,(R Z7559 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4111 u56 56) u120 120),Z7770,(R Z165 u12 12)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5837 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7050,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4641 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5369 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R Z6526 u52 52),Z2304,Z2304⟩,⟨Z3319,Z7239,Z3319,Z3319⟩⟩,⟨⟨Z652,(R Z4998 u100 100),Z652,Z652⟩,⟨Z1649,(R (R Z5485 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z6779,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R Z7446 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5127 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨Z2740,(R Z6889 u85 85),Z2740,Z2740⟩,⟨Z3753,(R (R Z7595 u28 28) u52 52),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7607,(R u1 Z6 1)⟩,⟨Z869,(R Z5140 u84 84),Z869,Z869⟩,⟨Z1894,Z5728,Z1894,Z1894⟩,⟨Z2757,Z6894,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4150 u84 84) u106 106),Z7782,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5269 u106 106),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u71 Z2013 71),(R Z5843 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7063,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1373,Z1373⟩,⟨Z2319,(R Z6546 u28 28),Z2319,Z2319⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z675 u30 30),(R Z5005 u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1655 u94 94),(R (R (R Z5491 u56 56) u112 112) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2544 121),Z6785,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7454,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7654 u85 85),(R u65 Z27 65)⟩,⟨Z919,(R Z5171 u84 84),Z919,Z919⟩,⟨Z1925,Z5749,Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z6939,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R Z4283 u90 90),Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5866 u56 56) u120 120) u124 124),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 Z3059 121),(R Z7111 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4727 u56 56) u120 120),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u93 Z1485 93),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2354 62),(R Z6666 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z7277,Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R Z5044 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5601 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6813,Z2602,Z2602⟩,⟨Z3611,(R Z7481 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7716 u52 52),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z5198 u90 90) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1954,Z1954⟩,⟨Z2865,Z6983,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4359 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5319 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6094 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4929,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1579 u29 29),(R (R Z5440 u56 56) u120 120),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2409,Z6731,Z2409,Z2409⟩,⟨Z3428,(R Z7356 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R Z5069 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,(R (R Z5647 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2647,(R (R Z6846 u28 28) u52 52),Z2647,Z2647⟩,⟨Z3651,(R Z7526 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3963 u56 56) u120 120),(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5220 u124 124),Z1079,Z1079⟩,⟨Z1975,(R Z5822 u112 112),Z1975,Z1975⟩,⟨(R u57 Z2943 57),Z7017,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4559 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6409 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3255,Z7197,Z3255,Z3255⟩⟩,⟨⟨(R Z620 u29 29),(R Z4959 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,(R Z5465 u106 106),Z1614,Z1614⟩,⟨Z2463,Z6756,Z2463,Z2463⟩,⟨Z3489,Z7416,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z796 76),(R Z5096 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1790 u43 43),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6873,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3707,(R Z7578 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7618,(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z5145 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1900,(R Z5732 u112 112),Z1900,Z1900⟩,⟨(R (R Z2770 u85 85) u125 125),(R Z6899 u52 52),(R (R Z2770 u85 85) u125 125),(R (R Z2770 u85 85) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4191 u90 90),(R Z7801 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5273 u106 106),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5848 u112 112) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7076,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4667 u112 112) u124 124),Z436,Z436⟩,⟨Z1378,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z1378,Z1378⟩,⟨Z2325,(R Z6558 u28 28),Z2325,Z2325⟩,⟨Z3333,(R (R Z7255 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z679,Z5011,Z679,Z679⟩,⟨(R u1 Z1663 1),(R (R Z5496 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6790,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z7463,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R Z7673 u85 85),(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z5176 u84 84) u112 112) u124 124),Z928,Z928⟩,⟨Z1931,(R (R Z5761 u106 106) u112 112),Z1931,Z1931⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4298 u90 90),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5872 u56 56) u120 120) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7121,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4910 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R u93 (R Z1498 u85 85) 93) u94 94) u125 125),(R (R Z5406 u90 90) u124 124),(R (R (R u93 (R Z1498 u85 85) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u85 85) 93) u94 94) u125 125)⟩,⟨(R u62 Z2362 62),(R Z6703 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R Z7297 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z5053,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5609 u106 106),Z1706,Z1706⟩,⟨Z2611,(R Z6824 u85 85),Z2611,Z2611⟩,⟨Z3616,Z7495,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R Z7734 u28 28),(R u65 Z63 65)⟩,⟨Z976,(R Z5204 u90 90),Z976,Z976⟩,⟨Z1959,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1959,Z1959⟩,⟨(R Z2873 u120 120),(R Z6990 u52 52),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4498 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5323 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2145,(R Z6163 u52 52),Z2145,Z2145⟩,⟨Z3211,(R Z7156 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4934 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1583 93),(R Z5450 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2423 u43 43),(R Z6736 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,Z7364,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5073 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R Z5656 u100 100) u112 112),Z1757,Z1757⟩,⟨Z2652,Z6850,Z2652,Z2652⟩,⟨Z3665,(R Z7537 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4082 u106 106),(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,Z5241,Z1089,Z1089⟩,⟨(R u7 Z1984 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4578 u56 56) u106 106) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6425,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3259 u125 125),Z7210,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4980,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5469 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3503,(R Z7428 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R Z5100 u84 84) u124 124),Z811,Z811⟩,⟨(R u107 Z1808 107),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2722,(R Z6881 u52 52),Z2722,Z2722⟩,⟨Z3713,(R Z7586 u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7632 u52 52),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5152 u84 84) u106 106),Z897,Z897⟩,⟨Z1911,(R Z5737 u112 112),Z1911,Z1911⟩,⟨(R u62 Z2780 62),Z6912,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z268 u8 8),Z4223,(R Z7810 u52 52),(R Z268 u8 8)⟩,⟨(R u7 Z1139 7),(R Z5285 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R (R Z5852 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7089,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z457,(R (R Z4681 u56 56) u120 120),Z457,Z457⟩,⟨Z1388,(R Z5391 u90 90),Z1388,Z1388⟩,⟨Z2339,(R Z6594 u52 52),Z2339,Z2339⟩,⟨Z3351,Z7260,Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z5017 u106 106),Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R Z5503 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),Z6800,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7690 u28 28),Z35⟩,⟨Z940,(R Z5182 u84 84),Z940,Z940⟩,⟨Z1937,(R (R Z5766 u106 106) u124 124),Z1937,Z1937⟩,⟨Z2840,(R Z6957 u52 52),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5308 u124 124),Z1187,Z1187⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4915 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1559,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1559,Z1559⟩,⟨(R u62 Z2368 62),Z6716,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5057 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R Z5616 u106 106),Z1717,Z1717⟩,⟨(R Z2634 u52 52),Z6834,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,(R Z7506 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7741 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5210 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1965,(R Z5785 u106 106),Z1965,Z1965⟩,⟨Z2877,(R Z6996 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4507 u100 100) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R Z5341 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2160 u44 44),Z6266,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3234 u64 64),(R Z7165 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4944 u90 90),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u93 Z1590 93),(R Z5454 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2439 107),Z6740,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3454,Z7377,Z3454,Z3454⟩⟩,⟨⟨Z768,(R (R Z5080 u84 84) u90 90),Z768,Z768⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2658,(R Z6861 u52 52),Z2658,Z2658⟩,⟨Z3675,Z7549,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4094 u112 112),(R (R Z7766 u28 28) u52 52),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1098 u30 30),(R (R Z5256 u100 100) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),Z5834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1362 u28 28),(R Z5365 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2241 107),(R (R Z6486 u52 52) u85 85),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7221,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u93 Z641 93),Z4990,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1640,(R Z5481 u112 112),Z1640,Z1640⟩,⟨(R u57 Z2516 57),Z6773,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3517,Z7438,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z5121 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5710 u106 106) u112 112),Z1825,Z1825⟩,⟨Z2732,Z6886,Z2732,Z2732⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R (R Z7644 u28 28) u85 85),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z5156 u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1921,Z5742,Z1921,Z1921⟩,⟨(R u62 Z2792 62),Z6926,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z285,(R (R Z4266 u90 90) u100 100),(R Z7830 u52 52),Z285⟩,⟨(R u7 Z1146 7),(R Z5290 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5859,Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4722 u56 56) u120 120) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,(R (R Z5395 u90 90) u124 124),Z1392,Z1392⟩,⟨(R Z2346 u125 125),(R Z6622 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5033 u56 56) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5507 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z6808 u28 28),Z2589,Z2589⟩,⟨Z3579,Z7474,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7699,(R u1 Z39 1)⟩,⟨Z958,(R (R (R Z5191 u56 56) u84 84) u120 120),Z958,Z958⟩,⟨Z1949,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1949,Z1949⟩,⟨(R Z2850 u56 56),Z6966,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4330 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5312 u124 124),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R Z2105 u43 43),(R Z6022 u52 52),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7138,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4921 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1571,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1571,Z1571⟩,⟨Z2401,Z6723,Z2401,Z2401⟩,⟨Z3422,(R Z7337 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5063 u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R (R Z5636 u112 112) u124 124),Z1726,Z1726⟩,⟨Z2643,(R Z6841 u28 28),Z2643,Z2643⟩,⟨Z3644,Z7517,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R Z7747 u28 28),(R u65 Z71 65)⟩,⟨(R Z1047 u29 29),(R Z5215 u112 112),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1971,(R Z5817 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z7010,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4529,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6342 u52 52),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3245,Z7182,Z3245,Z3245⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4951 u90 90),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u93 Z1595 93),Z5460,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2444 107),(R Z6746 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3470,Z7405,Z3470,Z3470⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1768,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1768,Z1768⟩,⟨Z2663,(R Z6867 u52 52),Z2663,Z2663⟩,⟨Z3691,(R Z7566 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4112 u56 56) u120 120),Z7771,(R (R Z166 u8 8) u12 12)⟩,⟨Z1115,Z5264,Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z5839 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4643 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,(R Z6534 u28 28),Z2310,Z2310⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R (R Z4999 u56 56) u100 100) u120 120),Z653,Z653⟩,⟨Z1650,(R Z5486 u124 124),Z1650,Z1650⟩,⟨(R u121 Z2535 121),Z6780,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z7447 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,(R (R Z5715 u106 106) u124 124),Z1874,Z1874⟩,⟨Z2741,Z6890,Z2741,Z2741⟩,⟨Z3754,(R Z7596 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7612,(R u1 Z7 1)⟩,⟨Z873,(R (R Z5141 u84 84) u112 112),Z873,Z873⟩,⟨Z1897,(R (R Z5729 u56 56) u120 120),Z1897,Z1897⟩,⟨(R Z2766 u125 125),Z6895,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4151 u84 84) u106 106),Z7784,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5270 u106 106) u112 112),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u71 Z2016 71),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R (R Z5376 u90 90) u106 106),Z1374,Z1374⟩,⟨Z2320,(R Z6547 u28 28),Z2320,Z2320⟩,⟨Z3327,(R Z7251 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z676 u30 30),Z5006,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1656 u94 94),(R (R Z5492 u112 112) u124 124),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2547 121),Z6786,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7455,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R Z7661 u85 85),(R u65 Z28 65)⟩,⟨Z922,(R (R Z5172 u84 84) u112 112),Z922,Z922⟩,⟨Z1927,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1927,Z1927⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R Z4289 u90 90),Z291,Z291⟩,⟨(R u71 Z1165 71),(R (R Z5296 u112 112) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z5869 u56 56) u120 120) u124 124),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7112 u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z493,(R Z4904 u84 84),Z493,Z493⟩,⟨(R (R (R u93 (R Z1495 u85 85) 93) u94 94) u125 125),(R (R Z5402 u90 90) u112 112),(R (R (R u93 (R Z1495 u85 85) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u85 85) 93) u94 94) u125 125)⟩,⟨(R u62 Z2356 62),(R Z6682 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7278,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),Z5046,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5602,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,(R Z6816 u52 52),Z2605,Z2605⟩,⟨Z3613,Z7482,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R Z7725 u52 52),(R u1 Z44 1)⟩,⟨Z969,(R Z5200 u90 90),Z969,Z969⟩,⟨Z1955,(R (R Z5777 u106 106) u124 124),Z1955,Z1955⟩,⟨Z2866,Z6984,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z324 71),(R Z4442 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5320 u90 90) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7151,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4930 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1580 93),(R Z5441 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2411,Z6732,Z2411,Z2411⟩,⟨Z3430,(R Z7357 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1735,Z1735⟩,⟨Z2648,(R Z6847 u28 28),Z2648,Z2648⟩,⟨Z3656,(R (R Z7529 u28 28) u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5221,Z1082,Z1082⟩,⟨Z1976,Z5824,Z1976,Z1976⟩,⟨(R u57 Z2944 57),(R Z7020 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4565 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5355 u90 90) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3256,(R Z7200 u52 52),Z3256,Z3256⟩⟩,⟨⟨Z621,Z4960,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5466 u106 106) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6757,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩,⟨⟨Z798,(R Z5097 u84 84),Z798,Z798⟩,⟨(R Z1791 u43 43),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6875,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3708,Z7581,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7621 u52 52),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5149 u84 84) u106 106),Z882,Z882⟩,⟨Z1902,(R Z5734 u112 112),Z1902,Z1902⟩,⟨(R (R Z2771 u85 85) u125 125),Z6900,(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,Z7802,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5849 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7077,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4670 u112 112),Z440,Z440⟩,⟨Z1381,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1381,Z1381⟩,⟨Z2332,(R Z6559 u28 28),Z2332,Z2332⟩,⟨Z3337,(R Z7256 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z5013 u106 106),Z680,Z680⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6791 u52 52),Z2560,Z2560⟩,⟨Z3564,Z7465,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R Z7675 u85 85),(R u65 Z32 65)⟩,⟨Z930,(R Z5179 u84 84),Z930,Z930⟩,⟨Z1933,(R Z5762 u106 106),Z1933,Z1933⟩,⟨Z2836,Z6952,Z2836,Z2836⟩⟩,⟨⟨Z295,(R Z4299 u90 90),Z295,Z295⟩,⟨Z1182,(R Z5301 u124 124),Z1182,Z1182⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5947 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7122,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4911 u84 84) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 (R Z1499 u85 85) 93) u125 125),(R Z5407 u90 90),(R (R u93 (R Z1499 u85 85) 93) u125 125),(R (R u93 (R Z1499 u85 85) 93) u125 125)⟩,⟨(R u62 Z2364 62),(R Z6710 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7299,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5610 u106 106) u112 112),Z1712,Z1712⟩,⟨Z2612,(R Z6829 u28 28),Z2612,Z2612⟩,⟨Z3618,Z7496,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R Z7735 u28 28),(R u65 Z64 65)⟩,⟨Z982,(R (R (R Z5205 u56 56) u90 90) u120 120),Z982,Z982⟩,⟨Z1960,(R Z5782 u106 106),Z1960,Z1960⟩,⟨(R Z2874 u120 120),(R Z6993 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2154,Z6202,Z2154,Z2154⟩,⟨Z3231,Z7157,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z584 76),(R Z4937 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1586,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1586,Z1586⟩,⟨(R Z2426 u43 43),Z6737,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩,⟨⟨Z754,(R (R Z5075 u84 84) u90 90),Z754,Z754⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2655,Z6851,Z2655,Z2655⟩,⟨Z3670,Z7539,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u106 106),(R Z7758 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R (R Z5244 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u7 Z1986 7),(R Z5830 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),Z7026,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z386,(R (R (R Z4579 u56 56) u106 106) u120 120),Z386,Z386⟩,⟨Z1355,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1355,Z1355⟩,⟨(R u107 Z2228 107),Z6427,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3260 u125 125),(R Z7213 u52 52),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4984 u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5470 u56 56) u106 106) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6762 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7435,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R Z5116 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2723,(R Z6883 u52 52),Z2723,Z2723⟩,⟨Z3715,(R Z7588 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7636 u85 85),(R u65 Z19 65)⟩,⟨Z909,(R (R Z5153 u84 84) u106 106),Z909,Z909⟩,⟨Z1914,Z5739,Z1914,Z1914⟩,⟨(R u62 Z2781 62),(R Z6922 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z269 u8 8),Z4237,(R Z7815 u52 52),(R Z269 u8 8)⟩,⟨(R u7 Z1141 7),Z5286,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R (R Z5854 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z458,(R (R Z4683 u56 56) u120 120),Z458,Z458⟩,⟨Z1389,(R Z5392 u90 90),Z1389,Z1389⟩,⟨(R Z2342 u125 125),Z6602,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R (R Z5018 u56 56) u106 106) u120 120),Z693,Z693⟩,⟨(R u1 Z1674 1),(R Z5504 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2584 u52 52),(R Z6804 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3570,Z7471,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7691 u28 28),(R u1 Z36 1)⟩,⟨Z942,(R (R (R Z5187 u56 56) u84 84) u120 120),Z942,Z942⟩,⟨Z1943,(R Z5767 u106 106),Z1943,Z1943⟩,⟨Z2842,(R Z6961 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨(R u57 Z2091 57),(R Z5991 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),(R Z7131 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z531,(R Z4917 u84 84),Z531,Z531⟩,⟨Z1560,(R (R Z5413 u90 90) u124 124),Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6718,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z5625 u112 112),Z1720,Z1720⟩,⟨(R Z2635 u52 52),(R Z6837 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,(R (R Z7510 u52 52) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z1024,Z5211,Z1024,Z1024⟩,⟨Z1966,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z1966,Z1966⟩,⟨(R u57 Z2935 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4510 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R (R Z5342 u90 90) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,(R Z6310 u28 28),Z2161,Z2161⟩,⟨(R Z3235 u64 64),Z7166,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4945 u90 90) u112 112),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u93 Z1591 93),Z5456,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2440 107),Z6741,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,Z7383,Z3456,Z3456⟩⟩,⟨⟨Z774,(R (R (R Z5081 u84 84) u90 90) u112 112),Z774,Z774⟩,⟨(R Z1763 u106 106),(R (R (R Z5670 u100 100) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩,⟨Z3677,(R Z7550 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4099,(R (R Z7768 u28 28) u52 52),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1101 u30 30),(R Z5258 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z7047,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4638 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R (R Z5366 u90 90) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6506,Z2295,Z2295⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z644 93),(R Z4991 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1641,Z5482,Z1641,Z1641⟩,⟨(R u57 Z2518 57),Z6774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,Z7439,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5711 u106 106),Z1831,Z1831⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,⟨Z3738,(R Z7592 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7645 u28 28) u85 85),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5165 u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1922,(R (R Z5744 u56 56) u120 120),Z1922,Z1922⟩,⟨(R u126 Z2803 126),Z6935,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,(R Z4271 u90 90),Z7834,Z287⟩,⟨(R u7 Z1148 7),Z5291,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u8 8),(R (R (R Z5860 u56 56) u120 120) u124 124),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7101,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4723 u56 56) u120 120) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z5396 u90 90),Z1393,Z1393⟩,⟨(R Z2347 u125 125),(R Z6623 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7273,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u94 94),(R Z5036 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5508 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z6810,Z2590,Z2590⟩,⟨Z3606,Z7476,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,Z7705,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5193 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1950,Z1950⟩,⟨Z2862,(R (R Z6972 u28 28) u85 85),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z319 71),(R Z4331 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R Z5315 u90 90) u100 100),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6030,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z7139,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4922,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1572,(R (R Z5417 u90 90) u124 124),Z1572,Z1572⟩,⟨Z2403,Z6724,Z2403,Z2403⟩,⟨Z3424,Z7346,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R Z5065 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1727,Z5639,Z1727,Z1727⟩,⟨Z2644,(R Z6842 u28 28),Z2644,Z2644⟩,⟨Z3645,(R Z7520 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,Z3923,(R Z7748 u28 28),Z87⟩,⟨(R Z1049 u29 29),Z5216,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1972,(R Z5819 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z7011,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4531,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5350 u90 90) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3246,Z7183,Z3246,Z3246⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4955,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1597,(R (R Z5461 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u107 Z2446 107),Z6749,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3471,Z7406,Z3471,Z3471⟩⟩,⟨⟨Z787,(R (R (R Z5086 u84 84) u90 90) u124 124),Z787,Z787⟩,⟨Z1771,(R (R Z5685 u100 100) u124 124),Z1771,Z1771⟩,⟨Z2665,Z6869,Z2665,Z2665⟩,⟨Z3692,(R (R Z7568 u28 28) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4114 u124 124),Z7776,(R (R Z190 u84 84) u100 100)⟩,⟨Z1118,(R (R Z5265 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4650 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5371 u90 90) u124 124),Z1368,Z1368⟩,⟨Z2313,(R Z6538 u28 28),Z2313,Z2313⟩,⟨Z3322,Z7242,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z5000 u100 100) u124 124),Z654,Z654⟩,⟨Z1652,Z5487,Z1652,Z1652⟩,⟨(R u121 Z2538 121),Z6782,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,(R Z7448 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5132 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5716 u106 106),Z1879,Z1879⟩,⟨Z2744,(R Z6891 u28 28),Z2744,Z2744⟩,⟨Z3756,Z7599,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35520 ok35520)
