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
private def s28882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105972) (lf 8781695132953935151192) (lf 155653)) (node (lf 15101075613) (lf 1785908) (lf 15101075613) (lf 15101075613)) (node (lf 119310502125765) (lf 112155958083660) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 7305703361494888349704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900803497552822404) (lf 1008916276754251848) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131661) (lf 126458870415456) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 128658162253924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105581) (lf 7305658332095684329492) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 7379472332187444281368) (lf 1543675923) (lf 1543675923)) (node (lf 170427993604118) (lf 918839882200645684) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287348761) (lf 134702523695130) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 936849887898239002) (lf 3326231) (lf 3326231))) (node (node (lf 7969822186296669536392) (lf 8412490002516081475612) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13356277955) (lf 125356808634454) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 1103489673596534846) (lf 15101321433) (lf 15101321433)) (node (lf 3539285) (lf 8781541988576371720240) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 15435874315) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 15302344804) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 128656551641164) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062978719843958954) (lf 7674728314962298044424) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81000834017446539126980612) (lf 15704162315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 128654403600428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1103489669972656136) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388959) (lf 8560145015501272629268) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29139004497941) (lf 83570937217048) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844221082) (lf 5772050484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15034163400) (lf 1103503965503078436) (lf 15034163400) (lf 15034163400)) (node (lf 3260711) (lf 1044936279626416164) (lf 3260711) (lf 3260711))) (node (node (lf 8043618171440365453450) (lf 1026922980091658268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 981896881838325824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 1103503967784779846) (lf 15772442819) (lf 15772442819)) (node (lf 3285391) (lf 972886383511928902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 1026915279751708683) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642914) (lf 123158724870216) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 128658162090068) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452463) (lf 8560289124092278980616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1053954474534076460) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1103492968776024076) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 7969732112650693017622) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 1035911484024717336) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691405471) (lf 128657893621812) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1103478677137915946) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 1071957877524906022) (lf 3522869) (lf 3522869))) (node (node (lf 14832345237) (lf 1026906483659014172) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 1144039662563393600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 130856380121176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1105931) (lf 7305793463174249873470) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 123154362794038) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 15301640276) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 139653278367830) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 972878683977744396) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 702645112806801432) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 139652607868972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922882998292) (lf 1103496267847827476) (lf 186922882998292) (lf 186922882998292)) (node (lf 3244301) (lf 1071957876451164182) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 94568469331996) (lf 10268893333) (lf 10268893333)) (node (lf 106115691389105) (lf 918839889582719040) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 1103500667773452336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227975) (lf 8560262121186212380714) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 12483657772) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 1035937872303800392) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191)) (node (lf 119856969080856) (lf 8560199086184591867974) (lf 119856969080856) (lf 119856969080856))))) (node (node (node (node (lf 548883) (lf 1523851) (lf 548883) (lf 548883)) (node (lf 15101075601) (lf 1916980) (lf 15101075601) (lf 15101075601)) (node (lf 128107132035271) (lf 112158239785036) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 855785093397463048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 221195) (lf 119860458258443) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 126459138850916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 2007224) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 828759098391920660) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 774702706844860440) (lf 10403094675) (lf 10403094675)) (node (lf 1515672) (lf 128655745876020) (lf 1515672) (lf 1515672)) (node (lf 53332287332425) (lf 1103475378200330276) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 7674737332057157451802) (lf 3195163) (lf 3195163))) (node (node (lf 1270031589404983306) (lf 1144008873821437980) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624729795) (lf 125358956822628) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 1103490773510832196) (lf 15101305049) (lf 15101305049)) (node (lf 3342687) (lf 8560262124484747264048) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 2080903) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 2080954) (lf 12013887651) (lf 12013887651)) (node (lf 8560226109437932765320) (lf 125351037157460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 7453376393276635529224) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 14630838358) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 128655344107564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1103496267042521096) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708850118878) (lf 7969885233938512265236) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 46732801187861) (lf 102264782913560) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559227) (lf 126450682986548) (lf 12953559227) (lf 12953559227)) (node (lf 123159866572952) (lf 1103475378334548006) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195179) (lf 7969930278730879074340) (lf 3195179) (lf 3195179))) (node (node (lf 156132597514260) (lf 981890282352541724) (lf 156132597514260) (lf 156132597514260)) (node (lf 112713432342661) (lf 1008911876090396736) (lf 112713432342661) (lf 112713432342661)) (node (lf 195720049893444) (lf 1103500669518282826) (lf 195720049893444) (lf 195720049893444)) (node (lf 3375481) (lf 936859785516154954) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 105557411659787) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 13422755912) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 15704457300) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144045712696787118) (lf 7969669056758351577100) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302667) (lf 128658162089995) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1008900880974118956) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 118756651761676) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 7969741119849947774998) (lf 3449251) (lf 3449251))) (node (node (lf 711652314142883974) (lf 119856968679448) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551866543) (lf 15704457268) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101304989) (lf 1103500667370799146) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 7969885243834116915238) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 139648446398492) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 918844283200045128) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 7305541231908302716936) (lf 61029942616135) (lf 61029942616135)) (node (lf 9060401163) (lf 7969930293024530235454) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1630343) (lf 12482936843) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 2080852) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 1035953273251348580) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 105563317338136) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 1026915281094344748) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 1103509461987557396) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 7969876227838769135638) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 10469670940) (lf 12416393367) (lf 12416393367)) (node (lf 17248559295) (lf 119860459159628) (lf 17248559295) (lf 17248559295)) (node (lf 1144037465621479582) (lf 134703329247300) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162443) (lf 936849889374634032) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 11543429164) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 1035947774485250120) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 7969687068957837836296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 10470088732) (lf 8560226107782356140102) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 1138821) (lf 688139) (lf 1138821) (lf 1138821)) (node (lf 1008911880251703440) (lf 15301640246) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 119311039013061) (lf 128656551362636) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638233288) (lf 936849886690279432) (lf 15638233288) (lf 15638233288))) (node (node (lf 1269899) (lf 139651668074572) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 15705358438) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1103464381204840456) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 882806691967041556) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 83568655499288) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 109956934729780) (lf 105016045559963) (lf 105016045559963)) (node (lf 48933972287513) (lf 1103486373316771876) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 7305676355290286866468) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 1026906483658752028) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 128658162794596) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1103503967650562116) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 102266124468235) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 14631305280) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 123159932829780) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 9060679766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 864785692092792876) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 1148553160883421374) (lf 8191291198819703324692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86321931657363) (lf 900803494129762328) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559197) (lf 123151745466420) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 1103490771497566246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325))) (node (node (lf 10537361557) (lf 981894680399118364) (lf 10537361557) (lf 10537361557)) (node (lf 918844288368394372) (lf 1008911876090413120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474425541) (lf 1103500669920936016) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473785) (lf 999913478834339920) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 14630158347) (lf 13221601413) (lf 13221601413)) (node (lf 95668720124038) (lf 123158993305676) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 14630715478) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 828755799320117260) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433735) (lf 85772107743256) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 94566053740588) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1103472078591655956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 83570937479192) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689374) (lf 109959216431158) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690001999) (lf 1103512761998884906) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473729) (lf 8781587019075087368230) (lf 3473729) (lf 3473729))) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 1026930672914825288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1612349146718330918) (lf 828743704423596040) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 83571943833624) (lf 7969885260326791331908) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176651328) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 2080854) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 17047568602) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 7969930265536739541004) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 14630977560) (lf 14026940557) (lf 14026940557)) (node (lf 102266595197074) (lf 5637586996) (lf 102266595197074) (lf 102266595197074)) (node (lf 1540282755513507862) (lf 1103478675795738646) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3293455) (lf 8560181045397803286550) (lf 3293455) (lf 3293455))) (node (node (lf 10268876937) (lf 125354795368476) (lf 10268876937) (lf 10268876937)) (node (lf 12953526449) (lf 12482953300) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 13960151120) (lf 1843297) (lf 1843297)) (node (lf 3539277) (lf 7305766433879904206896) (lf 3539277) (lf 3539277))) (node (node (lf 12953313433) (lf 126455380754476) (lf 12953313433) (lf 12953313433)) (node (lf 57730333745221) (lf 1008916275747618888) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 828753600028393480) (lf 7047274597) (lf 7047274597)) (node (lf 864776894657298443) (lf 8560289158177139441734) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138823) (lf 15033491552) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 13691732044) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 139652608131148) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207851638955) (lf 1071957875511640072) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42333143965709) (lf 14630871124) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 2080888) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 141304358953151) (lf 972878684514615316) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7748434236364146507923) (lf 83570937200664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 119860458258484) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 1103492970386636836) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 1026906483658768412) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 17047175288) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1103492972668338246) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 936856486981271620) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 94563637493771) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 17047224384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 1026943867054456916) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 8560226073697495678984) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046286980775231620) (lf 125358956118027) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 1053952275510788140) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 1103478675124649996) (lf 6510223433) (lf 6510223433)) (node (lf 141304291655872) (lf 828747003898052630) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 83572884127876) (lf 83568655761432) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211759) (lf 126458467762228) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867162) (lf 118758396592166) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391797) (lf 936849888703545382) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 1053954473460334620) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878649892996) (lf 128657491755072) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 122060286967896) (lf 128108474179749) (lf 128108474179749)) (node (lf 3219847) (lf 1044953873154637912) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 17046077451) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 17047322700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 123153356161110) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317119488048) (lf 8560081960708442816524) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1695919) (lf 7084252369413516525592) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 128654403878956) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 134702523645972) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 936849887629803542) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 8486529178191163850776) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 8053768246) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 1103490772168654896) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195205) (lf 8560081977201117233194) (lf 3195205) (lf 3195205))) (node (node (lf 1302679) (lf 1144039660147474460) (lf 1302679) (lf 1302679)) (node (lf 48933166964805) (lf 139651399188552) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 7969660047360073564168) (lf 131407277777063) (lf 131407277777063)) (node (lf 864774695634010123) (lf 8560226106682844512324) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 110511187435657) (lf 1026926274868150283) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 1917146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 1026943868396666976) (lf 130305886822541) (lf 130305886822541)) (node (lf 25233924200) (lf 7305586274501646270484) (lf 25233924200) (lf 25233924200))) (node (node (lf 1450129) (lf 15704719384) (lf 1450129) (lf 1450129)) (node (lf 169328347742228) (lf 123157785346100) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882133) (lf 114359276273686) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 8560262110191096102934) (lf 3211543) (lf 3211543))) (node (node (lf 12416393353) (lf 17046929436) (lf 12416393353) (lf 12416393353)) (node (lf 1597507) (lf 126456320278612) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 14899675230) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375445) (lf 7674737344151785357360) (lf 3375445) (lf 3375445))) (node (node (lf 12953297049) (lf 1523764) (lf 12953297049) (lf 12953297049)) (node (lf 48933703852041) (lf 1053968770064498760) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 828755799051681800) (lf 7047274569) (lf 7047274569)) (node (lf 128653329661963) (lf 8560262142076933308496) (lf 128653329661963) (lf 128653329661963)))))) (node (node (node (node (node (lf 286725) (lf 425995) (lf 286725) (lf 286725)) (node (lf 12953264273) (lf 15033172020) (lf 12953264273) (lf 12953264273)) (node (lf 128106595147973) (lf 1008918473160163404) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 7674638242969750470664) (lf 8121032777) (lf 8121032777))) (node (node (lf 900803498022609030) (lf 128656283328584) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 15705309280) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 17047568504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105565) (lf 6494019607249497178132) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 774702704428941336) (lf 1812111379) (lf 1812111379)) (node (lf 12886417560) (lf 105558753935412) (lf 12886417560) (lf 12886417560)) (node (lf 66526426882121) (lf 118757591285786) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 972878684917268506) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 12483231830) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 1103490773108179006) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359063) (lf 8781560002974881234992) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 1106040) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 15436562534) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906121) (lf 139653681872972) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071985919098699946) (lf 7969876220142187741192) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 15704612948) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 94566053478444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1103490769484300296) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 7305793440084505690132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46731190542357) (lf 102264782618648) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295844155546) (lf 14630420532) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15034163352) (lf 122056797306916) (lf 15034163352) (lf 15034163352)) (node (lf 3309863) (lf 7305766427282834440228) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539877081226) (lf 128655343976476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571876035) (lf 1053954475876253760) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 1103509465343000646) (lf 15772442787) (lf 15772442787)) (node (lf 3457393) (lf 999907981276201030) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630814725) (lf 128654403534859) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 125352379449428) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144045712696983758) (lf 828744804203675660) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302673) (lf 128657893621771) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1144026467081486380) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1103496267310956556) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 128653061685272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117051) (lf 139653009899572) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853197) (lf 1103489672254357546) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 7305793449980110340134) (lf 3359031) (lf 3359031))) (node (node (lf 12684861581) (lf 1035913683047972892) (lf 12684861581) (lf 12684861581)) (node (lf 98531217821732469624815622) (lf 128655746334784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1103509466953613406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9060139019) (lf 7674737351848366751806) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1122439) (lf 17046790198) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 15435874388) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323595) (lf 15704457302) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 1044936278015803404) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 1053965469650518060) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522401300) (lf 114359142055956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 7305766419586253045782) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462613) (lf 10469408796) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575609) (lf 105565599203392) (lf 12953575609) (lf 12953575609)) (node (lf 140202699612319) (lf 1103503966308384816) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260743) (lf 855785096081817648) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 128656282927176) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 7674521149379438624776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1008889888475185176) (lf 8781560015069509140550) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (node (lf 864778000343957648) (lf 983092) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 114912455614601) (lf 139651667624012) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249700) (lf 882806691161735176) (lf 15638249700) (lf 15638249700))) (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 15705342052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 16443572328) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 7305703368091958116372) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 83566508015640) (lf 12013707411) (lf 12013707411)) (node (lf 12886417560) (lf 139650862153780) (lf 12886417560) (lf 12886417560)) (node (lf 66526963769429) (lf 1103478676735262756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 7969885237237047148570) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 85765531271196) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 15705260218) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1103496271069052996) (lf 15101305041) (lf 15101305041)) (node (lf 3408225) (lf 8781623053369664536624) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 2080779) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 8560262138234951729288) (lf 15704178772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 7674737322161552801800) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 123154362794070) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 102266125090860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1103500665089097736) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708850118846) (lf 8191246162823429537812) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46732801122309) (lf 864774696976515096) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 15704162356) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 1103478676869480486) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 8191327236412815376420) (lf 3309867) (lf 3309867))) (node (node (lf 156132597514252) (lf 8412580074508629049372) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907571875973) (lf 1026926274868314176) (lf 125907571875973) (lf 125907571875973)) (node (lf 195720049893412) (lf 118760812511306) (lf 195720049893412) (lf 195720049893412)) (node (lf 3408249) (lf 972888582535184458) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 112155286732811) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 17047289928) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 17047568468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144045712428351662) (lf 8560027917512914272268) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433739) (lf 128658162409572) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1026915279752036396) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 1103509461450686476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 828759098526138390) (lf 3482023) (lf 3482023))) (node (node (lf 711652314142883974) (lf 1008889885857857560) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551866527) (lf 17047568436) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832738461) (lf 118758665027626) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 1008892084881113116) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 109956934828104) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029942616103) (lf 7674476113383164837896) (lf 61029942616103) (lf 61029942616103)) (node (lf 702645113813434392) (lf 8560226103384309628990) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1122313) (lf 125356808634379) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 15033172054) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 128658163056740) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7969885229540465754124) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 112160387203096) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 1035922480349102124) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 1103512760522489876) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 7674737329858134196246) (lf 3211535) (lf 3211535))) (node (node (lf 14563877015) (lf 10469687324) (lf 14563877015) (lf 14563877015)) (node (lf 106115557171377) (lf 1026932877709574220) (lf 106115557171377) (lf 106115557171377)) (node (lf 9371954918371161129118) (lf 134703463465030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391821) (lf 972878686393663536) (lf 3391821) (lf 3391821))) (node (node (lf 10671595673) (lf 14631141420) (lf 10671595673) (lf 10671595673)) (node (lf 48933703852101) (lf 128657491820616) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 828752500516749320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 774704900767711243) (lf 8781587036667273412678) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1204357) (lf 1106006) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 1916982) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 112158239801420) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962059) (lf 972878683709308936) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 9060401236) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 15436021862) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103466580228128776) (lf 6375989323) (lf 6375989323)) (node (lf 1153055660864929980) (lf 891813891221798932) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14161207443) (lf 1008889885857579032) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 119860189790260) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865689) (lf 1103489671851704356) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 8560054952304818077732) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 1035913683047710748) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 139653279072356) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 1103509465208782916) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3539297) (lf 999903583229689918) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 864785690750451723) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 125358956118100) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648378493358686254) (lf 7969903241739952013320) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7526974222789667537028) (lf 17046757462) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1053947877464211500) (lf 4228259887) (lf 4228259887)) (node (lf 5436465225) (lf 81373255860236) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 8560226080294565445652) (lf 17249067233) (lf 17249067233))) (node (node (lf 86321931657349) (lf 900803496411463704) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684992669) (lf 125351037157428) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1103492970520854566) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7305703377987562766374) (lf 3211569) (lf 3211569))) (node (node (lf 10537361549) (lf 1053952274437046300) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 1026926274868330560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 118761215164496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506553) (lf 1044949475108126800) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 125351036878859) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 125358016593996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1026943867054456918) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 8560054939110678544396) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695879) (lf 6346382606463792283672) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 139649520140332) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1103473178103300116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 8781442895090918227990) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 139648177979416) (lf 1253401) (lf 1253401)) (node (lf 1144019871287591070) (lf 112158239719478) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1576312652513787934) (lf 134702523875376) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522881) (lf 8191327237512327004198) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 1053965468576776220) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1035937872303784008) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 7231790284410349322248) (lf 131407277777123) (lf 131407277777123)) (node (lf 83571943850008) (lf 8191246189211708604484) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 9740205138888510980100) (lf 105558753935371) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 15034171488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 17047437432) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783975) (lf 8191327223218675843084) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187977) (lf 123155503644696) (lf 1187977) (lf 1187977)) (node (lf 20669964324) (lf 105565599039540) (lf 20669964324) (lf 20669964324)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7969903249436533407766) (lf 3326223) (lf 3326223))) (node (node (lf 12416393365) (lf 126454307012636) (lf 12416393365) (lf 12416393365)) (node (lf 17248559289) (lf 14631256148) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457315920) (lf 134704671424600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 8781505959779352690736) (lf 3211601) (lf 3211601))) (node (node (lf 15100797081) (lf 15704883244) (lf 15100797081) (lf 15100797081)) (node (lf 48933166948361) (lf 8486529204579442917448) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 7305658325498614562824) (lf 66527500755045) (lf 66527500755045)) (node (lf 918820090991050763) (lf 8191327257303536304202) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1204359) (lf 15033171979) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1523796) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 1053965471798001740) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458690250) (lf 7969849198544423469064) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 42334217805837) (lf 123154362794068) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 94563637559340) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 134702523547656) (lf 14027448523) (lf 14027448523)) (node (lf 141304358887647) (lf 999900282278887444) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220629) (lf 83568521297944) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1026932871938015284) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 1103496268921569316) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 891813892295540772) (lf 3162407) (lf 3162407))) (node (node (lf 6862900449933387776138) (lf 102265051070492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 900825484228100160) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1103496271203270726) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 972885284000301124) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 94567060389932) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 112163608428616) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 1035951066443415636) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 8191327221019652587528) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647215) (lf 15705260043) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 900814491527741484) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 134702523580428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371))) (node (node (lf 85771907383428) (lf 119856968663064) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211743) (lf 15705260084) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253801626) (lf 1103503965637296166) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424565) (lf 972878685722574886) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230797) (lf 918820093944234012) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 8412724209487914467392) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497435301) (lf 1103509466550960216) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 1071975470918910040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 17046790196) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 704596) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 139653009899606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 8781442889593360089100) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 7379400274593406222360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 94566053756972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119860928987282) (lf 12349243412) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 1026904285978066968) (lf 48929945329673) (lf 48929945329673)) (node (lf 21475369022) (lf 125358956118070) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195679) (lf 1103492971191943216) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227973) (lf 972878685991010346) (lf 3227973) (lf 3227973))) (node (node (lf 1564831) (lf 128653330415644) (lf 1564831) (lf 1564831)) (node (lf 57729259987013) (lf 119860189904968) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 8191020976244990836744) (lf 128108608413863) (lf 128108608413863)) (node (lf 900803497418096664) (lf 8191327254005001420868) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 684626317392527492) (lf 1026926277485690944) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 1785976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132676) (lf 128657893818464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 25233924184) (lf 7969669061156398088212) (lf 25233924184) (lf 25233924184))) (node (node (lf 1712273) (lf 10201530392) (lf 1712273) (lf 1712273)) (node (lf 34638307581975) (lf 125356808634420) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1103500666028621846) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 7305649328194964455450) (lf 3227927) (lf 3227927))) (node (node (lf 14563877001) (lf 774704901304713244) (lf 14563877001) (lf 14563877001)) (node (lf 4765294659) (lf 15704997972) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 134705745166440) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391829) (lf 7969885249331675054128) (lf 3391829) (lf 3391829))) (node (node (lf 15100780697) (lf 12885426228) (lf 15100780697) (lf 15100780697)) (node (lf 57729796874249) (lf 1035937873511891016) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 7674611221371986198536) (lf 66527500755017) (lf 66527500755017)) (node (lf 85771236081692) (lf 8781623070961850581072) (lf 85771236081692) (lf 85771236081692)))))) (node (node (node (node (node (lf 548869) (lf 1105974) (lf 548869) (lf 548869)) (node (lf 15100747921) (lf 15301640244) (lf 15100747921) (lf 15100747921)) (node (lf 110514274869385) (lf 1026932871938080844) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 7969786148149640167432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 109960491892808) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 15033368672) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 16443015204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105533) (lf 828755799856988180) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 774702704563159064) (lf 1812127763) (lf 1812127763)) (node (lf 1573049) (lf 119859652853812) (lf 1573049) (lf 1573049)) (node (lf 48934106505241) (lf 1103509462390210586) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 1044936278955327514) (lf 3490073) (lf 3490073))) (node (node (lf 10404098780955983101962) (lf 1053936881274028060) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161584323) (lf 17047175254) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 118760007204926) (lf 15101321425) (lf 15101321425)) (node (lf 3277145) (lf 7969930285327948841008) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 983051) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1917114) (lf 12013854883) (lf 12013854883)) (node (lf 8560262142083443769540) (lf 14630436948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726117) (lf 8191237149027105013768) (lf 15906726117) (lf 15906726117))) (node (node (lf 112710479126669) (lf 9060679764) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 139649519878188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 108860778528776) (lf 14966972619) (lf 14966972619)) (node (lf 140204310257855) (lf 7969876226739257507860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29138736029701) (lf 102264782635032) (lf 29138736029701) (lf 29138736029701)) (node (lf 846779546229620890) (lf 123151745450036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564262040) (lf 1103509463061299236) (lf 14564262040) (lf 14564262040)) (node (lf 3326247) (lf 7674737337554715590692) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 139650460254236) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 105558888316992) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1103512763877933126) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1044943977549987910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 9060139060) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 126457259802696) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 139653278367828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712696983726) (lf 7305586270103599759372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1433745) (lf 123154362990688) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 94563772039212) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 114358605185036) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 83570937462808) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117039) (lf 1035953265466703924) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853149) (lf 1103490771766001706) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 7969876236634862157862) (lf 3424567) (lf 3424567))) (node (node (lf 14832345229) (lf 128653330120732) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768226848774) (lf 918844280784126024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041038983332) (lf 1103512766159634536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 112159246352395) (lf 7969885257028256448574) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1237127) (lf 105565599039499) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 1917012) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1026943874973335648) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1071957875780075532) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 10200973336) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 1008900882584829996) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681532436) (lf 1103500665894404116) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575601) (lf 1026926280639807552) (lf 12953575601) (lf 12953575601)) (node (lf 1144037465621479630) (lf 1103509463866605616) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293511) (lf 882806693846089776) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 112161729380396) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 109959216545864) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 7969669054559328321544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 83571944390680) (lf 7969930297422576746566) (lf 83571944390680) (lf 83571944390680))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422878792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008893188419813520) (lf 2080820) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 128107668906183) (lf 1008918473160179788) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 891813890416492552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 614411) (lf 128656551280651) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 15301804132) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1103458883646619656) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 8560081965106489327636) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 900803493190074392) (lf 14161191059) (lf 14161191059)) (node (lf 12886417560) (lf 918844280247222324) (lf 12886417560) (lf 12886417560)) (node (lf 53332287332377) (lf 134702523777060) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 8560262112390119358490) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 900805692213329948) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 14631256184) (lf 15235342531) (lf 15235342531)) (node (lf 15101272273) (lf 1103500669115629636) (lf 15101272273) (lf 15101272273)) (node (lf 3440993) (lf 891817192172601406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 2080907) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 12885590080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443769480) (lf 8053768276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 7969885227341442498568) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 123154631229526) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 139650460385324) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 1153061708849987774) (lf 8560181044298291658772) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 83417800140907063963435012) (lf 8412580072309605793816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107357) (lf 8053751860) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350171) (lf 12349390886) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391789) (lf 8560262117887677497380) (lf 3391789) (lf 3391789))) (node (node (lf 1279038238836817932) (lf 1053947876390469660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 128655746039872) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848296484) (lf 1103509465611436106) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424633) (lf 1044946176573243466) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 9060384820) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 13690896460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 123159932829782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449944145) (lf 828753600296828940) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695883) (lf 139653278367755) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1035922479140995116) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1103512759985618956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))) (node (node (lf 83573018345606) (lf 1026904284635775000) (lf 83573018345606) (lf 83573018345606)) (node (lf 864796144299262110) (lf 12483231798) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008927827197264028) (lf 1103503965905731626) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3408193) (lf 7969930279830390702118) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 1026906483659030556) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 119860189888584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 7969624018563054534664) (lf 57731273252903) (lf 57731273252903)) (node (lf 10201653272) (lf 8560262132181328658494) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 40133852274697) (lf 15704997899) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361715875) (lf 15301640278) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510062301381) (lf 139653279334500) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 8191246158425383026700) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 10201235480) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 128654404157484) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1103472078725873686) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 14631010332) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559225) (lf 128656552181836) (lf 12953559225) (lf 12953559225)) (node (lf 1144037465621381278) (lf 13289062470) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440973) (lf 1044936280431722544) (lf 3440973) (lf 3440973))) (node (node (lf 12953313437) (lf 123156845821996) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874309) (lf 119860190183496) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 7305649318299359805448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85770967089180) (lf 8191327255104513048646) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 1335429) (lf 1138774) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 983094) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 1026940575498928204) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 999900281473581064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 9328836692) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 1917048) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 1103472077786349576) (lf 6375989319) (lf 6375989319)) (node (lf 141304358953199) (lf 909828289731313684) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013756563) (lf 1026904284635496472) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 109959216431156) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 1103490771363348516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 828759099465662500) (lf 3195173) (lf 3195173))) (node (node (lf 120409073885339) (lf 85769960456220) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150531) (lf 15704998008) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 127556503011396) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 1044939579503476798) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416455883) (lf 15705260116) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485287) (lf 7969930263337716285448) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7527046280383705464964) (lf 17046790230) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 900814489111822380) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 1103472078054785036) (lf 5436448841) (lf 5436448841)) (node (lf 17249067201) (lf 8191327227616722354196) (lf 17249067201) (lf 17249067201))) (node (node (lf 702645114753925252) (lf 1144024266716020760) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864795044787617948) (lf 8053768244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 120410684874907) (lf 1103496269055787046) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337))) (node (node (lf 12684861595) (lf 900805695434719260) (lf 12684861595) (lf 12684861595)) (node (lf 1026930679425286276) (lf 128655746056256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 1103509466014089296) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539321) (lf 1071971072872398928) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 9060679732) (lf 13221666949) (lf 13221666949)) (node (lf 126455045701766) (lf 15705145420) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 1035951066443415638) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522337872) (lf 828759097855049740) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1433759) (lf 702645108377616408) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1008900880974135340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229187940496) (lf 1103475377126588436) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 8486511163792654336024) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019321196232862) (lf 5772050486) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913153249393488019486) (lf 12349472816) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 8486529180390187106332) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 128656282910792) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7305577260705321746440) (lf 135805726957799) (lf 135805726957799)) (node (lf 102264783036440) (lf 8560181070686570725444) (lf 102264783036440) (lf 102264783036440)))) (node (node (node (lf 9740205143286557491204) (lf 105562176667712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 15302606948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 8486529217773582450784) (lf 130306155323533) (lf 130306155323533)) (node (lf 17047675110) (lf 8560262104693537964044) (lf 17047675110) (lf 17047675110))) (node (node (lf 11879456905) (lf 125354526933016) (lf 11879456905) (lf 11879456905)) (node (lf 20669964308) (lf 12482936884) (lf 20669964308) (lf 20669964308)) (node (lf 53332287348821) (lf 12349259798) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7969930271034297679894) (lf 3195157) (lf 3195157))) (node (node (lf 14563877013) (lf 15704752156) (lf 14563877013) (lf 14563877013)) (node (lf 17248559281) (lf 123157785346132) (lf 17248559281) (lf 17248559281)) (node (lf 193520556818520) (lf 14497022040) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244369) (lf 7305793455477668479024) (lf 3244369) (lf 3244369))) (node (node (lf 15101075615) (lf 11543707692) (lf 15101075615) (lf 15101075615)) (node (lf 57729259970569) (lf 1053967670552854600) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 7969741112153366380552) (lf 57731273498697) (lf 57731273498697)) (node (lf 85770967351324) (lf 8560262138778398425162) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1335431) (lf 15301640203) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1786042) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 1008918474770874444) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071986469458690218) (lf 8191210127429340741640) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 80999653353768227677749252) (lf 123154631229524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 119858310578220) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 12349145096) (lf 14027448519) (lf 14027448519)) (node (lf 141304358887615) (lf 1044936278552674324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 29139004465171) (lf 83568655515672) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 128656551280692) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297449857048) (lf 1103500666968145956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211559) (lf 936849888569327652) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 119859250954268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 900825484362317888) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 1103500669249847366) (lf 15772475619) (lf 15772475619)) (node (lf 3309929) (lf 1044942878038360132) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 119858310512651) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 13422461000) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 128657893621844) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 8560262102494514708488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044590002182) (lf 1026943869403299936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 918828887621337132) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 12349177868) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075))) (node (node (lf 85772108734596) (lf 1008889885857841176) (lf 85772108734596) (lf 85772108734596)) (node (lf 11732417495893667069982) (lf 17047437364) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 990912328639266970) (lf 1103509463195516966) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473717) (lf 999900283486847014) (lf 3473717) (lf 3473717))) (node (node (lf 10537312397) (lf 85767679016988) (lf 10537312397) (lf 10537312397)) (node (lf 56630687899719) (lf 1053965470992695360) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 127557845188696) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 1044957171689521246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 9060384822) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 1785940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495237412451287052) (lf 1035953265466703958) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 891813890684928012) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 8412417942723020161048) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1026940573351444524) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103489670777962516) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765))) (node (node (lf 1261056275853262868) (lf 1144039659879039000) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475369008) (lf 123153356161078) (lf 21475369008) (lf 21475369008)) (node (lf 140202833862863) (lf 1103496269726875696) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162439) (lf 1044936280029069354) (lf 3162439) (lf 3162439))) (node (node (lf 1826975) (lf 139653681479708) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 1008916274136924232) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 83571944095768) (lf 8560262135479863541828) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 7379382255801213173892) (lf 109960223178824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 2080986) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 139653682036832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 206716307046488) (lf 6272631656766815633428) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14027202705) (lf 17046896664) (lf 14027202705) (lf 14027202705)) (node (lf 170428463505446) (lf 12483231796) (lf 170428463505446) (lf 170428463505446)) (node (lf 53332287348809) (lf 118757322850326) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079))) (node (node (lf 14564139161) (lf 774704903452196892) (lf 14564139161) (lf 14564139161)) (node (lf 5033730115) (lf 17047175252) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 15570763880) (lf 15101321437) (lf 15101321437)) (node (lf 3424597) (lf 8191246178216592326704) (lf 3424597) (lf 3424597))) (node (node (lf 12953297041) (lf 13690830900) (lf 12953297041) (lf 12953297041)) (node (lf 57730333745161) (lf 128656283205704) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032805) (lf 7969759126551875895304) (lf 8121032805) (lf 8121032805)) (node (lf 11543830572) (lf 8781695128555888640080) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 286739) (lf 1523723) (lf 286739) (lf 286739)) (node (lf 15101075609) (lf 15435874356) (lf 15101075609) (lf 15101075609)) (node (lf 119311039013063) (lf 128656551346252) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608659657) (lf 8191147077034557440008) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 106507) (lf 112155823800331) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 17047486560) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 16443113520) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 8560054943508725055508) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 8264916047727113371672) (lf 10134659219) (lf 10134659219)) (node (lf 12886417560) (lf 1026926274868150324) (lf 12886417560) (lf 12886417560)) (node (lf 66526426882073) (lf 1103473179177041956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162395) (lf 7305793443383040573466) (lf 3162395) (lf 3162395))) (node (node (lf 10404098780955983101962) (lf 774704905868115996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 123159933567072) (lf 15235326147) (lf 15235326147)) (node (lf 17248821471) (lf 1103509464806129726) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 8191327243009885143088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 1138808) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1523832) (lf 15235080355) (lf 15235080355)) (node (lf 7969930299079227113608) (lf 123151745466452) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726093) (lf 8560172030501967134728) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 9329115220) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 119859251085356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 140203773386943) (lf 7674737328758622568468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801155093) (lf 128655343943704) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 125351037141044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159866572952) (lf 1103512761596231716) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 864776895999770652) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 119859653017664) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789)) (node (lf 3252619) (lf 1071965575314260038) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 12482674699) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 15705112648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 128658296324180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 7674521151578461880332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695889) (lf 139653010219104) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 119858310840364) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1103500665357533196) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 7674593214670058078230) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 139648177963032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 139653278367796) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 1103492970789290026) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 7674737338654227218470) (lf 3522871) (lf 3522871))) (node (node (lf 8117414155484147122316) (lf 85769960718364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1053954476413124680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 828739306377019400) (lf 1892455) (lf 1892455)) (node (lf 9060384779) (lf 8560181067388035842110) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 1368199) (lf 112162668904459) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 983124) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 128657894621280) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 12483493912) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 1053967668673806380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 118757188632596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 7674728322658879438870) (lf 3326221) (lf 3326221))) (node (node (lf 10268893321) (lf 112160655638556) (lf 10268893321) (lf 10268893321)) (node (lf 141300197744817) (lf 112162668970060) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926708908190) (lf 1103512762401538096) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 891813893100847152) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 11543412780) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 139651399204936) (lf 48933166964745) (lf 48933166964745)) (node (lf 8781695141208057757862) (lf 8191029983444245594120) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 139648178413592) (lf 8191291226307494019142) (lf 139648178413592) (lf 139648178413592))))) (node (node (node (node (lf 1106053) (lf 1106004) (lf 1106053) (lf 1106053)) (node (lf 1008911880251736208) (lf 688182) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 128106595147913) (lf 1026932871938097228) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 909828288926007304) (lf 15638249672) (lf 15638249672))) (node (node (lf 1155211) (lf 128656551796812) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 17047519332) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1103463281693196296) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 855785094202769428) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 83568521281560) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 109956800512052) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 12349374500) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 7305658340891777351716) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 85767544537116) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 17047437498) (lf 14161633475) (lf 14161633475)) (node (lf 17248821465) (lf 118760409858116) (lf 17248821465) (lf 17248821465)) (node (lf 3490145) (lf 936853188446388286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 94561490010123) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 17046356052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906480301) (lf 8191246156226359771144) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 125351037157387) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 7527136367765052981292) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1103509461182251016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153061708313116862) (lf 7969930269934786052116) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 83418980732527781374738436) (lf 900803493995544600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559213) (lf 17046339636) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1103489671985922086) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 7969759143044550311974) (lf 3440941) (lf 3440941))) (node (node (lf 156132597465100) (lf 7527172387765978988572) (lf 156132597465100) (lf 156132597465100)) (node (lf 1026932878649893058) (lf 139650862317632) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1603338648727093284) (lf 1103512764146368586) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3449251) (lf 972891881070067792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 9060401204) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 14631403596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 125358956118102) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 7305658327697637818380) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302663) (lf 15704612984) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 128654403862572) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1103464382010146836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 7674638250666331865110) (lf 3547567) (lf 3547567))) (node (node (lf 86871620378758) (lf 128653061701656) (lf 86871620378758) (lf 86871620378758)) (node (lf 1144019871287689390) (lf 109956934729782) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 8560226090190170095654) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 1026940572277702684) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 1008916274136907848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 5534689829625983565832) (lf 61029808136231) (lf 61029808136231)) (node (lf 774702707851493400) (lf 7674737355146901635140) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 9739988966106397196292) (lf 15704998027) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 983126) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323589) (lf 15705260152) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108019663920054450) (lf 8560181039900245147660) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 10201251864) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 139653681610796) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 90170020102166) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 8191246163922941165590) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007063) (lf 123155772080156) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559217) (lf 139651668459596) (lf 12953559217) (lf 12953559217)) (node (lf 1144036915530023070) (lf 134704134553680) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490125) (lf 1071957878195994672) (lf 3490125) (lf 3490125))) (node (node (lf 15100797085) (lf 125355869110316) (lf 15100797085) (lf 15100797085)) (node (lf 44535120437257) (lf 1053965471529566280) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7969732104954111623176) (lf 1908841) (lf 1908841)) (node (lf 102265050595339) (lf 8560262136579375169606) (lf 102265050595339) (lf 102265050595339))))) (node (node (node (node (lf 1597573) (lf 1785995) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 13423296584) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 128657491853388) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411765419) (lf 1044936277747367944) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 14630420491) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 2081002) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103473177297993736) (lf 7449731143) (lf 7449731143)) (node (lf 141304358953183) (lf 936849887495585812) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14161240211) (lf 1035911484024455192) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 112155823800372) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 108862657576996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941))) (node (node (lf 120409073901723) (lf 85767544553500) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 17047568570) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 1103512763743715396) (lf 15772459235) (lf 15772459235)) (node (lf 3457381) (lf 891820490707484740) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 94567060373548) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 12885884992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509478091) (lf 17047437396) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 8191291192222633558024) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980976582794) (lf 123159933182048) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 900814489246040108) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 1103475376589717516) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 8560262109091584475156) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772108734610) (lf 1144026465739309080) (lf 85772108734610) (lf 85772108734610)) (node (lf 1564735) (lf 125358956118068) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 1103500667102363686) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 891813892429758502) (lf 3309873) (lf 3309873))) (node (node (lf 14832345243) (lf 8412634117704157593628) (lf 14832345243) (lf 14832345243)) (node (lf 1026932878448541828) (lf 1026940574693621824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 1103512764549021776) (lf 130307766132901) (lf 130307766132901)) (node (lf 3187075) (lf 999917876880851032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 9329115188) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 13691191372) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388872717) (lf 128657893621846) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 7305703363693911605260) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1695903) (lf 837755302798655512) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103478675661520916) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 891813891356016662) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 1008889887468552216) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 8053751862) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 1103489672657010736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178821) (lf 7305703380186586021930) (lf 3178821) (lf 3178821))) (node (node (lf 1302683) (lf 1053967667600064540) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 109959216529480) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 7674512142180183867400) (lf 131407277777095) (lf 131407277777095)) (node (lf 864774700399067160) (lf 7969930296323065118788) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 9740205143287027277830) (lf 119859652853771) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695816810634) (lf 15436824678) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 1053967672163467360) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307046488) (lf 828744804740546580) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940553) (lf 126454038577176) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 14631256116) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603593) (lf 1103490770423824406) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007061) (lf 10469965852) (lf 119309428007061) (lf 119309428007061)) (node (lf 9445602264933595545776) (lf 125356808634452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818512) (lf 134705074077790) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342673) (lf 7969876242132420296752) (lf 3342673) (lf 3342673))) (node (node (lf 10537345169) (lf 17047060524) (lf 10537345169) (lf 10537345169)) (node (lf 57730333810761) (lf 1026930674257133640) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 8191102041038283653128) (lf 8121032807) (lf 8121032807)) (node (lf 85770967367708) (lf 8191327260602071187536) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1597575) (lf 15301959780) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 15033909344) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 1026932873280389196) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071986469458493610) (lf 7305793433487435923464) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000833945388945089052676) (lf 125351037141003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1026915279751774252) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1103486371437723656) (lf 14966989007) (lf 14966989007)) (node (lf 141304358756543) (lf 1071957876316946452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 46732801122323) (lf 1008889885857595416) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 139651667558452) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622395033) (lf 118758262374436) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227943) (lf 972878685588357156) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539944263818) (lf 1008908581582143516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 1053952276852965440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 118760544075846) (lf 15504007331) (lf 15504007331)) (node (lf 3244399) (lf 936857586492899398) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483200005) (lf 1026915282100977708) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 14631370824) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461699) (lf 123153356161108) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 8781623031379431981064) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 1026943867054456843) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 981896880496148524) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1103490769752735756) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 1026904284635758616) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405487) (lf 1026943867054456884) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 1103512761730449446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 1044936279760633894) (lf 3506485) (lf 3506485))) (node (node (lf 12684861589) (lf 1008892084881096732) (lf 12684861589) (lf 12684861589)) (node (lf 98530627489893313900199942) (lf 1053967670015983680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1103512765085892696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 83571943604235) (lf 1071984267011932264) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 319495) (lf 9060401206) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 15033172052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920055308) (lf 128658162090070) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 936849886958714892) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 8486204919017992585240) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 128657491591212) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922882998340) (lf 1103490770289606676) (lf 186922882998340) (lf 186922882998340)) (node (lf 3195149) (lf 1044936278686892054) (lf 3195149) (lf 3195149))) (node (node (lf 1261056275853262856) (lf 139653681446936) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575613) (lf 1035953265466703926) (lf 12953575613) (lf 12953575613)) (node (lf 140202833862815) (lf 114361021104176) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211591) (lf 7969885246033140170794) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 11543150636) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1026930672914841672) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 7231799291609604079624) (lf 135805726941383) (lf 135805726941383)) (node (lf 83571944112152) (lf 7969903275824812474438) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 900799099506311300) (lf 119860189790219) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1035953266674679908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105589) (lf 6493992585651732906004) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 774702702281457688) (lf 1204243) (lf 1204243)) (node (lf 170428463505430) (lf 17047175220) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769431) (lf 1103509462121775126) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 891813891624452122) (lf 3293463) (lf 3293463))) (node (node (lf 119309428007049) (lf 981879287236100124) (lf 119309428007049) (lf 119309428007049)) (node (lf 5033746499) (lf 123157785346134) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 134706147819630) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 8560181059691454447664) (lf 3490133) (lf 3490133))) (node (node (lf 15100780689) (lf 688180) (lf 15100780689) (lf 15100780689)) (node (lf 114912455614661) (lf 139653681840200) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 828759097586614280) (lf 7047258185) (lf 7047258185)) (node (lf 11543863340) (lf 8560289168072744091736) (lf 11543863340) (lf 11543863340)))))))
set_option maxRecDepth 524288 in
private def p28882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2440d043cf80d20f3a1e8c06907a1416e1c4905aa29b012481a50cb81ee432a12cc06704b1452e35986928e4318ac349414980ca07640b4814882c3076403281610e4145262d0802ca28f1ae434942d58c7a0b52398c7a50e61435e07290d6a28b11d4814514383b2053e032814ea28318bc15150f1839a017c17d90f0a09b1614826513f837a013409e513d83ba160410643d380d20f4a89dc1dd0ad91d263c38748a16707448595079809241e2383c7b70e0d44e604380e1050a00ec04e513780520eda3d1c0670f4544d610d82d1217944ce0ec80daa26300ac1db512f84360912869c3e121a544b6031804900fd1c8e25485ec8ddf035c39140bd8dde02f2823c049208d44ae24f80daa217003488586e0a18343040505129858e0ba2893c75d0da11b1602d808d0d8a444a892c7550ea60d72856c2b72159448e04982c101b5112604a8448a24303e410650c5817a43140a2444d812a113288fc0670586036a88ec3ef0975446e06380d905c9446617d90b284af019c12b51178062028288ac0c705d1444e244805b06fe0f8c1e046ed8dda02f2888d0c10139443e25386488ddb1bb436a8072a21b163426946f38de602f2885c7a70d81442606180d505c9441e36a87748dd31ba405e472381aa1922372c6e50e45433602d90cca20b1b5439a407780b601da866c03500dd42ce02d90cd0f0e1c8c1268007000642ca866c05b0db21bfc866510381aa0ba2880c27d05c11c2e37d870a8e571e1c39550b5812642d287fc36306191d6e3d3875aa1fb0874153414d80ca05323b3c74b0ecd430686080bca1f7013c1498709843a08fa0c2c0bd0e12061287cc371061943de872835ca1eb016c06f809d00e243ce36a86e0a1e304140a150e180ce4382877c0d521dd0976045825ca1df030c174477781f20ba2373c7770e961b9a1e5c069093a0e041e550ed80a604e2875c72b0dcb1e1c37250e981f2439e16182e8a1cb1eb43a7425185860942871c065020e0532366c6cd0efd438616187a2a1bf13542ba50a9934604a45bd47ad8f5e1eb2378c6f101791dee3dd877a8e5303b485446f58dea1ee4369407b81e6059c03d471b8942036a375c0eb0e35097e12f80bd0dd61ca2393c7b70e4d1c7e3d3871e8dab1e9c36a50d780be435a86ec0fb0b1a084286dc2f321b3428433c50d7806601ba36fc7b90dbd434602f90d0a1831ba43db86dc8e37023c02280b08d8f011402381c68d8b1d9c05e86c70de51af638d87230d7a1b1436887652181435637680bca183430403950d3817a0f0437687618f4e1d82868c219049d0f1e1bf84ef078d433e08290c2a19b01bc0008142a197012481f4733813a0b6c36f87b90e65432604a90c78936036a861d0c301791bee3d386faa18b1bec3d386eca1871bbc83181428e6f1b1439b50c1800a0f02854c08f037a42a237bc7b70ded42ae03780bd21561b4285fc2cf217b019c128470d8f421c32858d0b10e3542ee3038244a1731edc38d50b780c601ea85ac21d04f51d763db875c8e131c24375c7b90dd5067e048819e8e43041c0a446fd8dfa1e8439050b3828601bc37b90b18f6e1b42857c7b90de909260498248a0b3025482c42778d8a1c8a124c2cb04ed090612080150491068e04881a2a15b086412641a3821e068a855c7b70dd142a602680b0a14f019c16787a384360942040c06301011b2e36587a2a14b01a41c083cea04b005c015823e8e8f012c81243518122068a1a7c35101aa0d3a367c5150972180c84442278d9e1d1a112c225044e19ba366c6cd0f65428e0528484a1431eac39cc7bb0e711b263d686c90e9e0d6284fc2d706b1427684e85748f7b1e343be84e08e871ef43a1509d8ef61eec3c542ff82820bfa3bec7af0ef91c1636687048ef31de43c1c7bd0f05426e190832305da09d284cc7130e771ebc39d509784560b3413a50958a020504278501d8cba4072849c3310d2542461658272a11f0b2413a508d8c4e422e2a1843d08f5422633b90878ae613563d687af0f19132e26580c709a9421627b84dea107004c01483b0a103087c10e8324a0ff0c841928093043a0b2c13a507d843a0a44139507b86860c8283cc06301ea01ea815c389205541de04a84a30712113283ad0751c6a0f847165075a0d238e41f28e2aa0e70cac19250718186031c2b3506f8d6a41b61978692a0d7031c06b820ca0d30fdc1ef8e30a0cf01a41e550658ec6418e3d086fca0c3079c0a8505f819a034c016505d843e0884337505b80d2128c1e55059894a113282bc173026941560be8528a0a712b406d5051821a136a827c5470901413624f904b83ba159a824c0290275411e079806302f201ea822c1750a51410e2a38484a0830304067820ea07f018c210807ea07b18bc349503b8b0a127c269503985d240de06a820ea06b018c07a807ea067018c20d807ea06303e41b882e8a05f19cc304502d858e192a815c09509461112814c5910b161a4a813c5830af61a4a2b4c49d00d20ffc1c083cc8acb15a406b8564a04b018c07b841500fd408e317865f2043152c1998692a03f197c80ec3312037152c3495019844609ca80bc679202b16ac809c7ab0f2b1eec3ca50118cbe18bc807c5470d25403626084c901b5402e283867aa013045c0ce500785b2196212cc22305920962802c2d9050d400e25a84b91839) (ReplayFast.packedGroup 6 0x3e492bc1dd01b5495625583d0a4a7087413952519ece3e34927c1db058a0d941a6524d81e64592925ce6300723a728eec35b23ba1d3a809c04900f916be2fe85af202619e2924d23501b6024419252478cae491636587b0a487188c3138444a48305540ad8ed0a47f021c862523d89160f8c83283c4a0d30a04834470b82aa1c2a91dc1cb020a061a91cc2c5069948de879809ca323037c018918f0b0a13340d29190a46b024c16580daa467189c30e46f58a8a071a097c3f309ba01c437a812ea46304541a850c580ba4312385c101034e072c385522f8b720912916c6b30d5148ae16f832f0c5e029c1535229855e085c13f825ca44f125c2e483c0a44b077c0878150a447078418d82cb06991ef618d909085d71ef42b942e385d6031417152218e761d3a90fca0b0bfa281290ec4f509c1486e3ca85aa827b04240cd4137827a004c09b52198726137a90bc2cb06a541f6166907c877303c426843af875e005c1dc521581e202d2909c05108d648461c183b0a41f1e542d4445d873a1172906c77b09bd482e2a180af241306540e352078d6e164a902c26920e5480e27c9201a3e613828ffc5970c3547f62a1843d0a6d47ee2a291f9832a14e28fbc57909aa19ea8fac59b005947ce3bf87b30cf51dce38a8772a3e3166c2cc802ca3df142c26f8393090a47b62588578a3d7199429b51e986561a4a8f3d0e506b547960ff81ef01b5478e16c8288a3c304a40d651df84d218728eec7ad0cf5476e134831ea3b3023404391d7896e116a8eac6a50641474e04480870355474604780ed01b5473e009823e8803150c29e43818702100483351cd80a202ca8e5c449089a0e0c82151c980a609128c7c0fb231d471e36f875ea38b0dfc1f4912b878241968938072878f077407d912a828f017427783c720ca051a8e1c6710489470601b80e507ea01ca8dfc59d0c3546f60708455007a1eba8ddc03707ba0f0489380709eeb3ddc7bd83f31ee93dde1ee83e71eed46e602280b2a36f02442ae855901b6006c0ce51b58c5e120a8d9c531201140ce07a804b2065050e0e882fb028546c608481d70362066a8d7c0e3007a115c050517f8c4a45fa8d6c19b033e045c29b51ab8da201ca8a4c41f0105440e01a80728bbf168c8a445dd8bba177c33750ad858a0b9a1c6d10304150e2e1c6838b0cdd061604582b9030911ce23981c501651bf617d8101215a1bf40a151a986ea0dbc34943cd893a0f328d3c4eb028946960ed834ca347085486690b10499468607e82e8a33f1b4424686e8a33b00c4037511d8b0a08423cbc053223a1e5a8cdc03107de115c8ccc07121e6027a8cbc6270c41465631d86a8a327165c2de42e1858e0b82899c06522654646227809ea31f1614107518d83d20d328c5c17d0b1a149a8c4c1cd030d0d061a080daa0a707a482951878c9619248c2c59d0c41460e1bd83bea2fb12b48be518189520f4a829c2d320a545fe2cb8620a2fb1a9c8b6517b8062037c834517988ae027a8bbc419010145d606280c3069940fe07b903ea2e71274833517185e61ce43a68358a2bb16e48ae47b981da1ee214fc29f053a1a4a8b7c38120cd45b6169864aa2d7420411f470b828a1c2c0c35163a2c60d328b4c38107a5459e36a8072a2cb012485b516385a61aa28b0c37b0781457e24e83d2854b18a415142a1854a1a3c150515d8702100c1da515b809e03b414e9159838602c28abc6270d25455635382d306a5454e0138246a2a316e41da514583ca053a88ec0270275445e36a806ea1eb03c423880b4a1830e041da50758c520a9a834c09d21d609721c3c387070a19ba830c04f053e11e405a504985a61a741a9404781e605c402390b6a0730ac4399c0e100760a1439947bb820e052a3dcc4d3228a133a3dbc01720911cce04387328f5f021c86046c589221b1235ec0610d791e9e073911c878f124c1e347a5810e43d23d0c5ef20e91e7607c90388f37021c88b479780a608fa3c8c3f920d11dae032906080e7016c039406f80b601ba03ac05b00e901c602d8070849b017c12640a1810e02820c3c089030d06260448188878701841e143c180c20f0204ec08701390efe03083be878b01841e2424f80be093a0a3c05d028d051602e8144828701740a14433811a10ca04fc087013d116625b84588e8b1ebc3a247698f761daa396c7bb0e591c463dd87108d831e9c36047178f4e1c5a374c7b70dd11aee3db86ba8eab1edc3b447538eaa1d4a3a0c7550e811e3e3c8878e8eff1e443bf476f8f221dba3c4c7a50f351e1e3d287968e971d2c3c447858f0e1e7238cc7870e311d663d087848d7f1ee435f47158f721d62361c7b90e290036361800c8d831b0400646bf8d7e003235dc6bb001942b602f90aca29f03ac02290b684a3019c128407b80c601ea84bc093212d423e049908ea123024c848507d812641f281dc0fb2075111604a84448173023c05c40b5811e02d22dfc6710b7d111e04a844688970254225425580ce0952129c06704a509ee049827a84e7024c1394275812609d280cc093203109e60498278879b01a41e6415180ca054203ec06300f9020e03180828167023c05940b1811e02c205bc08f016d052e032814a8b7b19c42de45c58ce217122e0c6710b81170e33885c280ff018c03f5009812240220cec0910339066e048819a8343)) (q (ReplayFast.packedGroup 6 0x82c0df932b8d2611be23784cea64b034c0608463099d4c7e81c8516a62b007c00783b50c560ec281cc17525dd3c9606780c100d205cc1068211034a06f41ab90391cd50bae1758818910301a40338f4911023d1a758cf2707f23c92755ceab07f20fec7f74eab9fca0ff47f4451785d6206428b806900c637547588ea707f23aa42c08eaa9d6b007c00783b09d6301a428b8eab0b0a376e1ea90948a2f0bac40c851707ce0f8c6ed85850b023aba6edceb50b1a3ac26e7c0d30182133a28bc0631bb60f546e793150a2e149c6ec531580c616042c28dd79bb20f7c6eb4dcf80c6376c0328dcf1ba20bac0be8dd907be13b46eb858511551b363668676917b0e4c2d885a911790bae1ea80d30182018c2b884b905d64c542698dd6a62b15c498a931ea6430f6c710531fa63e12e417583d501a6030403184d30a4e38d298fc4b905d60f5406980c100c64c7c2698e10a63f05dc175806301a603041ea84b909a638d2986c5950b7d422600d800f0a9604ea175c2eb21120f54986931ea1134c842f784b9264a0f9c8448822a6530aec88c53278b724722992d31509720f5406980c100d24c9a990c2eb263e12e41ea80d3018201a4990932507fa4c34993c4d31fc94c961ea931500d24c347f7532187ce0fa4175931f09720f5406980c1261a134c7fc45eb8e720be22f3c5eb0cc6179a175c4b907aa034c060806905d6134c75342eb89720baa987c0cf01824c3a175c3e705d5337600f800f0ce20ed466e531f89720f5406980c1263e134c74b531fa63e05d4990531f89720f5406980c1262a4c7a991d32307fa0f9c7d253239f420fa47dc532187aa14a298fc4d31f5d3e767ce83f507ba3e927cecf9707d23e7298ecf9f26370f747cc5151803e003c8a842eb85d6203a96ec5b925b94c662dc82970485445e88b86e08f831f043745317887a186a98ac51509fa22c2989c62f015e1212988c36304214c3e0be8210a61b05dc293530b86fe10ca984c7ab0e720bca3e2c063010e02343e28dc708d6383a983c7c921894c1697b8e0ca60712e443052ff819e030497f530180d2018c70683e11c2d44ae005800322554bfe0a98210a5fb12e440c52fb87421c5436952f980c6382a97bc3e307de3e5a97ac62d20dd1de640c88050ef2204a8ddc62d0d2537ce1bd91ba910301a4033806307be0fe46f9487d90fa220427b88aa90fb13d4284887ca51f16ac94782f29f93033c03480651dea3f9417d85cf1f9245547fd47e381a6033c2b645178fc64bd4455851710f94bd6280850511011f8e3f187db09fa1f7a7c3d1a11f0d4bce034806500c638ec6f384ed1c5d387642f83631c394bc62768812a5df006c0078138a5db055476c52eb819e030410883310419387603280631bce0bec70e4edd9c2a3b740aa8e9aa5d3224c093884ea5cf0ef440952e58d26152c1d847ed81a2030417447cb8fda1f2a971c5450d251f4e17d87d2a5c301a403392df8b2a17a296ec00f003a091284ac0d30182134a3bcc801101e4b743bc9094a5bb049c90e527f8d1649fa041c4230105186630b86190bc51af635e824ea5b719a4336822ca5b30cac19052d786f60f641df52d5939a13fc4e852d3842a4b4615e824e81770f0405d824ea2cf12ec8b38774a2ef012c8bb52cf8b3a188a834c6370b3a178a395c46b0e1f0e0c22246e3844a42f2003c2810dc6061c000800720d11b8e387870d0e561b8c12e8003013937ee13e828104ea37ea80dc32d203541a615790688de301740e986f0a59b0e4433749c180aa0eda4c8c11302a12456075807e91bb014c2e147f5894e184c1c884468fbb1f743fa88dd024e27023fac121025224fa3eec9151322048c59347cb8f961f7409487d08fdb4b343f681270fe94b36091812110994b2e90787aa9de7141c0a08e491dea114c77952c986521a4a963c6730d5141b635b906ca2bf10ac8af842ea58b17f496287870b554b1639e82f6a587076c91a52c18736483a83ec59722fe41f430d52bf887a120a955c59525551dbe3b78798a42316fc2de805724214af62cb82630c394aee3418681086e120295cc3330c5e02bc15352b787460eac0165137802644da95ac0510171461604a809323094ace39d82f2a5633b2c79882fb1ec54abe2a78576a55b3d7473182811ed94aae30385bc90af0cdc35547fb90ae04a43fd52a9812a02442a2853aa54f0adc37452a585e219ba94cc095012645fc04780250022189c94c52a3873a16a2950c77f09bd4a7e04780210022024409c81c6a53b152c240529b8ace1aba944c54125114a66241848109860ed294bc2f50e824a563da867aa527023c04982a7054218b493d52918bfa405a947c7870e794a3608d81c6903f17f440f528b840e0c22944c0950122156429d528785ea4a163a08780a50707e418445d38ba619ba940c32f011e0044049802320de49fe8e182a8a4fb0a9c06580bf05d1471624891c4a4f700440118244a4f3134c2405277806201c4879879a916f226428588b6a4eb1b342705273819602fc1725015a02a19da938c2c324d549be5308a4d073228f2114c229045619ba936c6850cfe0bb4337822b064949ae10d8252a4d3485419980b2a4cf017c10a86baa4cb023424986e8a4c70aec0ea90d4846f085411b526183c20c6c0cd525f81f249760ed80daa4b7151c2348692a4b3) (ReplayFast.packedGroup 6 0xdae00d800f027601a4031836b1baa0fcc751436b87ce0f646e9424d849a04fc1ea80d301821334236849306d6160e03480631bb23aa41ee8ea4892704fc1ea824d01a6030484484cc86d70f5443e8dfb1125093609f8e290b06093406780c1038205cc106424d8036003c2a49056827f04fc2a7806700ca018c00e836b092638a42c187cf1c5e12541dd8dd71c0a38d46f28df501d20ac41eb84ef1c461f2499386f11bde09dc10a824d05f6386c73c86e90b2539e606780c102e64c426ebce2f09d2375a717c06900c601947168de109d6375e0b988b10a361f7a3e7ce2900d201943e78dd707f239c47754dd780d23aac440854f00ca00747f28f7b1dda0fbc073848d0562074c7e893271d6200d479280cf018201a402c85930d6e05cc10581a5037a39ac043828522211f3e1f383e31b65124e1ea80651d4e3c9c6ed849307ba0f9c6f687cf1cf63ba49978e2e8f9f04fc7278493827e3a9c7938ddb07aa01a4033806509263d247408ec507e613ac9978dd71e85124e7538f271bb60f540348065092633dc7768e7907e64cbc7178ee4892704fc1b58ea71e4e376c1ea806909263a2c7ba8f7b265e13ac6eb4493827e074c7538f271bb60f5406980d1018201a402c801d05621f3c0ac8ea91b3a4cbc814846f1fa21ee499284cf236a39ac7ef8627092609d48de87d785023d7a3e7c2b11d4e039409f81d31e4e376c88c8e7107aa01a47548d9d1f8a4cbc374869302e60d8c3eb80d30182133c31787ce8dd3034406786b70d660d4a000c49500b2074c27787c901ca0ac437490c50da200040374f279d4e01a409f80651e4e3e847278eda9e4f01a409f806507ce39c476b4ea7827e01a40318ea71c5a01947278de49d4f3a9c09f4f0f87ca0fc470f4ea780d201940318e411bc239c627588129c8313a44094dd79c0e11bc34986b31165337635b836d0d250dae1ea80d301a20304034806306d6160c66e8dd5191e37641ec8dd3234211bc72084d299bb0dac2c183d501a203046eb83dd07ce33747529095234211bc720d06d05c9375e2c180d100d23a4c1b891a08b0701a42c18dd71d520fe47534dd787ce0f8c757458380d2018c6eb8dd486d7160c7208e2906d61fb2727c4ef10253906345868f01a246a48d0458387aa034c060806900c6160c7148e411c1a384c64d83d91c1638bc2694e419c520f5406980c100d2134c7208fa11ad60fcc7178f969c8338a41ea83dd07ce37b47cd8e2f88de40a2714c06925e6387670e83e707c63eba70ecfa11b630fe47cf43bb80d2018c17587a107760f7c71c483b90763f441fe8fd490770fcc1fa8fee8b0705cc977457b9b3a0fcc6c4451787ba0fa41f38fdc85d70f9c17543bb80d2018c3d08e3c85d70f8c1f48ff8827f0f54068851705d64c7c1dd883b07c60f741f3857b027e160c8188fae8b070f541f183dd07ce15ec6f685831c0211bc6d886929c0337b406980d101823e6c8d08e01099d15ee9968fdb0af63f5a09fc3bb10760f9c1f1851705d64c7c09f8e1d265e3eba70ec51705d64c7c1dd883b027e0f9c6d8c585265e3eda09fc3d507ba0f9c6f685831b6204fa6f6ce071b1936c61f383dd07aa1a4c23785851fb504fe1f383e907ba0f8c1ea806700ca016400f800f003a3fe47a68db11fae3ebc77a8f850d264c9c07281730b6a3ca41d98035089e18bc23c8e71050a04fc717483b8a2e0bac98f83bb0b0601a40328ded10760fe47cf8eeb02b205cc3e6483b910201a475583d501a2019402c801f001e00747d08eed1fca36741f780e71fa24cb49938f2702e64cbc01a86930b6a40c41d98f7b089e496c317847905623f7c7358489107537b628b82eb263e0eec2c28dec9c070adc868446f81a603042374e0186d640f417247cf85b21f3a438c2d910e137ee28184f7114937de072806900ce3c3c7278035050a445c3cd4ded8b060f5406980c100d23fb47d18da107e60fe47e98fe71c3a4cbc9954dcb9f0e3fda2c1c58307c60f9c2c385911fed160e0348dcb1f423e8c1fc85831f3d372e35b83049b93074488c43bba63e0bac28b83d500d2018c6fb8e410f424bcc1dd8e2d110238ac71883eb1c3e161c0318069003a4c9c6f6932d00ca37846518e2b01a2016400f800f02e64cbc34985b520620ecc700844f24b611e431780e9056238a46e48489007620ee142813f0f5d0eee979806900c61e846fb83d501a2019c0328059003e003c00e8dcb195637946fa8e351c7a0f5c711932d264e37bc10a858702e64cbc34985b520620ecc702844f08f218bc07482b11b9a00ec14283bb027f1f3c09f883a9b974bcc03480630f4237dc1ea806507be0f646f18e391c4213b42c3932d00c632a4068801f001e007499786930b6a40c41d98e0308f218bc313883b1bf6372a997c1730036003c0df8134a65b007c007854707614bce03480631c1a384c1ef8e109c83145c175931f0b0a37da71bce3107b2389a717c2b1042a0a141ddc7af01420eec370871f049d389686c82f490eb21d416c883a9c0f007c0078671076937de1ea80d301a203040348063003a38ec70a8e2f25e60f7c1f283d91c6e390471293271c3a37dc34086850d6e468443a84cf1c0e11c416c82ab1075387600f800f08da0ec26fbc06300d238bc71d83d91c4a0f7c71b92f300ce37dc65683d501a6033c06081731c3a))) (q (q (ReplayFast.packedGroup 6 0x3e749918fb30b1a133422784611f5a090e248930a830f1b4437b86d300da0f8c09f806700ca061c2498e291db23ce408081431f1e1bc41218581039e3ec2121c13f00da0f8c1ea8e070dbe00cc00f800f0762033c00d844f08d2119c2358e5f013e06940d390411e020da412146f1827e01b41f180651db204040338f390da200cc1ea8fa9011a0dfc93391511e39124e03683e707aa034c06080650926443476d449387aa01b41f380d301824434031806d027e046c1ea8065030242542c284931f6d073e0e984ef0289061e03683e307ba0f9c7cd8f990b1a01b41ee83e31bb63e62036c3d501a603040348ca500da061c0e792f70de1073e0c38ca500d201b41ea80d30182073c7d283fb0de344347cf4243a592066a0e7c187027e0194034806d1dae32940aa83d5001e00741b58f9f01ce073c36890cd245e3c6a0e7c06d194a04fc03280691dae055408083d5030e0dac7cf80e7039e16047d181d3091a090c19b858f0b1235ac060800f0e0e1bc47b3925106ca3c943498dd9065a0cac77f80b12476069c72e46f180d2019c79b805905621f02361c7c10da1090e03280691dae019c79b80591f1a0aec17d82378f86430a0e7c06900da0f540c3836b25fa3e7a0c3cca5027e0194034806d1dae0554031811b07aa38747d08181212a16146f78fa280db329409f83d501a6030403480651d4a073c036818724823dec76683f907fa3de47bf8237099a16147388f7c846f01a405e8e5701be113c11b86d3219a4b7478b423781be01a40328ecd00ce3ccc019801b0dbe027c05092dd034a069c78b8efd050637ec7ab91a324c20bec7b8418780da0f540e78e07027e329401980690182007c007818702aa08dc12180bd1102435c36986c325ba3ac410a8eb508ee11e41da85a5047209f405881c30d260dcc182424380d20f5406980c1001e3a8c7558ea9099a49a48144237830e04040aa80e507aa034c06780c100d2019c02c82431d561bc438b87b907fa3d2c7f082b121ae1b4436986f70dbe050c7e38363232208dc7f847b982aa039406980cf018201a403380591e923b947ef82b121ae0d8c36886d30dbe464411b8fec8e2f007c007846107611bc673783fd1cd5090e0c3815501ca00cc1ea80690486220486b86d10da61bdc36f86c325ba3ac43788e6907f239aa378c215003e003c3788285089e08e42d283b28487034c06084cf08c2113c0aa80e5006601bc36886d30dee1b7c96e8df705621bc481d82428de301a400e809f0142069c3e7827d05021f8477d87bd1e21090e03480591cda399c11bc1d324c9061e072803300d20f54032800f003a3bb41fc815b07fa3bac0378ef10da61b7c05e8e451b9e113c050827d050a090c75e40bd9c0e034c060800f0f7211c4934406d87aa073c703813f194a3a94034806502fa0dac0c392dd0de205540368eeb1d9a3af441b8ee3046e391443880bd0366040c75d423780ca01a403381551d8a05f401980c100b2021c1428733034a048489e82371dde1c5c24692628e670ac439984b386ae0c1a05ec06500d2019c76282b107aa381c1b58eeb02fa016443881b3107e3aec3868089039a12cc05e4871819e0304007820b041a02c4059858908f241b241fc06500d206940d991891d7520de0be90fe8fc301a40328ebd1e4604040a146f182fa1f320c3c17d1d4a034406780c100d2019c378815502021efc41b8363261e082c2c081a5107e0fec7a38f791fce435c0e986d10e0e0d340c387e1032a3c2241fc15500d2019c02c8f4b1fd23dfc7f882b101ce435c0e9919e906f1bc40348067106e3d2c7f48f7f1f8e0ac40738dc8906f01a403383fb1e8e3de47e182b101ca3722378c06900ca3bac1fd8ef0839f3294034813f039e1bc475347d787aa149223ac2d906b9073e752806907aa034c06880c1003a0dac7ba8ddb039e11d4267862b0c5e189c13a857b10ea1f5c41f8837073613dc7e847d780d221c427b87d71cd515ee10382010f95073e6ed858b00d215ec66e81ce8af70f548c5857a9dcb0394034806700ca3bb47a48fc5056237220e7cea500d20f5403380651ebe3dd42bd8ee51dda3d240aa810121ae1b4437b870702863f1484a90290b0a37647f68f0b039e0622772c06907aa034c060806700ca056c1f98ee51e86040486b86d10dee134c03480651dca019c7a181431f8240a42c28dd91fa63c1c0e791a69ebf16349874f279e4e0fbc1fa8fe89e4f3f3c1fd8fd49e4b0344060801f001e0b9c317862d07653aa61ea80691d5611bc41d4ea79d4e0fe41f98fce9d4f3f441f78fe49d4b0dc43f64ea39d5611c441d4e8b819e03040be930f041616242c78e8183861a4a73dc3f51b1139e60e893289c5f150c2404dfb80d2006c15882bb056e3dc49308f569bdf13ac3ef4ddf8116086435f4dd9819e006c0da83110335375e95386dc994b018c0348ca49bab4c543494dd3810e0ac407086f288eb034c0608475099d22a603280631bbe0f5c6f1487d87c24c823e7c2850141124e27787de848716e4121424d89261bca09fc24d027e1bc61ea817d0a49160e29d88a8849b09341ea813f06d7034c060910c849b04fc12690391d2d09361b58063027e0f8c12645558e02124e3a5855486d704fc03490391d25093681c8dd0827f04fc1ea801f0036003c12685470a920ec41b5813b0b05) (ReplayFast.packedGroup 6 0xf5411b83e700ca0f8c77a83dd1dd211bc9968cfb19ba0fa477c846d1da202f472480cf018240a496e8ec1050a09dc10583330ff909de0328067046e0f9c76483e91df20f7477492dd1d8208541ea83e31dea11b476882b102a6435c13b86d0846f01940318de507be378c6ed85851c82379a0afc03907aa41542c680650002018c11b8de3007201b40be83e109e61f3441186770f661c140af4277a1724b9c127423787aa01b4000823700ca00e409f803307c60fa477b806500ce3b1c9968e07003e003c96e858f1d7e08547528ecf01ca0ac413b85b50766182422784790b8e391c12786e50f9d09de03280671d8e05f406780c10d260db41058e8b034a1ccc723423780ca22a41ee83e31dcd070e0d980b2830f1dec3c585788003061c3eb8000830f00040be8038830b09dc127409f8a660672037c23f0b8500fe40787e902522002000c13f020201b4033803f07ce0f741f1815500de00041dd8f4d1fae027c10387ed1f0a039486b82b10da21bdc85c92dd1e52468c10a824f039e3f247fb409f807e04fc0aa87cc800301bc1ea806d007e0f9c1ee8ded027e055408080390b1616140008717017a11bc0c28cdd0fbe13bc04f400180de16142c58591027e00fc0aa806d07ba0f9c1ea80671e8a3f6c70080011eed061609f806f040e16141ea806d007e05540808717017a393c04fc06d07d20f8c09f803307ce03440338fff1ea639cc7f98dcb010e0dfc86b86d124ce4b74795406f904601b401f83e307ce0fa403784ef0cee1ecc3c78573103101be01f806d07d20f8c1f388ab0cfa1ecc3c78578807f01b4978803f007201b409f83d500c601bc71a83d70916388c0e18185030e08dc0e8809f1c3508de080806300b2430c043808d1b9a38cc2358eb4830f018c06880e9030d027e1ea806300da01bc71a83d71c4608dc99681cb1bd2376404f418587aa018c036806f1c6a0f5c7118237265a00e409f8101007e122c0c280671bea033c17d8e1b0dd2164c8aa836b053638121b5cea500710a6e03186511c7d08de037806325fa38d20e1c06700c637d406882b1030f40c4702418580ce018c6fa805906e20d8c7028e1b056203a417d81d1046d01be01f806d027e0f5406980c109a6040403185710b0a38ec0e9849509de15540e7403f80c601b409f83d5019e03040a9803f1c460f5c71a806f0422161471d84ef25d101be2bd9094807f018c0a98cab00720f5406780c1003e003c01f820d04224bac1b992e507aa4c5201fc3d50072018c655932d007e0dcc1b68dd4807f0f54996806d00c604fc01c8153007e38d406780c1041601bc04fd31500da018c65586930d66161c71d84ef116501be0d2848b00c6040406880cf00b200740e181b506660cb46e68de904e6038c0e58dfd030a0d3470d403f80c632ac06780c10e2e11bc84a932d0b0a40a471d8cdd09de082c0da8582807304fc031806f007200fc0aa81571c2500fe01c806d00ca018c6ee83e71db500e609f806f00c601b41ea8065007237741f1836b25d900e609f806f00da018c0aa803f007213bc70a85810ef100fe031806d07aa4be41eb836b1c2100e601c806300de04fc0aa8c9b02a601b41ea80cf01820dac708848b007e4bfc105932d0b1e160470a81d31d6a113c3e28dd5034a019c0318df101a2016400e81c306660cb46e3827301c6027c6eb8df8807f019c031806f027e05546f883d506d638440c38deb042a00e400f800f053600fc1d8429b80de04fc10087f70242213a01fc06f027e055422787c50202054c03680cf0182018c02c820d034a152c01f847908d2371c70780e3013e0dfc885418780de04fc0aa83d522a24c0201fc06700c601bc09f81551be2326c0a992eb030e1a4a01cc06700c601bc09f81551be2326c0a983d5019e030401c8041007e371c7058deb0536456c05e90610d2638442c78211030f0da470482fb260501be036813f00ca018c007801d00de377408081871c220f5c24593011c160dbc0e984ef099a37fc2498039007e371c98c8dea89271c1c22786f100c601bc1ea813f00ca377408081871c2201b424583d71c160dbc0e984ef099a37fc24986f90dbe4c040338df1193603440608059262a45446f582150d7e0dfc707846708d646a46e380e322020282383c06300de0f540c38e1100da0f5c75a8e0a8de301bc031806d030e38441eb8e0b07aa1f142278eb4899b018c0328ddd00ce37c415880e9260d0dbe037806300da061c70883d71c164c041f08e2909e638542c084b910c223140318e1500ca37740338df100d20bec1b78e08892701bc031806d030e38441eb8e0b26020f8471484f3027e01946ee810100ce37c403481431c12073c70a8581097223141b7c8c70d4e1a9470c85cf118217b445e87870f6219da0c3c3d501a60304269806f00da04fc08d806500c616342c28e130302385427487de80df01bc07280df00da0f8c1ee83d5030e3da47b280bd1ca9061e03780df00da0f741f383d501a603040c384cf09a60dbc238858d1f350dbe2c68e60830f01a403683e3263a01bc06f8e5f1ade061a14dc01f001e11dc1d8418781a2030400787cd05d20b940fc837506de0a6c05984770d2501be09f8033030e01ba236c46f1c0e034c06880c12342133c26982e508da41b20c3c06d07d20f8c1ea80d3018201a43688755030e)) (q (ReplayFast.packedGroup 6 0x2b7c5dc8c171abf0b6425b8d5e9fc3319c6eb8c6f0c560cb461a850b15be2ee416c867b0f561ed4737872d0e721d4c04b82f306b20a24117833704b63e8c2e14fdf8bde17027edcc711fa715143e287f70c563d32623ce45188d0e1e33983869f9300b41768386998b026c6624fc78bde180c2fb85bd0b2a2fe27e2c33722e13dd62fe860317e9375e1948dd70d6a3dd22d7c2330b5d3f0e19b86c89f8308cc4f64fb1846627d27d4c32506420b2c13a49eb846627aa1f2c3f707e20f947e74fa38cd60c7a7ced0df0cf53e6608d82f49f2f13fc6154dfd9bfa09d27c7c23314c11b2636486788f334a843cc49e38466278a7c3c54b214537f62cd8dfc9eff015c1da4f7d873a483a7bdc12724013de600b90b69eef03b405847ed8cb619742f147d78d1a1f5c40084a70fd93dd61a18ee49ee34a1c2734251802a09427b3c197069614e433286ac9ebf17142df83ad23e93d5e19b909e9d473a8c61c4f5389fe2c827a6c32d0a863bbc21a81950f8a14e4334866d20fe0c842e182cb075a09d47a5ce73003a4b0a7a4c66b20fd3d16943921c97bb13e42878bdc9e8719ac2de4f338a6a19ba795c0d50415236e09388da9e5308cc792d3090cf539ce0528e73038d3c8e02780b88f8b151419687c49e3b0e3c9664f1b89f2142c62947f78fee1ff43e0809510020cb40ca80d901ae071c84d813903f20d4a78bc65f0d253c4625380da9e17199429c4f099c0e17b23fbc02700521fda783c50b1bd93c0602780b2937b13fc4de4c0189fe3002727ce4f24013bfe28592009dfb126c2c94efb9c92480277cc4f916613bd617a90a10ced3bc611782f29ddf13640cc85389ddb199c4384eeb8936111a774c5f30cf138ce719873e9bdf04a46f74ee78712128c2234ee58ef21ab2771c4f913953b46839831f03c20672767c0ad054d3b3624d84d29d93031c22645fb8bf62a22763c44d09361212762c0d706a5135626a85749d8300a422645ff8bfa17fc5fe4ebf897215e2441c00111053af6160827a9d77009c014827b01b211324afc1f912bd3ad6014801702713ac62858e6f0cf93aae26280da9d53049c17a4e71803e39c2753c2d706b93a9687b867a9d4713fc6144e8b83d6036a739c1f7027139c6069844c9cdf152c3d587b30ef61e3c8f74e6d8d664b1a735c6b50d5139a633985ec9ccf0e441c185bc845708ac10e85be9caf13e42878be29c9f142c724c4f918ad391e2fb86769c8b0e9c9554e4181f6134a71fd3090cf9375e1a18dd69c77142c33d4e338efe1392385c4ef0e15155627f851517950bae175855491b304a409388d89c53015c1224e1d85ea48841ae4e1b86ba385687286789c1f005c1224e078cb61a4a493c127124d381600e80d104f5380616f82aa9baf1ad46eb44d589aa19f26fec21d0b852ffe25c8bfe830f13d40948187243937ee068802c9bf30e9c2e14df780ae12126fac4f91bd937be3a082f49bdb04a494b4deb875a08f42e14de9840e14926f3c1d701b537961d684849bc714242858bfc9bbf0b041744ddb8f5619da6ecc12909ce4a1417c4dd78d5e1ab433986449bab10242f6860a9ba70314061827b004e066a6e7c5090a1613d45f24dcd89fe24e26e5c3051ae537262f8928e9b8f039c8b340078566001a652c5f3017931fe343927e97f7017c9314bf381ce48f20a3c1d3028d29160f191b68dfb074437e46c581ce1b122c8c4b10b2109de31482768f9f00ec3e74a3b80be374a43ec05f1bbd20ee1f4887c8a2f145c41d49638d1e41f24b0c543257d24560719178918f0b1492f48c1865a482a3f0c0e32335097615c825c8f4b00c43d2436f8a8a1f82161c2c306dd027e0f1809e917b152c98948b38c524af2454c547253122060f4915490eb07748c7447381da11ca3cdc0df0f3521c6194907a90c318948ff4045808a245241fc1e32365185630a9096906f0b2480c47c18f821ff405a48018892111c015838f23f209e23fec015002e1fde13a80d9088d1fb634686810d521abc332831b0a711fa62e786428fc3065429d47d78d1e1a343e2c1950f8714e433683248f83031406382750056111a3dec4ad0f730b3406d47a1a1320bd20d6c1ad025222823c8c4b70ae51de6333831e8eeb1dd4420862510851dd6316862911911dce045808704660a2c959872e8e670d0c35547178586095a383c02700260912382c0ed22b11be610d82548de3165c31285be8dd3490c30e46e58cb2491433e46bf81ca190a35ec37b0785191625382cd0c2e191a321d12b0d7917e635986ac8b6b014c09d44938bfe124a2cfc5ff0bf2180c63f459187c63c9a2c5ca490b0717dc52242eb85d61e822bdc0f505d115561758e390f2238f2175c2eb1d55133652184938c062a3223cc39d073628ea237c5f10bfe17f45fd446d97ee17dc5f9446981d646e21c3c66f070e167c01643bb8a1640521aac35506a60ca419243b38446423a1b7c5d904ad0dae4b089710466258a14dc64301b2191213bc269054508de02880b082bf0fac22b803d01c6122c1bd815f25ae1d7c3b087150eea0e7c28684ba82bf0fac22b803d01c613ec280839f0ee612ea09fc4fb0a02141c61f408381ea020a05ed2cb0cf101b6036889b09fe224a036c50b09f222aa01cc5cf25a1000603283d500da00040af823707ce0f8c77a909502be0004036813f0072) (ReplayFast.packedGroup 6 0xc12135c32d198a338c18f86990f81051e06887290b561ad41d38521028e018c03292ff030200043ed4147865a0e941d6854b188e16ac35a83a7051214846628ce3004e1f0433986970d321a541e7891f1bc60c7c739818d04d60dcc24382111d92051a243c32d02a607dc17380db090e12bc24d81479d323b6c7d58f911f6e3e847dd8f3b020233bc2e78146895f3a6476d8faf1ed63e447db8fa11cc204040e980e3056613bc91f4373814a484c23884af01b5034659e8729075a0e942d58e4f06e6034200cc0910032378a1b9c32d03f20da40d881390036378a144c5651b9e155427e40d19c9e1ca41d683a7074a16ac2a5862b065a311c068837306d21de41444373845630fa144c32d0a96311c31585ab0f82338c61f80c101a639c4269848103660da419140d19c9e16ac1b987290b6217bc196854b188e393c1d383ad074a16ac0fc878d06d2247c30780d10cce0c840c881b3051103463e08ce30036136c06847c1804e136c3e0491f80ce0ecc324ccc5063d034633887c11f92417c033806901a219242f6478d8aca373c68b8945027e30b22b2cbcf17ba3bb2144c729075a0e9c2a585211c9e07e4040814d0c56247c1448481096215e43c687ad0cee31ba144c565051130fe6fd8ce2979f309c61f8503179d179e83385e69c9f1ae42d54e458122008c7d44e3381f63e1a394c5ab0a9618ac71986b51c9e01bc5dc8e45014a033c108862b0a9639c423d806500c600740378bb9060a0cb439481b303023ea420e8f429c9f38cc2a5862b1c9e3b1a77dcedb1e76384c7b58e991f220aec17d815501ca42ca776cbf109ee316248fcedb1e76384c74c8f9105f6055448f4e4f8182393a763c06f1c8939ce912815101aa426a722c5ab0a9618ac1968bb91ce6023c05586670d3238ec18f4e338a9618ac1968e450b5e01bc5dc8e33015619d43e0823f0b8619ac0d98fa89ce7152c3158bb91c66023c05587c119c513f661684fd17ad3916315806f0b56152c315832d1772023c05580a51c76393c7228ce29c9f034c73884d308f5391635c82ed06d20c7a71dcdfd01a209ac6714e33865a19a433684db0b86064483f406f8056005c2cc806e9c3b12942b64dfb81a209d2489cdfb1226141c5984dfb8a3213fc4884de386420c8c0498cc49abf024404983229a4712b48254d178a3213fc28a893099df0cdc17d831f07663cea671c32d198a00b40c88fa8998b0bb4177802c988f024404781c69883166c11649d786460c84049866713ad308e77689ac97ff12e48034beb85b22bb25dccec709052b66160827493b7199c4e949d78d6a0d0c84d832313a70b3435549c5832a0cb42d584390d2e1a7c9368dfb213526e634086aa8c2b0c7c30a866e935b1ad41a186ac8fef0e0c22347c18ce20bb42cd866e8f0f0174867477d8b7a3d242e247718bd2179425590668edb03540f4909a8b5f18ac72245ab8ce218ac80d42f7a0ba08fa144c18705122a5c6eb85af0eda0bdc4c28f0715d90bde3b882330efa04a417b873d0e7e1e1c3bf85ab243a17f4631477d84664a444ed477193ae3fcc5df476d959e3104119929118910a260c3832d0eda375c2d787710efa15140ca87c51dde47ec12d866d064241fc7d4833706920d2c00a801d02a226b41448ad90f82046c7a247c18a8a071c3e0843523a10a2614482330fee2ed46778d2309de345a4d6c09509463b9c4afce7301b51fde11982d9200a1cc43a8835885132efc16c83590e9a1cb439c828905ea025c946477d95be31ac11982f30e821ed471d8c6e8ee30cb45678c41175a08cc16c8c35032a47ec3368fc5064116be61e8ae318f631dc2fe82330b5e4b1426e90148edb1db43be838f23f631c23b6c54b065a31c40ca87c51dde10d429c866d06423ea400a8f4a8a13049c4af418788621db41c187f7138a375c4e98509088e1dc406c80c709360b9c0c389851372357c4d641879e0e061c5e145099bae0e4c1d38bb91bae2b0428446e582520bd2284c985136626b425c850905b21b944ed4bb9959e2f545d682d91892180c70d49d3872630f44e98ac18252277671982f4938b1fdc3b68383138a4ad4223849b18fa27745778c23096e33124e2c7f70eda119c1d38461075a31f46258c711dde04ec4ee8bff0252338a3fbc76d0706025419687f71bae2714560844b088e15140ca87c50fae036484d87c104ea08ac19b81c70bde046c5dc8e4f15292ee65678bad18920b643644ac19bae18ac1d38f4d186a378c6378adf17722fac16c84b90dcb180c37249c5865a1db41c18c3d138a112c2a281950f8a315c3e081c718f6046c90149c58c563d3463347f78eda0e0c3be862b1e9a31c23bec44b0a8a1fdc3e2476d88623f6c7f38dd71df6311c3b889750252061c7f8876d0efa48745da41878252387456084b7030e2b623b8cacf180e27145d68fed05b244943b84c479bae311c7e389db15da2f0c7f9c1291c3b0b6470e4fc78a1637b43158985135a0b6433d87ab0f621ed439c86cb0ea60bcc1ac822f066e170c2e286630bde1ac43188656988f18ac5678bad18920b6470d85f7188e3f1a77dcc3d13a604a477d8c7a9fe32acc5d18fed896e026c22d4fe798fa3f6c6418c4b1fc33c1c4ee4fdb865a3f6c7f08545032a14e4334866d20fe170c31587d69fc3375c6338fe108920364063849b05ce)))) (q (q (q (ReplayFast.packedGroup 6 0x111400f8ae318e50d9e33885ab04d2165c31486210c3a129c4a483670cce025419980af0a9637ac95c843b055241bc662902d25c2181c2dc84d30909116e57382690b2e18a4310861d094e02542188671088a007c1c185bd04d20ccc314894915c60d04191818d01b617bc16e82a7012e16ac33b87ab0ed2306422d84b714e50d0619f834095cf19c42d582690b2e18a4310861d012a2b9c3f1c949066606542a287c3064641bc3f1905295cf19c42d5828695c718f41a180db156f06341914287850e313427c8c308b5718a42a4906c86cf02541999073063e06340ca833f01b6007c22285ab06ce4ae24a4c33301460b7c1534939927213e42898948929f135c2234943895210b249dc94f128524e649d8507184914465738ae30a2213ec5f249058a1e146c49c490192022adc28d89049203140c283890096772cec27c851312092cee56285071205250e61585071285253e27c8513129d2cae1199290956b2ad428784f9156d2ad6562850315692c2672b8bd50a0630aa577cb9b0a062e92576caed0a1e13e45ed4aed984a140c5e64ae7985a25142828bd695c724cc27b895095bf065429e4ab39ed63ebc3288fba898f131c2c94731873a1cc2550c2cd0645274e0088139188d247e26185248e7b0cb41a5818d06411cc61cd8bc8898f15748f244bf8692274c18f406f898e12fc06d401d80de2a2c00e8a82850f13fc2858c24828f13fc2858ac4803b00740a387310a160a1c5774731803a29a21c3c15306150a1e7948b4a828f320c00ec01d00de31dc00e806f065a051c0c3819518d5051e00e806f15ce051c037801d14c2142c3988bbe828f00740378a8c82671b9c25d401d865a00740c3819518ce00740998147050e142c1968187032a1cf2143c32d030e065459d4147803a0cb40c3819518dd04ce00e832d030e065461a401d803a30f4542813315c6315c11984f91e4904ce5a0801d870e04cc143850b003a051c39ecf2504662b7a0a3c133070e0a1c59d801d8a160cb40ca85450e7a247c9009295003a046c3a9866d038e14f40558439028e0d6a39ec50b15421cc694a83bb8ea611d2143cc6f070e0cb40ca8b4915da2fac1199171050e0bca1c3c13317862c2455982330bfa0eea099cc3518922cac1c3801d026617f471f8233159d04ce0ca85450cda14f404a806d0266303200ec19500390a1e19b873d06461cc412d82869297144c27c894a981b14646e64bcf83fa036a099c545032a0cb421c813319892c7611989f693b708cc6e4495f80a6454a0a3c337028d04ce09980ab038d1c0e39c8702803b152c4ed832d1c8a3ea41928321002a007401382cb0696257a4edc561086a14ea4ebc4a71e3a113225ec4bd1d5527161c583d291bb16f402b823e8ea31b2c3a8489b877a3fba400c0d9059a1ff635a929a8faf044c0a647c18ce61aaa3c9c4b71ae11e2602881c68efb4adc2de46579c3a14f22e0ccc50acb0c9490b83208a13076c1a943b385b2195a135c0270056136a069c3ab0b81034601587c080df01bc5a48a7901a201bc284889b1656142c069854f0f262c72069c32d032a09ac2a285390f864aa429d866d09ae20043eb87fd0aca034c3c4877d1c76046c2f783930765226e0378b4a8f2712dc2d84509968201be53c8195065a01bc0c38c8314f201bc3c9832d032a061c625850b065a06540c38509252d1e4e53c832d032a01bc63e81878686275a037c06f1786034453c819500de226c2a28c49184212dc5f58c6309ea061c2a78573224a1e4a0c3c1870a75226e0378c7a8d2f12942234565864a0c84165856480df29e4068806f070e142c48f850b174613f625b91f6870f3e5c4e2406f81a229e40378e49123e2ef2037c32d14f2065434b854501a22374135889b113a2b245d48c2705b23a9409f893d09fa0e1c2b0806f0d022f3c191832113b6426a5e7c34903ee036a037c32d0ce21a4c3c4869f0266378c1d1806e89fb06542a2832d0a7214ec33687d709fa0c842f78fc291bb148414484cb179e2372366c6cd21092f3e48f8bce97bb0e5c8424bcf974612dc6d949c5975a247e0ca8545065a4a5c94a811b0ea602d400a8fa906b619b419b853d0ffa0c8a46ec4cb1b662fbc25a8c1a8d2f0cb453c819504d6151406888dd0a9e31f4625850b24024a5408d8741016a071c02890df0d2d23760ca85451fa614ea3c4c0b5038e013c02885c28ba31ec43c485d0910712c42a785728efb13f43be82ed05de4ada3edc5131ef51d5e35d875707411a5e33e869705e51de62ca85c08edb153c356472989f2303234bc22f1fbd16c6843867a816b071c07680b48acb37f413a8555802a00ac1d844fd84d641fc2df44e3874a170a257c54b0c5602ac6f244878a9618ac00b80ab075a2ee217ec24b05f90ece36684e284d719ac2cd8fa8828f0cb4190832300320bb461f40d18b56152c315832d01a206540a3826b0d3e0c84191866d0cd60bbc049853d138a02ac1d688dd038d09ae19680d1032a051c1c3854b0c5615b406680d3086a12a4256826b08020e941d383ad0cca19a433684d9005a0c941d9822b0bda183a1c3c0c90ed909ae24f843508f5051e3158f4d06dd03462d5854b0c5619c439483a5074e0eb4068814720a20dcc4418cc519c609ac013822b070e183a1b9c08f012a02fc0669278828f051c2d580d10d6a) (ReplayFast.packedGroup 6 0x15c61d41858eca08541588184a1830854127c2b1049d318e893807488d711ac1db40eb885610b407584712399316e1ff84091b2531560e88c62939703e415548ab8ce2197432d867f0d0e22ac4e58c2718b2314c0fb84dd194a315c62d8c550c6a1aac354861d22a24b0a7dbc0e71f6d311e02590c0987719c486049c7987614644a04995860e35a24aac50b0a262552453c9c7024e26523fdc11b0d121a2c62387fb114d2cc63388a6f0bfa29b24a6c51312991d264778a5b0a2629ba075c0f101d610b237fc6890cbe033471f8566867b1bfc17d87490679272e4e58b310252309a8d3c4ed09d636828d1c6290b3a18728cfcf3f1dbe0bec7ca519b83ba075c61151998b3a18d430e5191a13217b28c7c34306ed215e1ac863110ad46261199016a2f3483c6ed517184ca41ca8b3c6350bc51b8e16786e2a2b318b42df515581e60832763c4ad1d8d454e21e836ea2a312b425291be9b9f078c6e751498ce618d42f24de180b601740308de0a27b122c2478f80a257086c8e449d58bfa2752892c5410a92067288cc68d0d220a9a799cf330649027e314826906460c7c3358115013e188288bc62b0b894446084810d0a71443604982cd1e951fa624b87e8a21700dc1be845525f6440606f8072a1ff0a6c32384ad0d5943de166827a87a312741e850f58d6a3aac35650e7873216a2872c0fb0b25437e0f384470052054286bc145151a3ec62f88a929e7b2a347d88a0a95133cf432c41458bfa17dc5444105820a0512868cb410269433e1148272a19b078418d91aca18f129438746438b9a190a861c3ff079542de1bf8491078142ce24d87f6a147079c0a740f781ee4522850c049048a08fc84fc62d0b79426e07b842109a60114265849b0905426611182c92179425e3d18049018a42da84ac0f521cd423e0798210a113128c1c483d2900b1894402430180ba017c1805087887a1002842c5410ab214e283fc2d104ad3bf62ab8efd0a6d41f619485390a7a12941c183411bc50e4633485390a7a0e4434b507b894a1112483d07b120e142c4814ae595a22b942868908a0f714642898ac8a0c3110c29b505f8bc210aa232c05718dd0ee623283b8a0af173c2e58fa48d7f0ac435f505584de098400e505183ae024407d90c69d03075c0cd46ed838a3a0212ac05b0dd9089611282548fff024c04782a10ffd40f624a92d6a073024c16480da9fcf12441bf83be90530fcc22a9198825f00cc097481386d20d7c34948058b2e18723eac8131fce2064402903d20720504291882900ce1f541a1830920833cec17d8f90a07b13fc28087e4a073148c03283091db540c6942921c8edb0cdc3b6501981ca01ca7ffc59d11893fde33683209fe7199c332819523f60cb48ea4ff18cce199429c869106413f9e06080cf04213f7e30b84469fb7375c29b4fd387ba3f627cec50b1f393cf692286789e6f01a40338f3709de3cf26f8cdf10b9e38327e4c03524ce46aa7e3d2750ced3f1690687aa9f870cac8ed4e3b918a09a47d148c58c52477a036c06d114a13d446247c3815e1f0a56fc54515bd37ae3178dea84ef0cac13b47cf81c21f3a4b0c62712c1116e2a2845a88ff18b471d447d88fe1a3423e4fb787de00dc0384fab85be0b7406d4f4d8ce619043554f4b81f61c6a7a4c6ab059a12fc191811503393d0e1048eaa9e07479c33c4eed82424a5a764c4350a6d3b1e16392589d570d1c1a280da9d173a6470981551db539ce15582a905ba09ea700c0a31c011c2e7d08edb1cc2384c7818e990e163eda738c04b0101395e30e88370bd9393e67782e49c8b023c04a84829c7f024404a853c987f145c7118c3f1c79046633286670231006619680c901960d4c00c400781c2001a71dc59b047616fa70ec22b04f537f60eb83509bf7064c09881c6973b00b40c88de295df2bbc27c850f173937960488093064931be04a8c6e9b9f07a4190445b8326116a68bc56d0a7533be16082c70c392efe2cb85bf177e245602b85bc91bb00f448a421f8cd6087c46e4ce383be043c0a54c7b804e473a637c3830059318e0808144989b0b2c13d438f871e1112624c2cf04a5062e0c581d9023130fe1ed8e2c985715146154c31860a0602615c4d9032630ac34b853c985715142d58539088e064c82f4c25831e14e2610c66725c23312606c5cf15252fae019807097870f841fd8e0c977f165c31087090b7d203602890f4800300044064b9b85a2094a362cfaf1f563cec7c88fa11c263eec78182bd0b9e07343624b4b838e07ac1a84b49815e4a725a0c10b021a19ba573c0c701ae0842440c1f71d151f0e2a591b48b57151429b445b89b214e21b3ca29003f0ccc2cb862904d218741b3801f032a15143e188810645007e00f83670b2e18a4134861d25720b1c3bb401f8b2e18a4134861d0c42129c04a8445003e116c2d582c723c916ae13485970c52187431084a7088a0ccc22d801f012a0a9c2d58ae385a647922d5c1b30645116e314859704d2188430e84a7088a007c2d5845a8fc71a8c33745ab8666028c284c0f9054d116e1b385970c5209a430e8621094e0254199845b0c7a036c1a58ab688b70ccc33886b923d2116c19182d30a11116e199818d0376036c16382a686cf165c31482690c3a188404a86710b561f8c1b382690b2e18a4310861d094e2524199809508b6)) (q (ReplayFast.packedGroup 6 0x421a92ec4ff0cf5463627a9286934f048409389a6a22f165c93b862b24c6258410e804f0526497283fc5d920fd3cae339855d0c7e1aa2529c3a7222d245e35a83771d8e1aaa0d0c19b0342078c29b447988f2245c529438b8716419a594c2cf2319290e0628f2a9283009c01585551ebe0ed248bd26f08f20e5c521447988f249ba416c82d1282048c0948916928325040908b28a4cf12142a1844d08f9495e35b92c8a40719cc3565163a2c61ab27f3c49b08893c46081812e9da30aec9014e8b80a6013c0e34e59a0ca3f9a395c32b04d247bc00f8ed08e0716f48c98599177102ce076804d809a02ca0aec12102ba1c0c17a46e981b20b1c16086e88b3f188415484a70e5511b62cf846c8ab7156c6124e538c4e4c5a725c65b24cd02060248080984f18a4134832b0551255e25b865481a7165430380d2827f04fc4ab85130a32309a4e3c09500ce0b44788495592aa271a62cc095094a495a237c46f1cb2392c13f8e5292af04fc4ab8c58985b130c8214957827e143461649519db23a5c0aa8e10927b24f44ab894509ea25424a5ce8b129639dc0ad8ddc929705640ab8dd0927b37344a5893c9b9b142c6e64b9b97361872716c90707de38b294dc62d0b854a663188804a51f189413892b723254a3627c9287873a137a942c1ed036e053c08c527f83d215b293cc62904d2188293bc43d232d497605880c501e2423413a4f598c4e18bc00e4f1981e202c25a4c62f16913c4e169925c88df11bc7ac82831e3111be14282811e2511b6237846ca4eb0a6c32584a70c4149b621b8627237d49a606290bc974b13fc2858ba492f700dc1f7897aa4531d848b04727806a01cc36887272451499e317906c8e33426487082a88473085401a897b04721c6436c52658b8e1c5a858c035216148f6160923ca2c3122c1eb9160a4c7165c2e152618c520aaa913c3e9244d1c6e07e871aa0971294825525f8d4219ba928c27b25b209d2922c6a90cc6186a921c0371b8d1c6e163871a800b1c9485c87670da20f040028074a3070f5c8c152418b3a185c2f2523f8e021d9c1e2523d851a0b92901c0e704a942ce0f281508573074415c50b1a16201ca15cc08b05724352572c4a10d4e15fc2b6497da0ce031c03f497b81ce01ca128c25100fd175623090b28ba717542e94907920e388c1f18fd6920f0f5c1ee8e349207144c28c8c3890df0cac43748ff920e2b92469c8d311fe25f4093897a91ff04840918a9a91a7240c469812911fd30962a28c249de734746768d151de633428d3cca108d6329a897c671225d44c62918d7297bf06f45ef509d9e0e29fa839cdc51b46173c69e4ef389da1d226f2c057076d33de06f927698770c3465d4bdf809a04ea235c0510ce211aa4f1c055027511ae1c1846a938719c400a913093270c3466c48df91be297c27c8a8491bf13d427f8a66916f298454684f914d922d667b8d9d19be469c3a448ad89560f4a451c8a30b9617346d248a39a7e1724698489d89f22f7a44cc30d193522561828d7a9123014461d400980120efa437d07303c20c7a416c8df1386049c4c94827843e090237ec1550df915ae2b58d1701b505fe0bf80f6903f04540cd481793f6278c519481587c60f5c71346f581ea012c03f420d87da3f92010c6f50042004409d820d0dea046c41381fb102e4aa42a78827112a207c8f38815105a480c44e482d914642744484817916e480444c46f5902e20b440f8de523ce032405f88ad041e1bd4196886e915b479c45a886e8deb023c04886f4912b225427c850b1159225644a84ff113937968f380cd019202fc04a80911a2e15b42a2853f041e19b46f28b96905b4a24416481f903e209a4e9c4b70af122d61a18326912313e42704327812a024c0488323064e1a44336853c90c7144c90047e78a92452a106c817019202fc3f3820b0122025410685410a7a19b46f288088fcf209c04a808f00421514954923d0b0a160494489d30d1e413c06480210296025404788630fce224477988b4a47b15140648021017e084419889d2a477023c04990749a2f033406480950122345a73fc283050239fa6f2c3291bc940863179020a45f025404992cea443026c22f5217a30e187a747c1551d1d3c9e2f783e91e4d0dce3158373074e3912909c7a32619434e03080e321a5483e049809123fd482e049809106560c8a8ffc3290645459e339859d22cd3d7e3158f5ea3f300ac01482f0a32318ac2de51238b2a4642702c2a905563814891428f86560a3c162832503c2036a8fbc32b033209943244199805a06646f151f5886a155c29b51ef8b2e00a413482ef118a45fc83984a7033211128f3c093012a45fa8efc269065609dc8edc2a901de02ca08ec11d05e946d633891b4968b32bc5a28db4a3ab0b4c30e490b894e45b23cdd0f30f351d961f183ef0ec92356485891b025223528e7c4370c351d963b28da2968b0f8c6d1496b8bfa17dc5a248ab8cc21a2c6f288088e93296c537896b0e92142c45551bd8b8e182a825c533209546e607380e51ab92cc688f85e492d71d2459881fb12d52cd625284ad0c352cc63a48207166213cc08d91b9060a2c8459a84dd0a1e2c440c08d69083635ea8dcc74902d232228dbcfc114fd25ae52d812912d546d614b82409f1f279c3388f8ea36719c430851ab9ade057c6b547659b26) (ReplayFast.packedGroup 6 0x229442681390f8e252c86e89511126402c3d587b50e721d4c1ad885d05ea050419d81251dae3774761848b1da13dce8208eda9ed307ec5964ef78c6a39a276cce530cd247f2769c4f909bd3ace2f885a89d4319b42d9878984e20c9202ac0550f113a363148269240a0c8c330866b03d21a4c82488c49d0f0ca41a18d5f254138c675589168b23164471c8fd31fd120560318065030116462c888151c612b561d391909593051c56a84f91591397e8298c590c35396e8db8a02990319343298f8a8bff3dd42ff8c809bcf02446f34c55899a35ea51bca371cbe03a472a4a3781c2038c7b4497d92fa005451b44cd98aa17f42664c558926292251bd0bd01b2419a106c3db041924767ee8fef07ae3fe202ec21b0092017448e478781121e1a49ec66f0dcf14bc252838e878b125c1e2456f86560c7a25dc71507410286244845309761b9c050413f827e24f202ec6f900ba15bc37c41b7836e159a37dced90df63b2a2b7c0490add1c0633785b389b216ca37dc6511dc116ce26b802c80bb017410d8049048a1654850456f843642ea156c62f1859017684b805d0df106de2b786b30d5501ee27c850b14d5017610d930300f6086c20d8063217a0b4415680d9214e438484c805d0042012489792b70df6101415c8701083616cc2f18673074e16ec2e381b708d219343298f831ee628dc72d41b7826204640fd81b5036e07e48a34a379f023b4c046837f03a2434a380c48b091e12247f146fb88361bea03dc04900f51bee823821b00ba1d1c87090bd05a23ed420cc64f1ed105b64fa82d9146d01763a3805d08323bdc3a3816d1f65106689a90e1208e3db43288fbe85730e0c1d38805088d01760238419080a1d1c1ea821b2132438485e9097214e1be4168815300ba411c7d2405d8b8e0174759848b0df61c0427683c50ec231547438e8d05723a8262acc55208e3e52380d0471f711bee24587010df61d9c98584ed07893ace7598ff91f963ff42768c55092e48fa985c05d1f123d847e682b981d20ae2981c049048905b60b69096a343468406c9302a6131acc2fc8fe50b2549a62da89e30b85471e93c84a71189460e02782449ff7035c2224fdf8c52168c133861c9d1f3a3c7044f8580e640f40198cb29cff0cac134907496b3129c7ef481fa306471c8d747bd81261ef218cc1e10632207a35fc3e30d7d2d5e06f87e89107423444191fc96ab0d0c490c329063d2476934807e92372c7450644fb923613ec49084f9123913ee27d851316b1246e48d8b550a0e2d5a575ce7f196517067fd864f1f090d3e2e0834e95d32bac2f88ae8a60f0334220853b0a7a414c33486229d8f1aac76386aca60b0b8c7b4530381fa134a980c269100908de240823708f52ee6057862f17714bf61998976a1cf129c38745f58bea439a1c5c38b0bd94bee37883a70c1d4be630781dea5e7078c0cf4659896e1962978c54f0ae94bbe31a91bea1371d1c84d512d81e644b2976c60726191db61ad876d0ae94b3e1d39262a33b129c222515d83b6458a596c00f0036018c596477d88fe1df24d2caff134a04a45be4f2f80ae4572596c13b0301001e0d38006928b085c10a8f2e9233037c8ce48e1a1ca082a0d4c1290f4206a2453c8e1114e048c0908b2c91c32514470812912312de62fb8b7881ef03dc24251f58d221a3c2e19263072142a68548a088807170c20185bea39b096412982d11009447670084ce8feb1fd429b501b88a633da0d0c1a10a792f2e2ce8bca9fcb03ec7f24dcda566406a28cc5191b992b960f48ae4902b0f8440a409f8656027a77ec1dd223938062a08efc9857009c6154801866238020e6c0d51001001e0e68006a32703f49674e4b8a8e392a8c1c48b2305094607a8250a29315048fa51018b3a452237fc0c90dfd40f601891008773126c1dc503989d240f27e7c0672071006601280189e571acc79540b3837a02ca0efc6252325068e0ef81a29bab37543084f4986923d225cec32d173939ce1978e729857004c6154801868a2002482c0e52389006600880188a23241428841878652061a7b3c5631ecd17ee30085fa8797416c1e584808f73186c31084ab0f7138b607691cc838703b40e1410583960412483ce2d120e0f9c1ef83d91c4138b67168fcf07e60fac7154fcf9f9e0fe470f4e2d9c5a3f42975d3051f3d4ba62a3862b09860e9c23d52e78842106c45e52e5859e095a8bcc39d0a1645e28b4c2d70962196280dc01d0c5e406a298c66d0cca26b429888709d9f169430549178d6a245a18ec62f063a3b3c662442f885e45a421652e18a8e452a96ec3490645491e9238678a5af18bc8f451bb8ce246ea968c60f232142ae07290aa9fcb12847894e2d9c5a3f92267d0e5099e164a0d4c129035110e62a1862b08720e9424152cf8942134a922c563248a14ec29b81e10cca1ac2966d2cd248b1a343419244a59b14ec29b91ad0cca19a44d686b12446188a962d2bf01b6158c87a52bf8ac218ec7354bcb8c6a46fc3118629106d254e617851312a524c6310861b125f0b343254905925e140c482492f925e141c2898bca925f24bc27c893084bf022c12f52bd81f208420aec14102b908b6138822c922f245c35652b38c4e406a950c343122e26b2931c62524c54a1e94389e6a31f1ad4194918ea50f13d44f4521b8466486a937d2770cd2))) (q (q (ReplayFast.packedGroup 6 0x3c1c504425d80da2ff451f8bf91c8e1ecc3c7825d0a9e15642ba8bee84bb01b45fe8bf90bee391c3d886cb05fe0974290860f1b7909761078b9f147e285c35985410bf21abc33286670c6214dc1d986450ade2ae2129cbfd142e2fd42ff86771f8e1eac08d8f7d14122f1c7948129157223044d9406d80da13cc51f8793051101b615f806d0ce618d44308805025b416c891406d8f3e0afc51f8a17025a094c187869b00da1a44307825c861f28fc15f85970c4a2184729878280db000451f812d0f821e7c15f91e70b2e18943388a170d361a848f4869325f201b493b83ad04e20c4c380406d800228fc2b0856323ce18f406d80dd142e0cb41298d85099636cc84189e30aaa4ad46738cc9061e14cc32284651a06352c68f81a700d90c3e50b832d22fe36ac18b84531a06069c4d742538c4a19c434f86a710c22014295830e825b1e7c51f8a1705fe094c34186910d5a1abc77282591fe24954912812c84a70afc2cb8a3f04a6394c3e34253800228fc15f8a1725f20bfc3cf91e70b2e19c412986950f8e47f493b83ad0cda09c438047c7947e0afc50b8eef25f2479c2cb86250aaa1efc02b860f0b7d094e31e9255142e28fc77782bf1ece1ab40a88665025a47f493582530aaa498a3e0c5210f3f0afc2cb8625147e15643598541024a0bfc2fc866523fa14dc3c1c60f24211cc65eb873117ed18ce1828d74857f1e0c14487830a4228fc3e085c70ce6167431a8e531b820ebc2658d8f1b66123c17f86ab1b0a1a0415f91bf0c66416c3cf92291b3d1f0623686091b791efe00085b320c200b23c9c5410d66156429f866523fa4472309c5410ab219a433185370c261b523c1c20f147e1acc2ac8125060a11b43048d7c8e9f0cb490446a58cde177e00085de8b5328245fe8bef17c613fc94b453f8002156494493090da90bfe10783050d4a0cdc29f84f323ba14fc3528a3f142e2ff444285a905fe1d3c8fd87c506de454c29084d716b21b523a7cd7917ca2ff450b834b147e1d3c67a84ef1ada416c966863524a91d3e0b5814e8a7f285c1a58a3f1aea1d3c5f285a90a7e35e22d4cbfd191228fc50b869f0d4e15642d48bf11792132c3c9474f9aea28fc3a7855905111d3e6ba8a17069628fc6bc874f0a7f13ac2748cf51ada48944c8905b0a7d1d3e6ba86a5066e2f8c14486b3024a2f842fb8f028e8b2c4427c8b0e8d4b083c515424d89de093217fc001142e2d441a58349066e28fc33286631fe61a8c35291fd17ca26d446292cd17922aec218844105b2036c1ac874d0e9e1da43a28fed05fe2fc410289328ea318d47ff46d58ab248b2361c54322ad16a62a1843d0c4e187c187c30f0d2513c61a4863d0d550bee23a87510765083e10782fb0ab228fa17dc2fb147d13860008343241e3a1c8c7866724b209bc5aa435d8a86189c96442fb85120bec524835d1481135612d929886bb083c2a784d485f7285c1a182fb0d6a19cc3558635148d0bee1078a1706860ca435a82fb17fa17bc12e846c85f7083c50b834306521ad42f7846d04ba17dc5fc425d8ce2285c31286f103be1a4c02b85450a8614ac1448521013e132c95a83b11b5636cc66487b708a6339c5868bc5025226ba107ca1706861ad4901825d05f604ac10742fb97da17dc5f4425d942e083c0958201179a2f6c5f689b109f23f1c0948b12841f285c1a186b50d5e480c92a8c23244a0ca47728259025b0a242908db91b0a34e46cf8cfd09de0bec5a7412b935a19942a08fda824b18d4963411f8a8610f431391fd0a76407c26c819a820718a434940e980021f148fd82650b65033e2ce86350c3a1a0496340c18c56410a036c03b0506085c04e90eb04b901a6277881e80cf03e46ef403f857a2d5a000c001007e07e401f87d50402000201fc823007e1f2c40788630f9900fe0008207101e206401f8efe80cb18a430e4063872616a202cc333015e18bc155401b8d661f02007c4f923e63b4a000c305101e003c42a800f024a1f4400d88190002147c422401b8036003c427401b8a1619ec3d5877b09c2137c02087b30f1e15c40078125019e03040328f9d0af213c47db86d3215e083c0d287e1025a04040818e4303663ae2007c12500020f54405806500c60164007811b0256047c00d88190faa06042798067104619ec75287b30f6a1e3c3a9857906b6123407481d5056601a427886c300e101a6032806300b21f2442f90c51bba0d6c1ae83392155019e7ce8822803704ac08d83d500ce019400d84f30a3e1f943ef867b0f6a1d4c036854f09e21e0c0348f371d8501a63df806900ca1b5424a8ed70fa60d6a3c1c0e51d491b5603886d517f60d6a278c06900ca018c6ee84ef1c1901b6279867b0f6a1d4c3d4878309e20d6c3e985811e6d006e40a87e50fbe13e433d87b50ea6019c03280631d4a0d6c16b83371df5003e09280010036003c3e3806d1dfe206442287df027213e474c484580ca3da2036c001024a1f1c03288b10fca2cb40fd806d1ae91f1e279920111621f9428f8f4510310496034806500c6006c0078153024a04e44a592ff0b021f1c42a88b1024e39dc74984ef1d351f1e0328063001e054c00d8139129613cc3e38f7b10891f1e0328063001e054c00d8139129613cc33d87ab0e723aa4427814119e904960a9800107aa202c067806900ce0194031801b001e) (ReplayFast.packedGroup 6 0xc9c0cc4b718c52477a3f4c4a521bd0af615e87e8825f056c09749bf8c4a2efa463d20b118d19266af8648937b12d48034925937e142c4de4923924613e428989249247248c2838b7095232f74627438b8cca0e2a545c13f1f710c6633683192109251e31f8a408a37143c28d894684a7094c281850f185d215e3da87530f621b2c16c885707651f961a583490fc9298e3598559146b45742fc477986862f122e0cc810b811d3e2a2874f015215d42a780e881a728d454885ef14c6034c504807b0b2a3c9433d822f0f561de48ac877b0726007426f8b7a94c72a2c6b68a630b5e15245128a9714f2065479587c894c72a2c5318a070fb607ec5fd45338ab214ca545ca8b141125ce2fb897293ab17dc4ea4a8b95162a462fb8a9095172a2c09b830912ea29940948cda951735b4069851f152e1db453c4a358bfa2a2a3b6c6730a7d034e5048bef1c6201ec2ca86711ada00842f78f25252e19ec94a822f18fa1eac3d9875325da1de406990a90ce61dec3c7868107260e8c61084df146a19bc61e85310eda2eb2718c5fd1c5725c484e8a609c3f280c2858f529bfb142c77c4c7d98963f8463e4de7a24e42da6f1c5fd1299377e0f090489bbb142c7cb4dc1832e370429d866d1b9d37060cb853c9b733c6c7514a358cf61eac3bd84df186917ce51985f314692776094839d13b91fd62a087f497db2fb41514dab82523dc23fac6630fe9367e07682a68633156418c85f88c2b078c30a483b9e4e20ec70f83ed1c552f0e5e18e1107d23e7a6c7c6710c564b826c2c137196535e628780409adb180c0204d4b825232ca69ccf251419348e281850f1851347e82c86a88feb19a42ac87f50da9340e19991ba99fb22b48c086a899eb0e948c842ad900a45fc31d8444853b18b433883a725c20a741564cc5845e3c92637cb9f0aba28fa62cc5490d6e424a611c5b30a6d2ff6316906c97f300ac5fc477d8c5a1df2503c5f7140d2fee2fb88f694c717dc5314bf98052005c812862d14b52fde07c82e497df17dc5f78a8097eb031406c84d08b07180c2c14bb181f61342394c50b0e512e6e12c8b9a94b700842f78815116216f203dc07b14b52ea65b884ff16e91016202805d25bd2e965d28bb109f22ea24dfcee3137d2fbe50389731e0e298a5f6cf01054d087e335821f0b7d2f8e8968180929b2f8c4a68c2892ab150434941a192aa17cc48188f482130684084853c97d319a429b49eb93d628025f3c5370d1219ba52dca5b09fe297a488c2a323060a9a487c911121e141c590491189f2144c488495392a613e4283894697cb08144994b9f83e62e7a29fc5410a7d2f8e28384f9127d28fe3598a3e97c312b44864bdb8c8218fc06d4bd59e0e29825e8c32b1c751d7e2a5875e913b22745e84bcf825238925e6c6370c72036a5e3c63720d2128c8df47c78f8e46fa280c0ed1e010576280815c85fb0cdc17e4bc5a1fe1aaa5cfc20501b528fe51f86a8973b031481b4b59a34a1aba5abc6730c6a1ac25a8c0c701ae082a5a7c7bd0d552d2e0c68884965b1ad41b28a2a9627157c32386ae962337f40e34b0f8d5a348c3554b0da2d222f2584c2f3045e2c22311c43d0c452c26753805895c70ccc0578b4a8b530ccc2d442e785ce0b1416386b09577458c0ed86ac871719a4336838a91b71f4446d4ab99e92082406d483f8a623f6a30ac83f033a0bbc30a412b8ab204aa000c0011cbd292e0008ea08f7b00043de4a478002379a520c0011c611c0600087008b6700042d94a3f80024c22515c0011d8d285e0009306869f00041a747b980021ee23bec0010ef926ce0008fe49363000496249178002245a18ec001063926be000928e9323000462c4941800225024a7c0012191119600084648e37000438d493380023c4a147c001051d24360008bce918f00048fb419980020662458c00123e115ae000856a914b000487a489380024432324c0010c9122160008faa91030004755486380023d0a42fc0011e952176000907c90ab0004828484f80022e72426c001110121160008c6e868300041a0406f800201ba25ec0010979208e0008cc4903f00046f1481980023d7a40ac001256d203e00092c29017000491a47e5800249223f0c001118d1f7e00091d08fab00048f243c780020f1a06dc00101b51f4e000900c805b000401647d18252048c48647cd8bbe23123e5c55923f9131e00086b3098d1f262ac9085129e14ea3e3d05b0bd91f0625890068f3f46b429d47938c5e41ba3afc001015e22f43e19051038d1c162a085590a7e133c3328e0084f709ec87b82cb0d5518ce2ce8e568c47189c97745ff80a21c122d4c62f015e0aa22a8c00103fa38c2299c0010ce639b47958ae30bf112ee7be8dda871f459c880902b17950c5e332838f0dce4652189c59d0c6a188a187c32b1d190bfe1348fa324f102e605c92b5009e498a15fc2bf0636421a15fc627087a49dc30f859d22f901060208a4a84bb47f48a9866900d9094e5f384f917b1083e256856c80db150c21e9277219a14ea020c06d17fa2c241078a3f008215642908632808328fc0368bd504a609742ca86730b8e2ff45f182ff240617e4358868117de14843188db90aa20afc82d8d9f0082046c2d440418b4a339c92e87ab0f621dec36584df072601041bd85bd078217bc3af895709750afe50b836f1366)) (q (ReplayFast.packedGroup 6 0x36a691ca1b1442287c6918a18980f30f425b8c069d9b19cc31a89b925de40ac2f64229845209ea763c6b5068a3d324dcc6352132468c4dc4e8f8ce618a431a8e8f25dd3b1635a86730c5218d497781250d5612941a385669d1f3a3c8374ec387024b7a75ec80510c2181c84c92409cd318d42ce83c9094a2f2c7344eb9887a150c843853b0cd21a6c7294eab8cd2186a753d2fb24c50fde18583f69c93392461e4b29965214fa535c51914d6141c4794ea58cee1eac3bd84df14353a8e03d8a8514de13d45334ea18c1e1bc271dc5410ab21acc0be859296d319e43d58b890f2a2dcc9518b6896ff0e8c1568e3b16fd1bf67ae8e9d1dbe3cfc70b86fd1f293a3e2958e6a9d1b0d1c0cd4e6f8bde077c0694b138d6a035406b834716252ee60e692529287152c5dc493d8d6618d48d181250036098c73748e18ce618a42ce8125127a4bba398d0ad0d5d1a5e359853f0ab2199447081d70a710fe64a1842e827b0fe402041098212111c34b80d7027a14e21cbc3970e613a1e34791f50b8602444584c6f8a3e31ba73ec4a70d5131e6310861b0c7a494a621c2ad070645fa286cc430a1a31e2737c55f069939b633186950c35397e83d86a8836f09cc84880d501b218f40db86b09caf005c00a863d0c7609cc22286209c9f187430f85a10889391e8a290a30d59390e0cf81e103c61ab271dd09105960d340158ffa984b158c612443f887e38e631d861a9c432bac73e4ba98d4241ec30d4b7f888a431c7104b5f8c7a2182545c52315152ca633291b1210926e62ce86350ce620dc067861d165226e23e5c5f716bd184e5d484f90a162dfa036c5590c261f2c0368c209c6319cc7184e378c4e4b8271ac4df186d09d606a8275170938c62ce9233106e1792713c31f06a62e1618f81e10649003e5be8b85001e2e6248ececd09050fae0ca854509ae110c29e43e581b23b121efc0c5018e192a106c20d07ca0fac7ec83df1fa9083648e820d1fae0f847e843eb87d60f647f44c09a3b60a8a1cbcc09072e310a691c5fd22f1307e31391971a46186a1cbc3970736307a604c399073630225e4d0031791388e26186272085388631d86ae987f10ec8cb46578cae14e255ec611099a0fda484ce8f1da924061cc839b1579162e21d917e87f318245e143f78a52388a1f8c58b1f710fbe1fc83ef07fa0fc41fb8e208a2f30fc28b8f0f1211001e7c48f0d1ec23f3475b80071ce90fe61f783f907e60fac71c43f99c4e0fe47ec45059202141263bc0290769294625c84b514a10fbe63b8e3107da0fbc71e4e319c6a0fd47fc4bf1895639aa5e4cbc9096e2fc260bc8fb182e285262fcfdd187e317c71e4e238f1a3ee2708d09920fe201201fce111c46056476b8e43007e3b82711ce611f4200fc7dd4e119e7605647614e0da4c621148bf4e0ba4ea18726d8d05b0bae21826b6c0f91c9d348e166827298fb187430f80950bbd31de7ee8fd707f6388a633c3af120d11f623e854c80d30a040344c5f87de45cc7fc4c1b85d633da56dd067120d20ee01980311965164641d85909213145c71b45059212141456d4bc39786306a608d2eb18224c6c7084c5798ae38441ef8e0c98af0f9c6d845c18b8240047c486511ff1306e70b8fb307c63e9260bc14114dd1f262a087c896bb05045ae4c11a5ee0f5c7054c039f4e3d042e68fbe977b15148dd4bb5975613e45d94b6d8052066a567c1930059261602c92b9117a2d2410e809300ae0e0c232884f08b63aea08dca0901a6389408d8b6c919726140948ace82371d3c512811b1412034c33c87ab0e7200744658974975b024c047927c8237282408d80d3174738945b6c975025229924c6c5412295232e3728a648237034c5d186790f561ed439c875302362c24504488f8a1615e208dc11b0e9f07ec633411b81a619e43d5873918fa1ecc3c78a650236306c44787290e9e305a08dca6502362a0c31686710b4a034c33c87ab0ef609f42858a0921b6137c1178393072e170c2e280410cd2198c2ca8225060a34b46ba841d084635c411c8c9c823729944658c110e52034c33c87ab0ef6306c90e811b1836223c06986790f661e3c4c6874f8e9e2db2465ca6501a619e43d9878f0f561dec5da850b22f2232c62f921d02362eb25dacc57251a31da5d6cb910e9e31aa5d1cc67176a2e8c0fd8bbc9747034c27f86770f661e3c4e98ba30c5e02bc7378bac9643024c04782a88e8b08bc86d45038e8a143c2818b209803300460146eb8c56147c2d783a725d2130c61690890dd6109a67ac0c524a1336e022903305552276691889c990315647364c7d9f322822633c93b11f2282406986770f561ce47548a64985f016403385a8985710743084b6785523af415549a796ce12dc5ba492b8c163ee246cc8d9134e24aa610c6650bf12c3645e88451691290e586805891b7026c46d498d81a6319c6359179182d236e25a845e8fa31f4446d898c8317290c3ef414d829a053c088818a807b037c01e4533a51214ca074d2a901d1250601189408ecb0f543b2481997ba206218cc66706310bfe19582fe97f703ec77e4bef805230aa5eec59919e9167e2cf861c90bb0704942431d9c7e217218ac31506390a3e047828e905303547a4403d807a20a2321c3e90c851c0e3158702935f024c4d74941802a25025dfc15b1e211d961fd87648333) (ReplayFast.packedGroup 6 0x2832263c33125060dda22cd1f91e39100604880950a750fae19892e28763143c36643ab86662ef21c8c8451845028607180a0870b48346ed434f8b86106c2df431d8ce21a4a139c5210b8109962cb89bd1ded003e1a78a790756003c1a7811b04e60994338862d0a8a41bc5cb42658ce218b42a2906f10020ccc0ca826507224a6c02a83b1070a0c721d5c00f069e09cc00e8a2486273844189434f875609cc1a792630de20c147088ebd0c1e105c03d8d748757498c139800f1e1e0d3c31286b5072619c419892e30cf201ec3d5877b149e10041d1c4df14bd0d3e78782730cf2498c1c98a8708022962139c00f0e9e0fac139433f8c5a19c41d14273801e1d3c19f800f0ce21894378926308b21f9c1d5832d04e50cfe007874f067e13cc00785490de2498c22c86b30e0a15641a74459801e0cfc0fd8952867f003c3a7833f07d718b4338800f07470ccc3f38366867f0cfc3a7800e867f003c31286f124c60cfc1d185550c1e0eae31286710fce0cb43598c5923ce1524209841716fe2d7c26343a3867e498c1c98f0f0cee1eac3bd8e34867f189400786711e1e479c931833f07263a921a7c413082e164a19fcc590a920cb40ca83eb131a015440f8a4b0ab60d3a132c54517de345c0ca839125360eac1d1881501d2231c411826503d20cfc1aa44018f621b2c3d5876908b108b60948fc6801f08b4007851b080230d4625812b16f5146e78786790f661e3c3d886cb045a003c2008c4b180e2dec61e86b50686195431892af0d5d10062008f0f0cf21eac39c86e5045a25d2200ca09045b167c28d8f0f0cf21eac3bd873924c610041c9800f045a1b9449284de845b498c378841708260e8c1d5859714ba29a42e98329045a0d0c0cc45d38c26269a2cfc51b1e1e19e43d5877b24c60e4c2cf89b90ba62bd22cfc51b1e1e19e43d5877b0ed2498c1c9859f0ba737f426f459f95362c9458b898f096e488228dc51b1e1e1bc49318401082e104c312800f0ce219e43d587390b3e1f6c372896d0a82081c92b88d68b3f29a452e85410ab2481a28dc59f0a36003a2cfcf0f0de2498c200841708260e4c33c87ab0ef6167c26f8b2e8b3f19e43d5877b09be35d45918e3b0611155679586350ce64bbc36a870e88031bc4307800f0aaa10042cf8f0f24c626e433885d31d1e0bd633c87ab0e72269417a45d3a4c626e431286710a9a41bc5c7459fa4c610044dc89f88aab1bc4307926321061554312800f0ce21adc200832f13723c4417888e1171d1006378860f1c221004020850f1d7a29a2200cf0f0cf21eac378860f24c60e4c7088ebd0801146e103890e88031dec3b4804109be2b4c4e488db1815094e0f8820315b5045656d8860801f046c3789263001e0e942cb82531bd6479c338851b0b3e10f4729927704ce00b42d98401022a1c042e986748b3f046c93186f1001e29f428dce11074e0c4e75e860e84730cac134859e822710f4729927704ce00b42d9840123fa045492f41118f362462007c1110236498c12989b90726003a088c11b24c6094c31291e7047213cc18983ab0222044c4028c090c7a18ec7518691173e1a5a089c4f30236098c13385b31d46150435986971c022e7a088c2391d46094c08d83130c4a165c11c926323ce310c13388150de20c141d1841b082613cc4dc86710d66146c5d48b41022619bc08881811245044e2798113030224e228dc5931c5a019c34882aa862708e4279831305121acc38243138236498c12989b9062508e608d926304a626e411c851a93732dc40288c26847309f437892630b4a0f5420b841308360c1470882388a37046c3788597175e36c44dc8ef684733c7c79d8faf0472384a189c6f10c1e18942cb8ecc84a7046c18986f11c223af430382530236498c37883131c223af41c98f0f0cfa1eac3bd851a845b0bb4116451b89be29a2189c11b0c4a498c2cb831315da146c1d38e0d1af230da28dcaed06263c3c5ec86790f621b2c6bc851a95db0c4c08d92631e1e2bb41d38aef0cf21ed43a9847515692bb61898bd915da0a225ecc11b24c64ad437885a507aa104c20d83051c220b8c6aa8d0f197a34b464e8bd91ae12bb635984f30e0a2bb2706c543046f10f4729893107be128411b4935882e1482189c11b0b2e0c4c08d86f124c6169495a8935175e0f54209841b060a38441718faf1c263c7c7308f3b1ed62f661428238975f3a8408d49358236498c37884170c1d09ce31292630b2e15548418f030c7a395c1398e0c88b311644ab8431126926f62eb902b10c124d631888608a372ebc5698c0b137a2f62116c6f11c2208b2289c51b17b2144c49a4f118d6e2552787c5ef0de2034a786c5410a712b5e1ce8ad69e072014430827301b21c3a2eec5d30bba3c062c88db3885201024d3c9a71b653b5625e848488df024c010808f08dd03de8bb80f68fff02fc06582e924751b9e2ec905e84f312f421641b7836e09e21e6c42b079911be23787fe862718ac76a85be819f033c37383129dff18d44024adba3ce3b4207bc6910d1e453c07b451795b601021e6c0410a2e0f341f780409dfb128424f86ae9df3412c6eb4ee39da21aba770c97714ae026c4fa47c78b3a1f1a16ac5ef22020512137c34904de0b5276bc43701b53af62cb86250ce618d475e87c69dab37e43074ed384de036a768c63d0c76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c84689611c8a12c407886550c623b64922861f0ac23b4a147c19900c6046c1138af70cf21ecc3c7806d017a0e4c57c908d15ea12c444742378c4e0cac1348c27015a029c480808f104619245c287e51da210dc30f40638332046c11382f500c6462486d822f072a0cac1348277184e240404780ad104619241f2828e80c72c2c03182371549018e33c87b10d961eac3ca86270676401c2a1843d0962018c23d42f585ea2bfa31ccaff23122ab22f9c2691c4d168637289a88b3f19f43d592c1158d13f6138864886bb153c76c433ba3122cf20ccc5fd03310ce631a8e308333066419c8ba3065e238435a84fd06ba23841138679067626745b98f07170d0cee19d857787264b2a1aec22711c201b450e433983320cbc50483390d6a0d7427ec3430ab90d7619c8227017a0e4c57b833b8d6a0cbc3178543087a1b0c4b092810cb61974053862104c626c219cc22715fe08de12e8b3c83330ce40cc91890b4a405c7e0836b1e0e279a0ccc33914120cec1948199044e02f41c98a0106520d0c6af86b50a863d9c41f908d12c20d742b080f10cc2196c25f80da83330cec113862716862cbc42d86790a1602f41cd87b30726010459e878f0332150c21e908d1ca608dc6e084c517990cee11380bd072619e43d98af715ea1e3c57c843d211a258428588831e3219a400a8c1e8673089c2d2833b0aee167c1ca8507067213f22cfd1890aef0cec1138a09141a141e35b83290a8e455c32d866110e212fc4d6820914890cee11385a5067646241ca8339154e01b427ec8cb1de90e565698bcf13110cee1138a0915fe01b457b4339840e243a180d2cb072642344d1425d887a49e417f866904b90bf61348fc3238e48ac1a041998cd216842d1888304ba0ea40cc423584d23ffc31c8e26846300a40ce4227801a08bc94841ab845e405a006c1ab001e00344db8b1b181e37d460241ab860208d4007800d0356089c6fa8db909fa30e2113c00f001a06ac00d8231046a046c96a899913b24a5411389d124ba1ecc3c787b10d964b5419c85ef13aa1e4433991010c6a153c17e86b0867326844e8865905b20b5c13b8980860308d4007800d03562cfc40f8300846b003c00681ab18a627345998f07185108c600d800f001a06ac4d58b0717763c1c5d541ab801a006c00781ab0cea29d4359811b0ab2049486b41ab86760e54007800d0a0e37d46198339001e003419d82311c2a0c64007800d003619e43d58739023608d40d584750b3d141e007800d0036046c63086b30a0e17dc62e81250ab2313a283c00f001a38940948c28872b003c00d800d0672046c5a386b3072a25ac0928559166d0e56007800d1c2a2cdc57d8319035611d454f433b86720034007801b0236276435989a1067627540928559139d0cee006800f1c2a273c18c81ab08ea260219cc01b001e00344d58b071782046c5d9887b16ca0ce42f9850712463cac4968349173d0ce6007801b001a26ac5838bab176a08b2180cb3324ba2cfa11ac91915f508c66228bcf168d06ae6138b71240a3f0c13b828f002607840ce9125238e155c2208be883133f0c7ab8276823b1d4449e400d8bfa00344b386790f561ce44fe86e5149900362fe811d0312405c11882352312006c182811b017a0e741ca8969141e19e464487a90e860c040068a1b14be29a452e89e70d66150431491e88313047400d896513ba28b208ec0bd073a27fa04cc54f066e2d5a006c6790f6a1d4c3d9878f0f621b2c3d587390e2204748e9835b001a1b0419d83390e1a06240d5809908ae43544ab84990aed255642b8a9c928f13e45344939963a4052283c5071dd9243e59d894d2312243a3afc3330ebd10fe2d0843e924b1a0473649018b4230fa2a8c32f0aa1217633989468f7f152c571478783f22172202c41b08090afe20087be84bb0afc12e41cb83961e1a35fc48b0d7d236e0638a16862b024418a472781ca1c9a147c0ef051d1e6e4808ca489c32db477540cf8c1635f200dc8db09c2003c067801b0686080469144e191b6003c067801b0d6a131c49284e08dc7191c87f84a7095a170633285aa89c3236c00780cf00361ad435586730c1607e41848d7c85ab3c2c73540cf8d6a034c86b82d50ce618d42ce90990d56033c30e86870dc5006e27088db001e006c2e08d23065e1ad41a1855d0f351706007898e8037138446d800f0036289400d832f0d6a18a45b485c10ab20494305492585ae26322e0cb691916255200dc93905ae263400d455d84d2027c772401b8686483c35a8bd100361abc589855d1109138649284e10b8246244f689e522f2279a270c92509c226948c489e0934b27e4270c8db12720b5c270898d8c62491a270c4e1131924960078925131f38ac502498d86520d0c0958187127244240ce8027002600a456c864892734a2c8c74925801e288400788db025629d2491c635003513861a186b50d5e157494584e0923326845bb8b8109f208b246dc00f0cea236c48c8a5914d245e45434919941a0804470c979179e29a246dc00f151d235e93c91c70889207e27f8800902b19f4400c7b30f1e274a3cdca8314aa45e4532470584d20bfc8ff8bd1094e2d2a366c62904d223144378bcd1c151a5e3088d7a8ceb17f454745d38bfa27ba2e0c9fd140645e44ff459f95962a7c2adc6e51301146e4fb8a8f2312) (ReplayFast.packedGroup 6 0x49e219dc32d0a8a189c21e870d22a6370432f8669204e0cea437d1eb0a7d1f8e3158df887a3416c1e890a508f517ce195867104ba165c98082691bd62404324882305a6481443785f320121f8a35bc6b7126319c449847a781a619e2321c0e50562190a228c48908a21e9a0e7c08b254d002637b875d09de125400481ce84d709ac82e49658b023a0478647c78c6a1f1a4abc0d9222925260098c76927b3c74222493995ce390213ac275033a3ea2498c62b201d24b63428683038e075c847464b8942192a495c6531f69249e2a286568e4712b4391491f85b227ba48ec201027d23a647182d911d1097e10c82b704bd1efe01480af08721efa489c59b122524662b386a8922718b49318b66903311fc016823d103102b63168015047a0eb405692631ce5166e316859b0476170a487cd9f17d914a63c688a70a5204dc75748ff894224c2470c62b0b2e498c21e8c78809f013c7bb48cb84362e6a460c54b0e4122a64ec8b4702523112422c8450901223e0948a6691072b44094898690f72474265485d941208cc4f9485b99662bac1428e82907f23ac1ce88ec8f531ea447144358aae10d43cf43a9875202ac4b0439b87362c5a21dc43b0f851e661d785908797416c1e584828b5b1e642d647ff8ac2036a3d4c23311c91ca63948c008ddf24e450641af812e06ba376c62f053200322cfc2670aed163e049808f054d0fde11380da876b004401283b51c8903de2a38e3f2292036a067c3010236189c03185a5019e03dc19983f7098618442fe889520510fde61783330ffe189c45e8b4907ee10dc21d87070bbe189c7bf81ef0faa33bc3d443f78a9602ac6fb40f7907e03dc2d28de301ee20fc2d2890e837f18048c440f7819e0c0408d862700c6152c2d280f7066602bc3ff8c2f0b1e372c810883f061606fc2618c2d16924aec1d48707087a43b41fb458f80c60c0408d80f7185e0ccc3ff80af019e152c2d286ef0b1e16342c090230e0e13f445e8b4921da47f47bf83a9086e0fde2cf8b1081ef0c0441f830b05c6033c08d80630b4a22a407b81bf098607bc0ff83f721ae24aa1fbcbcd156506fe2d286110bfa3ee207bc0cf0602046c41f806310b617f429285810b1e0c2c2b886270a96113c1ea83f71af63ecc7de91570dda123407b81bf2496371c70b43f78b02163c18585710c4e113c20b8c2d07ee1bb242dc83f123e033a41fc0cf0fcb07ec03146ef8602033c28f85a50c2217f41828d7c8d83099c2d44639979a49b21fbc3d51ade35dc6bd848d082e108c4ca924319350cee313904f0c36465c05287bc819f17f4180811b00c6169419d80cf185e08bc1fb863921b6244a31cc0af060e1b0421e89610c722d22360cc2f0e0e02bc2a5833321da071c588818d257a39fa31cc41108263ee22cfc2691cfe24043f08648897f43cc81e43f78c220fda107c63f041d0cee03180cf06020cec36086788677018c06780af06020c140a9811b0b4a12fc7dc833b087a25845a484110a4112fe057827d089e18443c883d525ce398467b8e128677018c06780af0602046c31386ee819f01ec180811b0c4e018c19d843d019e4bbc10786388677167c02080cf0602046c313830102361674182833b0ce618d48cc8d75213212fa067c5a506020c1406746efa02e08bc61380af16e63ac45c346c18f6a1d4c3d58739174a2c2470f420f865a1c34334820e86770cec570459f8cfa1eac960859f23122c8a31fc6270a960cb431f8f170e1918fe0ca8eb88bd7377472445778a8a116c15f44ff898a3e1a25fc5ed081a1792180c5fd060112f62b08ec886a33b041a84375932239f2180c06309fe152c19885a50aee0dd435a84bd0c5e1e4c9408e070cc212fc3f28300897f1ad419883430e7a12fc4d68be10d550c06198854b0d6a18bc7039281165a4ae41808058897b018c0fc85a509fe0dd42bb86c103f20c2455e83310a964a7c0fe81ed0a463ee430586731d8e217459684bd1565146e25484ab0d5d128e2b0863f258d0dd6031833109fe152c0fc929f03da146c31780af0aee16943f28309157a19e43d585eb06ea0b7438c8885203a1bbc25e8b4909463c24810881f8c1635ea2f5c54b253e169495c8059045e1c1c27e821d21da00b41d48943118228242f5892716f51f96198854b03f24a7c0f68309157a1ea416e8885097a10dc5a447a98c5e02bc2a592b900b2099c131824507523b52382c7051cfd1bbe377871b221e2d223c8c417083a22f23a1ccab0f4a331a28dc5a50a351c3621e8ade8d8323fc8c489128c27189c919861b20aa3b5a107c54b087a394c8a98dc1041d16c62a5843d031e14ea2bbc20100c513fe0d5801a89fb00ac70743e592920d021caced117a10d7627e884e8603087413d428f8482006a113c6271da2473a0ccd19921324402031c5fd044e066408d8063051e0c041ae867921b608bc11b83951c4a04a48c48ac686bb19e48c490db0f561ec411787950d9608dc4bf8627087a0bd497783931d66260a180c301051e018c0cc811b044e0d74712812916e50d7633c87b30f1e3894094806d017a0e4c8468b750c2647b2180c0630332046c113899d00da19e43d886cb060212c44cf899b0caa13fc318835d0b610a3e0cc867900c6089c08d828f072a19e43da8753202e08bc11b8b0508ea2a721cac7b10d9615dc17ac43d0a86)) (q (ReplayFast.packedGroup 6 0x2a415344898c5238e2098c545026111fe67190a30fae14e2228c2d913f510e617a84510872405c21242f5884a0bd472d881708fe0b64228843913ce277c71287db02521ea40fd836a85eb205c23f82d908a210e4212857113d22b244f5925d0f621b2c3d5877b05b20bd44f2918d13cd0bd605e83930dde217417a89e088ff10e42128e1b102d114648f82e3089b0c146aa443b8a8e15240064439884a0c1417185fd123e3552219c8f50fb62982212c2e302da090479e83051e290fc67e2925c874b1f541b9c5590daa0b4c2fc4369915a47e44e243678d6a1cca0e5cd2d1f663eb47318f5d1e0a3b7c24480e3056e072a1a9c4ab0942109218ec31d1a590d467a78ffd0b9e3fa219fcf510b9a3faa18ed05718050c5606282c716610c0e0698a8c857f3edc8838450842312b406d41f78be217dc4ad41efa1e646ba099c457026623720f5c6dd0eaa10ca0b2c1650f75068e67486928327409463d84da826306541348314822f1974729411383261364843410f841e0072086c62906660aac15280a90b3d042e05583ad090503a677791170b2e49dc13883ad057d01661178f0e807f054c08840258a960ccc3168671004a165c8ab810b02262d0401f83670d2a187201fc0250216044c074859700b204c45738369020e02bc227862d04fa185c086924d0606043c45e81df12720f542d787910812232c09f8e131cc200fc088410f8ce2042c012859702262d0402c813101d22b9c1b4810d249a043c2a5833322ae0e9c23085b920ce0c0c82286b90f1a0bac33983f08227043c2cb8deb23ce261c360802c821f0e9421d410b81d2009400f810b0f7e18e2085c3330a9602bc0e381d7004a479c07485971bd619c48ab801f00b21ae40898b112462068c01381170cde19cc34c8695124a47344598437109a24b495e8523027e0c1c77d40e9867e009602c80af0a960ccc31680e903d6009425788bd253a25a41d2810b038e30bc11d89870322064c1a88ebb01b21ddc95c410b81d218b401288bd074a152c4b481310639009601280e903f602bc2a583330216043c0b881c70a960dcc02c80af0c5a30bc84d8747130e064c381410b81d207ec2a5837300b202bc199862d02e6071c61789870216064c0c88943074e39048d080d91c3a4ae2087c02503de03a40fd854b06e602bc19988190262071c0c9810f128606041d3852083df016407481fb0a960dcc0128c2f021702bc2a583330b72261c6fd8942804b03a40fb81eb03f6054c02c80af0a960694316827d004a2f741d2859908721f0c94d9077129e126c865887b07aa16bc08582612572447c894830502362a4c0f78df10f4a39742e78e4c83df38643d28e648217046c5ca40e9866618b4338810b01d200ac014801720522c32074c10b066618b43389029015e18b494e810b095e152c4b480e9094a03640f7867106661f9c02c895706a62612086c059185d03a60ff81ef066618b433891cb25c6161c22d80e9130e3812085c059015e152c199867106e62b9c1b485e7118218e4226810d095e195c23f88190b66064c22d8c25038e1a7c95e8211021633d495c4657917a01642dc8c2e821b01642a5837317f6116c086463980b218b40148017074a38cc10880d502721d7a2f3c0590ce21ae48104369969203ec340431d80b204364c38c2e80b302bc2a583330bce1f1418e8059047a08ec2dc87c3117a126c0fc81fd03da221406d92b904c20d440e3810d005204e2086c3330a9602bc2f387c500b208f411d831d0b721f0c45e849b03da221495c81fd01b609841a881c7040219c43c9802d1286043432b435186a210e456740598a960164316867123510c763e285e7015e152c199862d08fe2f7440c8639002639cc18e8369109d1f1604a80bf019a080434046398a9619c4316863923524ae231cc1ed03fa2f7440c8201047a11fc2f3854b0ce21e4c316863901b21a0422685b30326249a340cb490f860e9c26946398ce23874409884e8bcf152c3388793015e0ccc316915723ce18e42f391a903fa07b495c826301b610dc95d864b10c118e62a5862d0ce246a40fe81ed00b24ae42dc82630f86253c45e45e78b5e479c2a5862d0ce22f748d481fd03da4ae44c786391f9e179a18ac30f0f890bfe34083330146272a04fc32f1f8609a45e882ff013e240433383232456129c452902d06290f7e197862904d22f4417f809f1bae129c1ef902d17d913d653f8a6d09ea29824ccc7dd019e229a4c7d18517991f463e88a3c931b319c0204907920e010242dcfb324963eb40508e628a1301b42ac862f0a8e1acc32f868b0cb614e436a86ad03c20b4c07b80a71ba614222e8c61118a900e62e88ee88017216c710400586020c1a001c4970b9e001401c800b0006318c1e0488391062a8a485c2411e7a34922c5c3310ce21ad446044e3a1f6071a243c3ad24c6121a17ec62b1162138c42742358b2e37ac1958269118a49e42c586491046242c17e8234847318b42cb801f04d2498c11c92771371262600f855c923f247c5194987847a08ec01646439f2638247c68f631e6a3e5424a864293073ce47cf8c0d1f69260622b875b87ae1b843ad876106f645841d085c71d9d101620292aa92d70c0408d4969811e0254240496798e60c04636470586561ad41a187050ab9238631f843d0f862382386d2050cd6) (ReplayFast.packedGroup 6 0x3b942ea868f0f6e49a430583cc80db01b403240c180ca14fc036c175026d01a606f92371f09019603480b125121564359854100ca17e435786650a6e421491281d700da3b444e3830521ae284c305919e80db01942ac85f90cca421491286b30d5e150429b864500d202c4062820501e60c1c03640b7914e018c3ee406d84ae0b52032c06900da02c42ac854103b6019406280c701ba08140ff80fb01e603b48ba8eef029602c42ac85410ae20c1c06086d50cca198c29b90852112488c6f0812b118a046c31988a7010e3a5c7428e891cee3a6c7498e9f091e02da060c0b10c8e39fc21c40b7855e074c126406583b601a405892890ab21acc2a0806512660b4c4d986a3094e12ac1a6859306de082c6378e3b02f604f2032c1db00d201b405885590a821b5433286630a6e421491180c101b20b3c1a480f7041602dc095806525720a8427e8446825702c421c40f78daa199484292250a82156429b90890cc601a405886b303f63a0401480f702f205ec2c9843900ca046c2238a930986182418e40f781ee163461840f78d66164c28f80410c1225242c840c18a82156436a86650a6e422484280b125121acc06d80f7129e3804060813280db02c4944806d12ae1f82060c51f02f60104304879880db03e42ac86b30a8217e43578665058e14dc253819a80d302c42ac86b30a8201a407c80c123760cac92786af058e01b46818b51033501b616380f901621564359854103f607cc03684a70256191a060c2e10e6101b629d85370f3e199435682e7062246ea034c0b10ab21acc2a0806910de14ec29b858d0306075c33284d70d5a458c1b986d519fa488c0ca917f0236191c5a8851f02fa05ec0c083930dde25da034c0b10ab21acc2a0806d0daa1abc84486650cc642149129223100a01a40c580c0830330445eb8b15035226d2060c6b3060a03042c68180831707ec0ed86b302f6164c42a85d506923a042708013207e4642034c55900da02c435986af0daa19948429223100a076c099806901e6082c0da89311ef2111a034c0b10ab21acc03686af03b61b543329085026602dc1839223100a046c91280690b1a21544a58349125102de0d9818a80d3156403685410d66164c35780b10daa19948429223100a1494183811b244a422405b8d0300d104ce06c8b51032a2d6205bc0b10ab201b41838a370d6615042c986af0daa19948429223100a046c91290890ae214941ea8069034a06545ac80d9059e0ae40b689831eca395489e813280d32d44453863305723a5c7428e891cee3a6c74980691d2101b694484a70c8a02dc3ea864708860f4c095819b01f603cc076854108fe37842ac80dd00da18c405892890ae20c1c0e1800f045e49ac696843505f609f42d99175105a17dc39989511dba242424681d50aa6097c3a58e5114763d5217dc0b105f510d673b8e9b03a610d217dc82d11a617dc92382fb11b2114221accb31d2e3a147448e9b091a0a0412f41c381620c1c2a0847f03850e46453816d1d11070e4538c171ced066e9448559148e24cc6109084825708140f98ada816f191425380b10ab21acc2a080c501aa0dcc31e82d30cca199c3319089210a489405b8d030ade082c7408029088e0c14060858d0baa130c5f1929a8183164c28f817b0082183c5e140b7894e03141b98665210a48942ac80b10c7a046c331866705a20b4c06a86450d6602dc22387f70052005c09580c11dc904ae058811b1d0207ec183816d25622852060d0251d0d02de84480b10ab215046c7862b036a0cd41058eef0dd6030405b85d525a102de0a985590d6615042c98e3b02f602da060c04f0bfe170a05bc0b1251215642a080c1075a0e4462085b902da190c7988ecb1bfe28dc73c40b1a512156435985410256066c05b8207040207d443182090f3e036c2fc86af0c7a0b1c1668665210a46c47408027002600a405884470386164c6f48435074e030221ac2471332002c55442d58c16435c37e41c3816e15641008541025607d43cf86b32512218c357820901b618f42fc8665210a3a040148447002646c432d82c7138e081c23f858d0986118c66e851100fa3bea05bc6b301ae031c06c819b0ab204ac2a08207040210d43cf80b709360dd42c9866512ca31ec0068ee10c65066e2ac812b0d66150419791bb05aa080425a85090a6e136406b8441094e066c35780270026070c1b28c4d0e0e0a8226cc5410ab21acc10092890a120cbc26c81030cb6218c356450982561504284879289b315042ac86b302560b5425a8537088e00a474044b58cca136474686ac85ab0cbc2ac86b30a82421429d82d50cbe135c80884a70e8e111a22fc4b50bea0e643b7845e8dc7480c37186ae8ebf3b443e64747865e040a399d0db11c912a62548bf089c313848d6470380460044949823e8b7f24542df429185221c22377ca491416299c62b8daa8d83246c54746998f5223d2340cf3d1e41195e3498661063d043e01281fb021d18e610481f51d8e3cac06d414da1c61f5c0a64633914e3612091c12302422bc21c5c6b50ce218d476381250ce60e2a2f3cea7001d173e967800e8b9b19c45fe45b38b2e49e411d823d23de110c016459591c2445a2aac62b0ce200940878c590235100e312855503bd0e2e2ca86251dfe18cc8a88837219e494c201838a8b3f25743ed8c4489b7))) (q (q (ReplayFast.packedGroup 6 0x9f43ba81ad0376037411c817b09560936126884684731da404680871176002c2a1823883771ad413e8775065e0214464886b06861c14134855d23fe06ec32b41ad904a0c0446688590ce2209418080e904fa1eac3ba8769011a021c0d680250956316400f82399186475c44641ad8f561c440448087047206b43fc42398f56093439c8ef1047109363888089010e12d20ebc1d7010e022c14540e9904a0c043d5872d010e022c07488c910860a2c117800f1142022445d8711104a021c504886d23c209343fc40e98112209418087ab0e22021c0748841097a003c417883923c220c43f5824d107912f63d58739045e075e179882e81d3209418087ab0e5a021c045828b045e12f426c8627087a150c40e88070bce19c4194824d1b82075c07b92570ada03a226cc72d0116021c145822f104a0c043b4800d001e222c8ec8201117d13566bc920c897b209445c86250b2e3c3c2e185cf112e0e4c43f850f070912d63f791e110d112ae338802518b2219c8ec8a1e821f21244128089010e022c25588330ee621e402c87130e5e0a2c432822f001e3c3c7128873024e47843ec87f1021e21da255c825023602142558879096a21942f980a110ed12d600f88648957209408d806310ca04c443b43e590ce028444543bb81161cb48f1434ba40a09a4177832306961d7a13bc62904d20f920a3c301028e12ac06783bb096a2abc13b8ab0896b033c4b58063060212d45b08131174112d64b58063060209dc5b18131174d12ae1808147145d123e2d28438828f17f40a34277a51a13e48f9414792d6018c18083bb04ee02f480b8e15073a08bc52f86790f661e3c24784ab028e274a255c131031230da247c0bd073a286a086c10d04c6028c2b187fe84ef033c50c848f019e1ca433e87b50ea60eec4f281ab92d6018c0d5818984d218a41968277184e062459082d701de02a417786c90ebe0cdc55b448f819e25ac031830107762b0c24781311831123e0678b6e87772cac2fe8e1f0776123c0678b18891f12ec59143bb9c3e282405e83930cfa018c3d886cb0602123c1dd8b0109762c0a1ddce1f0cfa0eec3da448f83fe42343e08af288ff338466b865119d5118e2a1879288a7024c04a80cb019a485a133c01104cd08c632482310645111e87e82aa880b3fd473a84531ff10916015824484cf008c8f38404848b18a42d18266844318a4122822104cf099c1ef4435805a208c8b844058d1a091459043df8c3a467431043dd8d061a1474543cd85e628221d9ccd90d2508460ee8210874b26048d743918436460a1c5c4270a2d0dce84c871705450dbe09b90ed204231ea091c8d50246265c093898a85d70bac85283ee869b0d4c497433b9abe202219ac70721d90c761978377051a248218cd2e50e2e0dda188c7e114550bee2f5893b040e046a173c5890b990b862fe85f70f96050462e41f783ee25642fe8a9285ab064448092b30bbe189c3248ddf0c390ae61998102846b12dc54440598e761eb417980590cf1052e11a817b02950a8615088ed11f613e447742a191fa097c47a82a111d623b441f920d11e21e2c00589d311e50a8647e88e711ca097c47a88f111f2097431188e313b623da132c5491a05097e12f88fd001623c212fc8fb14d6097c007822f11f63c94472425f91fa239447d88f311da3c1c46880250b160c34535852305c623a47b5417b8d6a05ea050d1e7014109360ff8554848f0ccc26d410b8a96042a107c40525d9073e02f81ce84172fe427e41ff8676083a0f0c5430979075e31b926c83a7185497941c39c8a3b520dac41b19b506c613291008353240c286419b87aa14120c5c7510e123bfa0c1c707033906062cb91e724f2007c23285f323dd027e04f83de82f70cbc1a18988829700942f9413d8bee04ce33c87ab0f621cb4365812ba00a13541d940f78c6a19cc1b3838a81e7189c84580f112c1037633892f4816326445e58722814316cc11c406f85b228e2032c7450bcd002e2ac86b300ca0494058811b014203dc06e8065190219042ac86b3024a480c3b68f2b01624a24095908503c2036c07c8be50fbe229c099806f12ca0cd41248027002624c4123800b155501be058928900ca32042ac86b324063cac32080a1210a07840378be501b603cc2a0853701ee0c6406e8311060e336492d85dc826703dc94480651902156435992031e5602845f288a7016203742a0813313264b5a095c12b0d661504050865f25ae019433980b114c504ae09580f701ba019464086410ab21acc9018f2b01624a242a081331ece036c07c8be5072104ce2ac86b300ca04945ca412b81620c34032817d0ed90286032876d0b1a04ac94480651e56320432085590d66480c09287c903c2036c07c80b101ee046c91180dd0eda15c45f287df01e6229c18386330a4a3a546e88e851d123a5c1ea883b05020282095c0651e56156435981250f92480c33980f7016207848b183112512320408d92230fea0c6406e8f3317ca229c4c940dd81ba04dc07bc53300c9037603281750ed90306657806d9b460f746c94065a5121564359854100ca01b40ff81b1210a14ec332837306ea0e92036c5410ab2019488880b10d6601b451a8b290cca2592036c0650a821564888804725121acc7b380c10cca198c29b9085211201b42c990e510aa0d2435786451da2) (ReplayFast.packedGroup 6 0x4be433886b30c5a47a421d823d047608bc19592e123de296c86d418994fa074453d828b1402062450e80630bfa19e49658393202e08bc3da87530f621b2c3d58795148606ac5d092a3174d06265db8b8918d61d4463485f721b63854117823703120032145ca1d0686482c0428a78846b199c5aa81cd0ce60d0c35a86470d5e373c3fe409f8d6a2c3a042c343010a1d4404f41d183a229ea105c59703be2b5438741d1846a280402082e308720a2c2f780d31e1e39bc10589bf060a0e9c7f390e703a10a2e86d822f0b9e29e211aca01008229f41458a7b052e08d486d822f0b9e289211aca7b052e0ca411a8d8f0e8a006a11ac34314f60a5c35a82950b16131c16b8a73046a293a14bc0d30bee03dc53b429594e625b47838a5c851729ec53a89eb25210a0e09490d905f10a0622c844484c31d2466f424d849a0a0c1428d40849b34241408d0a84731d2466c41e183b2224a0d4c95f21d906860fb81a11f6206a20ebc447260507460e8892b1edd07463268418839734b47b682b11eda385c07282db220a01da0ddc70308dd02e630587e30c1d021e00580b9000e021c0d6ca0b14de2a144bb8a67032f04a490e8def0f01021e04386b50cb619942638545184a0b7408188850ac21b8a003c00b00f6196c05c8463003608bc032800706121ad40d681239e4a2822003c0b90cb6118c00d822f000e0c0403283090d6a19cc333860b09fa379408492d91f86248446381970a5a098402486af0c8e22b4449817d06a62632084cf2515f5001e32d80b908c6006c03283090d6a19cc33386650d260374081829f052a0a6486b860b0e0e13f417d8921098e04240be8e81000d02e605c800b00ca0c2435a86730cb619940dd80d305f619e43d886cb0396006c0f081230c16074472d81d70caa12c425c804102f205f421741d78016196c35a80b900ca0c240dd82fb0396006c091867301a6182c0e88e5b0cf21ecc3c7863125e21aba0e8c17d1e59072e0dd822f01a619e43d58739079906ee35a865b0d86006c120865b0d6a06b612981ad0d5d02e600580650d6a19cc32d8a9301722a520d6c62510c214ac34940b98d860c2450589f513b62a3431292e312ee3b8405c8ea301c632cc0bb8cc88247150c39040e3911e282a032c06500261ad41bb80f90cb6199c07180dd0d260b9416089210c4a2892071c68d01f20b5c331866701c60b946b682c112422892071c545001619cc33180e30bde45641178ea30246062e7928a0681c715142a1800b1d46038c11781230cfa1eac3d887390d960bcc501865913f9048e5428a0b14de25dc53381290359038e0058ea30cc6456494d89351ae90196032801300161ad433983190c16435c8cf914302d63a8c7dc4065942a0c0450840138d6a19cc18c8065040e450c00990d70c16467c50a830116b5004e53d86b500ca24c41bb8673010e07d41039143040203e418c801b247a4934009812305ce17340718f730afa3b8c17d412381f219cc33182e52236409416386e908920f4c35782fb209a160436240e38402081c17384fb026e048c74c40658ce629ec18080e3140629fc0328a8081d308bc2f340658bee019454140e3837619cc35a8319031629ec180854f0d5e0ddc07c80870cb6038c0fc81f10dda3b4434985eb01a603a430581d702d63ee2074c6b50a9e1abc04381f1110a129c38d81f902a6199c074831d051a0a5c0cf81cf1f7205ac0e541cf8b7211f20e5d19f0395038e3398d2d14f60c048a181d701c6034c7878e6f0b060a341d38c4281c719cc33186790f661e3c545860f021e0a3414b85b90a46450c13e85191db615e47cd8e611f223d6c0e8848d235e038c0e786dc83af435c305919f16b506ee35a818b06ee153c35782c717ed062e0c58a7a835b40c417c418b94e63e7452e410f8fc6003a074c6730cc603748ac860f0fc61532046c6b51d8e128c06d408b8d6a1aac5ed860e810f483c4044013833e06740098230810b0d0c19886b50e0a09a47728bd101460c8c0f18ed080b302143d5810f104a201c33c85ef0bfa17dc410859d00b21dd40438f0f0b7e062c415408780b2209404287ab0cf217dc41085fd100e043c42087511199016641280e9010a1eac33c85f7104217f43a6810f05b20d6419b8059119a248c0464059904a03a4043808b23c61cbc02c8802811b22fc92e88ae811302843954085821e021404681ad0112221c43481bb0296227a0ddc089011a075c4434089811a06b441281bb011208e406788b88473043c12e8825019e21aa044c0890e22043c0748357010e222442591e110ce04c43f941d7819e20920ddc1ad0376169408783e5111106ee012810f010a052c12641ad902206b441a882f011220f4388810f010e478441881ff0fd506b604383bb01d10236396882501d2021c045844f011a06b40dd800f23c621020ddc7390e5a08bc0eb41ad889e06ec11781ac8377043c0748357104a003c00688b9026221aa0d6c44f0e720bcc087808510a621442d98846811b1da40468810821f20940748357023503a6412810f0602207441280e90cf2180c2fb8821037606b441280d30b3a17bc2df86f10082082c40385af07be235c38441bb904a043c18080e90cf6207433881ad1022201c28583291e22206a0d6c8250c4a1e9a046c08d010e1172074c7ab0ed2043c412830101d2)) (q (ReplayFast.packedGroup 6 0x19c400386b5001e013c09a86250b2e31e418b845920ba06dc156407d805619c4003807c826b013c0038b8a80fb31ec13581932549013e35a802b009e01f400e84f1068626b400384c720e20b9203ec0a7009e00ac35a83430d5626b43388329000e074c0c386250a9a4b22027c02b0d6a0d0c11b89ad241e0ca400382010abe2ae2015c0a700fa003c0ec86730cce001c1008209040e013c09a868f0c4a16dc2dd80d305f600ac225814f026e49341ea85710d6a457c2c68581085222b4357834306c6493c12492ad10b5053e80981370a4a317c3e88eb6805700ac0148275171504d60ec820703ea053c053807d001e080410486730cc6001c63d916502460c242c1860f0b7e3b7c70b81351d3a055412f407d814e076433986630d6a162c49881f50412081c1b6814f064e0eb41d3813700fa1494198c94b05410c9e31585bd0b86013c616860e83b30c9c053811f0ce6001c2f38bb9100a0ce40538673023e179c63d81d902a2001c1938bb9100a1a8c37c833104a644848aa836d06e507660538673023e001c2f383271772201435186f90662442419c825303b20db492683738a461e5c5358efa86d717bc56a858286731a8c053806504a60c22198c327014e162c007811f000e2ee481282ac864f029c08f86250cce001c4388ef9137e089e09183cc830717bc73785bf0e12310a08fc00714f1029e05381ed023e001c1808c6a823f060c0538331000e1ad408f854b22ae189c80e865b115607f4106c6b51da2089c48c411f851e060c00386b5023e2c3c0038183023e029c10682fb01a60c0435a865b0cfa40843d9878f18ca274c60a424586e2019211bc6ad095a1aaa106c0a703f20c2405381fd0c520cc435a837705ba08dc00d8b210a96083406d411f8686047a106c0c705723b4432d865d0d521294244419d848a10fc01641838402029e00380a702470f540c440a7800e1ad40208611014e048c197811f06861574193866710e2060c72582350a42035c77e851b033a25241064183823e001c0538123065e1ad41a1855d064e199c438800d2336060a193c6b510521de211bc32f06ca0dc493d80651659048e091811f0602001c147850718d5048e0038301166e029c02085fb060208dc09190da846f0c0453f412397aa0daa045c88505be022a08fc301000e2e22053c0070602029c1a18b88822f0ce41c740a78d6a19cc18080070d5618d4635408b8abe2292003c08b022e001c0058301014e36e4084c00d045e0422053c08b00160c04003811f02460cbc2b185610d6a150c3178afb2502381c6dc88851e4a08bc8a082ab014e22045a741238116045c003800b06022bec6dc867b0f561ce4792836b0dca298208bc08b02461514198811f0ac615840fe81170d6a18a49408e071da222043554117823e045c045828e822f151419885630ac2002c35a811722ae18f437f890c823f08dc08f81fd064e4aa435a8881114a1abc3328c251da10c9e22085c1257d047e35a8007046e0dcc3568347023e0034117808b064d0dce11b808b0cca47f40068007045e0c9e005830105ef36e408442378116048e1808b91000f0d0c193832907360c24045832906860c9c00389ad0ac61ad4355839b040605f40468ed121ae182c17d8dbc8117002c04585210732003c20c81230c5a02841dd82f70805048e20c86b506860ca404583730016148409182370bde181c003840304a61aaa091c08b0732003c11784f30c4a048a11bc00b0116148420c83430732003c3388c7b077608dc4d783e488330e64007822f05ee436c4fc42f78732003c04584f30bde39bc2dd82f687771ad433984a31d8e4aac30387a31d850e6e00389168733002c04585210ce21ad42a1858b0c560e9c9648e6f0b2a0f7a045c6710d6a0e641f5839b0bde0eec045860707ca0f7a201c67107ca1ad41f583de87cb1ad419483432592001c35586ad178a14b4550408b87760e6c35a867107320fac1b983e506520d0c19380070d5a158c101808a87cb17bc1efc2fb16f642a47e343bb87360eec00785cf0c46183a1e6ce110c1e19cc3e343bb873617bc005822f0776436c5018815073616e42ca89fc877717bc86d8e1e8737002c03d8dbd07320bde0698f0f045e39bc02b83930d6a19c41f5819907360ca41a1853102f6001c17b439b940e25cc6ec8b78873318ac312800f01a60bec2db8dbc86e7002c2918373001629aa1b9c3091ae90cfe19f85cb0b923d1a0dac62d036a0114489435d8c5a165c8f7826922fe1df4908414b8b2e052a1acc32d06b90d4e31a86730d62248c2a786cf14bd0c66336856485f3453437a85c485cf16fc384414b865619c413491c724f2052c799893c85b3151c2e64081810239c42e142d7847a37ac00742c18482003214fc51514bd016602c875684ab016412a429d80b23f2214cc0590d750a5e02c86f2847308e46b94295895a1a9c93f406f80de27da08bc1170d850a2e37c83728507166c9318c4c846f0ca4413831e83a30e641cd41ab98662f3c4e7418994fa074453d81890356280411b8025052908de50081ab001e08bc17987410f6a0a1c33d41ab8516280435981ab0082099411b829d045e2e2c14185ef0bee100c53b4283933a0a0c5b942378d6619c42e7810f001e19ac331859925d2275c68f41ab8d6618b433891e9087608ec08d87510302) (ReplayFast.packedGroup 6 0x1ec439686cb00bf436c0958a9a809b0004015800b0ce6299c003811b009a179c117805f21b62bda02fc5f7144500ae0158a66809f152415c402b8002002c6198007009e19ec3d5802b0236000435986730cb6018c02c854905720104300805f2436074405e405f8f362b32027c00702360004359865b009e018c2a482b900b22ad402081bf0a050166000800b0245013e000800b186500ae0678a60800300ac000811b028e016402f8065009e30ca032cea30056016402f867b028e30144008a5e80bf00ac0328ea300be3314007405f8056000408d8ea300b2297c027805e80fb17bc2fb860315aa2f4a02fc05f0cf501964ff80598056051c75180590cf61ecc3c7808700ca280c4e98b1a80cb00ac0a380870ce63a8c33d87ab0e7201640448c75143e17dc03e8ff300c902260158147010e3a8c33d8059100219ec3d5873900fa30547f98b6a810f3a8c01580010cf61ec436587ab00b2046c3338087140627f490683931cde196422889f90112277a043c0590056003c117811480fb3bc400640598056000408d804f028e19cc02c8c690bee0196751818907aa14848178dbc80b33a8c015867b0f561dec90c80590056000408d804f1d4639bc33b805f8f661e3c75f818880b300ac000811b009e3a8c501867b0f561dec26f839300b239bc116802b0002046c31386730cc6196c33391e703be183c50f896f25661cf427f86950c2501660a38c64809b198c333804c809f198c3328e530d4247f2015c02b141501367e186a3118900ae5428a6714de29ec5138ff3032e25da009c013000e2a52013ca510081004e009802b0406001c01388fa805719cc35a86350d560d8c1af8343245e04942ce8ec701622902013c0130ce61ad431a86ab06c60d7c1a1922f165a049476383c70c72001c01381fd15fa00ac0268c128057054c8a18b830df600ac5ae402782a619cc35a86350d560d0c9178125000e29047348026805700ac5a6404d96a630740ae89ba8057050425b8cf8804f149c2658bc90f1a3eba009c0070026009c01590d7009e09f400980270056435c02f8343249e4b9402c800715261ad41ab8d7b0e8e282c52b8a8d1b9208bc9308097038a03b4234804d08be25dc74e81210395017e02c80070d6a0ddc6bd804f048a1d1c1338b2c80b3001c197804f84821a02015c0130c15009e009860b06da0d8c35a80270d561abc184808702f205f482683f905d60102013c36d06c60c240f8820306763b42009c013004e132c2cb8625000e2a4c5e4860f0de216f446590a50056094c02781ed03fa2b6a027c0070a5100ae19f8350804f009c0fe82030026001c453813f0a4604dc6734027a3ce001c35a80270c7618f456d82531102291c108919b0d5a0c2433280650d2214e45c640278026009c43091e70c4a1ad419780dd02f622cc4c886a90d5e01f44408441087e15340e28787130e0aaa013c0070026189433886b5004e0fac0d6402790c220142cb86250ce21ad40e689910d5e375c1a3881306c642445dc80270456170c1a781510a9a24d40e081f90661004e005812303ea082456d88610b2e18943c14007823e00ac05380dd000210ec11e86b504ca0b64197862d000e479c0bd81f50412081c2808013033e0c2409b914300ca04640ce88808027029c8f38001005605ec2cb82d9065e18b433880070d6a02e4045828120ea218416688630bf2082410840018002004c053802b065e18b407b822f009e06d402282f90555013e00980a7005608bc00780ad089e027c316832f164201ec000804f0d6a19c42d283d5041e043c52983a70cd222c4211840f044a08a407f894522820b745e283611a5a3e847cd805f06f6010c02c40f781ee045603d8f2481ef004c0038af6813f00ac05380071d8a179a000c09f06ca027c00980a700560374197862d0002003c8a082ab08ee0a0a05cc63b087e397c2444001814e00ac11d832f0c5a163c04f8347068a013c00980dd0d6a0d8c00081c503fa154488c8375022a09ea000c04f000e004c04f802b014e08f411d832f0c5a0d1c1a280dd00023134153890f08ee1f7c23984a90246148448340018172013c04f83630056029c11e832f0c5a163c1a383450ce2165c000906b21a21f7c053802b009e1ad400380131c86027c1a386711d8a391c2b38e6b06d2148c3854001814e165c1a2802b0c5a1ad4101825300021aa205cc09f014e00ac197862d0b1e0d1c17d80a70b2e013c01580dd000e153409f82030419027e04f804f8056004c027807d865e493c122404f814e00ac331867300fa0cbc06e862d000e013c15380b90c1e427c23b84cb18860bec07b86a304e503de35a84c70a0102e60038122809f029c01586630ce601f4009862d000e073485a8227014e00ac31680130cc619cc03e8007039a42d419783390c3608ec06e909f08ca119c2a680a700561e1c06e4013814e1ad401580dd065e09f40038343241e021406982fb009e199c3318673046a004c5aa88711dfa146c1848ef902a601f41468293098e05e40be81cf1cea101460d8e3c80fb003c05c9158809f0d0c04f402b814e013c2c5807d0056034c1ef402b80fa029c027858b005619c400386b506520d0c4d6818703a61aaa03ec07d009e029c2c58507068600ac04fc007013d01f6053807d01ee179a03ec0a70b2e01f2027c02b014e)))) (q (q (q (ReplayFast.packedGroup 6 0x401494340998c4a165c2f3860f05cd0166000805900be18d477f8861025a1894303819880b3017c04c80070056013404f804100b219ec3d587390146018c51686e51355028e015804d00c6026404f804100b219ec3da87530f561ce4051835b066e0d4c23a855a8133001c0158063009a027c020805914062c9c58391dd01323e72051c02b00c6013404f804100b21d4457d86030cfa1eac39c82f3045e003431181aa813f00ac026809f00be018c6dc82c10ea2042204fc05f07aa188c0c4404985da1e22015c04d00560124196805f000e000421c82e30ce2479c04f8e1104de028c6e680a50322063405382d504e20c6c38482fc814f152c312810b075a02ac257843703863902052c05f0c7e001c21c809f065a02941ee8486814b001c21c805f0c4a165c8b5810f0799028e02f80070056012421c91e7065a003c8128c7b014615140ca90811d1600b2051c0070056012421c805f0002027c70881b10246183a04fc62523ce165c338832d03be1bc42df821f137e31ec3848c7d064a3ccc31d82d50e1d0126196805f034a001c13e8629003e04c41348751012239fc15492710c1605141828895175a13f43838f5d1cc634b415b821922f6385c024822105aa10d2048c32d011e028c054834b032206343af402b814a0ccc05880ad00be18a401580b508b615142008091009a051c00380b10002029c22180dd233203a4076822f0552027c05180a907723b441db802d184a422496d82c3212a3c02076c14705ed03a6314845b0d62187463e8669048e309491c40dd8c2e098c8d286b0814f017c31485450802001c29d85ab031e19a48b1861b1da22bec0538f24816b01340a380b10a9e36e433d87b30f1e15d450f40a7845e0bfa052c0b1014d02460268147016200ac02f80010c4e10f431181131b7219ec3d9878f016a153c2b080a50122186c30f86690cd6197404986a501560ea42698e2e812315842b1863d01b61ef4048926e814b051c6dc843d0c4e02940798e2f072612c42628573008211b452f83b118a502d621e86270a8a100476c85b10c7a3b44052885f1c5d02c6015804d00be00042cb8625016202d421e862318f23a9a05ac02b00be165c3128001009a02c40078c790882001c8f386710a8a31ec06e801520ba08742978535100a18f405a884d21d902d605a86851575037663d823f05e219bc297853507ba2aea058c05f23ce165c338854506660eac01282d7001e08ec2bb87010d360bc4402886120962d04271402b816200ac012804d00f6003c1178f2515ed02c60268147171102b602681471b7100ae0038439009a0a1c02f802b0bde3c3c08b822f031500ae015804d143d00ae33e87b10d96001c0158a2d03122ffc563402b80be18942cb80ad0056170c1c983848057001c02f822f24a6436c77f802a815b017c000863d015a02c406e880504da06da06ec00700be18f40568439016303643148fdf04c622cc72788bd1c5216a2056c0c5009a036409184d2813f0ccc152810d24c10166287829e809b000402c804d013e1acc2a4805f0572001c08e8d0303f60c2c40f409f8d66152402f82b9000e047468181fb061607dc72382e119e502262a481fb253d013602c800b000e00040c480890cf21eac04f80ad009a02c49608adc8163001c00586790d662cac42b8bb6815b1acc00580ac813f001c00580890cf21acc04f404d8016017c02680070cf22a9c00586b310ae28c2026c6710c4a0132056c9551609029e003843880b30164359800b000e00040c486030cf21eac39c80a70a1e02b442b8a9d045a25fa056c5a11609029e00581890c0601643598007013f00045168857158d022600586030311021e26f8a2c8103151c1da84c312d1016602c800700be047486b806300162cdc031800b0355016602c800700be04742f3822f21b6002c500405980be18a40008597000e1acc08e85e723ce19c400585ef06d60d7405c828112c6040c2be8a348057016458240018002002c0158a0080b32ce409e8a9c805700ac043808100b219cc33185e706d61d12015c0010102016400580cf189e196c000800b0d6600ac04380590102033c27c8ded17124acc4e7408180b200ac000800b0102143c0c4408180b2021c00086b30cb602040278cc5001902060408059005600040058f250cf61eac3bd8089182a2a440c440898bfa08cc25d8abe81030164000802b0016048c007822f1af23c9202cc0010016020404380890c4a19cc01586b30cc6016430781df0de216fc1c98c43045e1c2413282f30e7e1dfc272812912ed020604480870002198c6c78081074e1f8c8ad8e228103000404480870d6619cc331865b013e23ec29291430c4a3a9c040830906de252a04fc0010112363c043862523ce19cc3318ea70c1e16fc14892330c7a07cc10283f6811319cc02c902f08da02241cb83af1b290226537867315260164020846d205e021c01580010a8e189c1e880890a4a027c21c82070001027e02c802b0ce62a4c020902f08da29bc0008547010e189c1e880890a4a196c71b83bd25fa04a475681771f49022627b889a810f2a5402fc007023500ae0158a66809b0cb43f3402b8056017c007822f000e046c312804d000228b400586630306019202fc04d000e00ac516811b0ce6198c03e86790f561ec439686cb01d2017a032c6790f56) (ReplayFast.packedGroup 6 0x54c22381050372324a023c0412366023c338849d09fa419a01fc671070611841db402380ae0044338868b0d0e090427e91c3076e11c4223401180b2008c33886110046004401f8251195d004601f80230cba196c008807b0ee232bc00b9034802301ac01f8011004619c432d92550c1a368c6578045229a011c38d84a1232643bc884808b205901ae01f8023008219c4035860d08da32bc07a86f5008a453403f8d93002e0f3c6d1804707b236ec0bf8d7a80d701ec035407d851e3cf2035c03f004619c432e865b0bca1fb403584cd195d01ae07a807f002e25f201fc03f004601ac8d98041218602e4052806d8b1a1482035c023007e416c344868700d601f41e5406b80f6008c01f905b00d6010433883af014e0fbc0a985210ae213346d68db5057e364a033c6111b6900fe01191b300d6019c01180410ce201b41d7844f010e368c5a283e708e236ec665803f0a49021e3388023075e113c033804107f60ff41f48d9d1b3614942388153022232fa036c06b010e01b2033c67104fa090403340b987fa0fcc6c940a7804601042888525014b36341fa8dba813300dc01a8d12811f0304043c0871cf6328a043c3db07d2328203ec89108f5019e033807b804646ca033c27d00b219c4032cd25013201ea02cc023009719c4266404780821a2433886871b6a32bc1eb8d93075e25244a0804b1089008e02380118022024c011808f18fe49ca023c65b0cfe011c3bb80d9058a0c44330868b00ce1ddc18f80591731011e023837100fa020c0328c9a8107059c207842302e233cc6b58d7309da08e2032c04703f20d941b8815307aa1a2433886610d1619fc34380651a1a46d41208707063a16d465d827d1d020ecc3d281a71a010196023820706e2054c03e83d50d121a2c33f86871d4635cc49a840d083a05d40b58d691ad635bc1d98cf306f6122c0738101053a37cc9328d2c808f011c041837100c9020e07c838c808f01f4041804701f20f541868899225235fc0438d73081a10746b58d6f01ce0af48748d2c810f0a84344868b0cfe1a1c0ac815b19e605841d9408386e20292023c6890d161a1c83c90330106103c2108047229e071c2428ce31de6021c0538371123a35ca053c30d132a30ec8d58d72810f19c4345868711f61a6400d8067055101f603e90f9010e01f407c8d7b01a6019407480a584022474898408780fa021c877837103da0192043c07d01f219c40528f3d010e036c17488fb0d1219c432e865b0d1619fc34383711af6435c90f8a670792049c2f483b3227e1c62052c07d11f603e434486710d1619fc343808705d20dc46bd8d0d243e299c38380a481470c24686407d81ba031403e80ef014e19c432e865b0d161a1c44a80a30e3202d62f490d6814f031c061867105be029c79e8c8480fb197434380fd19de0b9405a868701fa01f4338865b21ae2f1c07b40b581fa01f406280dd02a6197432d867f0d0e01ec07980d701a202d410380b1041a02e2079c07b0cba1a1c6778661110a040c0e483570cb619fc44091670d5a361c12b81e303ce03ca07ec07d018a196c5968c8281ef07c4442407d818a01f4074c65d0d0e03da062c0c50cba1a1c0748207023603de67782e881d300ac3388147151d031633880dd018a031c07a80fd040a10b421484f30726051c33d87ab0ef60e8c530867107e2139c5998129109a273206ec65d0d0e037467780e921de255c07c80da81d303dc32e868701ba19c407490d7033235b432e868719de198416f81038d9a2e6207bc0e90ce200ac33a40e986e235ea06ec0dd05f6034c6bd817d1b75037606e80e90cb612a464140e981ba03e407482dd03e2036a079ccff1a0a34f487882bb067903a6338865d0cb6442488d82e500f60c5486b40dd82a60f54338868712ae01f407a80fd01de081406e8ee70712113c933839307021094074827d195e33dc66540e98ce2109490f8a6704fa2b04751874281bb1a2434384810ce2109413e80dd243e299c52b80e91952369c661845515821e92076c39d0b5903a625b8a8481bb32bc6da8dad2036332a03ec95721de196c33f80db058a01f2068c65d0d0e2cd205ac65d0cb6198432f844117cd02c63388966815b1d9c14b40ab8386006a053c67124f6221412040658d1219c4345867f0d0e04dc03240a5a1da049c1d940a3860a19c41208d0d013f3cf404cc02b0d81021e32e865b0cfe1a1c1628cef00fb0b1c3558c8280b31974343805880f719c44854065816e0eca02cccef02350136070828505b500ae02f805900ca298402c804d00ca01ec015909d12e101ee02c8a0500cb00ac0314059809a016403285e7045e01ec79289f880cb0194138802b000e479c00082ed029601342cb805901a249dc006822f060a01f46be807b031501f62f7809e80cb01340038597000218948f3867100b20264402917f0c76028c37885bf0b7a399c11783930302208c38082ad04160a2433d87ab0ef6021c26f807d00c9028e2f78099100a18948f385970ce200ac02680070626043c04f82d70be616cc195854d0d261a7411880c321de2fb204fc007045e436c051409980b209a404c826904b618948f385970ce200041ea809f0b7e26bc17787010311027e2cb810f045e001c02685ef013e3c94051c9fb0266277a04fc597021e08bc2f786790f561cb486d8a0313f6)) (q (ReplayFast.packedGroup 6 0x42dc24a8dad1b86023604a83c6811700ec8d9918b1af5022601d80030ce230ac692403b800a171c0018011011600ec1ea80891a1632546928d151a223474072805b08260acc0218d1306f6023469080710da21d7485c90b70d7a0f0468c84ed092e33b469385d91a0e380c7518d090986185c3f440718022342c072807102a6028a046c1d5092a02b481c4089811200ec6578413194200140458ca30022326404c83d50b8e023464b90c10e4a1d9c81c86bd016232b2046cca30cb619fc2ec86ab011a32b42748a70811b1614751408980760f5404580050b8e004401a808d1ab2368c6c180e5056601cc36890b9218234c42ec8da50e4e02246a28da101260b241e3408d806a0014045803b01320f542e380110cba196c05284131aca361c2f487ed01ca0acc1688073011a03ec3688dc30eba264485b8dac814b00d4002808b007602641ea85c7002210ac0528d811aae0acc07280730da21d7485c808d1b22430469785d91b2e0f14058c58511bd02360ea808c814b0dec05280a7806a0f542e3801100ea1b443ae90b90782018424b8d2b0bb2359a03ac3d5002201cc03a807f02a6056c89f8cd6814b0dec01a83d50b8e196c33f80e500e61b443ae90b920720f0c46f8061014a17643558947153102962c28d3a81330f542e380111b7632ac6b08d9d082600d40728d8d00e60dec368875d21720f0424b8dbf0bb234dc030c215017500ee04580030ce2010404c803b0c2236ea01dc04100060044338809d1932327c65182b300c20f6465083af08c211c42278ca7191a124401d80e1050a1ebc0ea903b1959027602080110ce21a2c34383f307ce36246ac83af08e2113c1558cbf050a04440a9819a8133325468a83e71a39022e001808b0ce21024308408b995e36ec0118c5b1d46349401a80111aca03941ea80730dae1d6436986df0d121a2c33f86870ae2130c0458099034613740ad851d001a069489c8bbf199606cc68240998b0a05846e184eb19fd022e344868b0cfe1a1c3a481a3016634940088d650ce21a2c34382ab19960a143e78ad71589008e24e804122de02e2002c0030022008c002806b195e35946928d871b860394159803503aa022c26180410b1a36ec04680b90ad2368a045c0050b1a008c001867f0cb61ab4002806b1b86361c0ea8caf1a4a00d40088d65056603943448dbb011a368c24e8569099e02e4045834d011f1c9c6a7408d87ce125412a407b8022039403f8d59016613a43a48cd6800b19fc32d80230d5a000c00284cb17ea0f54325806b0115001633f865b00461ab400180110ce21a2c343807b055603c423883b9000a023402084d30c121274060408d8cfe196c01186ad0536000c33883d50c16022e0088caf1aca34946c38dc31b8a039401a82b30113075424c8254810312fc3e7407f8022039406f8cb880f7008c00186710c1619fc32d86ad0ce21b04692402380061a24338865d0cb61a2c33f8687093e008c0498095017e03240658621178a15ac0408089001a233a011c49f00060044011804300d6364c6578d651a4a039407d903b078e161426883d5089e01cc36886d30eaa1b7c38a87cf19960ee46d6837d073e01ec20382431b4501ee00886890d1619fc3438dbb09ba068c0de913f173a05cc1bb406b8ce2182a021c0991942010c64a40238ce2008c20986088047000c0088caf1aca3494072803520760f1c2c283d517ea01cc22784710da6332c36f87ce8007008c0014059914641ca002c65d0d0e23fc30d40038116001400180210bde3224338865d0cb61a1c86b85e5060a03ec0f8898f17b6034c6414005800617bc32e865b000a01ec00180478ce2435a004c5c721ad00160028003008e32240088671080e32ac6b08d8d01ca470436c87370012339489581a91a6e09f415884b305b5002633880b7029a33ec0aa82a0800b3224002800900b2323c0ab9143192101663388334801319c419a800502b605648a18cce800b19c447d80051299000e0238c89045e1a24345867f0d0e000c2048407195e36ec00481a302e643b40838cff02b21ccc47d40098ce209040048047000610242038c890ce2016427e915e80b31a2c00886870b1e10242038dbb0e92316c6578d6501ca127402c812f034a05a467f84eb01f6370c2c2887503ba4134046913a80b304040b48cfe8013011c0018409080e36ec657815b18b613741178671127e405c47d4003808e0f5464480110d121a2c33f868700b201ac2158d651b26368c01b837b0012068c0018cff011601fc369901881170044338868b0d0e086c84c80879222090203fc0111aca03946d18d3d057a37140f08d4f10fa03fc0a44009802235940728671225605dc0d481371a7a43b413e81a5203203fc369887d0dbe353c04e82931995000e6d1807f00061be469e400382aa00446b280e517d61b440048dc30dee040400181431b8a45f46c3407f8cba196c03dc7ed226a17a2035cc890ce2182c1848671048249ec64480110d161a1c035821b21322442035c0fb0022197432d86610d161a1c32f85ed09420c1410381f117b6224c2b682a707722f9c0584059808e0f54644867119463284657837b083a1c1c3058cab0b8e0164648806b191e1d24274876b195901ae338816306690166338870704820044345868709da1d241e18c8f0ec60cd48e485b520c6) (ReplayFast.packedGroup 6 0x130c0fd800c802f00f41ea80030012010c072800500e61b4485c80291a3a005c6d480210062193c6df86450e4e3522018c6e70c9e36fa010c0030052347400286711a6e435c2e390c0802f000c0148d1d000a00246c685a7007a0f5402180e500e61b4c38a85ef0856127401086710cba1a1c218910b06fa331c1d080f1089e13446b9801701aa1ee418140178042036c0f981f5060d002601e83d50052001400183ff002e011c0048cab007e00c46d4403f8022358468e86710d161a1c1c1846b08c2175401f89c10556331c006805a806300f40148009195600446b080031a3a00d41ff8d9d000a24142e380228013001401e83ff002e011c01080110096014402c800900d60f1c03d8d62801300443458687000600c440682a3000a17bc01e83ff005203ac078867100b201440258017008e008432e865b00da00d400481bd04c2018445a913303c201d426085e3034101d60fd88de80c3127c030406d87fe34540048033037a3342018c05900a2012c0018005007a0ffc03f806b00da345465a8031001101b634380110d160aac338913707aa00d480c86d30dbe002465f8285227206944f1800d1106337a004c67100122412035c003000a00443388d591a1600d400491c480b301440258003000a00f41ff8017008e0f5401480210bde0044338844f098611c413c807f039201646ac8d0b006a47142f884f480b301fc02c8d15196a12440188255120a396415a82b30b8e13a46938d1122fa348202cc03520321b4436987550dbe1f3c1218cbe80a3012c01e83d500060044028844f08c211c468c8d5b01023302028c04b0006001401e83ff002e011c1ea8029004217bc008867100b203c4075846b00a2366468c8d5b076e00d480c83790da21d749138daf0942018202cc04b0006001401e83ff002e011c1ea80590006003434380110d160aac338806b1e7a32d2035c003001a3b8202dc5ef0ce2196c393828511062ba430c8cd480b301fc00881a5007e34646ad8cc1220643cc89c403f8d121a2c02d803e8097000c002803d07fe005c02386890d16012c653846b08c200fc02c805b90aa0152023c5ef0cba196c16885e3008d012e0258005007a00a41ff806d004217bc02d80f101d601863ea84d080b7012c01e83ff1946000c64a801119320f540028671191a01640d291390dc21d8400490b680b332540088c99191a0a14343868b055619c489b89e3001a220c647404b807a0ffc651837f0922000c64a80111932113c2388c8d03d61f3a01ec04b000900a60028671099a000c008868b0d0e101c00b802921320a8a01dcc950b4e3282014c407002e4264203801700760b4425080030d0e00a48c389f7007a16341dc4029807600a400280210cb619fc4d986ac807b00441268cb9196a09fc65b403b880e00142f786710cba196c01d4029880e00142f786710cba196c014803b8bc6435a014c407002e001401082d1078d008e0238004802f00142f786710cba196c05a400580460f5400b841d195e000c20880430022359480c86d10eba03942038da3000a00a42bf8ae50dfe371415e8d3d059e0f1a014c407083a368c2088d9306f60f54344868b0cfe1a1c6e1849507820efc2e384ef19fe07940b281a3005212848b682d300561fec3e9852302de35ea014c1e50b8e196c330867f00b21aa4167922504b20d5200bc017093e196c330865f0cba126c5f386870942186c33f86a918e1005e01180030ce2005c6dd8d1d0812026430540178076008c1ea80050006005c035803d0826010c02d802900c21b441ea901900e90186008875d2172022403090c10e4e34a2044cd071c063422030cd591a56355c1bd806080e300446968d0d2182354a02dc0030046001401d801700d600f4209804300b6088c85f405b859e104c1ea80110d161a1c151805b0da201c434486710d0e076c3ef8f3d015610e202dc0110d161a1c15182cf08260f543ae808900b6350c6a2903906f642dc6a683c11a8e07a424b80950fa60a546a8408987aa345468990b7207234640468d2080b71d7402d83d50022085c0448d591aae0dec35e829909da03fc8598cf081130f5433880e5055e09fc03986d90e6e0b6c1ab82f4807b0f54008803c80d700ec01183d5000a000c0088409007b3594692808f005303ec40740178076008c1ea800500060044344868b0cfe1a1c2e3806b08120ffc62d8d650086039403986d30e2a42241e98dad002e0de401481a309ba0e7c2278455199603c490a81db10160a8a014c0291b5a3ad43db8153034a00f45ef8cca80fb34940088d650ce21a2c34382ab199610e479e828f089e1f3a035c02300d610ac2e3800500221a2432d868b1d46130c4e18c49037601648b6917d147d01ae2e3806a807719c465791bd007501b66518cab0cba196c33086870cbe126c250849f0982186c6568be70bd613a4628403b804632bc2048ca3082632840018c951956004464c80050ce2197432d803b192e3754169818507aa1af485b903911be329c65684c903d2253a01dc0230006325400886710d161a1c01d84c319364264151807d060900ee7518caa8047000c338806d0c2232bc6928dbb00460272002c03b000a32bc20e91b2800b00ec00285c70022197432d808901160f542038411083a17a46d187ed1b263594168837b01ca440c368875d0782))) (q (q (ReplayFast.packedGroup 6 0x143c1168974802f150c0044015802e008406780150056010430080630236144c33e87ab00462cbc8c48ad3001204c45be40238e723df449b8ea9163d008600b87e5028d005e00a8005087200ac5c9802b023604c46364015802a005c18080070b3d005e180889d002a0c040fc800711524a5a00ac3011409004612e80a0801b0c14982400994fa00ac53d4005805619d4002802b006a3892002c0631409000e002800302f20c22002c0030ce200146b78009008200341f683e11ad2311c6b5400d801219c434b4009800a35bc00180091af6103c211841b1ad635cc6b48083001a23ec0af914f197500366b9802b12a500260088d53000a194c6b74005800619c432e865b000a10842058d7b016a000c00284211af610546b4841f1ae601740108d0c800b19c42e84003800a000c00886710012171c00b800d1932350469591b91c0642e4368801507aa124c3088d64802b0044338910300e601dc685802f0066054c383813919ad003600b80090b8e001400180110ce21a2c343800d04821c1c13e8911002a084c01491b9004634d4158824f0e3e42e439a86d105b60d5c01883d50926019a011c01123721a1c345867104822444109801504fa1c1c2e386890cfe194c01b802306ae00e403980770066054c09c8cd3034611fc35f85d719bd00e636886d921721cdc12782db055e34a2011c0370082194c34380110d1619c412089110426005415384fd0e0e171c01886d12172093c6968387004500de33883d50c221d92018c07300ee00cc0a98139132500a600b868700221a2c338800d0482244410982a70012171c00280031952325c3298651049e32bc65887250c22175c3b383d50051008e1ea8d3d0b8e008c6978fb70da21d748b08d310bae194469f40238ce23cbc2358de51a6234cc057911302761d9c66986db17d5005e00b90fb000608748e1805700a600bc338824104fa00240028023006232a46468ca10ca619448d78457195e32c43ad85d7194500c63438689090a19c40188cc31b16338423c83d500d20694071802b006b018c45440318b8e194c32880311b2634bc6cb86bf0bae3622018c5c712f61b44369875d0dbe45848d78ccb199a175c65f40238022357464c8cb91aae07bc4bd40178022321c006c0050012171c00180110ce21a2c3438017004632a464b86530ca243046578cb10e4a184400685d70ece0f541558029994642dc8b091a68047002400280170b8e000c00886710d161a1c8dc80231a6a194c3288d3d1a7e184400685d707aa0aac69891030da21d7488991611a6611ac69740238012005c01a85c7000619c4860871d21721b7c368901907aa124c01b86111b6a01f44bd88911b25005e2e38005000632546838d1b0d7e194c3288d151a4a175c693400d8012171c338861107aa00342f780050006004400b8c991a1634ac8dc91031e7a1b4492390b925a5005e2e38651002e32546838d270d7e175c68a40178ce2027a006c005000600446548d351aba346c8dc90b121810026338860b21ae322a002c003002219c434586870496001430590d704b235946da8009001a34941518f3d13e227bc3288038801b0044338868b0d0e086c04340098ce209f412080111aca349413f8d4e800b00240028003002e00140118037001a00240018031005100de001867107aa18445a240318ce2090401885d900c900c6020867108720d5c12085c70cba196c2f18417006219446938dbf006a3cf401b8da509f22fca01bcf8f13fd00c66db8d9b1a360ad401a90190da21b643ae8737216e01346d3846b198500a63388023001a090400480050b8e000c01b85d9006200a46cd4037968a36ca018c0430b8e19c432e865b0bc618441ea86511b4a00ec6cb40238012001400185db0bc236d43288dc4801b00240028003001a005e6578ca90bb21944658400d80120014001800d1b36368c2ec86511b49003600480050b8e000c008868b0d0e008c2ec8db5168a0104214800d0556349423580352032005c6d640238012171c00186710cba196c2f1861107aa008c01480311b2e00dc01dd1610ece1b6c80c40318ca20022014c011237236dc6c584971be6054c1848d6e804700443458687001a0aac23580231a36369c01a8de72031008e3288d271b5e00d480c8017a24e444a004c011000600146b285db1ab2357400b8cb90012342c0088c99006a000c6ae8d5907c6010407385c70046105c6ab906522c1008e00180111aba32646ac83e30082109c6b0846b1ab60dfc0534017802235946ae80091a1619c43458687012e0aac04f4009802219c4006912f072209046ab802f197209f41d240058022001464c80031aba0fec02085ef0c9a359c2f0842d001205f418440098022354c002c5ef0b8e000c002864f0ca636dc2f08d9b07d201042148009001b015c8974009802246e4338868b0d0e346c01a91c51b4e11ac66182ab050a174c79e40058006194c6544003800600140148009001a32ac01d8016801b00a40028009000600440068d611a16355c010c5a7002f19c445b400d800a00f4004800300860f5433880e500e61b4485c8017001a435c2e38ea3098600845468a6714ae0e7468990c11a5d008600d830500e1003600b803d07aa000c004804301ca001403986d90f0a00a433880230b8e1b9c3278d271b2e169c30284f5129a) (ReplayFast.packedGroup 5 0xfc0038095017e032406580cd00320144011856a800f0cb401f8015000e0034004866d06420c9416587d4801300fc2c38008801b008c196803f0002035c02283190011001e196803f002a0004002801d001a001c0258051009e12b4755400d865a415419283230cd64752003c6b903da2432000c005065a009400e8001008600fc0248015001a007c026804b2112009c04a800700aa1b1c5d8884d0a460e2a013c32d20aa4b7200fc03f00860cb4028804f0d3e3fda006c041008e013a000c005065a009400e8027000210e2003c359005a1a7c0034001800a0cb4012801d2332415431a92ef004e0004891801f001a484c880401f8b5e416a002c02f003e09f419681a5001e18a43a8803104d2024486b828b0c1649ec73f808521de0c146968f5d1cc60adc10c917b1c2e00142bd907900f20d2401d402f808600bc2a4832d00ae071c0fd8053000e43b4613800e80af00bc2a48201003202a402980070012010421a4053805e08042a4830f001d00be007803f00860cb4134870d005e0c8c04a804b04ee1ae200fc01f001d0146021803f00a1002629c800880a314ec004404f8a7a0022026c43d0011012e2208008808f110c00440458aae0022021c1950011010626b8008807f1514004403d865e099a01dd20b0729009e31a867306cd003630384cb004e00e4006400380062a3201cc00302d900de0018976806b000c54c40338006289a015c00314ad00a600189f48037000c50540118006299a007c0031529001e22d8008800b01148a681d6800700ac54b802b000600140208515001e08bc69c4005805600142e7822f0006001c2858d38800f00ac5344005806600ac5474003800a000c0038a28800b00140018007150e0ca4008862d00520022008c00700662a3a002c0030066001401a801b0022281200dc329000e1adc00d8a0d14b23c8c4fb897901361e5c6a58a68806b000c0038a86800b000c00380048023081c219400584022a1a001c0050006046c0158a7d002228a2002c30505c600ac0378d548007046c0198a7f087200cc00280030d662a3a019c03700c600d44b5802b0c52114c067803316dd00de031803512d600ac3148453006e00ce0198008806f286c1ce85fd017900d6180848e806706542a28269026247fc0fe88db068100c60488c268017002c00440038006013a017c003057100a60018f10804b000c3f3402380063162010c00320dd00560018692801f008c00a800f004200943a7801d00be2e5a011c015001e00847879263072600ac004867903fe1eac26a8b7c80430054787802124c60e4c01586790f5613545344021802a01045048a651e1e)) (q (ReplayFast.packedGroup 2 0xe4c09480010c4e013400b81af0905000e00180328003000400982e3089a004c01c4001801e002c314803300020cac13480050f3a243a002c629010a00f4010400380060004312800e800700140018f590001000e0038003000a006c119802b00223a8c0764005800a080421c4007800a00a2000c0430002) (ReplayFast.packedGroup 0 0x1a8001000600da000c00f003600440948ac10f42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28882 : (runProg 6 (evenMask 217) (s28882,get4 s28882 0) p28882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 46] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s28882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7851,(R u1 Z5 1)⟩,⟨(R u80 Z800 80),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1846,(R (R Z5708 u106 106) u107 107),Z1846,Z1846⟩,⟨Z2680,Z6832,Z2680,Z2680⟩⟩,⟨⟨(R Z191 u84 84),Z4486,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1079,(R (R Z5173 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1974,(R (R Z5858 u53 53) u124 124),Z1974,Z1974⟩,⟨(R u126 Z3201 126),Z7100,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4772,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5341 u90 90),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2249,(R Z6254 u28 28),Z2249,Z2249⟩,⟨Z3430,(R Z7357 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z596,Z4931,Z596,Z596⟩,⟨(R u65 Z1689 65),(R (R Z5553 u29 29) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2487 80),Z6570,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3715,Z7717,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4171 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5109 u20 20) u29 29) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,(R (R Z5748 u53 53) u124 124),Z1863,Z1863⟩,⟨(R Z2770 u125 125),Z6858,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z270,(R (R Z4575 u53 53) u106 106),Z270,Z270⟩,⟨Z1123,(R (R Z5204 u53 53) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z5998,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3254,Z7143,Z3254,Z3254⟩⟩,⟨⟨Z452,(R (R Z4811 u91 91) u124 124),Z452,Z452⟩,⟨(R Z1496 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6390,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3503,(R Z7529 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z650,(R Z4973 u29 29),Z650,Z650⟩,⟨Z1735,(R Z5600 u45 45),Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z6642,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3823,(R Z7750 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5131 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,(R (R Z5775 u53 53) u106 106),Z1911,Z1911⟩,⟨Z2869,Z6881,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5264 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6078,Z2061,Z2061⟩,⟨Z3321,Z7211,Z3321,Z3321⟩⟩,⟨⟨Z503,(R Z4863 u106 106),Z503,Z503⟩,⟨Z1582,(R (R Z5399 u53 53) u90 90),Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z6450,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,(R Z7596 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z691 80),(R Z5015 u106 106),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1788,(R Z5642 u63 63),Z1788,Z1788⟩,⟨Z2610,(R u61 Z6699 61),Z2610,Z2610⟩,⟨(R (R Z3903 u20 20) u84 84),Z7769,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4342 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨Z1951,(R (R Z5806 u63 63) u107 107),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z6997 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4749 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R (R Z5291 u45 45) u63 63),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6150,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3375,(R Z7256 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4904 u20 20) u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1637,(R Z5510 u29 29),Z1637,Z1637⟩,⟨Z2441,Z6518,Z2441,Z2441⟩,⟨Z3645,Z7683,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5059 u20 20) u29 29) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z5675 u107 107),Z1824,Z1824⟩,⟨Z2658,Z6757,Z2658,Z2658⟩,⟨(R Z4018 u45 45),Z7821,(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4136 u20 20) u29 29) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z804 80),(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1850,(R (R Z5715 u106 106) u124 124),Z1850,Z1850⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6839 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4523 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R u61 (R Z5915 u28 28) 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),(R Z7118 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124),(R (R Z5348 u53 53) u90 90),(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124),(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124)⟩,⟨Z2253,Z6354,Z2253,Z2253⟩,⟨Z3443,Z7378,Z3443,Z3443⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4936 u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u65 Z1698 65),(R (R Z5560 u29 29) u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2493 80),Z6602,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3757,Z7728,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4186 u20 20) u63 63) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5114 u20 20) u29 29) u63 63) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1867,(R (R Z5755 u106 106) u107 107),Z1867,Z1867⟩,⟨(R u126 Z2807 126),Z6863,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,(R (R Z4590 u45 45) u107 107),Z290,Z290⟩,⟨Z1127,(R (R Z5231 u29 29) u53 53),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3258 u125 125),Z7154,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4824 u29 29) u124 124),Z459,Z459⟩,⟨(R u126 Z1530 126),(R (R Z5377 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6402,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3519,Z7557,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4983 u45 45),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1751,(R Z5610 u106 106),Z1751,Z1751⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6658,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3858,(R Z7754 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4263 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5136 u20 20) u84 84) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,(R (R (R Z5784 u53 53) u106 106) u124 124),Z1921,Z1921⟩,⟨(R Z2875 u120 120),Z6913,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4679 u53 53),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5270 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R u61 Z6087 61),Z2074,Z2074⟩,⟨Z3333,Z7223,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4868 u45 45) u107 107),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1594,(R (R (R Z5413 u53 53) u90 90) u124 124),Z1594,Z1594⟩,⟨(R u126 Z2390 126),Z6478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,Z7614,Z3611,Z3611⟩⟩,⟨⟨Z705,(R (R Z5020 u63 63) u106 106),Z705,Z705⟩,⟨Z1797,(R Z5661 u124 124),Z1797,Z1797⟩,⟨Z2619,Z6724,Z2619,Z2619⟩,⟨(R Z3939 u107 107),Z7787,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4383 u29 29) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u106 106),Z1058,Z1058⟩,⟨Z1956,(R Z5823 u45 45),Z1956,Z1956⟩,⟨(R u121 Z2961 121),Z7017,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4755 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5301 u124 124),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2194,Z6162,Z2194,Z2194⟩,⟨Z3382,Z7268,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z578 80),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1642 80),(R (R Z5534 u29 29) u45 45),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2450 u107 107),(R Z6538 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3661,(R Z7692 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z5682 u45 45),Z1828,Z1828⟩,⟨Z2663,Z6775,Z2663,Z2663⟩,⟨(R (R Z4050 u20 20) u84 84),Z7825,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z809 80),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1855,(R (R Z5721 u53 53) u107 107),Z1855,Z1855⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6843 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4552 u63 63),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R (R Z5183 u20 20) u53 53) u84 84),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z5962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z7129 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,(R (R Z5354 u90 90) u107 107),Z1476,Z1476⟩,⟨Z2257,Z6366,Z2257,Z2257⟩,⟨Z3452,Z7505,Z3452,Z3452⟩⟩,⟨⟨Z631,(R Z4946 u90 90),Z631,Z631⟩,⟨(R u65 Z1704 65),(R (R Z5573 u29 29) u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),Z6618,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3763,(R Z7737 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4199 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R (R (R Z5119 u20 20) u45 45) u84 84),Z873,Z873⟩,⟨Z1871,(R (R Z5761 u45 45) u106 106),Z1871,Z1871⟩,⟨Z2825,Z6867,Z2825,Z2825⟩⟩,⟨⟨Z294,(R (R Z4614 u107 107) u124 124),Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z5237 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R Z3263 u125 125),Z7164,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z467,(R Z4840 u107 107),Z467,Z467⟩,⟨(R u126 Z1542 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z679 80),(R Z4994 u45 45),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1760 u106 106),(R Z5618 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2589,Z6674,Z2589,Z2589⟩,⟨Z3862,(R Z7760 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4283 u45 45) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5141 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1925,Z1925⟩,⟨(R u56 Z2888 56),(R Z6972 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4733 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5275 u106 106) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z6114,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4874 u107 107) u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1602 u91 91),(R (R Z5452 u91 91) u124 124),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2406,Z6490,Z2406,Z2406⟩,⟨Z3617,Z7626,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),(R Z5666 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6738 u28 28),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z3986 u90 90),Z7799,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4430 u106 106),Z163,Z163⟩,⟨Z1067,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107),Z1067,Z1067⟩,⟨Z1963,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7027,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4760 u20 20) u45 45) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6190,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3388,Z7276,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4915 u20 20) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z5542 u29 29) u106 106) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,(R u61 (R Z6551 u28 28) 61),Z2454,Z2454⟩,⟨Z3679,Z7698,Z3679,Z3679⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z5068 u20 20) u84 84),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1832,(R Z5691 u124 124),Z1832,Z1832⟩,⟨(R u56 Z2667 56),(R Z6808 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z4071,Z7830,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4162 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5104 u20 20) u29 29) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5731 u45 45) u63 63),Z1859,Z1859⟩,⟨Z2764,(R Z6847 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z262,(R (R Z4560 u45 45) u106 106),Z262,Z262⟩,⟨Z1115,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u124 124),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3244,(R Z7133 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z436,(R (R Z4797 u90 90) u124 124),Z436,Z436⟩,⟨Z1485,(R (R Z5365 u45 45) u90 90),Z1485,Z1485⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩,⟨⟨Z644,(R Z4960 u91 91),Z644,Z644⟩,⟨Z1724,(R (R (R Z5586 u29 29) u63 63) u124 124),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6630,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R Z7743 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4215 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5126 u20 20) u63 63) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R Z5768 u106 106),Z1902,Z1902⟩,⟨Z2864,Z6876,Z2864,Z2864⟩⟩,⟨⟨Z298,(R Z4627 u45 45),Z298,Z298⟩,⟨(R u7 Z1143 7),(R Z5254 u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),Z6058,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7178 u28 28),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4859 u106 106) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1558,(R (R Z5392 u45 45) u90 90),Z1558,Z1558⟩,⟨(R Z2344 u125 125),(R u61 Z6435 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3564,(R Z7592 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z5008 u53 53),Z683,Z683⟩,⟨(R Z1764 u106 106),(R (R Z5628 u45 45) u53 53),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,(R u61 Z6691 61),Z2602,Z2602⟩,⟨Z3868,(R Z7764 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4311 u63 63) u90 90),Z88,Z88⟩,⟨(R Z969 u91 91),(R (R (R Z5147 u20 20) u63 63) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5800 u107 107) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6990,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4738,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1197 56),(R (R Z5281 u53 53) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2128 121),(R Z6130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z7252 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z555,Z4889,Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5479 u91 91) u107 107) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z6506,Z2430,Z2430⟩,⟨Z3633,Z7641,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5046 u63 63),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1820,(R (R Z5671 u63 63) u106 106),Z1820,Z1820⟩,⟨Z2646,Z6744,Z2646,Z2646⟩,⟨Z3999,Z7810,Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z185,Z4447,Z185,Z185⟩,⟨Z1074,(R (R (R (R Z5168 u20 20) u45 45) u53 53) u84 84),Z1074,Z1074⟩,⟨Z1969,(R Z5841 u124 124),Z1969,Z1969⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7046,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4764 u20 20) u53 53) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5333 u29 29) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2245,(R u61 Z6215 61),Z2245,Z2245⟩,⟨Z3424,Z7288,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z589 80),(R (R (R Z4920 u20 20) u63 63) u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1659,(R (R Z5546 u29 29) u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R u61 (R Z6559 u28 28) 61),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3707,Z7713,Z3707,Z3707⟩⟩,⟨⟨(R u80 Z796 80),(R (R (R (R Z5074 u20 20) u29 29) u84 84) u90 90),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1836,(R Z5698 u53 53),Z1836,Z1836⟩,⟨(R u56 Z2672 56),(R Z6819 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z4107 u53 53),Z7844,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z801 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1847,(R Z5710 u106 106),Z1847,Z1847⟩,⟨(R u56 Z2683 56),Z6834,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4498 u53 53),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,(R (R (R Z5174 u20 20) u53 53) u84 84),Z1082,Z1082⟩,⟨Z1975,(R (R (R Z5871 u53 53) u63 63) u124 124),Z1975,Z1975⟩,⟨(R u126 Z3202 126),Z7107,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4774 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5342 u90 90) u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2250,(R u61 Z6279 61),Z2250,Z2250⟩,⟨Z3433,(R Z7358 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6574,Z2488,Z2488⟩,⟨Z3716,Z7722,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4182 u20 20) u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5110 u20 20) u29 29) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1864,(R (R Z5749 u53 53) u63 63),Z1864,Z1864⟩,⟨(R Z2771 u125 125),Z6859,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,(R (R Z4576 u53 53) u106 106),Z287,Z287⟩,⟨Z1124,(R (R Z5206 u90 90) u124 124),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6002,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,Z7145,Z3255,Z3255⟩⟩,⟨⟨Z453,(R (R Z4816 u29 29) u106 106),Z453,Z453⟩,⟨(R Z1497 u125 125),(R (R (R Z5374 u45 45) u90 90) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R u61 Z6391 61),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨Z3505,Z7532,Z3505,Z3505⟩⟩,⟨⟨Z651,(R (R Z4975 u29 29) u53 53),Z651,Z651⟩,⟨Z1741,(R Z5604 u53 53),Z1741,Z1741⟩,⟨(R u121 Z2551 121),Z6646,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3829,(R Z7751 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4239 u53 53),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R (R Z5132 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,(R (R Z5777 u106 106) u124 124),Z1914,Z1914⟩,⟨(R Z2872 u120 120),(R Z6907 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5267 u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6082,Z2067,Z2067⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z514,(R (R Z4864 u53 53) u106 106),Z514,Z514⟩,⟨Z1583,(R (R Z5402 u63 63) u90 90),Z1583,Z1583⟩,⟨(R u126 Z2382 126),Z6462,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,Z7605,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z692 80),(R Z5016 u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1789,(R (R Z5648 u53 53) u124 124),Z1789,Z1789⟩,⟨Z2611,Z6702,Z2611,Z2611⟩,⟨(R Z3915 u91 91),Z7777,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4368 u63 63) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1053,Z1053⟩,⟨Z1953,(R (R (R Z5812 u53 53) u107 107) u124 124),Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R Z6999 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4751 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5294 u53 53),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2160 u41 41) u58 58),(R u61 Z6151 61),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3376,Z7258,Z3376,Z3376⟩⟩,⟨⟨Z575,(R (R (R Z4905 u20 20) u84 84) u90 90),Z575,Z575⟩,⟨(R u80 Z1638 80),(R (R Z5511 u29 29) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2443,Z6522,Z2443,Z2443⟩,⟨Z3647,(R Z7688 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5060 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R Z5676 u53 53) u107 107),Z1825,Z1825⟩,⟨Z2660,Z6759,Z2660,Z2660⟩,⟨Z4022,Z7822,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4138 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z805 80),(R (R (R (R Z5086 u20 20) u84 84) u90 90) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1851,(R (R Z5716 u63 63) u106 106),Z1851,Z1851⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6840 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5179 u20 20) u53 53) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R u61 Z5947 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z7121,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4784 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R Z5351 u63 63) u90 90),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨Z2254,Z6358,Z2254,Z2254⟩,⟨Z3445,Z7379,Z3445,Z3445⟩⟩,⟨⟨Z626,(R (R Z4937 u90 90) u91 91),Z626,Z626⟩,⟨(R u65 Z1700 65),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2495 80),Z6610,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3759,Z7729,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4187 u20 20) u63 63) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5115 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1868,(R (R (R Z5757 u53 53) u106 106) u107 107),Z1868,Z1868⟩,⟨(R u126 Z2815 126),Z6864,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4594 u107 107),Z291,Z291⟩,⟨Z1128,(R (R Z5233 u29 29) u124 124),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z6014,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3259 u125 125),Z7155,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z460,(R Z4828 u106 106),Z460,Z460⟩,⟨(R u126 Z1535 126),(R (R (R Z5378 u53 53) u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,⟨Z3524,Z7561,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4985,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1754,(R Z5611 u106 106),Z1754,Z1754⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R u61 Z6659 61),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z3859,(R Z7755 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4271 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R (R Z5137 u20 20) u63 63) u84 84),Z917,Z917⟩,⟨Z1922,(R (R (R Z5785 u53 53) u63 63) u106 106),Z1922,Z1922⟩,⟨(R Z2876 u120 120),Z6957,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4680 u53 53),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5271 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z6094,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,(R Z7238 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z541 u107 107),(R Z4869 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1595,(R (R (R Z5414 u53 53) u63 63) u90 90),Z1595,Z1595⟩,⟨(R u126 Z2394 126),(R u61 Z6479 61),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,Z7616,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R Z5022 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R (R Z5663 u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2620,Z6726,Z2620,Z2620⟩,⟨Z3974,Z7789,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z141,(R Z4399 u29 29),Z141,Z141⟩,⟨Z1060,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1060,Z1060⟩,⟨Z1957,(R (R Z5824 u45 45) u53 53),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7018,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4757 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5305 u124 124),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2196,Z6166,Z2196,Z2196⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z579 80),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1643,(R Z5536 u29 29),Z1643,Z1643⟩,⟨Z2451,(R Z6542 u28 28),Z2451,Z2451⟩,⟨Z3672,(R Z7693 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u80 Z785 80),(R (R (R Z5065 u20 20) u45 45) u84 84),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1829,(R (R Z5683 u45 45) u53 53),Z1829,Z1829⟩,⟨Z2664,(R Z6796 u28 28),Z2664,Z2664⟩,⟨Z4055,Z7826,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),Z811,Z811⟩,⟨Z1856,(R (R Z5723 u107 107) u124 124),Z1856,Z1856⟩,⟨Z2757,(R Z6844 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4554 u106 106) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5185 u20 20) u84 84) u124 124),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5966,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7130 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4792 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1478,(R (R Z5355 u45 45) u90 90),Z1478,Z1478⟩,⟨Z2258,Z6370,Z2258,Z2258⟩,⟨Z3454,Z7510,Z3454,Z3454⟩⟩,⟨⟨Z632,(R Z4947 u90 90),Z632,Z632⟩,⟨Z1712,(R (R Z5576 u29 29) u63 63),Z1712,Z1712⟩,⟨Z2501,Z6622,Z2501,Z2501⟩,⟨Z3764,(R Z7738 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5121 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1893 u45 45),(R (R Z5762 u45 45) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6870,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z295,(R (R Z4618 u63 63) u107 107),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5243 u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2036 56),(R u61 Z6031 61),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),Z7165,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z477,(R Z4847 u124 124),Z477,Z477⟩,⟨(R u126 Z1546 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨Z3546,Z7581,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z680 80),(R Z4998 u53 53),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1761,(R Z5619 u107 107),Z1761,Z1761⟩,⟨Z2596,(R u61 Z6675 61),Z2596,Z2596⟩,⟨Z3863,(R Z7761 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4291 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5142 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z5796 u107 107),Z1928,Z1928⟩,⟨(R u56 Z2897 56),Z6980,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4734,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5276 u63 63) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6118,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,Z7247,Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R Z4875 u63 63) u107 107),Z546,Z546⟩,⟨(R Z1604 u91 91),(R (R Z5462 u91 91) u124 124),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6494 u28 28),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R Z5038 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),(R Z5667 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6740,Z2640,Z2640⟩,⟨(R Z3990 u91 91),Z7800,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4431 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R (R (R Z5165 u20 20) u45 45) u84 84),Z1070,Z1070⟩,⟨Z1965,(R (R (R Z5837 u45 45) u63 63) u124 124),Z1965,Z1965⟩,⟨(R u121 Z3055 121),Z7031,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4761 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5327 u29 29) u90 90),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨Z3390,Z7279,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4916 u20 20) u84 84),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6554 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3690,Z7704,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z791 80),(R (R (R Z5069 u20 20) u53 53) u84 84),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨Z2668,Z6811,Z2668,Z2668⟩,⟨Z4079,Z7837,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4163 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,(R Z5734 u53 53),Z1860,Z1860⟩,⟨(R Z2766 u125 125),Z6852,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z267,(R Z4562 u106 106),Z267,Z267⟩,⟨Z1118,(R (R Z5198 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z5990 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3245,(R Z7134 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z440,(R (R Z4803 u91 91) u106 106),Z440,Z440⟩,⟨Z1487,(R Z5367 u90 90),Z1487,Z1487⟩,⟨Z2262,Z6382,Z2262,Z2262⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z646,(R (R Z4970 u29 29) u107 107),Z646,Z646⟩,⟨Z1726,(R Z5588 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7744 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4218 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R (R Z5127 u20 20) u84 84),Z897,Z897⟩,⟨Z1903,(R Z5769 u106 106),Z1903,Z1903⟩,⟨Z2865,Z6878,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4635 u45 45) u53 53),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5256 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z6062 u28 28),Z2052,Z2052⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4860 u45 45) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1559,(R (R (R Z5393 u45 45) u53 53) u90 90),Z1559,Z1559⟩,⟨(R Z2345 u125 125),Z6438,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3566,(R Z7593 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z687,(R Z5010 u124 124),Z687,Z687⟩,⟨Z1771,Z5632,Z1771,Z1771⟩,⟨Z2605,Z6694,Z2605,Z2605⟩,⟨Z3875,(R Z7765 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4312 u63 63) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5801 u63 63) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6991,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4739,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R (R Z5283 u107 107) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R u61 (R Z6131 u28 28) 61),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3359,(R Z7253 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z561,(R Z4892 u124 124),Z561,Z561⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5482 u45 45) u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6510,Z2431,Z2431⟩,⟨Z3635,(R Z7648 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5052 u53 53) u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1821,(R (R Z5672 u45 45) u107 107),Z1821,Z1821⟩,⟨Z2649,Z6745,Z2649,Z2649⟩,⟨Z4002,Z7812,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4448,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,(R (R (R (R Z5170 u20 20) u45 45) u84 84) u124 124),Z1075,Z1075⟩,⟨Z1971,(R (R Z5848 u53 53) u124 124),Z1971,Z1971⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7049,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4766 u20 20) u84 84) u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1358,(R (R Z5334 u29 29) u90 90),Z1358,Z1358⟩,⟨Z2246,Z6218,Z2246,Z2246⟩,⟨Z3425,Z7313,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z590 80),(R Z4921 u90 90),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5547 u29 29) u53 53) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6562 u28 28),Z2482,Z2482⟩,⟨Z3708,Z7714,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z797 80),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1837,(R Z5700 u124 124),Z1837,Z1837⟩,⟨Z2674,Z6824,Z2674,Z2674⟩,⟨(R Z4116 u124 124),Z7845,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z802 80),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1848,(R Z5711 u106 106),Z1848,Z1848⟩,⟨(R Z2690 u20 20),Z6835,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z194,(R Z4508 u124 124),Z194,Z194⟩,⟨Z1088,(R (R (R Z5176 u20 20) u84 84) u124 124),Z1088,Z1088⟩,⟨Z1976,(R u61 Z5899 61),Z1976,Z1976⟩,⟨(R u126 Z3203 126),(R Z7108 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4775 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u124 124),(R (R Z5344 u45 45) u90 90),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u124 124)⟩,⟨Z2251,Z6286,Z2251,Z2251⟩,⟨Z3437,(R Z7360 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u29 29),(R Z4933 u53 53),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1694 65),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2489 80),(R u61 Z6587 61),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3729,Z7723,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4183 u20 20) u84 84) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5111 u20 20) u29 29) u53 53) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1865,(R (R (R Z5753 u45 45) u106 106) u107 107),Z1865,Z1865⟩,⟨(R u126 Z2803 126),Z6860,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z288,(R (R Z4582 u106 106) u124 124),Z288,Z288⟩,⟨Z1125,(R (R Z5207 u63 63) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R u61 Z6003 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3256,Z7148,Z3256,Z3256⟩⟩,⟨⟨Z454,(R (R Z4817 u29 29) u107 107),Z454,Z454⟩,⟨(R Z1498 u125 125),(R (R Z5375 u90 90) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6394,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩,⟨⟨Z652,(R (R Z4978 u29 29) u63 63),Z652,Z652⟩,⟨Z1744,(R (R Z5608 u106 106) u107 107),Z1744,Z1744⟩,⟨Z2560,Z6650,Z2560,Z2560⟩,⟨Z3830,(R Z7752 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4254 u90 90) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5778 u63 63) u106 106),Z1919,Z1919⟩,⟨(R Z2873 u120 120),Z6910,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4666 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5268 u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R u61 Z6083 61),Z2069,Z2069⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨Z515,(R (R Z4866 u106 106) u124 124),Z515,Z515⟩,⟨Z1588,(R Z5403 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2384 126),Z6466,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,Z7608,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5017 u53 53) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1790,(R Z5653 u106 106),Z1790,Z1790⟩,⟨Z2612,Z6710,Z2612,Z2612⟩,⟨Z3931,Z7778,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4371 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),Z1054,Z1054⟩,⟨Z1954,(R Z5817 u45 45),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z7000 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5296 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6154,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩,⟨⟨Z576,(R (R Z4908 u20 20) u84 84),Z576,Z576⟩,⟨(R u80 Z1640 80),(R Z5515 u29 29),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2448 u107 107),Z6526,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3649,(R Z7689 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5062 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,(R (R Z5678 u107 107) u124 124),Z1826,Z1826⟩,⟨Z2661,Z6760,Z2661,Z2661⟩,⟨(R Z4042 u124 124),Z7823,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4142 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z806 80),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1852,(R Z5718 u107 107),Z1852,Z1852⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6841 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u53 53),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R (R Z5181 u20 20) u84 84) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5954,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),Z7126,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4787 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z5352 u90 90),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨Z2255,(R Z6362 u28 28),Z2255,Z2255⟩,⟨Z3446,Z7393,Z3446,Z3446⟩⟩,⟨⟨Z628,(R Z4940 u90 90),Z628,Z628⟩,⟨(R u65 Z1701 65),(R (R (R Z5564 u29 29) u45 45) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2498 80),Z6614,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3760,(R Z7734 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4188 u20 20) u63 63) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R (R Z5117 u20 20) u84 84) u106 106),Z859,Z859⟩,⟨Z1869,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1869,Z1869⟩,⟨(R u126 Z2816 126),Z6865,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,(R Z4596 u107 107),Z292,Z292⟩,⟨Z1129,(R (R Z5234 u29 29) u63 63),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3260 u125 125),Z7156,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z461,Z4832,Z461,Z461⟩,⟨(R u126 Z1536 126),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2325,(R u61 (R Z6411 u28 28) 61),Z2325,Z2325⟩,⟨Z3528,Z7562,Z3528,Z3528⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4987 u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,(R (R Z5613 u53 53) u106 106),Z1757,Z1757⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6666,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3860,(R Z7757 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R (R Z5789 u45 45) u107 107),Z1923,Z1923⟩,⟨(R u56 Z2884 56),(R Z6961 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4691 u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5272 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,Z6098,Z2078,Z2078⟩,⟨Z3337,Z7241,Z3337,Z3337⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4870 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1600 u91 91),(R (R (R Z5429 u29 29) u91 91) u124 124),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2396 u106 106),Z6482,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3615,Z7623,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),(R Z5023 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R (R Z5664 u45 45) u106 106),Z1814,Z1814⟩,⟨Z2623,Z6727,Z2623,Z2623⟩,⟨(R (R Z3978 u20 20) u84 84),Z7792,(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4407 u29 29) u53 53),Z159,Z159⟩,⟨Z1062,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1062,Z1062⟩,⟨Z1961,(R (R Z5827 u45 45) u63 63),Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z7019,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1279 121),(R (R Z5308 u53 53) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨Z580,(R (R (R Z4913 u20 20) u45 45) u84 84),Z580,Z580⟩,⟨(R u80 Z1644 80),(R (R Z5538 u29 29) u53 53),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2452 u107 107),(R u61 (R Z6543 u28 28) 61),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3674,(R Z7695 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5066 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1830,(R (R Z5685 u45 45) u124 124),Z1830,Z1830⟩,⟨Z2665,Z6799,Z2665,Z2665⟩,⟨(R Z4058 u90 90),Z7827,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5100 u20 20) u84 84) u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,(R Z5726 u45 45),Z1857,Z1857⟩,⟨Z2758,(R Z6845 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4556 u106 106) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R (R (R Z5188 u20 20) u53 53) u84 84) u124 124),Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z5974,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3242,(R Z7131 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z430 65),(R Z4793 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R (R Z5361 u90 90) u124 124),Z1479,Z1479⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z635,(R (R Z4950 u90 90) u124 124),Z635,Z635⟩,⟨Z1718,(R (R (R Z5582 u29 29) u53 53) u124 124),Z1718,Z1718⟩,⟨(R u121 Z2535 121),(R u61 Z6623 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R Z7739 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R (R Z5122 u20 20) u84 84),Z884,Z884⟩,⟨Z1899,(R (R (R Z5764 u45 45) u53 53) u106 106),Z1899,Z1899⟩,⟨Z2862,Z6874,Z2862,Z2862⟩⟩,⟨⟨Z296,(R (R Z4620 u63 63) u107 107),Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5248 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),Z6046,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3294 126),Z7167,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4848 u63 63),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1547 u90 90),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z681 80),(R Z5000 u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1762 u106 106),(R (R Z5621 u53 53) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z6682,Z2598,Z2598⟩,⟨Z3864,(R Z7762 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4306 u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5144 u20 20) u53 53) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,(R Z5797 u107 107),Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6982 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4736 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5278 u107 107),Z1177,Z1177⟩,⟨(R Z2082 u120 120),Z6122,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,(R Z7248 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z548,Z4884,Z548,Z548⟩,⟨(R Z1605 u91 91),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2426 u63 63),(R u61 (R Z6495 u28 28) 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3620,(R Z7633 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),Z5042,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R (R Z5668 u53 53) u106 106),Z1818,Z1818⟩,⟨Z2644,Z6741,Z2644,Z2644⟩,⟨(R Z3994 u29 29),Z7801,(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4434 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1072,(R (R (R Z5166 u20 20) u45 45) u84 84),Z1072,Z1072⟩,⟨Z1966,Z5838,Z1966,Z1966⟩,⟨(R (R (R Z3069 u91 91) u107 107) u124 124),Z7032,(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R (R Z3069 u91 91) u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4762 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5330 u29 29) u90 90) u106 106),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2243,(R u61 (R Z6195 u28 28) 61),Z2243,Z2243⟩,⟨Z3413,Z7283,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z585 80),(R (R (R Z4917 u20 20) u53 53) u84 84),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u80 Z1652 80),(R (R Z5544 u29 29) u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R u61 (R Z6555 u28 28) 61),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3691,Z7705,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1834,(R Z5694 u53 53),Z1834,Z1834⟩,⟨Z2669,Z6814,Z2669,Z2669⟩,⟨(R Z4082 u106 106),Z7838,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4167 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5107 u20 20) u29 29) u45 45) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,(R Z5736 u124 124),Z1861,Z1861⟩,⟨(R Z2767 u125 125),Z6853,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z268,(R Z4564 u106 106),Z268,Z268⟩,⟨Z1119,(R (R Z5200 u45 45) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R u61 (R Z5991 u28 28) 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3246,(R Z7135 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z446,(R (R Z4804 u91 91) u107 107),Z446,Z446⟩,⟨Z1490,(R (R Z5369 u53 53) u90 90),Z1490,Z1490⟩,⟨Z2268,Z6386,Z2268,Z2268⟩,⟨Z3500,(R Z7526 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z647,(R (R Z4971 u29 29) u45 45),Z647,Z647⟩,⟨Z1729,(R Z5589 u107 107),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6638,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3799,(R Z7746 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4223 u45 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R (R (R Z5128 u20 20) u84 84) u106 106),Z909,Z909⟩,⟨Z1905,(R (R Z5770 u53 53) u106 106),Z1905,Z1905⟩,⟨Z2866,Z6879,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z317 7),Z4650,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5258 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R u61 (R Z6063 u28 28) 61),Z2057,Z2057⟩,⟨Z3318,Z7208,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4861 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1578 u63 63),(R (R (R Z5396 u45 45) u63 63) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2346 u125 125),Z6442,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3568,(R Z7594 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5012 u106 106) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1773,(R Z5634 u53 53),Z1773,Z1773⟩,⟨Z2607,(R u61 Z6695 61),Z2607,Z2607⟩,⟨Z3881,(R Z7766 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4330 u91 91) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),(R (R (R (R Z5149 u20 20) u45 45) u84 84) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5802 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6994 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨Z1210,(R Z5286 u45 45),Z1210,Z1210⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4893 u63 63),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5492 u91 91) u124 124),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6514,Z2435,Z2435⟩,⟨Z3642,(R Z7650 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5053 u53 53) u63 63),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1822,(R Z5673 u107 107),Z1822,Z1822⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨(R Z4010 u106 106),Z7813,(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨Z189,(R Z4478 u107 107),Z189,Z189⟩,⟨Z1076,(R (R (R (R Z5171 u20 20) u45 45) u63 63) u84 84),Z1076,Z1076⟩,⟨Z1972,(R (R Z5849 u53 53) u63 63),Z1972,Z1972⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7083,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4767 u20 20) u63 63) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z5338 u29 29) u90 90) u124 124),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2247,(R u61 Z6219 61),Z2247,Z2247⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z591 80),(R Z4927 u106 106),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2484 80),(R u61 (R Z6563 u28 28) 61),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3710,Z7715,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1838,(R (R Z5703 u53 53) u124 124),Z1838,Z1838⟩,⟨(R u56 Z2677 56),Z6825,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7848,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4135 u20 20) u29 29) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z803 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1849,(R (R Z5713 u53 53) u106 106),Z1849,Z1849⟩,⟨Z2695,Z6836,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4515 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5177 u20 20) u63 63) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R u61 Z5911 61),Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z7116,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4777,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u124 124),(R Z5346 u90 90),(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R (R Z1443 u90 90) u91 91) u124 124)⟩,⟨Z2252,Z6350,Z2252,Z2252⟩,⟨Z3441,Z7370,Z3441,Z3441⟩⟩,⟨⟨(R Z621 u45 45),(R Z4935 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),(R (R Z5559 u29 29) u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2490 80),Z6594,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3756,Z7727,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4184 u20 20) u84 84) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1866,(R (R Z5754 u106 106) u107 107),Z1866,Z1866⟩,⟨(R u126 Z2806 126),Z6861,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R (R Z4584 u106 106) u124 124),Z289,Z289⟩,⟨Z1126,(R (R Z5227 u29 29) u45 45),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3257,Z7153,Z3257,Z3257⟩⟩,⟨⟨Z456,(R (R Z4822 u29 29) u53 53),Z456,Z456⟩,⟨(R Z1499 u125 125),(R (R Z5376 u90 90) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6398,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3517,Z7548,Z3517,Z3517⟩⟩,⟨⟨Z657,(R Z4981 u106 106),Z657,Z657⟩,⟨Z1750,(R (R Z5609 u45 45) u106 106),Z1750,Z1750⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,⟨Z3854,(R Z7753 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4259 u29 29) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5134 u20 20) u53 53) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1920,(R (R Z5779 u53 53) u106 106),Z1920,Z1920⟩,⟨(R Z2874 u120 120),Z6912,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4670 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5269 u45 45) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6086,Z2071,Z2071⟩,⟨Z3328,Z7222,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4867 u63 63) u106 106),Z519,Z519⟩,⟨Z1589,(R (R Z5407 u63 63) u90 90),Z1589,Z1589⟩,⟨(R u126 Z2388 126),Z6470,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,Z7613,Z3579,Z3579⟩⟩,⟨⟨Z703,(R (R Z5019 u106 106) u124 124),Z703,Z703⟩,⟨Z1791,(R Z5659 u53 53),Z1791,Z1791⟩,⟨Z2613,(R Z6721 u28 28),Z2613,Z2613⟩,⟨(R Z3935 u106 106),Z7780,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4379 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124),Z1056,Z1056⟩,⟨Z1955,(R (R Z5819 u45 45) u53 53),Z1955,Z1955⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4754 u20 20) u29 29) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),(R Z5299 u53 53),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 Z6155 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4910 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1641,(R (R Z5532 u29 29) u106 106),Z1641,Z1641⟩,⟨(R Z2449 u107 107),Z6530,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3651,(R Z7690 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R (R Z5679 u63 63) u107 107),Z1827,Z1827⟩,⟨Z2662,Z6761,Z2662,Z2662⟩,⟨(R Z4048 u63 63),Z7824,(R Z4048 u63 63),(R Z4048 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z808 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1854,(R Z5719 u107 107),Z1854,Z1854⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6842 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4540 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5182 u20 20) u63 63) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R Z7128 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4789 u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R (R Z5353 u90 90) u106 106),Z1475,Z1475⟩,⟨Z2256,(R u61 (R Z6363 u28 28) 61),Z2256,Z2256⟩,⟨Z3447,Z7494,Z3447,Z3447⟩⟩,⟨⟨Z629,(R (R Z4942 u90 90) u106 106),Z629,Z629⟩,⟨(R u65 Z1703 65),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2499 80),(R u61 Z6615 61),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3762,(R Z7736 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4191 u90 90),Z35,Z35⟩,⟨Z864,(R (R (R Z5118 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨Z1870,(R (R (R Z5760 u63 63) u106 106) u107 107),Z1870,Z1870⟩,⟨(R u126 Z2818 126),Z6866,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,(R Z4599 u107 107),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5236,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6022,Z2024,Z2024⟩,⟨(R Z3261 u125 125),Z7163,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z462,(R Z4839 u106 106),Z462,Z462⟩,⟨(R u126 Z1541 126),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6418,Z2332,Z2332⟩,⟨Z3530,Z7574,Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4991,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1759 u106 106),(R (R Z5616 u63 63) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6670,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3861,(R Z7759 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4278 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5140 u20 20) u45 45) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R (R Z5790 u45 45) u107 107),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z6964,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4716 u53 53) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5273 u53 53) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),Z6102,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3339,Z7243,Z3339,Z3339⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4872 u53 53) u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1601 u91 91),(R (R Z5445 u91 91) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3616,Z7625,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R Z5030 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z5665 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,Z6731,Z2632,Z2632⟩,⟨Z3982,Z7798,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4408 u29 29) u53 53),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1064,(R (R (R (R Z5163 u20 20) u84 84) u107 107) u124 124),Z1064,Z1064⟩,⟨Z1962,(R (R (R Z5833 u45 45) u53 53) u124 124),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u125 125),Z7020,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5309 u53 53) u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R u61 Z6179 61),Z2207,Z2207⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨Z582,(R (R Z4914 u20 20) u84 84),Z582,Z582⟩,⟨(R u80 Z1646 80),(R (R Z5541 u29 29) u63 63),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2453 u107 107),(R Z6550 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3677,(R Z7696 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5067 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1831,(R Z5689 u53 53),Z1831,Z1831⟩,⟨Z2666,Z6802,Z2666,Z2666⟩,⟨(R Z4067 u29 29),Z7828,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4160 u20 20) u45 45) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5103 u20 20) u29 29) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,(R (R Z5728 u45 45) u53 53),Z1858,Z1858⟩,⟨Z2761,(R Z6846 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4559 u45 45) u106 106),Z247,Z247⟩,⟨Z1114,(R (R (R (R Z5189 u20 20) u53 53) u63 63) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3243,(R Z7132 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z431 65),(R Z4794 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R (R Z5363 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2260,(R u61 Z6375 61),Z2260,Z2260⟩,⟨Z3491,Z7515,Z3491,Z3491⟩⟩,⟨⟨Z641,(R (R Z4956 u91 91) u106 106),Z641,Z641⟩,⟨Z1723,(R (R (R Z5583 u29 29) u53 53) u63 63),Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z6626,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3780,(R Z7741 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4214 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5125 u20 20) u84 84) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1900,(R (R (R Z5767 u45 45) u63 63) u106 106),Z1900,Z1900⟩,⟨Z2863,Z6875,Z2863,Z2863⟩⟩,⟨⟨Z297,(R Z4624 u45 45),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5249 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z6054,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),Z7168,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4858 u63 63),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1553,(R (R Z5391 u45 45) u90 90),Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6434,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,(R Z7590 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z682 80),Z5006,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1763 u106 106),(R Z5626 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,Z6686,Z2599,Z2599⟩,⟨Z3866,(R Z7763 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4308 u90 90) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5146 u20 20) u84 84) u124 124),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1937,(R (R Z5798 u53 53) u107 107),Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6985,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4737 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z7250 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z550,(R Z4887 u124 124),Z550,Z550⟩,⟨Z1606,(R (R (R Z5471 u91 91) u106 106) u124 124),Z1606,Z1606⟩,⟨Z2429,Z6502,Z2429,Z2429⟩,⟨Z3632,Z7636,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5043 u53 53),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1819,(R (R Z5670 u106 106) u124 124),Z1819,Z1819⟩,⟨Z2645,Z6743,Z2645,Z2645⟩,⟨Z3998,Z7808,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4439 u45 45),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1073,(R (R (R Z5167 u20 20) u45 45) u84 84),Z1073,Z1073⟩,⟨Z1968,(R Z5839 u53 53),Z1968,Z1968⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7043 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4763 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z5332 u29 29) u45 45) u90 90),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2244,Z6206,Z2244,Z2244⟩,⟨Z3422,Z7285,Z3422,Z3422⟩⟩,⟨⟨Z588,(R (R (R Z4919 u20 20) u84 84) u124 124),Z588,Z588⟩,⟨Z1654,(R (R Z5545 u29 29) u106 106),Z1654,Z1654⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3696,Z7708,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z795 80),(R (R (R Z5072 u20 20) u63 63) u84 84),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1835,(R Z5696 u124 124),Z1835,Z1835⟩,⟨(R u56 Z2671 56),Z6815,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z4086 u107 107),Z7843,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4168 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5108 u20 20) u29 29) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,(R Z5741 u124 124),Z1862,Z1862⟩,⟨(R Z2769 u125 125),Z6856,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z269,(R Z4567 u106 106),Z269,Z269⟩,⟨Z1121,(R Z5202 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5994,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3247,(R Z7136 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z450,(R Z4806 u91 91),Z450,Z450⟩,⟨(R Z1495 u125 125),(R (R Z5372 u63 63) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2286,(R u61 Z6387 61),Z2286,Z2286⟩,⟨Z3501,(R Z7527 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z649,(R Z4972 u29 29),Z649,Z649⟩,⟨Z1734,(R Z5594 u53 53),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R u61 Z6639 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3821,(R Z7749 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4230,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5130 u20 20) u45 45) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1909,(R (R Z5772 u106 106) u124 124),Z1909,Z1909⟩,⟨Z2868,Z6880,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),Z4651,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5260 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,⟨Z3319,Z7210,Z3319,Z3319⟩⟩,⟨⟨Z500,(R Z4862 u106 106),Z500,Z500⟩,⟨Z1581,(R Z5397 u90 90),Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z6446,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,(R Z7595 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z690 80),(R Z5014 u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1787,(R Z5639 u53 53),Z1787,Z1787⟩,⟨Z2608,Z6698,Z2608,Z2608⟩,⟨Z3895,(R Z7768 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4334 u91 91) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5803 u53 53) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6996 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4746,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z5288 u45 45) u53 53),Z1222,Z1222⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6142,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3373,(R Z7255 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4900 u53 53) u63 63),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1635 80),(R Z5494 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2437,(R u61 Z6515 61),Z2437,Z2437⟩,⟨Z3644,Z7669,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z5674 u107 107),Z1823,Z1823⟩,⟨Z2656,Z6756,Z2656,Z2656⟩,⟨(R Z4014 u107 107),Z7819,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4483 u45 45),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R (R Z5172 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1973,(R Z5855 u124 124),Z1973,Z1973⟩,⟨(R u126 Z3200 126),Z7084,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4768 u90 90),Z387,Z387⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z5339 u29 29) u63 63) u90 90),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2248,Z6226,Z2248,Z2248⟩,⟨Z3428,(R Z7355 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z592,(R Z4929 u45 45),Z592,Z592⟩,⟨(R u1 Z1672 1),(R (R Z5552 u29 29) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,(R Z6566 u28 28),Z2485,Z2485⟩,⟨Z3713,Z7716,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1845,(R (R Z5704 u53 53) u63 63),Z1845,Z1845⟩,⟨(R u56 Z2678 56),(R Z6829 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7849,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28882 ok28882)
