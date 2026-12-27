import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s15740 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 936845484885409800) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 106115691389105) (lf 1630363545496010794) (lf 116560447045686)) (node (node (lf 116558702747780) (lf 882806692772347936) (lf 116558702747780) (lf 116558702747780)) (lf 44535120437257) (lf 16712016057) (lf 139650191573046)) (node (lf 12013854883) (lf 12544308438262509879316) (lf 3391803) (lf 1130507969470382092)) (node (lf 1958079) (lf 1585320401457348640) (lf 3539325) (lf 1130511270421233712))) (node (node (node (lf 11074183301) (lf 1044946171204288520) (lf 11074183301) (lf 11074183301)) (lf 5033746499) (lf 17114718439) (lf 112163608428616)) (node (node (lf 14631002258) (lf 8560081973902582349860) (lf 14631002258) (lf 14631002258)) (lf 119860459299010) (lf 1810621) (lf 9150539935839179931724)) (node (lf 127005875298467) (lf 1843413) (lf 3457357) (lf 1130500273559961622)) (node (lf 105015777091763) (lf 15369789635) (lf 125354795368476) (lf 1130525565549002822))) (node (node (node (lf 112161729912964) (lf 828750302298767380) (lf 112161729912964) (lf 112161729912964)) (lf 125907571876035) (lf 2056371) (lf 1736788)) (node (node (lf 8117414157133615939732) (lf 8560226095687728234544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8707854107422429315212) (lf 1157564758855778496) (lf 123159932829786)) (node (lf 11611234467) (lf 6241869909) (lf 3408225) (lf 1130517866014703642)) (node (lf 136902151184567) (lf 9003074083391570215076) (lf 7822338307344378200092) (lf 936830091722391560))) (node (node (node (lf 12013707411) (lf 7231844335302459260950) (lf 12013707411) (lf 12013707411)) (lf 1630279) (lf 17114800375) (lf 139653278580836)) (node (lf 6509830173) (lf 123709085556937) (lf 3227927) (lf 138000118136840)) (node (lf 130304007577741) (lf 14832803997) (lf 3252619) (lf 1130511269750145062)) (node (lf 1564735) (lf 7047274569) (lf 112161729380396) (lf 936836688792256520)))) (node (node (node (node (lf 1335443) (lf 108863999754248) (lf 1335443) (lf 1335443)) (lf 106115557171377) (lf 893005) (lf 1490998)) (node (node (lf 2214780949) (lf 8560145022098342395936) (lf 2214780949) (lf 2214780949)) (lf 13490512069) (lf 893021) (lf 9371954901322555981888)) (node (lf 8338730055520019054755) (lf 1827027) (lf 3440961) (lf 720657312091734036)) (node (lf 1369129474381414416) (lf 15101321377) (lf 3441023) (lf 1130525564072607792))) (node (node (node (lf 139273) (lf 5903651734897633214476) (lf 139273) (lf 139273)) (lf 15235326147) (lf 974899) (lf 1638472)) (node (node (lf 15944730714125) (lf 8560289139485441769508) (lf 15944730714125) (lf 15944730714125)) (lf 59928551710733) (lf 1720444884563640414) (lf 8412724216084984234060)) (node (lf 2617548809) (lf 2040033) (lf 3375445) (lf 1130517865746268182)) (node (lf 105015777091735) (lf 1035953273856082082) (lf 139648446742556) (lf 1130534361910591562))) (node (node (node (lf 148439304486928) (lf 7674566191972782178324) (lf 148439304486928) (lf 148439304486928)) (lf 125907840344261) (lf 9224480056518695862450) (lf 125358956118106)) (node (node (lf 2214846491) (lf 936857586492899398) (lf 2214846491) (lf 2214846491)) (lf 6376005711) (lf 3318163) (lf 125359358771296)) (node (lf 26941055131661) (lf 6510321741) (lf 3539297) (lf 1130496975696117792)) (node (lf 16644513974) (lf 131407277777095) (lf 112160655638556) (lf 101165136265224))) (node (node (node (lf 14161207443) (lf 936849887629803542) (lf 14161207443) (lf 14161207443)) (lf 1468229558850871362) (lf 17114783975) (lf 139654620758136)) (node (lf 6510092321) (lf 6107603027) (lf 3375389) (lf 138001863180296)) (node (lf 8707709976289488486540) (lf 69825498701915) (lf 3449251) (lf 1130525563401519142)) (node (lf 8523341879) (lf 8121032777) (lf 7822338316140471222316) (lf 792723697592205320)))) (node (node (node (node (lf 872488965) (lf 891820483057057800) (lf 872488965) (lf 872488965)) (lf 141300197695649) (lf 15906676941) (lf 116561118134336)) (node (node (lf 153933775536136) (lf 828753601907441700) (lf 153933775536136) (lf 153933775536136)) (lf 1663051) (lf 2056413) (lf 9150503904843137646664)) (node (lf 125905692565637) (lf 2023647) (lf 3195205) (lf 1130500273425743892)) (node (lf 12282388643) (lf 15101206689) (lf 8043555121041219354652) (lf 1130511271360757822))) (node (node (node (lf 9887797112474236461060) (lf 8560027917512914272268) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8338874188302428700867) (lf 2023669) (lf 123158993305676)) (node (node (lf 10478164982626875768844) (lf 8560181054193896308774) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 112713566560397) (lf 9445881521099734106302) (lf 9150611993433217990732)) (node (lf 7046750217) (lf 52232909840411) (lf 3490133) (lf 1130493676758532122)) (node (lf 105015642841239) (lf 130307497681093) (lf 7822284264148849655836) (lf 738667307118723080))) (node (node (node (lf 3288473609) (lf 6494001592850987663380) (lf 3288473609) (lf 3288473609)) (lf 117111747289221) (lf 2040053) (lf 125359358771296)) (node (node (lf 2080595991) (lf 8560199086184591867974) (lf 2080595991) (lf 2080595991)) (lf 7449731147) (lf 3178765) (lf 137999045009434)) (node (lf 11068532859376786292772) (lf 6241755165) (lf 3457381) (lf 1130512368859136032)) (node (lf 172627486720042) (lf 127008828350631) (lf 116558702215196) (lf 936833390257324040))) (node (node (node (lf 1220629) (lf 7674566195271317061658) (lf 1220629) (lf 1220629)) (lf 1646665) (lf 16577781943) (lf 8043699250522946633782)) (node (lf 123158188531868) (lf 14295916739) (lf 3522845) (lf 138003608223752)) (node (lf 1450151) (lf 15101321435) (lf 3187075) (lf 1130507971483648042)) (node (lf 17114325175) (lf 136355080093896) (lf 9371864818334892130348) (lf 1044925280483049480)))) (node (node (node (node (lf 4630618117) (lf 936857579513495560) (lf 4630618117) (lf 4630618117)) (lf 9445602264933595480224) (lf 1957999) (lf 126456722931776)) (node (node (lf 120407060603027) (lf 7674611236765148987428) (lf 120407060603027) (lf 120407060603027)) (lf 120410282221763) (lf 2105533) (lf 136352864600136)) (node (lf 125355399856260) (lf 2023575) (lf 3293511) (lf 1130488178931875862)) (node (lf 34638307581975) (lf 1859683) (lf 112160655638556) (lf 1130525565012131902))) (node (node (node (lf 112711552835717) (lf 828744804740546580) (lf 112711552835717) (lf 112711552835717)) (lf 55531042054213) (lf 2023635) (lf 119860995244116)) (node (node (lf 121506840682645) (lf 1044936280431722544) (lf 121506840682645) (lf 121506840682645)) (lf 8707854109071898132676) (lf 17249067233) (lf 9150611997831264501844)) (node (lf 7046832137) (lf 9224371956933029675162) (lf 3440987) (lf 1130507970409906202)) (node (lf 9076653869361651925142) (lf 130307497435301) (lf 9371810766343270563868) (lf 747678904554258440))) (node (node (node (lf 1204243) (lf 936849887495585812) (lf 1204243) (lf 1204243)) (lf 7822338331541218279556) (lf 8121147495) (lf 139653010145376)) (node (lf 6375858207) (lf 1712209) (lf 3244303) (lf 137999044263944)) (node (lf 95119232770189) (lf 14832853149) (lf 3285391) (lf 1130496976098770982)) (node (lf 12953559213) (lf 9076870067985174806694) (lf 9371972895929856196636) (lf 792721498568917000))) (node (node (node (lf 117108525670533) (lf 6494001599448057430048) (lf 117108525670533) (lf 117108525670533)) (lf 57729796874311) (lf 1693419988264583272) (lf 9371927874227233570870)) (node (lf 11208532131) (lf 1728659) (lf 3391789) (lf 1130493675819008012)) (node (lf 1564843) (lf 139653010940122) (lf 3416479) (lf 1130517867088445482)) (node (lf 175926223028256) (lf 7315480619) (lf 126455380754476) (lf 999890383049900040))))) (node (node (node (node (node (lf 1204357) (lf 1044931877552914440) (lf 1204357) (lf 1204357)) (lf 106115691389089) (lf 1630362445313294378) (lf 119858981978166)) (node (node (lf 1252030385236402194) (lf 891813892027105312) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 57729259970569) (lf 9445854497302812360888) (lf 8265096213702441074752)) (node (lf 15235080355) (lf 12544308438262509764628) (lf 3522875) (lf 1130512367516958732)) (node (lf 1450033) (lf 1585320401323032608) (lf 3359103) (lf 1130512369932877872))) (node (node (node (lf 13221666949) (lf 999913472794427400) (lf 13221666949) (lf 13221666949)) (lf 13356277955) (lf 17047609574) (lf 119860189937736)) (node (node (lf 1286173) (lf 1044936279626416164) (lf 1286173) (lf 1286173)) (lf 14631395522) (lf 9445858999802391134396) (lf 9371900864724097204300)) (node (lf 15503646887) (lf 1745097) (lf 3178833) (lf 1130507970141470742)) (node (lf 101717107957927) (lf 15369789603) (lf 126454307012636) (lf 1130534361642156102))) (node (node (node (lf 112161730035853) (lf 7010483405318030360596) (lf 112161730035853) (lf 112161730035853)) (lf 117111747289283) (lf 1859795) (lf 136353669906516)) (node (node (lf 8117414157133615939724) (lf 891820490707484740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8707854109071898083468) (lf 3187075) (lf 126458467762266)) (node (lf 11544125602) (lf 6241869901) (lf 3440993) (lf 1130525562596212762)) (node (lf 12886417590) (lf 9003074085041038983332) (lf 8043699236229295472668) (lf 1044916484389896200))) (node (node (node (lf 14161191059) (lf 7674566193072293806102) (lf 14161191059) (lf 14161191059)) (lf 1468216364308684866) (lf 16712130791) (lf 1884262)) (node (lf 35736342732817) (lf 123159329734856) (lf 3424537) (lf 138000520839176)) (node (lf 103915460010125) (lf 14832738461) (lf 3375481) (lf 1130512369261789222)) (node (lf 4362592311) (lf 66527500738633) (lf 116559775957036) (lf 1044923081459761160)))) (node (node (node (node (lf 1597587) (lf 114361557975048) (lf 1597587) (lf 1597587)) (lf 106115557171361) (lf 892973) (lf 139650191573046)) (node (node (lf 1543675913) (lf 8560172043696106668064) (lf 1543675913) (lf 1543675913)) (lf 15638012103) (lf 208914994790492) (lf 125357211287616)) (node (lf 1351717) (lf 1728711) (lf 3522881) (lf 1130491477332590612)) (node (lf 12953460909) (lf 123710025113761) (lf 3539327) (lf 1130531061630828592))) (node (node (node (lf 598025) (lf 828747003226963980) (lf 598025) (lf 598025)) (lf 13624729795) (lf 811091) (lf 139651399532616)) (node (node (lf 18143888187405) (lf 828759099599880230) (lf 18143888187405) (lf 18143888187405)) (lf 100344827939109294114897932) (lf 1720444884563640382) (lf 123158993305676)) (node (lf 7046750245) (lf 2040009) (lf 3391829) (lf 1130525562327777302)) (node (lf 135802505339063) (lf 1876069) (lf 100066027552796) (lf 1130525566220091472))) (node (node (node (lf 1140957193) (lf 8191075026037589147668) (lf 1140957193) (lf 1140957193)) (lf 125908377215173) (lf 991349) (lf 1785946)) (node (node (lf 2214846487) (lf 7674737355146901635140) (lf 2214846487) (lf 2214846487)) (lf 7449747535) (lf 3350935) (lf 139653010145376)) (node (lf 24741897609229) (lf 6510321693) (lf 3375461) (lf 1130500274231050272)) (node (lf 136352328261814) (lf 131407277777063) (lf 9371864809538799108124) (lf 936831191234035720))) (node (node (node (lf 12013756563) (lf 8560172038198548529174) (lf 12013756563) (lf 12013756563)) (lf 15503794375) (lf 2089207) (lf 8043645207327418089526)) (node (lf 123708011454621) (lf 5704933395) (lf 3391773) (lf 138001997414408)) (node (lf 8707709974640019669132) (lf 53332690034719) (lf 3473785) (lf 1130534359494672422)) (node (lf 12953575607) (lf 136904835916005) (lf 8043699245025388494892) (lf 101166075904008)))) (node (node (node (node (lf 1409359877) (lf 936856480001851400) (lf 1409359877) (lf 1409359877)) (lf 141300197630113) (lf 15906676909) (lf 119859653066816)) (node (node (lf 1269787) (lf 7674593222366639472676) (lf 1269787) (lf 1269787)) (lf 6107537483) (lf 2056381) (lf 9150539933640156676168)) (node (lf 94569074278532) (lf 1826967) (lf 3162439) (lf 1130507970007253012)) (node (lf 12282388627) (lf 17248821409) (lf 100066027552796) (lf 1130512370872401982))) (node (node (node (lf 9887797121270329483268) (lf 8560054939110678544396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1613893) (lf 2007267) (lf 125358016593996)) (node (node (lf 88521223397525) (lf 8560226090190170095654) (lf 88521223397525) (lf 88521223397525)) (lf 121510062301381) (lf 9445881521099733975230) (lf 8265123246295321624660)) (node (lf 3288637449) (lf 12765561280206010400794) (lf 3539285) (lf 1130494776270176282)) (node (lf 100617327796375) (lf 125909316706469) (lf 8265006121918684200988) (lf 765688905285599240))) (node (node (node (lf 5435957257) (lf 8560036929110215540756) (lf 5435957257) (lf 5435957257)) (lf 125907840311429) (lf 2007269) (lf 126458870415456)) (node (node (lf 4228112411) (lf 8560226107782356140102) (lf 4228112411) (lf 4228112411)) (lf 6375989319) (lf 3195149) (lf 137998104625160)) (node (lf 11068532857727317475340) (lf 15101305051) (lf 3506533) (lf 1130514567882424352)) (node (lf 172627486720026) (lf 135805189808295) (lf 9371900838335818137628) (lf 1044919782924828680))) (node (node (node (lf 1946329093) (lf 8560181047596826542106) (lf 1946329093) (lf 1946329093)) (lf 44535120453701) (lf 2023607) (lf 8265060179407863906358)) (node (lf 15033958561) (lf 14295916691) (lf 3227943) (lf 138004279394312)) (node (lf 1564849) (lf 140202833862875) (lf 3219847) (lf 1130511270018580522)) (node (lf 139650863194294) (lf 136355080077512) (lf 8486484153190006341676) (lf 792724797103849480)))) (node (node (node (node (lf 10000375941) (lf 999907975236206600) (lf 10000375941) (lf 10000375941)) (lf 9445602263833815416992) (lf 8523735143) (lf 1572928)) (node (node (lf 10470252690) (lf 8560054952304818077732) (lf 10470252690) (lf 10470252690)) (lf 119860459299010) (lf 2007229) (lf 8043735291414593568844)) (node (lf 125355869642884) (lf 14161600663) (lf 3342663) (lf 1130491477466808342)) (node (lf 65425170161703) (lf 827491) (lf 116558702215196) (lf 1130534361105285182))) (node (node (node (lf 112711552966797) (lf 7674521155976508391444) (lf 112711552966797) (lf 112711552966797)) (lf 55531042086981) (lf 2023603) (lf 123159530176596)) (node (node (lf 121506840682637) (lf 7305793455477668479024) (lf 121506840682637) (lf 121506840682637)) (lf 8117504253868195217548) (lf 17249067201) (lf 126458065109076)) (node (lf 1333122667527831560) (lf 9224371956933029609626) (lf 3539291) (lf 1130511268944838682)) (node (lf 9076626847213796245654) (lf 9003074085041039229124) (lf 8265042150715703230492) (lf 792714901499052040))) (node (node (node (lf 1812127763) (lf 8560145015501272629268) (lf 1812127763) (lf 1812127763)) (lf 8412634141899923931268) (lf 8121147447) (lf 126459138850916)) (node (lf 1318945) (lf 53331750395977) (lf 3260687) (lf 137999446966280)) (node (lf 103915728511141) (lf 15101305037) (lf 3309935) (lf 1130500274633703462)) (node (lf 12953559197) (lf 1908841) (lf 9371981903129110954012) (lf 101165807435784))) (node (node (node (lf 85771907383428) (lf 8560036935707285307424) (lf 85771907383428) (lf 85771907383428)) (lf 44535120453641) (lf 206716307161204) (lf 123157516910646)) (node (lf 11476967587) (lf 14698569923) (lf 3309873) (lf 1130494775330652172)) (node (lf 1958059) (lf 1843297) (lf 3441021) (lf 1130525563669954602)) (node (lf 1441187619047604256) (lf 7449698347) (lf 139649520484396) (lf 1044926379994693640))))) (node (node (node (node (node (lf 1335429) (lf 104465953177608) (lf 1335429) (lf 1335429)) (lf 141300197744825) (lf 1941613) (lf 123157516910646)) (node (node (lf 12282159251) (lf 936849888300892192) (lf 12282159251) (lf 12282159251)) (lf 57729796874249) (lf 2089211) (lf 116561118134336)) (node (lf 12013887651) (lf 14295802005) (lf 3350935) (lf 1130517865075179532)) (node (lf 4362477613) (lf 123710025212065) (lf 3383707) (lf 1130514568956166192))) (node (node (node (lf 13221798021) (lf 1044949469739221000) (lf 13221798021) (lf 13221798021)) (lf 13624713411) (lf 974947) (lf 123158724870216)) (node (node (lf 18143888236565) (lf 7305793448880598712356) (lf 18143888236565) (lf 18143888236565)) (lf 1679437) (lf 2089087) (lf 8265123241897275113548)) (node (lf 126456052375714) (lf 2040021) (lf 3211601) (lf 1130512368188047382)) (node (lf 101717107957911) (lf 15504007363) (lf 1277980) (lf 1130517869235929162))) (node (node (node (lf 918828892453707908) (lf 7231844334202947633172) (lf 918828892453707908) (lf 918828892453707908)) (lf 125907840311491) (lf 1859763) (lf 139652204838996)) (node (node (lf 8117414155484147122316) (lf 936856486981271620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5436465227) (lf 3195139) (lf 9371981937213971415130)) (node (lf 1417261) (lf 6241869853) (lf 3490145) (lf 1130534358689366042)) (node (lf 136352328261814) (lf 1892455) (lf 8265060165114212745244) (lf 747680004065902600))) (node (node (node (lf 10403111059) (lf 8560009908611962896406) (lf 10403111059) (lf 10403111059)) (lf 12027736546106405347394) (lf 2040055) (lf 2031736)) (node (lf 53330676293661) (lf 14027423944) (lf 3490073) (lf 16845832200)) (node (lf 130303739076749) (lf 1826911) (lf 3408249) (lf 1130514568285077542)) (node (lf 8523358271) (lf 8121032805) (lf 123156845821996) (lf 747687700647411720)))) (node (node (node (node (lf 1597603) (lf 127555697704968) (lf 1597603) (lf 1597603)) (lf 106115288670369) (lf 7315693645) (lf 109964048269376)) (node (node (lf 2214780937) (lf 8781695102167609573408) (lf 2214780937) (lf 2214780937)) (lf 15638012101) (lf 2105595) (lf 9371972915721065496640)) (node (lf 6778363941) (lf 1728663) (lf 3547567) (lf 1130494775867523092)) (node (lf 12886352044) (lf 141302345490593) (lf 94568469331996) (lf 1130534360165761072))) (node (node (node (lf 1155085) (lf 828750301761896460) (lf 1155085) (lf 1155085)) (lf 15235342531) (lf 811059) (lf 116561923440716)) (node (node (lf 10478164982626875818004) (lf 8560081975002093977638) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 114912724082885) (lf 1720444884563509310) (lf 9371954907919625748556)) (node (lf 3288653833) (lf 136354475966664) (lf 3424597) (lf 1130534358420930582)) (node (lf 101717107859607) (lf 107598678076773038304280644) (lf 7379562406379015110684) (lf 1130534362313244752))) (node (node (node (lf 3288473613) (lf 8560009907512451268628) (lf 3288473613) (lf 3288473613)) (lf 125907571875973) (lf 958565) (lf 136354072559706)) (node (node (lf 4228128799) (lf 8560181070686570725444) (lf 4228128799) (lf 4228128799)) (lf 5302214727) (lf 3514795) (lf 136354743648356)) (node (lf 26941055082509) (lf 6241820749) (lf 3391845) (lf 855771897982861344)) (node (lf 16644571321) (lf 128108608413863) (lf 8043735265026314502172) (lf 1044917583901540360))) (node (node (node (lf 14161240211) (lf 828750302701420570) (lf 14161240211) (lf 14161240211)) (lf 15503777987) (lf 17114783927) (lf 8412580088802280210486)) (node (lf 12886220956) (lf 1745107) (lf 3440925) (lf 138002265882632)) (node (lf 8707709976289488437388) (lf 12913153249393756454942) (lf 3506553) (lf 1130500274902138922)) (node (lf 140200686117047) (lf 128108608659657) (lf 8412634126500250615852) (lf 936838887815544840)))) (node (node (node (node (lf 4630585349) (lf 1044942872669356040) (lf 4630585349) (lf 4630585349)) (lf 9445602264933595545776) (lf 15906480301) (lf 123158187999296)) (node (node (lf 6107144219) (lf 8191102056431446442020) (lf 6107144219) (lf 6107144219)) (lf 6107553867) (lf 2105581) (lf 125357748158536)) (node (lf 125355869642914) (lf 2023623) (lf 3211591) (lf 1130514567077117972)) (node (lf 1499191) (lf 141302345375905) (lf 105563585773596) (lf 1130514569895690302))) (node (node (node (lf 9887797121271134814221) (lf 8560081960708442816524) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 46734412161093) (lf 2056439) (lf 1671244)) (node (node (lf 88521223397517) (lf 8560289140584953397286) (lf 88521223397517) (lf 88521223397517)) (lf 130306155323589) (lf 9408965512754617893054) (lf 119860995244116)) (node (lf 7046832165) (lf 122610245001371) (lf 3359067) (lf 1130496975293464602)) (node (lf 135802505322647) (lf 130307766132933) (lf 8412580074508629049372) (lf 792710503452475400))) (node (node (node (lf 3288604689) (lf 8560081965106489327636) (lf 3288604689) (lf 3288604689)) (lf 125908377182341) (lf 2007253) (lf 1835104)) (node (node (lf 6375596059) (lf 8560289158177139441734) (lf 6375596059) (lf 6375596059)) (lf 7449731143) (lf 3162383) (lf 137998641561608)) (node (lf 97318390292645) (lf 14832853205) (lf 3359083) (lf 1130517866417356832)) (node (lf 172627486654490) (lf 9076870068535266394310) (lf 8412724189696705167388) (lf 738678302235164680))) (node (node (node (lf 5704491029) (lf 6125057710773940551712) (lf 5704491029) (lf 5704491029)) (lf 57729259987013) (lf 2039929) (lf 112162400469046)) (node (lf 123158188531868) (lf 1794259) (lf 3309863) (lf 138004682096648)) (node (lf 1958065) (lf 17114603743) (lf 3375485) (lf 1130512369530224682)) (node (lf 1581121) (lf 7449976907) (lf 123156845821996) (lf 101166210138120)))) (node (node (node (node (lf 11074117765) (lf 1044943972181000200) (lf 11074117765) (lf 11074117765)) (lf 1597507) (lf 8523735119) (lf 136352327729216)) (node (node (lf 14631010459) (lf 828759099465662500) (lf 14631010459) (lf 14631010459)) (lf 13691871426) (lf 1941725) (lf 8265096220299510841420)) (node (lf 6912663591) (lf 14966907031) (lf 3424585) (lf 1130494776001740822)) (node (lf 11437512784544503578662) (lf 843875) (lf 119857237147676) (lf 1130514570432561222))) (node (node (node (lf 94568470126724) (lf 8559964871516177481748) (lf 94568470126724) (lf 94568470126724)) (lf 97926090784102505085681668) (lf 2056419) (lf 125358553464916)) (node (node (lf 6936696433977169445004) (lf 7674728336952530599984) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8707800064226900869260) (lf 17249018049) (lf 9371981933915436531796)) (node (lf 1400875) (lf 9224362949183415074970) (lf 3277151) (lf 1130512368456482842)) (node (lf 9076653869361651826838) (lf 9003074085041039229092) (lf 9150485866255372320796) (lf 101165002031112))) (node (node (node (lf 10134659219) (lf 6493974572352735019030) (lf 10134659219) (lf 10134659219)) (lf 8412670170696942895236) (lf 8523800679) (lf 1867876)) (node (lf 4362346527) (lf 12396576851988690042896) (lf 3293455) (lf 137999715434504)) (node (lf 97318390243469) (lf 15101304989) (lf 3482023) (lf 138001058676774)) (node (lf 12684992669) (lf 66527500755017) (lf 139648446742556) (lf 855771894291628040))) (node (node (node (lf 116558702747794) (lf 8560081971703559094304) (lf 116558702747794) (lf 116558702747794)) (lf 57729259986953) (lf 206716307144808) (lf 9371972910223507357750)) (node (lf 12013838499) (lf 14698569875) (lf 3522871) (lf 1130496974353940492)) (node (lf 1564839) (lf 53332690051105) (lf 3473789) (lf 1130534359763107882)) (node (lf 175926222913568) (lf 1630363545496207434) (lf 105565330604086) (lf 792726996127137800))))) (node (node (node (node (node (lf 1597573) (lf 107764488110088) (lf 1597573) (lf 1597573)) (lf 106115691323553) (lf 893029) (lf 125356540198966)) (node (node (lf 12215050386) (lf 1044936279357980704) (lf 12215050386) (lf 12215050386)) (lf 12101424440460528091144) (lf 2056411) (lf 9371927879724791709760)) (node (lf 15235113123) (lf 9003002017000365523092) (lf 3408193) (lf 1130485979774369812)) (node (lf 4362477585) (lf 15101321425) (lf 3408255) (lf 1130517867491098672))) (node (node (node (lf 882795696851353733) (lf 1044957166320730120) (lf 882795696851353733) (lf 882795696851353733)) (lf 14161584323) (lf 974931) (lf 125357748158536)) (node (node (lf 18143888236557) (lf 8560226089090658467876) (lf 18143888236557) (lf 18143888236557)) (lf 59928820162635) (lf 69826438225983) (lf 119860458373196)) (node (lf 3288653861) (lf 1843401) (lf 3342673) (lf 1130514567211335702)) (node (lf 105015777091751) (lf 15504007331) (lf 136349911810076) (lf 1130525565817438282))) (node (node (node (lf 647185) (lf 7305631310497920057364) (lf 647185) (lf 647185)) (lf 125908377182403) (lf 1728691) (lf 123159932829786)) (node (node (lf 8117414157133615890572) (lf 1044942878038360132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5436465223) (lf 3252619) (lf 139652607492186)) (node (lf 26941055131685) (lf 6510321749) (lf 3514795) (lf 1130494776672829472)) (node (lf 136352328261814) (lf 61029808136231) (lf 8412634117704157593628) (lf 792716001010696200))) (node (node (node (lf 12013723795) (lf 855785094336987158) (lf 12013723795) (lf 12013723795)) (lf 1468229558850879559) (lf 16712130743) (lf 2080894)) (node (lf 4362346513) (lf 15034097864) (lf 3522841) (lf 138001460477960)) (node (lf 8707709976289488486564) (lf 53332690034767) (lf 3424633) (lf 1130517866820010022)) (node (lf 69823350956087) (lf 7047258185) (lf 1409068) (lf 765702099425329160)))) (node (node (node (node (lf 106663500726404) (lf 1044939574134423560) (lf 106663500726404) (lf 106663500726404)) (lf 141300197695665) (lf 7315693613) (lf 112163071557696)) (node (node (lf 2214764553) (lf 6494001601647080685604) (lf 2214764553) (lf 2214764553)) (lf 15638077641) (lf 2056429) (lf 126456722931776)) (node (lf 125905692565667) (lf 1827015) (lf 3178821) (lf 1130496974890811412)) (node (lf 450611) (lf 123709890896033) (lf 7527046286976412385308) (lf 104465953628222))) (node (node (node (lf 9887652997286160605188) (lf 7674584201973245181964) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15235375299) (lf 13651122103079349665842) (lf 119860458373196)) (node (node (lf 10478164982626875817996) (lf 1044936279760633894) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 114912724082829) (lf 9445881521099734106334) (lf 125358016593996)) (node (lf 7046832167) (lf 1794139) (lf 3473749) (lf 1130491477735243802)) (node (lf 105015642841255) (lf 107598678076773038304280612) (lf 7527136358968959959068) (lf 1130534363252768862))) (node (node (node (lf 2214731785) (lf 8560027921910960783380) (lf 2214731785) (lf 2214731785)) (lf 125908377247941) (lf 958549) (lf 139652607492186)) (node (node (lf 6375612447) (lf 8560226106682844512324) (lf 6375612447) (lf 6375612447)) (lf 6375989323) (lf 3547567) (lf 139653278580836)) (node (lf 59926672416781) (lf 6241820701) (lf 3424613) (lf 1130507970812559392)) (node (lf 4228210715) (lf 131407143526599) (lf 8265096193911231774748) (lf 891797393312530440))) (node (node (node (lf 7748434236364146507923) (lf 7453205266386399789082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 126457260597442) (lf 2023655) (lf 9150449851752004452406)) (node (lf 15033704604) (lf 14698586323) (lf 3490077) (lf 138002668584968)) (node (lf 1450155) (lf 12913288357382577569822) (lf 3539321) (lf 138001058709546)) (node (lf 17114341567) (lf 136355080093924) (lf 112161729380396) (lf 999889283538255880)))) (node (node (node (node (lf 1409392645) (lf 909835981346619400) (lf 1409392645) (lf 1409392645)) (lf 9445602264933595545760) (lf 130307430383788) (lf 125357211287616)) (node (node (lf 6107160603) (lf 8560036937906308562980) (lf 6107160603) (lf 6107160603)) (lf 12175256455500821782594) (lf 2105565) (lf 9150611991234194735176)) (node (lf 1026915284114751620) (lf 1630359) (lf 3227975) (lf 1130534358286712852)) (node (lf 34638307680295) (lf 9445746397716005126304) (lf 109961632350236) (lf 1130517868430622782))) (node (node (node (lf 95118293049477) (lf 6493929535256949604372) (lf 95118293049477) (lf 95118293049477)) (lf 55530505183301) (lf 2023651) (lf 139651667968076)) (node (node (lf 88521223348365) (lf 8560081977201117233194) (lf 88521223348365) (lf 88521223348365)) (lf 114912724033677) (lf 17249067257) (lf 123159530176596)) (node (lf 7046733833) (lf 9224371956933029675210) (lf 3391835) (lf 1130500273828397082)) (node (lf 7010591510958326464662) (lf 128108474179749) (lf 105563585773596) (lf 720657306387382280))) (node (node (node (lf 5436219409) (lf 855785094202769428) (lf 5436219409) (lf 5436219409)) (lf 8412670172896167502018) (lf 8523817079) (lf 136354475212896)) (node (lf 4228112407) (lf 7449862223) (lf 3211535) (lf 137998775795720)) (node (lf 97318390292621) (lf 14832853197) (lf 3391851) (lf 1130496975964553252)) (node (lf 172626681348122) (lf 9076843046387410583718) (lf 9371954881531346681884) (lf 747685501624123400))) (node (node (node (lf 117108525670547) (lf 8560027928508030550048) (lf 117108525670547) (lf 117108525670547)) (lf 40136939708425) (lf 1693419988264583272) (lf 8265123229802647207990)) (node (lf 2886000675) (lf 1728707) (lf 3457321) (lf 1130488178260787212)) (node (lf 1400999) (lf 17114587355) (lf 3391869) (lf 1130514568553513002)) (node (lf 35738356162593) (lf 7449976875) (lf 9371954890327439704108) (lf 936839987327189000)))) (node (node (node (node (lf 13221601413) (lf 936859778536783880) (lf 13221601413) (lf 13221601413)) (lf 4765294659) (lf 1648386740300070990) (lf 139650862661696)) (node (node (lf 119857237680274) (lf 7674638258362913259556) (lf 119857237680274) (lf 119857237680274)) (lf 14631403723) (lf 1941693) (lf 116561923440716)) (node (lf 1324114369164140578) (lf 1108007568218308758) (lf 3195211) (lf 1130496975025029142)) (node (lf 11437512784544503578646) (lf 15504023779) (lf 123155772080156) (lf 1130517868967493702))) (node (node (node (lf 112160656171140) (lf 6493974571253223391252) (lf 112160656171140) (lf 112160656171140)) (lf 97926681079912863791333380) (lf 2056403) (lf 126458065109076)) (node (node (lf 8117288054694580748428) (lf 7674737344151785357360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8707854109071898132620) (lf 17248821441) (lf 139652204838996)) (node (lf 368683) (lf 6510321755) (lf 3318163) (lf 1130514567479771162)) (node (lf 9076653868811560468630) (lf 9003056068993060733092) (lf 9371846795140289593372) (lf 855765297221763080))) (node (node (node (lf 10403094675) (lf 828750302432985110) (lf 10403094675) (lf 10403094675)) (lf 8412670172896167501956) (lf 8523800631) (lf 136354743648356)) (node (lf 4362346525) (lf 12396644407632502259728) (lf 3326223) (lf 137999849668616)) (node (lf 103915728511117) (lf 14832804045) (lf 3359091) (lf 1130507971215212582)) (node (lf 105565801250972) (lf 8121032807) (lf 100067101294636) (lf 882793492458504200))) (node (node (node (lf 116558232961156) (lf 855785095008075808) (lf 116558232961156) (lf 116558232961156)) (lf 57729796874309) (lf 141303956300009) (lf 9371981917422762115126)) (node (lf 15235063971) (lf 12544308438262509879364) (lf 3359035) (lf 1130500272888872972)) (node (lf 1958055) (lf 53332689952801) (lf 3506557) (lf 1130507971886301232)) (node (lf 106115691421881) (lf 1630363545496207402) (lf 109963377180726) (lf 101166881308680))))))
set_option maxRecDepth 524288 in
private def p15740 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa7c151821d044a0b0c0168181124e1e2a4c4c1810f29261e0e7898702f625f24c3c1cf0662025404b848705a6261c16c817b0eee260c4a1c29f009600441528942930f0cc4243898505460874493817b0ef1249e029827b124d26160bd87768f171e643cb870106621e2a4c1c77b0dfa1de4198893d0eed260626482d10ef92456243891492ff121c3c9879911f20cc43ca497d89920cc43bd497b894e0dba4bcc2a5053d1be637c874492b30874112895904c524c6498871e8f4f23e43d3451b8a361e8c16687a892ef1354024478b927a1e521e4c78b07921e0a4bac487059e0b4c3ca88f90f25138627087a6922f0f1c48b4751890e0b4416a87508cf3078c33c466b890e121433581e90d0d25ce1878792922f09dc132475385ae245a33cc487090a079433c47518ea623e43a8496781f6259a4b8c1cf0ef925be07d816880bb017448e4941928201224b6c01d02b203ec089496b8eda25a60e7877e92cf05540a148f3889623ca4b2c4cf00be031a4afc003014125760b6892d82de05aa280c5790a011c2e49681b88e0f046c243870b011e02344ae87068e17046c243871b01161c2c4aec05f0141251e0ae894692b7159c284495984ee1cea23cc47912af122c2b285790aed13de2ae84f688f7112c174834108f524be47f83809237121410081f291e7115c23c4757890e028404e849309220024001805f0226057406347478e8e1d6a29bc5790a6d159e2b485668e471ce408d87228a5715e4295473f82861cbe00484ce8e33063c0f481d28b0716142c184ac8df31cd41fd873e81a305f4068875d025a1b9227dc8f30db1034606881810e8d13ce02f84ce81a3060402380d109e613ec26780090006044c4b044fb8e5e1c64064871a89e7011c068811b12ba03244ad40d1808e244c0bc891b12be0fec09684870dae1bb406882a30db2002c26740478306011a263c7570df21bf208fc38706f1011e4898747025a011c16882d5129d011e4898747008e04b402a817d02f21b8402484d9098e13cc08f813f090e10f421a83fb0dda23e41ec84fa823f03dc242814512520fec376894f127a0f1c0c4892f023d1326243877711f21dd2023c7471226256c10180ed0146011c26444c387f61b82023c487090a011c16582d105ae0b544a789570986134438187a507161e9a381c487053e1c0c152801100611326242820303e606540bc84c9052224cc02484d9098e13cc09686e1129e251607b83c7023d1326264812d0dd91326242820303e606540bc895912ca02d41fd84c89263016c04144c98e3e13244a2893092cb258c1fd871f099224c4059871f0e1e022c370496380a201343694961824e04b436e4757829a05243ab49598352246c0bc895912bf04b4370495d825a1b624acc487010e002c02e82a312b6256409686d492b704b436d4959811e0fec376495789aa012416882d5025a253e24386ed11f21baa3a3c91302fa1d1c0d481790eb2021c243800b12ad1d1e0be894f1226121c38e874701a21ccc267817900161d644abc2a307f61d924a7c0510dbd1d1e0be871d129e244c4aa848512ae1d1c10181f3032a020a4abc08d0dbd255624382d105aa1d9447c8762929f016402d894e92a7015c02444ff8b0a13fa4a8c39101e524ce028804d126624f4369494f899e1cca381c48711f20a7c38182af0f3d24c64988082928b05e44a2472f8196034439746f9828e1be24a6c765078e1e724a5c57309a5252624387330e7e0f1c47c873c8abf1e7c18e87aa885f0ebc217855f0a95251e00e803c928b0144370421b81d6086a4a1c0490062250626a857109a1146e16882d50f39132e28d80490996137a49fc4c709b2012249dc3c7127524f6243891e927708841344939816a1d2a49bc48705a20b5449ac78511f21e0a27dc4850bf2106c2fd44e191f21e82264c05900b6133c39a418983120b2c37740838092136426384e101050626499804909ba062426484fa9267015c02886ee92631cd4068871e925f07d40ca81f2925b05f40dd40b5816a248a495c1731253124c247817902d1249e16380d500921364263851704c5249626b80489247121c04e492180ba021a2afc5850abd247e157829e8b0f161c2abc5790aad24760d480868237121c48c4115822a001408d491b890a06a410181f2923301940504917890e0b4c16789158f4623e43d4491382fa05cc3b5878d025a1bd2471c457095615d646f847689fb15d424544cf890e0282266c45711c5040e26784fc82030404081844888f70c04298847b099a15b2488c34b01c20e02487c095015912b622b84ac91db23b427f490d81fa003a485c45f0959242607481f8920f112c23d490589da14b62b4852c9207121423084b089cb133427245358b0a14d2476c5850ac50ea6004800b075110ce21e843311d924060ed84a291ff159c2b4854291fb000c005825891f7018403d48f984560a8a47bc485097623d60ec84a281ff122c2a785690af503f607e80ff08910e561ad82c2871f0e541c784a291e71bb419886f091e30894478438b87160de2478c2ad053523be1b181dd094523b60ed8363094523ae2258479075e23a62b2854d8af21532473c35b09452396031806d0181238e23c88e18956237e2b188dd8b0a160a46dc44b08b611ea46cc2f105e6003a46bc18f03c6074223bc44b08ed) (q (ReplayFast.packedGroup 6 0x1b0e0c0817f0d861d2c3b9c1cf0e9f04b43af474b84c625a2361c6c30e4b05ec4c546c384c605ec3b6455f87f61e522adc0d3022e149e24384850d8e106c361426382e2098a28dc9730f310a561fd855a84cf073c3bd40d581a603543cc426382e6098c018848702ea045c133879311f2149c3ca4267822e1d7c243843d086a09842af426384c600c4133851b02ea0a541878387890e12141bc83870f3d0a56243848506f20b5414a451b890e05d43a987af05aa0b443d3874a84cf034c131826702ea012426c85610a2e1c94170876704ce098c0698175009213642b085170e4a0b84243848506f20d9402d83870a351c9624384850f15157e1ec872484cf034c0ba804909b6156429e855f039e099c0698747806225ea392c3c70d85157e0e7874684c71d3c2af8263090e12141bc817506f625cc13d87250105147e2b9851e8abf157c3a7c2c705960b140ba89148abf098c187817501a6012426c85610a2e020c2af8762810709ec0414263890e098c3a7879311f21e540ba8527022d1d8624382c9058a13823a7c175039e121c01884850e8e1ca4133474b890e12143d087a30e53129c363452787f600d2133c16f0ef5098e163827b02ea099c3cc80d504c5099e0ba827b058e034c131c04909b2158428b808384c2098c133821d04421d744a687a8806b05bc3b840318062020c01a804f00a2014c28281730e51137e0c08116806b00d40be8526806b137c018852702e600d2293c4df0062020c4b944df8062121c24283790106137c3a5817d0a4d1d2e26f808300621d3c08b82d505c2145c2b084d90e95141624384850a091d3e26f8031090e12141bc80830302149e1c387968a0b1e5c1c5874e89bf121c018848506f20dec163827b05be149c28284df0e97025c0244749878a1d22170c2d504c2121c24283790e960874110875d129a0b84133475d890e0a8a3a5c2d5090e12141bc8269078e1d723a4c2670e4b144c2b8852305bd020e0188083009e01440298729039e1c92394c487090a1d2c1c587868e4b121c2428725071605bc3a4472582de1de2041c1cf01051bf6165817f1229157e02d83130e49156e187879c87930f24211451b8abe1ca21e4c12d02620f2202dc0d300b5132e18787a285c309ec1c387a4852b0e1c3d6408381a600c4243829511f2020c053817702f605bc26382d509b9029e24382a3044a12141bc829f05220784049849309221234264877305aa0b1c13b877d0ef224f41c582e10dfa030c0ba87490432029c3b681f70b59020e24382a3044a087447c808302ee05ec0b7804909b2158428b84dd098e098c1348277078e1d82041c4870546087414884c90996020a14ac0310e060a54187851a852b034c018804909b2158428b829502ee1ddc2ad8759861e1dd22adc1770442020e243848506f2098c13d8082852b0a54018875902de156c0188035806a1d9e1878762806b0c3c01a455b81a624fc02484d90ac2145c24384850442156c1bc826304f61d761c387668ab7088402484d90ac2145c2ad475981a6012426c85610a2e1ddc3ac893b0eea0c743ae429580621c0c3d482950efa05dc3b580d3009213642b085170f221e8c18e805b0e591e4624384850442098c13d878b823e1eb23a3c16f0ef91c0e0bf8703061e1d1c3c0c2cd13091c0e069804909b2158428b87030e8e034c18e817b0eb21d7602d871e8e8f05ec3ba4703890e12141bc89850442098c13d817b01070e1c3bc405b80b60664041403180621d1c0e787990eba05cc381474780621dec0bb87468ebb05f43b447478ed205bc381c12d0f11156e1e38268806300c42ad81cf0e06012c029817d0f151c0e0188943131a156c0e7875301aa121c02484d509b215c42b084d10a46145c3a3817d0efe25fc38180110f151d1e0b8855a8e07121c13d82dd054a098c10e82a0802305244bc80108ab700c44c681cf0e06014402580530f1605cc2ad47039286263401881cf022e121c1518225043a23e43a980d5009213642b085170e0605cc2638781078e1bea381c943022e25fc3af89170f211bee3a3875c898f1d8c01ac12d0f0500c601a803102ee05f43b84031806a00c40bc816f0ebe04b43bf411792261e6a01ac98d12861d4c06a8493090e123c14f82a3054a0034003821d044a00d40bb817112fa1dcc3b68927002a09dc0288983009200b426a81690ae213442878033047e131c1d58116806b263424382a3001a00c40b78143006a0144029855b8dfe24f43c34035828a250c243898d0546089414f875301aa1374253855b05b224f401a441f810e0c7a01ac04909aa15c42688487053e0a9404a80350e061bec1e3841e8ab7124424782c30076025424285dc89bb1dac096878c8063263424382a3043a250c4be877d124e00c4025898280230044019403192861d4c06a804909b2158428b84d50ae21344243898d12fa1d641e38095130e260c00889790061107e02484dd0a7e156c20f498d866226343bb81cf0f2a05f40b9893e931b05dc0b7893f8eca04b43c2478185a624fc3c046ff80a2012c37f47818a2e099413b8761025a1e024c5c12d0eb1262629182dc930f09ec13349439286261c0c08798930f073c0bd877a9287261c4a1818112fd250e4c38331012a025c24382d313120b640c0878b12861e524c4c331130e1244243848f1312) (ReplayFast.packedGroup 6 0x154168804909b2158428b800100b61b5c18e893b0dd5047e2468493006208640538001090e121437a86db09f61bc40fb84a70d0d029e0bd80a6822f000437140f789b60122066c2c512a5029e00081cf0dc1020e0b786e080b3000437a405180021b62027c0010dcd00c60b78030809725040194031802205d437c80298002073c373401380021bb2008c6e1000300040be8013090e029c008804a802700040be80110002004c0bc8181009e244c0ca83fb0199004e0008179030206b2008c1730003004400087230e72121c050805f01161c4a000c03100220004009817f0052121c47c80110106121c05380110e6e1d1402882d5009213642b0851712b21d72014c02906260162009c03100260002053c0a1006b002c151401380221d7400584cf00690006000801302ee06b424380a100be046c08b8001002605dc0d684870142017c08d8177014d004e018804b090e028402f811b01ee04b400940a7814e065c1fd811e832f022c38740a7814e1cb208bc72701161c52027c7850eda0fec3c6400182fe00c4000804f0236121c050805f0026121c0188001009e046c050805f025a00c407bc72101161c42027c011078e1cca000c17f022e046c02c8031009e05ec000893e819b04b43b240598022121c24280d7019a00a438d838906f1013e027805112721bfa000c221059a121c050805f0236012426b8573098a065400080138e3a022c3864001890e028402f805901ee0004009812d0e21065624380a100be046c0ca411782fe00c4025c011006b1cdc008812d0e6500c6008848702ea00c439c81170142002c01a83fb05461e5201ac035006305c400884870062012c47c808385461cf400580a0809700c40ba8441086a012c08d81bf02de020c2658295032e1dda041c16f02361214041819705be1d9439384a703321a020cbc4870142017c08d83fb032b1c3c045871e8107121c050805f02360652018c1750022121c0188291053e0a8c152800b043a0894267873b0e8a1ccc4a4801504ee0b5413485130a2a14642b885730a7e143c26284f5047e08f40b78011080e0e6c368873501ee251400081310252066c0cb82eb085d00c6243848500620de40ba804b07121c1a025c0110e6606b44b381290e6100c60ba8011090e00a404182910546002c10e8225099e1cec3a2894904ee0b5413285170ac21364024804b006224f437b4083886a05d4130843f010605bc0d6c0110df10656396811f81161c5a053c3fb0e3d020e08d831e80630044027804b00a61d5438280b50e8100a606b80d90e56046c3a140118052098c00880310d86244c0be8195025a2552018c011010600c44ba851a8063073c0184083810600c40088487090a0b4c0e7811f0f31020e0188083039e1e5a018c0110106098c0188493090e110421a8485091a029c3a98195035a099c16a82d1130205dc16f838b070e08643a888f9063a06fc3ca81f70cd50b7e24384e084cf1df40bb812d0ed506b600887530106121c3d687ab05aa0b441c388f90f49065649b878c814f00440bd8771014e132414882cf0e061dea053c2d30f02029c3bd401184c60b7c008819502fa131a0cac181002306541e4808301aa0b7c02484d50ae2134424381ad0f2e045c1fd8795127a004438041ad839e065617081770ede0b840bb80830ef21dc41e4877d01aa098c02484db0ab214f40188493090e121424681950cf219ac10c838b04cd06560bb8195035a24c2133c97b04cd0f260bf82e185be1d3c1e4808301aa0b8402484db0ab214f401884df0ed61d9c26e44df825a0b7a26ec97b0ed10f261708435087a09841ec80310a4e098c26e43c7890a0f2206ac0d30192141406a42e185c21dcc16f42e18e4a0b7e041826300621e1c17084df0f1a0f1c16f817907f61db21e3c17d0eb61e342498487087a10d42478261078e0f642af813d07f604fc3c285f3127a05a226fc2e103c2106426f42e184c61dfc06985230092136c2ac853d05c21e0c3bf878d01a600c4187897b0f110b86131877f01a6148c02484d90ac2145c041803105c205dc4b542e18f1a0b843a5452384c605ec4b5408384c6121c04182c705960b143b089150dfa060416f852311f21e540e787028a470b1c096876285bf121c49a408384c6148c16f817d0106131e09686fa8107020c131852305be05f448984c70ab6157e0bc876c8ab7121c47c83fb0f090b7e291808300620b7c0bb855f0ab61ca413381cf0eb1156e29182df02ee020c4b8855e85bf156c3a7855b010600c416f8729025a1d9c3b442df8a4600c404182df0ed60c5c02d872c8abf121c08b87930ee223e42af4729890e121439442df887a10d416f87a28ab7098c29180830efe1e0c3c6830f0f12034c02484db0ab214f43a34523830205fc0418263090a148c1e4875e8a47073c041872504c612140bf83c90eb5020e018843d086a0984361808302fa244c16fc3d90a4d020e361827b0062121c242808301a6035408b83790a4e0dec3a440838d86020c0bb827b090e012426a85710a460b7c08b877107f60b744bc879485bf1b0c0418177009213542b88523006209ec0e78487090a1df436382df094e0dec1bc877a81071b0c1308031087a10d41ec80830ab60122041c4d90ac2145c041474b84c210d421e83d9090e12143bf875b0f1a1e2425383c70d89))) (q (q (ReplayFast.packedGroup 6 0x11ac26a40f981f20492396c3770a151cae25c82ea8b870d042e146af8812101c35745c3869e0d342e1472984f61c5a393c2ef05c11c961a2890e844f11241138723874e003a2bac4570aea12a2390c06512391c7e23783d4875b10341d6471d86be098a17fc34105d20bfa38dc34105d21c6a078c0f107051c6e29582fe8e230d8438847178e2e0a0414188d28e2f232c14288cc857f0d5c15f4715858a1c4e22182628e230bb4131470d84f21c32107c39f0589082610782088e1f00640a4804a8ae30d042b8470d84ea204a383c39b080e0eba382c39f06711bc637887fa8e070fcc1f8839f04c91c0613b88c48da31b4423e451d85da0d7c28e46ff88ae12a2256c41500760b0a14bc1e50959088611082968dfb202437dc27b0502230a0e0c467038215fa37cc41309451bde04487c88deb1bd4046808f10711bd6420808b10bd1bce3e580890f81162e258858a8de3049c401454783ba151a377c08d011e20ea376c7d7025e1f62375c131027221e2374c35909451b9e42a87bb02622142372c89302621fb2371c12d02522272370c12910491b7e1cf83d68dbb21f4096887a8db70ac414dc22505351b66236831c845f0bdc11784488daf03a436ac50508f906f626b818103791b4e117829c8c7b168403a863c8da315942a683ac8d870bb4343c4730891149620685248cf312fc47a466b847217ce1cd83ac872f0d741cb456188da07b42b0457d85ea0b3412f831e8a4b08dc1f183ac878f0e7c2be436d86720b14012852485570db41e382aa8b0b077420a803b02d1160e120824d001d011600f80448b030e7c13583d68aff12f411e457d87da0b1227ec347089e063c0f484fc8af703c41c04579885e0bfa2bbc363057d133622581e9099915ce1cd83ae880304fc200457185d20c022b4c3490679158625d82ea8abf0e7c224419f88b6067c4838103820615ba2aec2f505a10ef61de833c88f3112c23c455b803e010227ec40b027e13f427f81d0820f041408384488ab30a7415183570a1515562c18562879f23a423b43078896255c46d422d861e08b418383cf04dd0e16010807e81e3120c1c340bb870a02ec078455180d602822a7c2650822104c022416182c2010205cc2170172128a2a3c3630076031a2a2c6650a7f0f9432e453d897a128a298c45708f5020602f809a80fb0204001807c84bf08ac137425784ae001c12f4527803e0ac4292c22504b1148e2178386885714ac2a683ad08560bfa290c2ef04c5147612782628a3711cc18f4519849e099228bc36505c1144e075821687930f241c345118746003a1dec52d06010b7622b8906847f0b7411f83bd0a49143e1d183a1001d10a621489068a1b0bbc166450b85ea0b82277c34109dd14164ad81f88a0711ac17544fb83c207e227cc957120d13d607280ae89e7159c48344f18736100a277c2e9066513ae1ab82d0807f007c01f4395853e0a8c112839489cf008408c44e386ba031a270c2f50599137e032809a89bb105416044db85ea0d4c1b882cc8167017c059809a80db026c04e806d059902de14780b689b3089c12c42098412128a26bc46b09720dd417544d589760c720dac02504b106c60da81b108910596006811882c705940b184a2840b081425144b389662622269c181060d1346235830689970adc0204229877612c40fc42278452089c22441bd897211ac1ba8306816f12041f84049803602dc02441b7836e10ec0de4001800213ea181c44f06050c06227830088fb112c23e42ff889e0bfa1d6c44d07590ebe22683ae899315a428e44c78ad2138a262c5690a9d0de62bc8378898715e427c44b58af213aa259c57112ed12c6286850a895f143428144a78a1a13c2245c50d09cd120e2a38544885f151c29843c98a8e13ba1e3c55d0a410f0e2ae8550878316142aa43bf8ab214f21dec5730a210eee2c0848a870f15fc24543798aee122a1b6c57d09150cf62bd848a8677008447d433988a60ef219bc48509690c7624284b0860f121425742eb890a12ca170c48706710b7e243833a85a3121c19e42cd890e0cda162c45307750a5622983c284cf114c1df426588a60f02131c455060d08f62288482843b0a4404141f78002253a0fac0010de106b600086ee83370004375419980021ba20cbc0010dbd062600086dc823f000436d40ed80021b5a06bc0010da9033600086d2817f000437940bd8972128a051c4110945012601f803d01da012420a81d902cd012601f803d01de03b420a8163097e239a018c0bf094202f2017c41502cd005e04180310002047c37686e7124602cc05180b50236000424384850dc61b5c4b186d30daa035c00b8189005e134c2b984d7019a012437782cf07161bc20c4c001028a052439f86e0823f00c408d80010dae1b6c27980890da9029e00086e48107000437681750dea0fec0414031806205dc0bf80010dda065437a40978092136c2ac853d06d900c6018805080ab025c2934031809e00043768031014e015408f8189071203ca0c4c487090a0e2c06981f500b2065c08b80010dbe06240a2814301f625820cbc059032b0004261411f80021bb401880a70002016c36f8059022e047c4b68960823f0b4408b80d3000213ec37889630092136c2ac853d12f5016e014801080ab00043768031014e000408b811f0db6000436f805901a6) (ReplayFast.packedGroup 6 0xb9207fc40701fd22b623881be912f05d436c442b88561cfa33fc4130671067633f800e820707a422d83df033a040c479419d823a0672378c8970de21fc244bc897025a04a44504897912e04cc45646ff82e61cc20e8c3690dfd02a60f4818f03a1029648180a90149243e208829480c7017c03182e0920b0d84131490381560292416c4bb03de0baa415c44f069e0de2052c82d014a20aa054c0a910d91b361f386cc91ff018403d48fb83b6030a41bc92300a11f1e0c781d28f7720dc3e387ba82030e7c1f5833880d3040403480868b7323ec34480e10b7123ee07480df0bad23d61a9837305c123ae1a786a891d30d5439643af889a11e421283ae91c3110c36982d08d570094401412586ee1aaa080c101024920de047808d106d1c9e1aa87268d3b078434e48cf86920de20cec18f03392336049871884ef09dc46748cb86c22402462c50103a117561a385d49187022c04487e29123104c38982648f5300ec3d443ff880e0ffa1cbc4bf072d1d1e20a87468be7101c2f945198822146237bc3530ded02661ac8098857b104c44840b983b602e215dc2bd093a0aea2bcc44d0af1148e2278522917b0d0c19e446981be22ba210c46908420c72457c34505d201d418089050e491e26072834b07010b3e0c5816c84430b3c19882208cff1fd433f46478f12191a455c3a1048e0b1244ec29506720e8412c47c7811e02243e341b9888a10dc0dc44e383b603ac271471b8aca1c6c2f4489388e20f5a179c2ef05e60282448c3a3021e0ce243ec0c70186017c1c241938326028243cc2fd001d1e5e239879682a304fc0a846f786e2142a37ac6f50fb61bdc3de40d181a2045a42fc24705e2098a3a9c46f0ea51e9e24387a69083045c068801690770d1c1c1483983c6182a3d3c7f50d0d026604c87a68d0f0bd434348139012128a032c065010d20264b280c290070894007474188961d02150c2a107420894132475d8eba005a400c1e503f11ffe40088bd04ee22fa17ec35905fa026414e82d08f5b11c43fa84488cdf079433740f1869203c2371c7ad0fd61b8c448467f88e61d4a27cc44b0cfe13e23fac1910fe9132e00f84ca8f93069422446ab85ea1aaa3d6c7c90f591fd60c9800e8f33115c3cc47ed839a029a337c1e90cdd1f2e1b286aa8f9304cc09387f48f83203445c812d115d160e2c182f988e60be40c984488f5f00ec2bb47ad91561b8c3ff47ab804601fa030c06100c611223d2c7a5115604c43ff47a986c61372355c359059908c617b82308c5b18b435547a785fa0b823d2c12f02721fd23d1c63505b618a2391c2fb05391b1e1cd8524827b04f414884028d6b115c36346918d6a0d0c34f458b84761a42255c58b09551a4611c8690874b11bc22483a50e451e8612182628cd70e6c203866a8aab115c2aa4573880e15ca335c3e50cd51c7e222871e8ae711dc47485728f3f0d1c320479d889e15ea1ffc39b07fd1e6e06080c3003601fa3ccc8e1120d1ce622587388f2f0bdc22446b78bce061430d40f185b603c2355c6ab0d6d18b61a483470c591aae1a686aa8f2b05fc38f46b3873e099a34ec36505d517b62f6869c8bd3102420585e8800b001400682588d3b1a741a4833f0d351a7634e83430d651c6e38d875a8abf114c2af479385fe192a33fc45708b6116433f479188960de23c6c3e90c511e2e1ef86628e6f112c39b478986920cfc317467186920cfc338478785460b023c2c22505391d6e20486a68cef10443ad46738cee0d0c339411381fa044a3c1c09306651e0607080ac8e7b0d2c39e477f88e20e9c22446478c620d0c323465b888610e432d477d8efa167c1a286468efb0cfc1a5859c8d53112c27c465b82420f622eac92f120d089e113865a8b8f17541a4834b0b8d175635483510ba9089e23882268d5b1df435683510bad1df61a4834b0b951dee3bd863106a2167a3bdc349069616623bcc35505de00940108262879f101c1e785f28b0f0e742c384a88af3103c1bc45538af2154a07fc0ff0be51dde012825c8953106c22e84a88d4b08ec215466b821a23aa2f6c341069a0d1c3524511852a0ce4129851081e303a407845098a12131c048455f88e6157a2e7c3e30cd50ff620385ce873b0e7420d83fc8bc3102c20485e08b9f102c20485ec8b8b17143bb85c10692173a3bbc34b06a21a722e2c34d068e0d3c2e2477581ca08a23b9c0930a15148e29183028ee308ac14e43af81fe0eba3b7c39f0edb11bc2244769890a1da23b5c3e30c511da6235844889e7115c279476783c61d22230c4b708c11c0e38182948ecb002c003807e89e3101c278476388be079c255476188de0f623afc0950b411d6e12483c68eb30fac1cf8758841f0fac107475988c60f5235dc41b0d751d5620d86628ea70be4224475185f2021428d406f88860214037474f80ae12ca29ec4510a791d2e47f847c8aab155448347498a0a236a3a3c2530e8b044413247438896113c321474186f21594479473f8aca11da39ec0e50159118623082ea8d93101c364473b8cc6106c333473988ae13e239bc95708f91cd622b845b0c151bae203865c845b0c5411646dd8dd61b72394c2d90e511c3613e870c8cd7101c33546c388aa1b0a256c36309591cce0f3890a8db312ec36c4731896e240a1cbc0eb072d1b660f686d880130024001811889ab)) (q (ReplayFast.packedGroup 6 0x12840ee82990932127c0b1828f057504060ec81dd00f6128424f81b90202157415686eb058a19f4222847303770734385410188e6073408041b980c61bac250849b0926126424f824909a6058c161414b8cee1baa080c4df00d61c2a026c5bf0b5a16f42dd86e08097013402540638dd604041b88063065a12840ee867d02020dc403182f503b2127c03e80f50372002c1d0829905a2052c1b641b980f607c417a849303721fd42af81dd03b2169430d86670cc61d5406f845c837312840ee867d00f611cc17a800302220b440dc84450e160a742408253121d06e60ec810106e2077407a806300fa128433e849f0672052e24086f4820301ec23982f509420774249849f0a160b3426f851b04561bac0a5832b0afa157c144810082971bac0dd82f509420b3403d81dd0a16137c28d822b08e606e40a581bf088a1b043b841b985ea128416681dd0a16137c28d822b0926127c0dc855f0e0a0a2608887f483730bd425082cd03ba142c26f851b045611cc0ec849f04de0a240e681b8862319442d080e50c2d06ee03d86eb0936128428581dd00d61a1c26f847303b205f40dd82f5059a146c115839f0efe09ba0f8c47309320ddc0f882ea80f7126407c845f03b2077403181f300f6182c2c981e50676181407285930c0201f407a83108677164c300832900fa0cea03dc45f03ba078c03d874907a2037c2d4407b88be07640ee806303c607cc03e807b0652169c19d864280f707740ec80f503ba018c03e845f03b207cc250867d03c6070c03d445f83b2077403181f30c3e17f42ca861103d2117c30e832900fa03d430a807501c2210a22fc1d90bfa187c1e8c45f03d212842aa890706ca1594285850111990cee0e3807510ad0c4603a884282b70d943b94063864a0774250832305ea126c24c815b00c60ddc474872d09be08b428d41c587a206ea031c1d900c60c8420386c90cbe1a2c3fb86ce82b707640e281d9093203e40f9806303ba12840ad83210cfa03d43b2415b880e19b207cc37708d60f4a03dc85710fe0224433406380c612840ee8325064219f418281d903ba03d40e686f480c70bd40ee84a104c601ec21b831100c501ee250832303ba0c9417a82630cfa01ec07c81dd0936124c3a288fe81f30e7c1f8407b83ba076424f8295058a056c19d8437073e073438580f90dd9018e3a2806300f516ee2d680e90b75038e0d081f2819f033c0718096900b07942aa4289863e0a2c14482c48e5b0bd4396806b0ed10a5e30a82970cb11bde04d86f68cfb0c4c26f850a8cc32014330466d8cda19f228bc0930a2d201632887f70c2d0b4604d82d08d4b103435247f9868223b23fbc0e90dc11db613c88ee85f711543b6429985320bea0a8c40b02a113d61a584f482630d6c09847a186be1e82068c92901a114361aa850c8fe7121421a843d08460f5c24388f90302005a3f7c1730eb90b3e0ec82ce8eb3124c4044687890e1a1a3a5c02112190ac600f82250562096a37ec6fd119110ae1a4823b085514963a58910898b112c19e8479098a109429246e19002256c16e46df8dc21522231c4630eb205fc36f43d5873e1b7c0bf83d48fd3048408447e381be2002352c34d0d491ed622787e88df3114c37c47a781261bda3b2c7b510090b061ab84110532091416046f1821a1972255c305095501fe011830511fa01fa268c41909a11b9622d847886fb079439c82dd0aaa15bc1be86e1896220021fbc3f711891b0622987470f4d134e124890e8957008c3b2825c8863168c03a863e85770b0c1ab82a305750f4e26982ea8037030c00d80c0879302042ae437f87921c9209bc3d907ae10641ed8574826310c421a83d28257143c1334129825204ac378813106fe1b92098c89502621fba095c4ab026e04ac3fc837f0fed04a6094887711520dfc45341298d821b84094887b06fe22d2370c7e306fe209a360c6e111650946128871c877b109c1a783bc8d6b1b0435a47e9869e01d41de46c1837a1b023f2c00b000e01ea3ebc0750b3d1f5632080750b49097e31c80750b39052e14583cd04bd051e0a588351062051c41947c9892a127c10a47c190d22164045880a8a2712fc0ed85128f73104c13240a9827e02a23d7c4150f5d1e9603e86f4829b076c10c414b829a22dc0a588a0829b05340a4889a8eff0cac0e643d3882a19e218cc087061a0c643e443d187a20f4c224465b8322196c3bf468d855a1e1233ec67d03c61a32336c1e503d219b218ac315061611222f1c58d00ea178a376c7a50f811b7636e86ed0fc51ece03a85a88de321d409887d4895704dc09587d688bb117425546e78dce1bc43e1812d10a501ae035809a8de3214409787b8826b1bc409a87b30fca1bc409a87b30fd104d63788135026e04ac3f947e5825e1f92477c27b04e620523b6c2ed0ed923b617480750601235e46d88ed11ad223e149886e90a304c409c88508ffb07b426b47e7882a23ba3bac34b0ee91ed643f808d10cd1c5e1ed827d0e2d1ece0988139026e223a3d8c7b30fce1ec40a387b48fcf05240a587e88f671ecc3f3814d0ff9144620885108e271044162468386be093c389851889d710241a8837885f7002c17d809b09d516c6341834b0b6102f624280bc8e8b104c12a874492070e8c087851889a30ddc26844ab83ca12ac4004165804a059412e42af855e) (ReplayFast.packedGroup 6 0x1992037c2eb09060d943c4405380c619540358063009a07743be806f0c96038422580950e4a0dfc27684e9094e159c26385350a92241c23e809112220e0c213828500a60dac1b38333054e12ca037c06f00c611d4196806f009a0774040809d04bd02060ee806300de02940408473009a1df40ec861101d21fdc32280e3010201bc04f853e813b0774031806f014a0204239804d0efa076403a859501d2040c2d4809d01c502963eb863a813f0f7c0a5863e813b0774040853f07be052c2d1408181021822037c063009a07743be808100e211d40ec84a109260c8c0e2806f0c0a17fc30186070b2617f4072810307c6182c23580e280df124c25081d903ba0134031847500e202040e2832305da098c119877d0896027c04e806f0c4e056c07f406f85da09442508263048611cc119877d0936124c0ea86170622198432887f501c61b0c1ee806f044d027e2398493094207640ee804d00c611d40388081038a03d4176826306461df40e981e304b6000c00f809f014a03c42cc862f0c6618c406f83e30206038c31b40f181ea1df422581c70c920c4432880f105b61d7c41482a910e223c443740a588ea07740ec8597039a02920f1c1d900c611d402681dd0efa12840388323092602040e281d301ea0bb413182330016089404f81e30c4a188c2cb862101ca025444741e3889607543288633081203c20eac44b07c603fa0e9c60d0c1e185c0e3c3e3081a13120e2c2ed04c6217c12a81c501ea181430181c70b2617f40728095013a21b20e2c7f50d86143c04e806e83770fb4382407b83ca01ea0cfc4090d3d052e1f6849b0926127c15e83c7073e160a081c3691009038e23e856d0906126436a869d070102ae17f82330f7102060ec861b03c6063c3a48089033d01ee0fc895b11e501be222806e80c707742d2807b00c60ca4190804d01be020406f88af0dc21932040c6e10c8501ee0318321065201340ee849900d6190403d87b308d60dd41e9407b86f60204235837505d6078403d84690c990206234864e80f701ec35a890701be141203dc571012a14a421784ff0ada10a40e9406b83ba1692031c321065201340ee81d900c6165424c83210c26187c308834105d211ac1ba82eb012a1fe43da81e10a5214d427f833307f20752031c1d903ba165430986110c3a01d4298404d83ba076403180ab009a01ac2ca832101c6187c03d834f0c2101ee39c861c80d70134190837b03ba038c197807b0102040c03a806b0c89020603d804d01560c843a181dd06f6038c031832f0102040e2d481e5100a1b843cc82d701ba039c04b4081864201ac32283bd11d501ae06f86e0809b01ac08181d903ba018c055804d08e606ec040410381c619640ec80e30c3e07640ee80630156038c0268473010220e422585a90eea187a040c0e30cd2195c33780e303e602042d387750c3902060e3878e80d7077403180ab01c60134237847300d6195c32981030c0901ae32c86690b520d2c27c404d80d6128417a804d05c20d9405581d903ba038c0318081089616e42d48659069615ea040c0e30cd101ae035807b81561992035c06b03b2186a035c65500c60df2026c06b038a052c1b2806303ba020439c80ab03b2077407184a1009a0d2c0ec80e3052e13cc2c4404d8b3e115c17a83490fee16bc03d832304c6147402682330b6a0f8c1e7406b838a126c24982f503ba01ac22483990102038c03184a104521ab411585d7068e174c19182630a3a16fc11985d907c61b42115c34b0cb108a60e2844b03ba052c1b281d901c6018c11486890b7215ea114c063038a112c0ee80e306f215040a583650cb21e242d441c58156038c33481dd02960d9405581d90c3a195c2d3878901ca1b7a0a5c1dd09be052c19181d901ea02ac0e687a4829712840ee84df0afa052c17a831f0156076411481cd038908a60ee806a838b126c24981c483771ce41a5837d0b29057e1a5873682b71dac332414b83b2077407a80ab038e020426f86f481c7126407c40ab8932119419480ab06ee0f4a055c1dd01c6018c0ec83250ef602ac2cd82290a0e057a055c0ab0c8220ac283865501ca200433340ab8c1e185430880ab06561832055c82b0a82113c11a82db0a460e0c05582aa81c7119403181dd03b2124c24c81bb064a08f4194814b01c6113c11485070a82057c1a783bb094e056c32c87e30c29056e1a784a101c201d4488815b0159057e2d4859f02be1652114c44f06f220ac0dcc3470b3d038e07a807d05ea166c30886450c7603a40f2834b045211343a687090c7a07cc071855e82bf0794484414b83ba0c940ec806306561194250867d065215f41b2815f0aba0a4411581b90b0e052a115c5b90b521914227834f0af619620afc1bb0652119425081dd0cfa018c195857d064a0a640af81d903ba01f411587d501ea0aec0748654857721343db8139107d0a6619a849f053108ae1b2822a85330b9c15f422b83b207741158594851321344618864845701ec115844f0c2108ae1c38483122218520f8c4450e1506ee0ec81dd065203d4192807d0902128433e86f48373187c2c386188297194c31f85a301ca0d2c3ce407b8b620d3c1a385b280c7018c195807b0203102431a407b83ba1284031807b08e6076424f814b02020fbc12481b904ca111433e81ba8373018c12484930936)))) (q (q (ReplayFast.packedGroup 6 0x1cda1acc3ed0d650d16190865484ef19ec13b86ca868700fc16742a985521a1216bc2d7081617a417f84090bd5099e1f88266853b12fc14e41098892042446c409b81362382121c2430e0d08de235812506ee0d0a00ec01d07bd00f625d81ef084100e601c803c83ab08dc0ea43438ee20f4a199c6ef0de50b7e3dd883f0fb2022c42e42d7889611e423b80dd8b8615942b380dc858f178439b42bb8b8a1cda155c44b0e820cf423c852d08b21b1435e87f90bb50aa635f82ab055109ae23b85650af217ea046c08d04d61f0a047c80f1112023c42d42ab8d761afa153c4870dd108de11b86b9046a08e43584237846e08e4350429d890e0b7a109c497042623ea08dc45b084d03b6075811f0192053408b80cb8302011a064c0c90196014408d80ec85170c3c3b8850c85130cc4410408d8512023c046883c85030c541eb427f8ea60a9c007409f8f62027c140827b117604cc452409f8f621ffc099809e84bb002c12e427191162054046886a84d7230c3e6423f82e205f410c410384fe040a114c1ad033209cc0cd41fb8dfa07ec380880a83f71bec139880683e7121c1ac86f883cf0ccc34841c78a1e0baa071c25500f2071a01ec683049e0d7c208885f0f0e007407189030079037606e83c10b81072e0e58351068616420e5c58f068a17aa036c35306e601b414e82290016026a0c3c1870b3a0d042cd4187869e0d1431c413d8b520d3c322413b89120e7425482910f9503ee0ce8585095a1ebc07d86ab013200d207ac6710ce5039e1cd83cf027a1c1a06ec409057502f623a83f081571e2428b873c812f16941a2864a8073093c0e34015802a1822015c39f05f5005604b82ab07ca116c23b856d09ca186c00a803906421f5431485a50056037c048403987ca0aac04b8327002b11d40e5861b01ea00e400a87db013b00ac314401581ea221c22d84770c360eac2b784b104e20274146828f0516102444088850fb6220c0fe8015043e015c163823e8073037c01c409d8b4a057c32a40978732186c1f4842b0556114c1ae81dd082602f41bd83e508b611dc2b784b10ac623742b584f70aca14dc295845d0c82199c1cf81e70e66027416b826b0c5200ac055818701ce025c06e876681cf0d04174847b05fe01c4119823503e618d2055c1fb0276039c06e810b0156025a135c3ed04d510ae19083e98c3619540748766855719741f4842b080e190415585a4885719741f2845b08ee15942a68707021a0fa423b85650aae179c215864087d30c8423a81cb07ca126419183e90c8110ae10d842b0c69126631483f300562032237c07900ee143a234c4ad10061eba231c77b0dc9117e20585e688bb1cec3b186668857101c215444d881219d2215c57307360f3c09ec10b046604f201cc0390b6d06ce21d81b288530df428842fd80160bf21d0c4910eb10df61d0837c85e30bc43d04427868e11e21f5c3eb08c504f60f1813d0f5100e6074859e8047001c01c80230f0d107e1f285ed0e6d0ffe1f2873687f303ac1ae84e300be23ea155c44b055623aa199c34106650fa61f483470ca90fa622588db0aca1bac1bc43e588ea15143c683db04d61e2a1efc15d00810f061a2869a87470e8c1ef426b84d60e7c3ca83c087bf1a7c1a885d087ab17c41a485f687a70bd404c841e87a30f442e9834d0b950f461a783510d450f06237858081ff093c07f43bd83ba104c0ce816d006e22721ccc5e70732186a1b6c39f06d909fe38b870d102209fc40c43bb803e138a1d6c1ef09ad0e8e1a7834d0b910e6609f88d686ff077437c437d848a1c4a010c01d0042031a0dcc1b90b360d2c31d412b80ee01e409543758da60daa15fc247057d0db6127871286d70ddc27042638cce0aa430d40ff86c20f6c20880ff121e01dc131436788a61a1c1d1887886ab0d7425f89008677104c33c42938c6a0a4c3254333869a1a9a102c78b0a7e0fa41028628863b0e143d5826686230ecc052420588e20f6c13583d483ff07fc102430588ea0cb215fc39f04aa0afa131c3db1156114c1628443087a10dc13142cb8596005a0dfc085037d0bae3fa86c285c30d2435442df86a6128a16dc01b008223ea168c455090e0bbc22442cb8106034215fc45511b21eb20d9c44703660c7a15dc4eb117a1732131c74b04c506e61a781b8855701d41de41218242224a154c1e50f310a9e17b83a48533077414bc03b06c6030a13bc1e911ba13fc48583650f8e024c393414d897e03ac0a64107820e050a12fc4551195096e1a5847884a304fc1ff42438a960f041ff423d8142031211dc0a111f508ae31283490c41078e0ee81e284530dcc47a872305bd01b603682de844f105447b415b869a08ec0ad8425084e154c1d6421b8d4a1cfa0fcc17b02f20c720f9c1dd00761ea406282910f05078e20a803b02d50756349858b0d2d074e25f81db0435071e1aa8520838b0dc42be419d83ba00ec20a816c82b71034215414b860a1eaa081c103104a09dc4694149888a10ec1eb817f0e3d040e394876d103903fe208824f06be1c52078c0f107ca0fa434a40f18d9a1a62071c8d904c502963cb819c813f22644178149113d027646d88df0ec50206165874e80d700c406383590141018e23683730e5501360ec804d0c35014e07088ae809b014c1928063009a01ac32a864b0c820394457405380a6) (q (ReplayFast.packedGroup 6 0x9c002847503ba104c1f881cb125a0ef2002c47507e2001403c80270bc203d4024846d07ca04ac12a82470fea027c17e850f05a1001600280790bc211d4024870304ce12741ba841e800b006c0c6847507e201e40138005028608cc02483e508fa01fc2b383d3028e149c092409f8c8e1cda03fc47d0e36107a024c079004e006c23a84c1009201fc042c3e500f211f42b2844b05c101fe1b0841303ba0fc4155404988ea01e400d83e5004e130402481dd03e617b423e85650a56104c39b819f04661c0a03cc1bd06420c9c013801b07ca11d403c84130e06104c03f81dd06ba23f43d581cb047901fe0ee841306ba136c0f983930e0601fc29380c680f30aa42f080778e6e0d3431a402787ca009c0808321073901ae04281cd03e100de225847d01ba0ffa00dc01b064600da021c44308de241201bc0f503d601ac0c58036807f18b41cc4037803600fc035841303b6059c0b6803702ee03d422980770f720904021829b0fea005c0a080a480ef11cc22281bf078101ae00d83e5064e01262f0806a808709341208104807f006c191802787ca040401f401b804e062c23a80490036009c07a8043053e01dc2ad804100f21c4203bc09f00ee24640c984730e1501de1b081db08a6084c47d80c5040e020c03c8077017205c42878175036e0a5418b876104cd027e1b081db041a23ec06380770141010e0718107048e1c0c0b0810705de091c17e80e30a1e0d84145823104ce11c4381849510be121c0b781db08a6027c02180b3066a085c0d8831e808723ec285820702e2010a083c0e3020b1fd41b3409f85fa038c28782ef090e0d84229820d041223ec14a826708e206443d683190516041c19a8230803711d400d804908261c0c47e832d0826076c229835d01d60d54267879a803717841f2806b004e0124172801b073e0e5c187817102ea1d8204dc0eb06ba076c16d401b8bc20f9400d806b8c5a1cda00dc02708ea01241f882e503b612fc1ae80eb072e0aac1b880bd02c2000c050801a8093009c0c5804907ca0c1a024c321004e062c2f083e5007f0e8c39b402781ea026c1cf802703b600fc209816702da1ee401b8045048e05dc3fa86c3022e06240938196808b11c412c822302ee05ec1ec403f813600f407a8475008a00fc38181eb0f9100fe07a809b021200fa022c02701ea026c01f804508ea0b8c2f08471073e0f94229844b08fa15940848703091e1254082819100d60bb417d82f9120a068c0d28079038e041c1368365026e0de41ea862b0092027a035c36103b611c41cf8453043206840d3806a821309541238471073e114c3fa82d10536210415f8105032101161b081db08e20e7c22981d301d605340d081a702f20114247806b8212157c179801a807f009c23a80f5013600fc381832d093a123c0ed839f08a6074c075814d0342157c472879b0d0e028201fc02708a603d404d8471060a23f40ed835d03a603ac0a6879b03421eac267806b003e1362013c09b073e009c20981d902da00fc3dc402787ca0c1c1908026808b12fc22984a3053a0a84420402781ea026c0e2802703da1b642b087c90e0a0f2c021c313036d009e2f083e50576026c22980f5073e07140d5848f0f9204140c8807d008a010c01386e3035e02920e2c0f508ea07143fe832c838b17840e285c507fd071607a84bf0356127c0e281eb0431071607a809b073e114c0d5848f020a0644022807d08e2010c01382f907120c64083419183221fa2083c27f001e111c136831e820b11c40bc8177028605ec08381050cb60c6c456404580fa0f940028045076a050c0a385e3109e215409987c28357026c1cf85e107ca099411988fd0dee0b5c1e883fe813703d423a809b038a076c0d5841302ce05b401b83d7048e1fd40bb83f10cfe10dc1e08179037d06ae0e2847501ea026c0d585e107ca112c23e83f10aca0de40958255052a0ce428782fd0c8d0a56247824704aa0ec417541ab83b60d8425f81d3029a06840d581a702f20fc415582950257099c221812b12090a56247845304aa0ec408441c588ea071414a434382fe04d214ac3e5052a0c1e2f0839c8557114c19c843d09450a56190809a84770a8400b41cb87e21c0c00f889c838b104c1a1870281370c1423a809b07e203d40e9814d034e04d205ec0eb06ba0fe411d409b88ea03d404d80bd038a099c21b8453091e104c221810707e210143fe804307ca051c0e541c588ea026c1338437017a127447084df0389072e0e582aa838b0d4c0e240bd813602f414a409b81ea114c47e809b03b60d740e980eb029a1e6c0d081ab0f56133c1dd84d88137026c20983428137011447e800507ca026c1da86f70286051c0e582c6813703d43fe88fd08ea0fc419c809b008a001411983e502860b5c0a385fa81370d4c04d42d788ae23cc2b2852b05ad0b862f08655119e18d207ac2e1089a0f941d5830701ea1cda183c3e9046e0c1a1f4c3e505c211341d583e884bf12ec12f43e98cea19ec34083490e810f7e2b2852b07350f5e1b087b908de22421e9c5e1089617d42b485ee833f067c17f875a8783104c2878037059d0b86170863486b3092c1ac42e188b60eac08082e10ca90eae183801508ea0724289817303a50e6e3c98640860f1824080839b07460c1a1cdc32107ca0e6a1cec77b0e6d0e6e3bd83998202) (ReplayFast.packedGroup 6 0x12e432a80790096169430d82f507ca11f42b2856d096a120c3ea80aa8097186c2d280e50c82192c025820508fa15942b684b50a56120c1cd80b304660b64161802d012a02ba025c61b0b4a03943b38608808312ec00a402f896e1994191802f0ed603fc32e402f896e199425c86550976186c074833f08fa15b4241838106ca0e0c16c856f0962159c225833d03fa060c07d845e801b0cdc1668419001a0a442f3845f080100a607286d508fa0784037856c80330cbc1514013850a18a2008c453012d00360bd8584800310f40038923090e104c006837d058a092400886db056e06b405f862904f2066c18780010c95004624382a3059500362488007054a104c0a2800d002205541db815902f205ec26e82c305220b640fb8199106e045c066805905aa006406a804a802300342498441087a10d421f8413008209140c480110fde05b2008c177032e055c0938116801b10f43a38493090e001c209800d02d6153c01786db010500362498007082600340b48837002205cc014400d801a001c0098837002201640c080288027001c009817d00a1004e2438491076e104c15c88f9000e251c1528419086a10f41ec8837022e0154009405180b620da022c0c9023d004e11480810359003649e80170022004c0c083fb00b1001e22981dd0076001c04d80070a8e077414b805f00760034022848d000e151c0ee829700be00ec2298051001e091416087a90aa208ba028c16f0339011624680070a8e077414b805f08a610e421d84370e8e011421487b908fe09241d283f0808b001c052400d8146078a003c04500a200340058007072211a2028c04500760774209845300a20e3c495875c80a300ec2098577008a07742098453072a0a9c1c68099001e2572022c0f300a2027c1db84ad016e03ac02282e6816f027c052c03b03ba151c14b805f0147003c16080a0813f077401d80a480a300ec20982cf06fa077405180510a8e017c14b405180a2062c2c2405186fa114c0ee815502f205dc3ae809704221bb2020c45304ca123c224402180120084020809f023101060208114809f029c00580b7030205ec0278011099e073c02840b7818a18a40038487087a10d4005800d018e020c10e88f9100607dc1ec8229033209d405b40c7818a01643148117018e005c00981790329031e0cb8487087a10d4003800b001a23e440183d9045204bc05bc0b7017d03163148007090e002c006817702e205f40088117009e005c0bf8933052223e440184cf053e01640fb82290332014415282d5055e034c38780cc8183076c22984850976025a007c111021e003a001c00304b902e620888e681130b7c04686e70dba04e409780890f8902d642487e10116218a059c0e510750296209895c81470af400781110851027e397879a81370d8c2088812812f0d8c0514085889e190203fc24504a61fd203cc79f0ca901b608685e680d71f94178405d888e0292024c38504790116146828f095901060b1887c807b017439080c0805716941a78640800b00541f28005007a1054015835f08aa23dc035403d8082101c022845b00790116203804100560014022835f080e11e423b83cf0efa159411982ef0aae1c74278829107910116022825b027e1792022c13f0b190106190802b8056101c0dc86e5007b164c0af8604805700ac002813100d601241b9882c805700ac203803d03721b94020402b875a00ac022406b8056199a024c18708fa1904325856505d214ac3ea8300808b04f439a826a8083177c302840f02bd00f62c685930b36167c207811a8057169401588f3000a101c2b28563094a1d04415834b0c8200f413b877c807b11540ec8415053a025a015c5e708ae19aa002c63507ca16941a8840d000a042c1d74005800a00aa01bc04d03bd001601b803d000a08141ce4037864200dc2e2803d040a1cdc002c0050d5d00de01e82050082011424483d100da00da022c40707fd010601e82050746101c3a0403d803e0052013c487090a0e2c00b808301a202d4000401f804e007c44b8027007a009c002801f0db211d41f78342803f009c0f78041004e0f9402284bb08ea062c00f4041800a009c1f28045090a0ff4024841704be107c02080bc8093009c1f2823700890106020895f013501160138045009215841b286550a4a1692024c0270ffa0116304804900d60114231406b800a171c3578736809306f40134045881a18d2013c667000a11d42a28635008a00ac02488f30aca15343638026808b00ac31a832108ae0112024c65502b61902022c21b0c8100ae002865c804f0c8c314401f83b6072410a401b83b60a9a002c47501ea006c0028027003e0e7c3a287b9048e1fd43f6802a803f00141cf80270f72104c0dd80f5009a11c44ae801f008a09640b3822302ea048c1ec403f83ba07ca013c02707ca17840248005004e0d641f2801b01ea11d40e685e1031a00fc39b40498642027a01fc10906420a2c17181fb0455009e002802707da006c23a83e5031a073445188b908ea07341f681331019009e00d8475000a0f941cf80f508a606340e682c703ce00fc359862d0d0e0dc401386e2807f0f9416381e7060a1e1426d4027879a06ca002c027000a021401f824b07ad00fe03c83e5007d0016013801b01ea11d4024800500fe0f5c12a846d07e219fc035850e80ff))) (q (q (ReplayFast.packedGroup 6 0x1dc0e0805500fa14f410580270116025c26a803b000e195201dc09d0f7e16ac0f485dc800f001402a84bd01c221343db8035002601144228849108e0b8c185830f055a140c4258007115e0da4322402782fe1b9a00bc0050656008c05f809f0002005c02e819b00760664265868d004e0e8204fc05500fa1f5406b4017800a070421a857f04c2008c18781f703ea0a441988017106e246c000884080830094020405d80ba02fa04ac0950fa1026e00286550656027430d80e901e61f6a04cc8b3008e22c204bc32b0009025640f83311045024e23687f500dd01b641382890fa501760cd80490359016601f866280af0a1c314404984f218a2023c27b0c51011613e8628807f0f84314403d87ce18a201dc2750c5100d6141862880670cbc050402b85ea192a011c4870c95008621f805c803f0ddc325401b8bf2061434740158036192a003c2cd0c950006000848f03b6062c0b3819d091a045c0538007008a08640bd8046800f121c101829f002d0006053848703b60004003801711f20054314801f123e0ac4114401f803e076c00b8491090e123c02c803509ce08f200fc49103b608340ae875701850056243829f0922121c191803b006a0122003c2030402015a000c485000e000400a8017040608040be8045022e011c21183ed0fe50056243829e80030004171801d035900061ae801f002a12fc01f80bd0002029c1008032803f0c9c02a83290046076c1ae80eb097e008400f825701e20fcc0ea8271118e00f40154041808201b2047c0410501008602080208037010400d408b808207fa041c04106310206020831480d30104034407f80820be2030c04100c101ee020876880ef01041044075808203f2039c041094501be020844880bb0104221805c80bf0d5c325402380820d7407584bf03b2105402f87e700760a6414e80230e5e04644ae406b847218a2020c451000900763d186548003000425f803f0082053400e806a80db1214089400186b6000400a406b8826000411d406384e618a202fc03b09c5016e19980b480b325bc0b64057822e01140654055864a0012029c1030c510146229807f062100360068592801300241c2404b82ea1bfa021c8610fbe022c422404186ba0dfa01cc3a7024100160028664806703b40e9402f846a18a2016c08d0352023a015c18b029900a6229876e801b01d4300400587ca00a408080510b4a00ac006864b000a19040de80530ca900a60028641001a00a4325402b800a1904006864b0682199c015845f0e7100ae333802b006600b2015c66707ca23cc2b188dd0aca14dc006864b000a19043cc8575099a07440f283650c12195430d804d005e0a4447c802b09de1d441ae80eb01261e6a016c66707ca23cc2b2852b005a104c22b80050c82003432583410eaa0f1c314839b046a18d4003802b07ea1aa2017c02d0826199c00684530f3207840f280170c3600bc1aa8293005500ce119800d000a0f7c16e402f805a114c05c84bf04c500ae3338457001a192c00286410b4a025427785390a76159c25784770e320152014c47d0aca0d043c8401588a60cea006c00d02020f9400280770c8100360168411090e114c00286410052182400a800d000e03041aa85e70cce13f432a400d805218240c783e5000a00ac006866711e61d040f4856507ee238a006c00d01f100a61f28357005a114c002802f0b4a00ac1ff845f0066195401c8667001a11b411380290c3500e60198655000a0f9423e8565005e169401584b506ae190422b80e10baa0d9428580930faa02b2019c00507ca11f401785a500560ffc22f856f09620d5c0168411090e0cbc229837b0cf2186c019866704c6201403d841d019d00ce031803309f500be1f2847d0aca155c2808357005a0014320800700a2179c09f802f0522100c212842d084e075c3d38654805f00141b584db0cce01e439c402d8cba00b432a853f005e0c9c314402f800a190423e85650a9a173a016c3e5000a19041a386eb0e6d00161f280050c6a0c8432a834907310016002802d0dd600bc0258666805f00bc325802d0cba00141f28455001a12143f385e708fa15942ab84d104a100be01683e50dd60c8432a833f0e6d0016016865d06be115400282050dd6015c333802f0c36089c36c85e7083204fc0368242805b00b412783e508fa159426180430a32042c00385e700a2010433380c10d6e0542016c321007201c412783e5082216941af8655069601ac070847d0a4a15941b284b50f0202c4049802d0e4e1e1a02bc3450b4a0d2c39c404b87ca23cc2b285570a9a115c020865d0e0e039c03640418642093c02185190216001c2f3845507ca23cc2b188dd0aca155c28084c30caa1d04054813f067e18240a9864b005a121c1778779058204ec3d686628067037c2d2402f868a1694006832308d618a401483e307ba0f6c32e836d0cc5003622582a5094a12e425d86550c360104102847d0aca15b42b784b5090612c400685a5069603943c486d5070607f406c82c900ae03dc49283bf12960de4072836f0e4a025403984f5029e00ca006c4b90caa012c25d8041040a11f42b784b10aca155c236861b092e00bc32582ef06ee03a436b81fd03c2060c0064055840a1822025c4bb002a012c25c80790896081423e856506f20146375800708bd012e24a84970976) (ReplayFast.packedGroup 5 0xc2c1848021001e001c0098039008a000445f40278012121402383b300fe006c01980250032001404b8011004e0c2c184802f000e004c0d38099025a2302013c009090a011c1d9807f0296020c1dc80050022007400b804100f607e402681a103461be40b4802f003f009c044401b8012007c015801a8033121411280190056024a023c0050012004409a80238012069c0bf8022802b005400440438012004402940098006002201dc055044600940da80510eed004e00380470026234446a833110e5006e01781a100f5001602580048003000400d4037800203ca01ac001006d00be2308004805300044a84027800202ea011c7310009007625b8004802f119c00240158002070a008c4810009003600186548017000430d40098002026a003c06d000e012404a40079036205c19887ce80070ca40024001800a0cac00080030822197420a85e7000a027401e86f1022a1fc424087ea80070014194832b003a000a000c00506560ca432a800300aa01e43d18641013a002c32e8001000e08cc031800900fa1f542b8802300be14f401387bc8013001410784bd03b60044027826f03350006002805506560ca432a8003010a1e8c03c84bd0a6610bc245800903b60044000845f070d002600283290caa0154004400b800a0cac19480550c8201e401e806b000e14bc1e185f280131f542d280e10121001e0028055097a0c0c17f80150fa9000e0028009000e0c4c18b830d06520cac2328055013a005c01481c100ca207441288270fa60b8c16982a5010e248400580670f8601bc0068003102a087c01783c504d2145428f82210ab22082017c005000e00a40e08329002e0cac04e8009104a021c17189210f861194186806700de0ea4006c0050382119402a84bd073e104403484330ff610c408e800c80530014240832b013a00ea00bc005002e12040534009800a001c18b830d06560f6c00b803d07b6016432e81490051001e002804307b6005c00381db0656015425e8009007a19743208011005e18d2004c00500aa0ca403c86550012036c021832b00b20e0c2a184c9013a00f402b865d04c20faa004c00508ca010c1ed80170656015401a805b001201641cf806106390026002804307b612f400381db006a016c11f83290caa0cac02a84ab0012014c187812880870014195809d008600d44124043800a120401dc80b006b0014195832905cd001e002832901de001419486550076120402a807d0656016c04680070b4a03843ea87b7006a010a003c00509020cac19482e3056a0acc003403b800a015403e832b06520b9c3e04027800a120424f84a1000f01543ea8005002e)) (q (ReplayFast.packedGroup 3 0x23a004c003001a005401b80710011004600086670cc6016420d84231119003600086670016025c04e800d0a122002006c0e9001900060008014801300b4004400f834e0022003c011001100160d080088003008c004801100aa001c04b800102ca001409a4007812e000c1738007012e010a003c009012e0074242830f045a02040d0802e8003011c04b8003003a12141d983b900fe052c00d8033000200a417182b7056600c401a80728003002402383b30036009400c848500fe052c04183b9000a025c008801d002e00cc013800100ea010403d81f9007601340d1831f0df2007c0b440018012025c01f801105ee) (ReplayFast.packedGroup 1 0xe000c000866703ca002a001c0030caa005400b800b01d2025c04e80370022002401e865d073e047c3ee8005001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15740 : (runProg 6 (evenMask 217) (s15740,get4 s15740 0) p15740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s15740 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6834 u68 68),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1637,(R (R u53 Z2743 53) u61 61),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7445 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1831,(R u108 Z3117 108),(R (R Z5507 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R Z2159 u44 44),Z3591,Z6068⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z2477 u44 44) u64 64),Z3879,Z6504⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6872 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z1672 1),(R u87 Z2869 87),(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z7520,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,(R (R Z1922 u69 69) u117 117),(R u126 Z3209 126),Z5715⟩,⟨Z958,(R u108 (R u107 Z2269 107) 108),Z3675,Z6192⟩,⟨Z1368,(R u121 Z2541 121),(R (R Z4946 u26 26) u90 90),Z6644⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z7072 u28 28),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1741,(R u121 Z2960 121),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z701,Z7725,Z701,Z701⟩,Z1975,(R Z3315 u120 120),(R (R Z5820 u56 56) u120 120)⟩,⟨(R u87 Z1050 87),(R u62 Z2354 62),Z3759,Z6276⟩,⟨Z1427,Z2611,Z5002,(R Z6743 u68 68)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7194,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1765,(R u121 Z3045 121),(R (R Z5407 u26 26) u90 90)⟩,⟨(R u12 Z771 12),Z2067,Z3425,(R Z5984 u68 68)⟩,⟨Z1118,(R u126 Z2393 126),Z3854,Z6420⟩,⟨Z1553,(R u20 Z2676 20),(R (R Z5197 u26 26) u90 90),(R Z6788 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6841 u28 28) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1643,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z5324 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u12 Z547 12),Z7459,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u108 Z1846 108),(R u62 Z3191 62),Z5637⟩,⟨Z859,(R u108 (R u107 Z2216 107) 108),Z3616,Z6109⟩,⟨(R (R Z1206 u23 23) u56 56),(R u108 Z2487 108),Z3883,Z6524⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6917,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u65 Z1695 65),(R u57 Z2941 57),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z657,Z7564,Z657,Z657⟩,Z1934,(R (R Z3232 u61 61) u64 64),Z5732⟩,⟨(R u20 Z973 20),(R u108 (R u107 Z2274 107) 108),Z3707,Z6216⟩,⟨Z1373,(R Z2556 u117 117),(R (R Z4951 u26 26) u90 90),Z6672⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z7077,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,Z1750,(R u121 Z2964 121),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7749 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1986 7),Z3326,(R (R Z5840 u56 56) u120 120)⟩,⟨Z1079,(R u62 Z2362 62),Z3764,Z6304⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z2645,(R (R Z5009 u56 56) u120 120),(R (R Z6754 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7252 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1791 u3 3) u43 43),(R u121 Z3055 121),(R (R Z5417 u26 26) u90 90)⟩,⟨(R u12 Z777 12),(R u57 Z2089 57),Z3451,(R Z6000 u68 68)⟩,⟨Z1126,Z2404,Z3861,Z6440⟩,⟨(R u29 Z1566 29),(R u20 Z2686 20),Z5258,(R Z6795 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6856 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1651,(R u126 Z2815 126),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z7491 u28 28),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,Z1871,(R u126 Z3198 126),Z5661⟩,⟨Z909,(R u108 (R u107 Z2221 107) 108),Z3633,Z6128⟩,⟨(R u121 Z1276 121),(R u108 Z2498 108),Z4929,Z6572⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6957,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1706,(R u121 Z2949 121),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R Z678 u30 30),Z7616,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1957,Z3259,Z5741⟩,⟨(R u20 Z980 20),Z2310,Z3713,Z6240⟩,⟨Z1379,Z2592,Z4981,(R Z6717 u68 68)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7096,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1756,(R u126 (R u121 Z2992 121) 126),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7821,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1993 7),Z3372,Z5890⟩,⟨(R Z1098 u30 30),(R u62 Z2368 62),Z3780,Z6324⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z2655,(R (R Z5018 u56 56) u120 120),(R Z6774 u68 68)⟩⟩,⟨⟨⟨Z440,Z7302,Z440,Z440⟩,Z1818,(R u121 Z3059 121),Z5456⟩,⟨(R (R Z808 u72 72) u79 79),(R u121 Z2117 121),Z3458,(R Z6020 u68 68)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R u107 Z2428 107),Z3866,Z6460⟩,⟨(R u87 Z1597 87),(R (R Z2717 u84 84) u120 120),Z5267,(R Z6804 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6864 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1656,Z2825,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z632,Z7507,Z632,Z632⟩,Z1902,(R u126 Z3203 126),(R (R Z5705 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u108 (R u107 Z2225 107) 108),Z3649,Z6172⟩,⟨Z1358,Z2507,(R (R Z4941 u26 26) u90 90),Z6592⟩⟩,⟨⟨⟨Z292,(R Z7043 u28 28),Z292,Z292⟩,Z1726,(R u121 Z2956 121),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨Z691,(R Z7695 u28 28),Z691,Z691⟩,Z1971,(R u126 Z3293 126),Z5777⟩,⟨(R u20 Z989 20),Z2344,Z3737,Z6260⟩,⟨Z1390,Z2605,Z4990,(R Z6735 u68 68)⟩⟩,⟨⟨⟨Z387,(R Z7132 u28 28),Z387,Z387⟩,Z1760,(R u57 Z3020 57),(R (R Z5402 u26 26) u90 90)⟩,⟨(R u7 Z725 7),Z2030,Z3385,(R Z5968 u68 68)⟩,⟨Z1108,(R u126 Z2384 126),Z3823,Z6404⟩,⟨(R u126 Z1541 126),Z2665,Z5046,(R Z6782 u68 68)⟩⟩,⟨⟨⟨Z484,Z7412,Z484,Z484⟩,Z1824,(R (R Z3093 u28 28) u64 64),Z5487⟩,⟨(R u65 Z840 65),(R u121 (R u107 Z2125 107) 121),Z3528,Z6048⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z2451 u79 79) u103 103),Z3875,Z6476⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u53 Z2729 53),(R (R Z5304 u56 56) u120 120),(R Z6815 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6837 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1638,(R (R u53 Z2744 53) u61 61),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z7446 u28 28),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1834,Z3119,Z5610⟩,⟨(R u65 Z853 65),(R Z2162 u44 44),Z3596,Z6076⟩,⟨Z1182,(R (R Z2480 u44 44) u64 64),Z3880,Z6508⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6875 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z1689 65),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨Z652,(R Z7529 u28 28),Z652,Z652⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R u126 Z3210 126),Z5716⟩,⟨(R u87 Z961 87),(R u108 (R u107 Z2270 107) 108),Z3689,Z6200⟩,⟨Z1369,(R u121 Z2542 121),(R (R Z4947 u26 26) u90 90),Z6652⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z7073,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1743,(R u121 Z2961 121),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z702,(R Z7741 u28 28),Z702,Z702⟩,Z1976,Z3318,(R (R Z5829 u56 56) u120 120)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u62 Z2356 62),Z3760,Z6284⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z2612,Z5004,(R Z6746 u68 68)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7197,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1787 u3 3) u43 43),(R u121 Z3046 121),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z772,(R (R Z2077 u103 103) u120 120),Z3434,(R Z5988 u68 68)⟩,⟨Z1119,(R u126 Z2394 126),Z3858,Z6424⟩,⟨(R u29 Z1554 29),Z2680,(R (R Z5198 u26 26) u90 90),(R Z6791 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6843 u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1644,(R u62 (R u53 Z2781 53) 62),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u12 Z548 12),Z7466,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u108 Z1852 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5640 u56 56) u120 120)⟩,⟨Z864,(R u108 (R u107 Z2217 107) 108),Z3619,Z6112⟩,⟨(R u87 Z1210 87),Z2489,Z3886,Z6528⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6922 u28 28),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u65 Z1698 65),(R u57 Z2945 57),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨Z663,(R Z7578 u28 28),Z663,Z663⟩,Z1950,(R (R Z3233 u61 61) u64 64),(R (R Z5735 u56 56) u120 120)⟩,⟨(R u20 Z974 20),(R u108 (R u107 Z2276 107) 108),Z3708,Z6224⟩,⟨Z1374,Z2560,(R (R Z4963 u56 56) u120 120),Z6680⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7079,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1752,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z710 7),Z7798,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1987 7),Z3328,(R (R Z5851 u56 56) u120 120)⟩,⟨Z1082,(R u62 Z2364 62),Z3775,Z6308⟩,⟨(R (R Z1445 u76 76) u84 84),Z2646,Z5011,(R Z6759 u68 68)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z7270,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u107 Z1799 107),(R u121 (R u107 Z3056 107) 121),Z5435⟩,⟨Z800,(R u57 Z2093 57),Z3452,(R Z6004 u68 68)⟩,⟨Z1127,Z2405,Z3862,Z6448⟩,⟨(R u87 Z1584 87),Z2694,Z5260,(R (R Z6796 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6858 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1652,(R u126 Z2816 126),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨Z599,Z7496,Z599,Z599⟩,(R u53 Z1879 53),(R u126 Z3199 126),Z5670⟩,⟨(R (R Z911 u84 84) u90 90),(R u108 (R u107 Z2222 107) 108),Z3642,Z6136⟩,⟨(R u121 Z1277 121),(R u108 Z2499 108),(R (R Z4937 u26 26) u90 90),Z6576⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6980,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1712,(R u121 Z2951 121),(R (R Z5367 u26 26) u90 90)⟩,⟨⟨Z679,Z7625,Z679,Z679⟩,Z1961,Z3260,Z5761⟩,⟨(R u20 Z982 20),(R Z2320 u61 61),Z3715,Z6244⟩,⟨Z1381,Z2596,Z4984,(R Z6719 u68 68)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7105,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1757,(R u126 (R u121 Z2996 121) 126),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),Z7825,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1995 7),Z3373,(R Z5956 u68 68)⟩,⟨(R Z1101 u30 30),(R u126 Z2377 126),Z3782,Z6328⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z2659,Z5020,(R Z6777 u68 68)⟩⟩,⟨⟨⟨(R u12 Z451 12),Z7381,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1819,(R u121 (R u107 Z3060 107) 121),Z5457⟩,⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R u121 Z2119 121),Z3501,(R Z6024 u68 68)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2430,Z3868,Z6464⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z2718 u84 84) u120 120),Z5287,(R Z6807 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6866 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1658,(R u53 Z2836 53),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z7510,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,(R (R Z1919 u69 69) u103 103),(R u126 Z3206 126),Z5709⟩,⟨(R (R Z916 u84 84) u90 90),(R u107 Z2230 107),Z3651,Z6176⟩,⟨Z1359,(R u57 (R u53 Z2512 53) 57),(R (R Z4942 u26 26) u90 90),Z6600⟩⟩,⟨⟨⟨Z293,Z7048,Z293,Z293⟩,Z1729,(R u121 Z2957 121),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z693,Z7705,Z693,Z693⟩,Z1972,(R u126 Z3294 126),(R (R Z5780 u56 56) u120 120)⟩,⟨(R (R u20 Z996 20) u28 28),Z2345,Z3741,Z6264⟩,⟨Z1391,Z2607,Z4995,(R Z6737 u68 68)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7143,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1761,(R u57 Z3022 57),(R (R Z5403 u26 26) u90 90)⟩,⟨Z758,Z2041,Z3386,(R Z5972 u68 68)⟩,⟨Z1113,(R u126 Z2388 126),Z3824,Z6408⟩,⟨(R u126 Z1542 126),Z2666,Z5050,(R (R Z6783 u28 28) u68 68)⟩⟩,⟨⟨⟨(R (R Z487 u76 76) u90 90),Z7421,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1825,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5491 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R u121 Z2126 121),Z3550,Z6052⟩,⟨(R u87 (R u71 Z1171 71) 87),Z2454,Z3876,Z6484⟩,⟨(R (R Z1631 u28 28) u64 64),(R u53 Z2735 53),(R (R Z5311 u56 56) u120 120),(R Z6816 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6839 u28 28) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1639,Z2772,(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R u107 Z535 107),(R Z7448 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1837,(R u126 (R u121 Z3151 121) 126),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R u108 Z2177 108),Z3613,Z6084⟩,⟨(R u20 Z1193 20),Z2484,Z3881,Z6512⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6876 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z1692 65),(R u57 Z2939 57),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨Z653,Z7539,Z653,Z653⟩,Z1924,Z3211,Z5725⟩,⟨(R (R Z967 u67 67) u84 84),(R u108 (R u107 Z2271 107) 108),Z3690,Z6208⟩,⟨Z1370,(R u121 Z2547 121),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z6656⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7074,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1744,(R u121 Z2962 121),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z703,(R Z7743 u28 28),Z703,Z703⟩,(R u7 Z1981 7),Z3319,Z5831⟩,⟨Z1076,(R u62 Z2358 62),Z3762,Z6292⟩,⟨(R (R Z1442 u84 84) u90 90),Z2613,Z5005,(R Z6751 u68 68)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z7200,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1788 u3 3),(R u121 (R u107 Z3047 107) 121),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z774,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3437,(R (R Z5992 u28 28) u68 68)⟩,⟨Z1121,Z2401,Z3859,Z6428⟩,⟨(R u29 Z1557 29),(R u20 Z2681 20),(R (R Z5201 u26 26) u90 90),(R Z6793 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6846 u28 28) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1649,(R u62 Z2789 62),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R u12 Z551 12),Z7488,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u108 Z1858 108),(R u126 Z3195 126),Z5642⟩,⟨(R u20 Z877 20),(R u108 (R u107 Z2219 107) 108),Z3620,Z6120⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z2490,(R (R Z4921 u26 26) u90 90),Z6532⟩⟩,⟨⟨⟨Z247,(R Z6936 u28 28),Z247,Z247⟩,(R u65 Z1701 65),(R u57 Z2946 57),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨(R Z675 u30 30),Z7586,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1951,(R (R Z3234 u61 61) u64 64),Z5737⟩,⟨(R u20 Z976 20),(R u108 (R Z2294 u76 76) 108),Z3710,Z6232⟩,⟨Z1375,Z2581,Z4979,Z6688⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7080,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1754,(R u62 (R u57 Z2970 57) 62),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),Z7801,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1990 7),Z3337,(R (R Z5860 u56 56) u120 120)⟩,⟨Z1088,(R u62 Z2365 62),Z3776,Z6313⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2649,Z5013,(R Z6762 u68 68)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7297 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u107 Z1805 107),(R u121 Z3057 121),Z5437⟩,⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R u121 (R u107 Z2112 107) 121),Z3454,(R Z6008 u68 68)⟩,⟨Z1128,(R Z2423 u43 43),Z3863,Z6452⟩,⟨Z1586,Z2695,Z5262,(R Z6801 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6861 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1654,(R u126 Z2818 126),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R u29 Z609 29),Z7498,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u53 Z1885 53),(R u126 Z3201 126),(R (R Z5695 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u108 (R u107 Z2223 107) 108),Z3644,Z6148⟩,⟨Z1341,Z2500,(R (R Z4939 u26 26) u90 90),Z6580⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6990,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1723,(R u121 Z2954 121),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z680,Z7630,Z680,Z680⟩,Z1962,Z3263,(R (R Z5765 u56 56) u120 120)⟩,⟨(R u20 Z983 20),Z2336,Z3733,Z6248⟩,⟨Z1386,Z2598,Z4985,(R Z6720 u68 68)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7126,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1758,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z720 7),Z7830,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1996 7),Z3382,(R Z5960 u68 68)⟩,⟨Z1103,(R u126 Z2380 126),Z3801,Z6332⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z2660,Z5036,(R Z6779 u68 68)⟩⟩,⟨⟨⟨(R u12 Z453 12),Z7398,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1821,Z3071,(R (R Z5461 u56 56) u120 120)⟩,⟨(R (R Z810 u72 72) u76 76),(R u121 (R u107 Z2121 107) 121),Z3505,(R Z6028 u68 68)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R u107 Z2433 107),Z3873,Z6468⟩,⟨Z1606,(R u53 Z2722 53),(R (R Z5295 u56 56) u120 120),(R (R Z6808 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6867 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1659,(R u53 Z2839 53),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z7512 u28 28),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u126 Z3207 126),Z5710⟩,⟨(R u20 Z926 20),(R u107 Z2233 107),Z3654,Z6184⟩,⟨(R Z1363 u28 28),(R u57 (R u53 Z2518 53) 57),(R (R Z4944 u26 26) u90 90),Z6632⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z7051,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1734,(R u121 Z2958 121),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z699,Z7707,Z699,Z699⟩,Z1973,(R u126 Z3303 126),Z5782⟩,⟨Z1023,Z2346,Z3754,Z6268⟩,⟨Z1392,Z2608,Z5000,(R (R Z6738 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7191,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1762,(R u57 Z3029 57),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u12 Z764 12),(R Z2053 u56 56),Z3388,(R Z5976 u68 68)⟩,⟨Z1114,(R u126 Z2390 126),Z3830,(R Z6412 u28 28)⟩,⟨(R u126 Z1546 126),Z2674,(R (R Z5055 u56 56) u120 120),(R Z6784 u68 68)⟩⟩,⟨⟨⟨(R (R Z489 u76 76) u90 90),Z7442,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1828,(R (R (R Z3097 u28 28) u44 44) u64 64),Z5498⟩,⟨(R u65 Z845 65),(R u121 Z2128 121),Z3579,Z6056⟩,⟨(R u87 (R u71 Z1172 71) 87),Z2458,Z3877,Z6492⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u53 Z2740 53) u61 61),(R (R Z5314 u26 26) u90 90),(R Z6818 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6840 u28 28) u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1640,(R u62 (R u53 Z2777 53) 62),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z7451 u28 28),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R Z1840 u44 44),(R u126 (R u121 Z3156 121) 126),Z5631⟩,⟨(R u65 Z856 65),Z2187,Z3615,Z6104⟩,⟨(R u20 Z1199 20),(R u108 Z2485 108),Z3882,Z6516⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6881 u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,(R u65 Z1694 65),(R u57 Z2940 57),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨Z654,Z7559,Z654,Z654⟩,Z1927,Z3231,(R (R Z5729 u56 56) u120 120)⟩,⟨(R u20 Z971 20),(R u108 (R u107 Z2273 107) 108),Z3696,Z6212⟩,⟨Z1372,(R u121 Z2548 121),(R (R Z4950 u26 26) u90 90),Z6664⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7075,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1746,(R u121 Z2963 121),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z704,(R Z7746 u28 28),Z704,Z704⟩,(R u7 Z1984 7),Z3322,(R (R Z5836 u56 56) u120 120)⟩,⟨Z1077,(R u62 Z2360 62),Z3763,Z6300⟩,⟨(R (R Z1443 u76 76) u90 90),Z2632,Z5006,(R Z6753 u68 68)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z7248 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z3048 121),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u12 Z775 12),(R (R (R Z2081 u72 72) u103 103) u120 120),Z3439,(R Z5996 u68 68)⟩,⟨Z1124,Z2403,Z3860,Z6432⟩,⟨Z1560,(R u20 Z2682 20),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z6794 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6854 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1650,(R u62 Z2790 62),(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R u12 Z557 12),Z7490,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u108 Z1861 108),(R u126 Z3197 126),(R (R Z5644 u56 56) u120 120)⟩,⟨Z897,(R u108 (R u107 Z2220 107) 108),Z3632,Z6124⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2495,Z4926,(R Z6533 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6954,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u65 Z1704 65),(R (R u57 Z2948 57) u61 61),(R (R Z5365 u26 26) u90 90)⟩,⟨⟨(R Z676 u30 30),(R Z7595 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1954,Z3258,(R (R Z5740 u56 56) u120 120)⟩,⟨(R u20 Z977 20),Z2295,Z3712,Z6236⟩,⟨Z1378,Z2582,Z4980,Z6708⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7093,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1755,(R u62 (R u57 Z2971 57) 62),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),Z7810,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1992 7),Z3339,(R (R Z5861 u56 56) u120 120)⟩,⟨Z1092,(R u62 Z2367 62),Z3778,Z6316⟩,⟨(R u29 Z1461 29),Z2651,Z5014,(R Z6772 u68 68)⟩⟩,⟨⟨⟨Z436,Z7301,Z436,Z436⟩,(R (R Z1814 u67 67) u103 103),(R u121 (R u107 Z3058 107) 121),Z5441⟩,⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R u121 Z2115 121),Z3456,(R Z6012 u68 68)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z2427 u43 43),Z3864,(R Z6456 u28 28)⟩,⟨(R u87 Z1588 87),(R (R Z2714 u84 84) u120 120),(R (R Z5265 u56 56) u120 120),(R Z6803 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6863 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1655,(R (R Z2821 u117 117) u120 120),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u29 Z615 29),Z7499,(R u29 Z615 29),(R u29 Z615 29)⟩,(R Z1893 u5 5),(R u126 Z3202 126),Z5696⟩,⟨(R Z913 u84 84),(R u108 (R u107 Z2224 107) 108),Z3645,Z6168⟩,⟨Z1352,Z2504,(R (R Z4940 u26 26) u90 90),Z6584⟩⟩,⟨⟨⟨Z290,Z7042,Z290,Z290⟩,Z1724,(R u121 Z2955 121),(R (R Z5372 u26 26) u90 90)⟩,⟨⟨Z689,Z7641,Z689,Z689⟩,Z1963,(R u126 Z3291 126),(R (R Z5771 u56 56) u120 120)⟩,⟨(R u20 Z986 20),Z2342,Z3735,Z6252⟩,⟨Z1388,Z2602,(R (R Z4988 u56 56) u120 120),(R Z6733 u68 68)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7128 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1759,(R u57 Z3019 57),(R (R Z5401 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R u7 Z1997 7),Z3384,(R Z5964 u68 68)⟩,⟨Z1105,(R u126 Z2382 126),Z3803,Z6356⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z2663,Z5041,(R Z6780 u68 68)⟩⟩,⟨⟨⟨Z473,Z7409,Z473,Z473⟩,Z1822,(R (R Z3092 u44 44) u64 64),Z5481⟩,⟨(R u1 Z823 1),(R u121 (R u107 Z2123 107) 121),Z3512,Z6040⟩,⟨(R u87 (R u71 Z1167 71) 87),(R u107 Z2439 107),Z3874,Z6472⟩,⟨Z1614,(R u53 Z2723 53),Z5297,(R Z6813 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6869 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z1663 1),(R (R Z2850 u23 23) u56 56),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7517,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u126 Z3208 126),(R (R Z5714 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u23 23),(R u107 Z2241 107),Z3663,Z6188⟩,⟨(R Z1364 u28 28),(R u121 Z2535 121),(R (R Z4945 u26 26) u90 90),Z6636⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z7071,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1735,(R u121 Z2959 121),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z700,Z7713,Z700,Z700⟩,Z1974,(R u126 Z3306 126),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u62 Z2351 62),Z3756,Z6272⟩,⟨Z1393,Z2610,Z5001,(R Z6739 u68 68)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7192 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1764,(R u57 Z3031 57),(R (R Z5406 u26 26) u90 90)⟩,⟨(R u12 Z770 12),(R Z2055 u56 56),Z3390,(R Z5980 u68 68)⟩,⟨Z1116,(R u126 Z2391 126),Z3833,Z6416⟩,⟨(R (R Z1547 u90 90) u93 93),(R u20 Z2675 20),(R (R Z5193 u26 26) u90 90),(R Z6785 u68 68)⟩⟩,⟨⟨⟨(R (R Z490 u76 76) u90 90),(R Z7444 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1830,Z3102,Z5502⟩,⟨(R u65 Z847 65),(R Z2157 u44 44),Z3589,Z6060⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2463,Z3878,Z6500⟩,⟨Z1633,(R (R u53 Z2741 53) u61 61),(R (R Z5315 u26 26) u90 90),(R (R Z6829 u28 28) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15740 ok15740)
