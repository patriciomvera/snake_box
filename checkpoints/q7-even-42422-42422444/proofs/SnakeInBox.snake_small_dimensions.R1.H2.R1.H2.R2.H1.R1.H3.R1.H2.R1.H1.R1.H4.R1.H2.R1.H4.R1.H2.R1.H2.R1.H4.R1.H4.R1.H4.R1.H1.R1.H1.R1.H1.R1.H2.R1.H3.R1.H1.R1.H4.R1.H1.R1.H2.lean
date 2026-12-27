import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 14899675230) (lf 155653)) (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 180324806459400) (lf 8043735284817523802176) (lf 180324806459400) (lf 180324806459400)) (node (lf 7315497005) (lf 1130511270018580522) (lf 7315497005) (lf 7315497005))) (node (node (lf 106507) (lf 83571944275992) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 14630600794) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1144030862041235540) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7305541231908302716936) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 116557292929076) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909034) (lf 1117018059967332392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52233044189211) (lf 1103475376589717516) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 765688905285681164) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 981894675969933364) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321377) (lf 1130507970409906202) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 11811553302) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 105565599039546) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979607107) (lf 9150503904843137646664) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718439) (lf 16845766704) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 12885426187) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 17046683754) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1035951066711900256) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 9126985736) (lf 893021) (lf 893021))) (node (node (lf 83572884127876) (lf 1116994971498381370) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 7527109346167288709164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 137998641578004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 96766418878476) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293663) (lf 918817891967991832) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 116555346772020) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1130507970812559392) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 107762474844186) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654346) (lf 125357211287616) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928551710733) (lf 954875278302806092) (lf 59928551710733) (lf 59928551710733)) (node (lf 974931) (lf 1071961173174108222) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 15033524320) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 119852807651368) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726246480931749908) (lf 1130488177992351752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445858999802391134396) (lf 90169080578056) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1261025489527668744) (lf 1008922873824018516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953575599) (lf 9371864818334892130348) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 137999446966294) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 6272631656766815633428) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453030032) (lf 981868288764755992) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840311491) (lf 136347495776308) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 107762877497376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 123158993305676) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 16845979722) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 17046790270) (lf 3288473609) (lf 3288473609)) (node (lf 12819308723) (lf 954873077803057192) (lf 12819308723) (lf 12819308723)) (node (lf 2040033) (lf 1130512367248523272) (lf 2040033) (lf 2040033)) (node (lf 17249067201) (lf 855785093397463048) (lf 17249067201) (lf 17249067201))) (node (node (lf 10404369013426501148682) (lf 1035951068658057312) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 175926223028256) (lf 9371972904725949218860) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 138001997414422) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 101165807435798) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 14630469672) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 954865382698156090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084331) (lf 1130507971215212582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 107763280150566) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 111063828348996) (lf 548883)) (node (lf 10846892702916925472774) (lf 12482723892) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512009) (lf 981890278997311552) (lf 13490512009) (lf 13490512009)) (node (lf 1941677) (lf 16443064362) (lf 1941677) (lf 1941677))) (node (node (lf 1155211) (lf 327691) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (node (lf 1695945) (lf 1008926170412744794) (lf 1695945) (lf 1695945)) (node (lf 25233924212) (lf 5903624711100845686792) (lf 25233924212) (lf 25233924212))) (node (node (lf 12013756563) (lf 125351036878859) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 837764092583641132) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 134702523580428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 891789696731103244) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 954875276826345524) (lf 1597507) (lf 1597507)) (node (lf 1843361) (lf 1130525562596212762) (lf 1843361) (lf 1843361)) (node (lf 3424565) (lf 108863999754262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 8265123239698251857992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718383) (lf 134703329247300) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401546) (lf 13690830859) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 918828887084204072) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 6272613635771236352008) (lf 2056413) (lf 2056413))) (node (node (lf 116558232961156) (lf 1116998270033264704) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565801365676) (lf 9371783753541599313964) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810525) (lf 738671711003901972) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 1071957875780075532) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293649) (lf 7527109335172172431384) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 1026940568519524404) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426180) (lf 1130525562998865952) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 7231871362397781671968) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 9150566957436944203852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007667) (lf 13154295876) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 136347495333928) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 1130493675550572552) (lf 14832803989) (lf 14832803989)) (node (lf 14093884496544902529118) (lf 7305658325498614562824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268876937) (lf 116557293109332) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117023) (lf 9371900847131911159852) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 137999849668630) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 6494019607249497178132) (lf 3293467) (lf 3293467))) (node (node (lf 6644080675) (lf 9150611964845915668504) (lf 6644080675) (lf 6644080675)) (node (lf 112713432342661) (lf 8412580091001303466042) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012120989734) (lf 1130514568150859812) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244363) (lf 7453250307880231714852) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 123154362793995) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 136353133035596) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 16846143582) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 104465954128038) (lf 112157300195368) (lf 104465954128038) (lf 104465954128038)) (node (lf 2039961) (lf 16442785800) (lf 2039961) (lf 2039961)) (node (lf 2105569) (lf 1071957875511640072) (lf 2105569) (lf 2105569))) (node (node (lf 120409073901723) (lf 1144039658134208523) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 954865381221548084) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 2007062) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 10737680406) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275619) (lf 868392) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 8486484160886587736122) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 1130514568285077542) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162463) (lf 12349423658) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 122059079008326) (lf 1138821)) (node (lf 11745419427) (lf 14227767348) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 9371972915721065496640) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 138001058758704) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 425991) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (node (lf 1843405) (lf 9150612001129799385178) (lf 1843405) (lf 1843405)) (node (lf 1040507) (lf 693629111150755848) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 918836587893719098) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 981879282806980652) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 1130512367516958732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 6272631652368769122316) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 918817891967893528) (lf 14966595743) (lf 14966595743)) (node (lf 5570650179) (lf 1035940071326974004) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 1103472079396962336) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 882809985133166614) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 12483117114) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 8486511190180933402696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941681) (lf 2007224) (lf 1941681) (lf 1941681))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 1026915279751708712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 16845283350) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 7231844327605877866504) (lf 2105565) (lf 2105565))) (node (node (lf 1252013892092182534) (lf 1117002667811340360) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956063) (lf 8412616112101741101100) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 134702523645972) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 101165002047508) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454623) (lf 864774698452910104) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505150531) (lf 1026943867054456884) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604257418382180388) (lf 1130534359092019232) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 96767761055776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 123158724870216) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 1130514570432561222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 868359) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 981886979388424232) (lf 1466515) (lf 1466515)) (node (lf 1728711) (lf 1130496974085505032) (lf 1728711) (lf 1728711)) (node (lf 140203773386943) (lf 7305676339897124077576) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416458905) (lf 1035947770123173978) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 9371927868729675431980) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451359) (lf 96765278027798) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 891813891221798932) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 1143997876692402200) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150485882748046737466) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 1071946879522947108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359055) (lf 96768029491236) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760533807327459983364) (lf 10201686040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 125358553464916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695943) (lf 9371954912317672259668) (lf 1695943) (lf 1695943)) (node (lf 958517) (lf 630578716099051528) (lf 958517) (lf 958517))) (node (node (lf 1187977) (lf 918828887084204043) (lf 1187977) (lf 1187977)) (node (lf 12752142502) (lf 1144030862041055272) (lf 12752142502) (lf 12752142502)) (node (lf 14295834777) (lf 134699569823756) (lf 14295834777) (lf 14295834777)) (node (lf 3187075) (lf 8191237149027105013768) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621706) (lf 94568200896536) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 141300197744817) (lf 102261695397940) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371954918371161129118) (lf 1130491477735243802) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 11006148630) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 1026922976736215098) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288167125515646877738) (lf 1071947979034574886) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342687) (lf 12349472816) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 15435874356) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 8043699260418551283784) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 1103492971191943216) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887797121270329483274) (lf 12482723847) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 15435907174) (lf 12819243183) (lf 12819243183)) (node (lf 15101141137) (lf 9371981937213971415130) (lf 15101141137) (lf 15101141137)) (node (lf 2089211) (lf 101164196741128) (lf 2089211) (lf 2089211))) (node (node (lf 10182981044251920580612) (lf 1035930178205564986) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 94565113954348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 16442818572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7305658327697637818380) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619609754) (lf 8264916047727113371672) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14161584323) (lf 981901273039798324) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1103478676466827296) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 15972810774) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 112163071557696) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 9150620998433449492552) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1130514569895690302) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1144008871808172072) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 1103463281693196296) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 6272631650169745866760) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 1035940073810214988) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575611) (lf 8412634126500250615852) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 16442884116) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 828750302298767380) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821472912) (lf 918817893981454360) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1103478676735262756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 999900283084193824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 136352864600136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832738445) (lf 9371981929517390020684) (lf 14832738445) (lf 14832738445)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 16644104312) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 1144016568389681192) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1745097) (lf 1130507969201946632) (lf 1745097) (lf 1745097)) (node (lf 1148555359906676926) (lf 7231916385199915925512) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751483038) (lf 9150593961442522431532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321435) (lf 134702925594646) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 111060607123476) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 12885426216) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 8412634134196832010298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387475110) (lf 792724802137096230) (lf 130857387475110) (lf 130857387475110)) (node (lf 3490133) (lf 130852890460196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900799099506311300) (lf 981868290710913048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 9371972926716181774420) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 6124949611188743929864) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 94567328989228) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 1144034160575987752) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711753881) (lf 1130491476795719692) (lf 16711753881) (lf 16711753881)) (node (lf 3252619) (lf 111059801817096) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 1026926274868150324) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348640) (lf 1103478676064174106) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506477) (lf 792726996127137814) (lf 3506477) (lf 3506477))) (node (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 9372062984415078187066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 1130500274902138922) (lf 7315742797) (lf 7315742797)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 15973417070) (lf 286725)) (node (lf 125355869642884) (lf 11543593004) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 8265096213702441074752) (lf 13490512069) (lf 13490512069)) (node (lf 13429720636300764741676) (lf 1130512369530224682) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 15101190349) (lf 9372062998708729348180) (lf 15101190349) (lf 15101190349)) (node (lf 206716307161204) (lf 7453115184498247565320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1144039658134208552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398212635) (lf 1130496974353940492) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 792710503452557324) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 125354526933016) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 1026930672914726964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843421) (lf 1130511268944838682) (lf 1843421) (lf 1843421)) (node (lf 3309873) (lf 1071953475719790614) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3260783) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508168) (lf 109963645616186) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99739700883462732043010058) (lf 8412670170690432434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 1071953476592713776) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 12886040640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 139654620758136) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 7453178234893030866952) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 954846693886673028) (lf 900825487650652224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559227) (lf 8043618180232095678508) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 1130488178797658132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 855785093665898508) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 1008889885857579032) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 1117009263874179124) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130511269347491872) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 8191093047033168429088) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 126456722931776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 9150539935839179931724) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 15301640199) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 123151745187880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509764628) (lf 1103469878763061256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2089087) (lf 6494001586253917896712) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349909) (lf 1026937272333533268) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 8412670155297269645356) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 134701180551190) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 9371927857734559154200) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 139646433312820) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 1130507971080994852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 108862389141536) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 125358016593996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8486484175180238897236) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 1103512764146368586) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 94560953106443) (lf 3288604689) (lf 3288604689)) (node (lf 12416606375) (lf 1026930672914726952) (lf 12416606375) (lf 12416606375)) (node (lf 1843353) (lf 1103492968507588616) (lf 1843353) (lf 1843353)) (node (lf 2105593) (lf 891813890416492552) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 9371981911925203976236) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 138002265882646) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522857) (lf 855771894291628054) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 15033172008) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371900854828492554298) (lf 1630279) (lf 1630279)) (node (lf 59930565173291) (lf 1130511269750145062) (lf 59930565173291) (lf 59930565173291)) (node (lf 3473755) (lf 108862791794726) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 122058944790596) (lf 548899)) (node (lf 88859811084653856798556166) (lf 12885426228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9150566950839874437184) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 16845717546) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 1138728) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 15033253984) (lf 7449468971) (lf 7449468971)) (node (lf 1843407) (lf 9150593986731289870426) (lf 1843407) (lf 1843407)) (node (lf 17249018041) (lf 828743704423596040) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 126453166161972) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 864785690750517292) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961290) (lf 138001058463756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 9395421196) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 981896874993221684) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 16845586458) (lf 17248821409) (lf 17248821409)) (node (lf 3473717) (lf 122058139484182) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488291) (lf 123157785346106) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416455883) (lf 981894677043822664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 138001998348358) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 918828891447050372) (lf 13691347020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 954857684640038952) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1144039658134257764) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 6493974564656153624584) (lf 2056381) (lf 2056381))) (node (node (lf 116558434312324) (lf 954873081225707592) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 8412580083304722071596) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1130493676355878932) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 107761535320076) (lf 3178773) (lf 3178773))) (node (node (lf 10625612834976808763408) (lf 8412553050711841521688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734143692867) (lf 1035947767908483124) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382426148) (lf 16442982432) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 91270202834976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 112163608428616) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 9371927886321861476428) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 16443277380) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 139646432870440) (lf 3557187603) (lf 3557187603)) (node (lf 14295802005) (lf 1103473177297993736) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544902529086) (lf 7453232278088559411208) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 116555346771979) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 8265123224305089069100) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 93466743095318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 93468420816916) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 864793390150582330) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 1130525563267301412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 93469494558756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926016521) (lf 10200743943) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511117) (lf 139651667968076) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349))) (node (node (lf 1187981) (lf 125351036780555) (lf 1187981) (lf 1187981)) (node (lf 12752191666) (lf 1008922871206674472) (lf 12752191666) (lf 12752191666)) (node (lf 15101239497) (lf 16845438984) (lf 15101239497) (lf 15101239497)) (node (lf 2105537) (lf 104462731952136) (lf 2105537) (lf 2105537))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 981886979388424244) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 2056214) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 747687700647411734) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 16643981352) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027628456416746422278) (lf 981886980462428218) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261609034) (lf 1130525563401519142) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244383) (lf 107763548586026) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 130855172161606) (lf 1204357)) (node (lf 15503515811) (lf 14630469684) (lf 15503515811) (lf 15503515811)) (node (lf 1646729) (lf 1116998268758081600) (lf 1646729) (lf 1646729)) (node (lf 69826438324327) (lf 1130507971886301232) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887652990688889487364) (lf 1105972) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 15301689444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173905) (lf 9371972930014716657754) (lf 15101173905) (lf 15101173905)) (node (lf 1007723) (lf 720650709317632008) (lf 1007723) (lf 1007723))) (node (node (lf 46732801155093) (lf 981886982677020730) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 1008900880973856812) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 1130514566540247052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7453223273088327909388) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1026904284635398168) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 112157300195380) (lf 6644392003) (lf 6644392003)) (node (lf 6778806339) (lf 1130493677161185312) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 13153894422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3162487) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 136351925076026) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 9150593976835685220424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105521) (lf 2056376) (lf 2105521) (lf 2105521))) (node (node (lf 385055) (lf 14228217940) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 1035922479140667432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 2007163) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 7305631303900850290696) (lf 2105533) (lf 2105533))) (node (node (lf 1252017190694215686) (lf 981896878281670732) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11732417495893935505438) (lf 900814490588217388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 138001058529300) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 909808493555531796) (lf 3211543) (lf 3211543))) (node (node (lf 106113677861009) (lf 8043699234030272217112) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1117015860944044084) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130494776941264932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 855785095008075808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 125357748158536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 1026932872340865100) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 1106026) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 1026922976333217832) (lf 12550824099) (lf 12550824099)) (node (lf 1827015) (lf 1130500272620437512) (lf 1827015) (lf 1827015)) (node (lf 1153061709118554334) (lf 7453250292487068925960) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12416393353) (lf 1035947770391609434) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866527) (lf 8412724198492798189612) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913153249393756454942) (lf 138000520839190) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 12349243412) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 11543085096) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 7822338323837052616762) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704518) (lf 1130534359360454692) (lf 130857387704518) (lf 130857387704518)) (node (lf 3391829) (lf 882806693040783396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 774702707851493400) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827023) (lf 8486529211176512684116) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 5682227753418909384712) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 918828891312324652) (lf 11879587985) (lf 11879587985)) (node (lf 12953526425) (lf 1008926169741606952) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 137998104707084) (lf 16711852185) (lf 16711852185)) (node (lf 3195139) (lf 107761266884616) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 10200973336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557171377) (lf 1116994970222805044) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 792724797103849494) (lf 3391789) (lf 3391789))) (node (node (lf 55528894275589) (lf 105564659515436) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503794375) (lf 9150620990736868098106) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176132714901618730) (lf 1130534359494672422) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 107763951239216) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 868404) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 8412634141893413404744) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 1130514568956166192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121270128132100) (lf 12482723851) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 1646737) (lf 1144034160576118874) (lf 1646737) (lf 1646737)) (node (lf 2056411) (lf 882780298318888968) (lf 2056411) (lf 2056411))) (node (node (lf 10182981059645284720644) (lf 102261695397895) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227824150620029082) (lf 1116987273641361452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 16845471756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 91268860657676) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 8412490000317058220056) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1008922871206674484) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130500274231050272) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 828750302701420570) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 116561118134336) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132458688581) (lf 1117002666804592712) (lf 51132458688581) (lf 51132458688581)) (node (lf 958515) (lf 1130525565012131902) (lf 958515) (lf 958515))) (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 105557411659816) (lf 12953460911) (lf 12953460911)) (node (lf 12544308438262509879364) (lf 1130484879457419272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1941725) (lf 6493992579054663139336) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 112157300195339) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405487) (lf 8486421102795223040044) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 16845537300) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 7231844334202947633172) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079192) (lf 9150503878454858579992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115941660810297348) (lf 1144039658134208564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 12349341728) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 139651399532616) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480269) (lf 1117004865827848268) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 1103503968053215306) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 16643981323) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 1026926274868150312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040021) (lf 1103489669972656136) (lf 2040021) (lf 2040021)) (node (lf 17249067257) (lf 7305703361494888349704) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738707987) (lf 1144034161180262490) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 138001460477974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 122055723565076) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 13422362664) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 8486421110491804434490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 1130500274633703462) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 7305703377987562766374) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900803497552822404) (lf 1008889888475185176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 123159932829786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1035944469642133588) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1026943867054456872) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 1103472078054785036) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260675) (lf 130851011411976) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 112160387203096) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1035933474257109044) (lf 141300197630113) (lf 141300197630113)) (node (lf 193520556818464) (lf 1130500273828397082) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522861) (lf 882802288551657494) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 138001058709546) (lf 7315742765) (lf 7315742765)) (node (lf 3539297) (lf 13154844740) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 107764890763326) (lf 155659)) (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9150539929242110165056) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 1130514568553513002) (lf 1941733) (lf 1941733))) (node (node (lf 352267) (lf 1143997877296545816) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (node (lf 1695949) (lf 8412724223781565628506) (lf 1695949) (lf 1695949)) (node (lf 206716307161204) (lf 8190984947447971807240) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 119856096297012) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 126450951569448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909905947) (lf 1103478675124649996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 101164465176588) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 126454038577176) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 109958276907060) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101304993) (lf 1130512368456482842) (lf 15101304993) (lf 15101304993)) (node (lf 3375413) (lf 104465953177622) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1333091880732491784) (lf 112162668904506) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291179273090748661770) (lf 954873079279550536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 1130534360165761072) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 13422878792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 94561490010152) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 1144037459111002208) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 6051252706886319079432) (lf 2105595) (lf 2105595))) (node (node (lf 116558434312338) (lf 1026926277217255488) (lf 116558434312338) (lf 116558434312338)) (node (lf 12685107373) (lf 837764095804915756) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130491477332590612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 999900281742016524) (lf 3260687) (lf 3260687))) (node (node (lf 53328528744465) (lf 1026904284635496472) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 1144030862041055284) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1130512368859136032) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 90170691190816) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 12885770304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601153092) (lf 8265123241897275113548) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007715) (lf 1103503967650562116) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 15301927012) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 125351036878888) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1130491476527284232) (lf 14295916741) (lf 14295916741)) (node (lf 69826975227967) (lf 7010510420318724866056) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805780629) (lf 1026937269984591883) (lf 10805780629) (lf 10805780629)) (node (lf 17114341567) (lf 8486457131592242069548) (lf 17114341567) (lf 17114341567)) (node (lf 1008927827197329612) (lf 90168208162838) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 1008889886529028120) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 1144050653250650164) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 1103490771363348516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 126457528238156) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 981901274113589332) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 1130534361910591562) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 94567328481320) (lf 9731940489) (lf 9731940489)) (node (lf 12819308711) (lf 954875276826345512) (lf 12819308711) (lf 12819308711)) (node (lf 2040009) (lf 1130514566271811592) (lf 2040009) (lf 2040009)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008776339) (lf 1035953267681312868) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691421881) (lf 1116987273641803820) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862815) (lf 134705073340438) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162411) (lf 882793492458504214) (lf 3162411) (lf 3162411))) (node (node (lf 29139809902627) (lf 15301640232) (lf 29139809902627) (lf 29139809902627)) (node (lf 43435608825923) (lf 8265123232001670463546) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930564976683) (lf 1130512369261789222) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490139) (lf 111061815083046) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 13422362676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646789) (lf 8486529200181396406336) (lf 1646789) (lf 1646789)) (node (lf 15906676909) (lf 1071950178057830442) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 11543085063) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (node (lf 15101173961) (lf 9371954915616207143002) (lf 15101173961) (lf 15101173961)) (node (lf 140754200461496) (lf 7453151213295266594824) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 945853788618653843) (lf 136348770959412) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 103916399648923) (lf 918828887084269612) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 1130507969470382092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 6493974566855176880140) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 774702701744554008) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1008918473160097844) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1071941381964808218) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 1507350) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105583) (lf 138002266783818) (lf 2105583) (lf 2105583))) (node (node (lf 139271) (lf 14227767303) (lf 139271) (lf 139271)) (node (lf 35737416622121) (lf 981879282806915112) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 1144050653250650218) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 828750301493461000) (lf 2105589) (lf 2105589))) (node (node (lf 10256524826167014998022) (lf 109960223342664) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 8486367059599694495788) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 1130494775867523092) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 108861046964236) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884619280) (lf 837753100688637976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530236715075) (lf 1117012562409111604) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 10738425888) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 828759099197227040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 116561655005256) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738507) (lf 8412724216084984234060) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 1103512763743715396) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 864793387331960872) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 91268592222216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715631349897) (lf 1008926172627337306) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325087) (lf 8412697176895033917484) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701903) (lf 138000118136854) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 96766955749396) (lf 3211553) (lf 3211553))) (node (node (lf 3422904355) (lf 1035911484293300248) (lf 3422904355) (lf 3422904355)) (node (lf 125907571875973) (lf 9371810782835944980538) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 16443015204) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 7305703376888051138596) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926082057) (lf 10201653272) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 119860995244116) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 8486511196778003169364) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 958565) (lf 16443621486) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 837764092583575559) (lf 10805715081) (lf 10805715081)) (node (lf 12349489318) (lf 1026937269984591912) (lf 12349489318) (lf 12349489318)) (node (lf 15101239449) (lf 1103512759717183496) (lf 15101239449) (lf 15101239449)) (node (lf 17248821441) (lf 7305793433487435923464) (lf 17248821441) (lf 17248821441))) (node (node (lf 837756402512576650) (lf 136348770959466) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744825) (lf 1008908577555300404) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587343) (lf 134706147213334) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 765702099425329174) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 17046683688) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 16443031590) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 108863060230186) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 130855440597066) (lf 1335429)) (node (lf 15503581351) (lf 15033172020) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1144019866924957760) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1103490772168654896) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887797105876965343236) (lf 425995) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (node (lf 1679505) (lf 1035947768177016922) (lf 1679505) (lf 1679505)) (node (lf 1007707) (lf 747672307484508168) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 1026922976333217799) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 1026915279751774252) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 1103503963892465676) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 90169349013516) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 83569997578264) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1117004865827602484) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1130494776672829472) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 13288128534) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 139650460008506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 1026930673317609544) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140753462198448) (lf 1130511271360757822) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 647215) (lf 14630469639) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 94565113888808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 7453205256490795139080) (lf 2007277) (lf 2007277))) (node (node (lf 1252017190627065862) (lf 1008918476045942860) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11732696719620923834398) (lf 7822338316140471222316) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241820749) (lf 1130507970007253012) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 9932292116) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 8412634115505134338072) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1035953265466703924) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 1103475378200330276) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195205) (lf 882806692772347936) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292772) (lf 126457259802696) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832738501) (lf 9150611993433217990732) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 16443293766) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 868363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 102261695397928) (lf 12550824083) (lf 12550824083)) (node (lf 14899888326) (lf 134702523547656) (lf 14899888326) (lf 14899888326)) (node (lf 1153061709118554302) (lf 93467615510536) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 828750302635262088) (lf 119853881704459) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325167) (lf 8486511174787770613804) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 16443179030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 426024) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8043699252721969889338) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704486) (lf 1103475378334548006) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424597) (lf 12349374500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 684626317392527492) (lf 83571943833624) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707655931444491223180) (lf 14227947604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1958095) (lf 1026937270387376212) (lf 1958095) (lf 1958095)) (node (lf 2007269) (lf 5903588682303826657288) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 1026915279751708683) (lf 1319057) (lf 1319057)) (node (lf 16711688377) (lf 1035947767908483112) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 1130488178260787212) (lf 16711950537) (lf 16711950537)) (node (lf 3219847) (lf 7453376393276635529224) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539877081226) (lf 102264782405656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557105825) (lf 918839882200645684) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690051105) (lf 1130494776270176282) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 891803990382395414) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414891845003001860) (lf 109962706092076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777987) (lf 1116994970223198266) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 1103478677137915946) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 108863462883376) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 16643981364) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081278531) (lf 8486421118188385828936) (lf 50033081278531) (lf 50033081278531)) (node (lf 13503584176538449985582) (lf 1130525564072607792) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95117487743109) (lf 12483387450) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 1843345) (lf 9372063002007264231514) (lf 1843345) (lf 1843345)) (node (lf 2056379) (lf 891787497707847688) (lf 2056379) (lf 2056379))) (node (node (lf 117108257235091) (lf 102261695397899) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150619963546) (lf 1144008871808237612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1103512759985618956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 93467883945996) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749209) (lf 8486276976612030644248) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624729795) (lf 1026937269984591924) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 134702523744288) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 87971265249306) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 119859653066816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 16443228222) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 112155286732840) (lf 12953460909) (lf 12953460909)) (node (lf 12544308438262509879316) (lf 134699301388296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941693) (lf 7305649318299359805448) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 112159515033676) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 918828889097732140) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 7453205263087864905748) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079184) (lf 9371864807339775852568) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571876035) (lf 126450951569460) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 134702523777060) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293511) (lf 1071957877122252832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 116561923440716) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 1144026463994724428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 16644137080) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 105560230330408) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745049) (lf 1130511267736879112) (lf 1745049) (lf 1745049)) (node (lf 2105599) (lf 7453277314084833198088) (lf 2105599) (lf 2105599))) (node (node (lf 10404224882845061103626) (lf 1144034161448697946) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356162593) (lf 1026915280154820652) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 134703328296982) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408169) (lf 130851816718356) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 13690830888) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 918836585679126586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084387) (lf 134702523793446) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359067) (lf 96768163708966) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900803498022609030) (lf 1026904286984699928) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9371981933915436531796) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 6493884492663606050824) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 102258474123275) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 123152416636968) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 81373255860236) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 105560230330420) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 193520556802080) (lf 134702523695130) (lf 193520556802080) (lf 193520556802080)) (node (lf 3522863) (lf 891809487940616214) (lf 3522863) (lf 3522863))) (node (node (lf 125355869642914) (lf 123156845821996) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 8412634137495366893632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 1130507971483648042) (lf 7315693645) (lf 7315693645)) (node (lf 3162467) (lf 13289062470) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286739) (lf 3506533) (lf 108864402407486) (lf 286739)) (node (lf 25841275035683) (lf 139649520484396) (lf 25841275035683) (lf 25841275035683)) (node (lf 1646791) (lf 9371900858127027437632) (lf 1646791) (lf 1646791)) (node (lf 1941709) (lf 1130525563669954602) (lf 1941709) (lf 1941709))) (node (node (lf 614411) (lf 1105960) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 15101190345) (lf 8486511200076538052698) (lf 15101190345) (lf 15101190345)) (node (lf 206716307161204) (lf 76974940848136) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 123154362794036) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 139646433312808) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 882782497342144524) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 10201415704) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1117002666804314164) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2105569) (lf 1130514567479771162) (lf 2105569) (lf 2105569)) (node (lf 3391797) (lf 107764488110102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 9150539933640156676168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718415) (lf 138001461477438) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046280383705464964) (lf 13691314252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 864785690750451752) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 9372063005305799114848) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 6125039683181291503624) (lf 2056429) (lf 2056429))) (node (node (lf 954846693886673028) (lf 105560230330379) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 9150422824656682041388) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 1103472078591655956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 12349177868) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 83569997676568) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 1008926169741606964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162274341) (lf 1130514567882424352) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 6272640670563140157472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 981896876067078220) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007699) (lf 1130525565414785092) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 126450682724392) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 1103472077786349576) (lf 14832804037) (lf 14832804037)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094446217) (lf 1035944471588290644) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117039) (lf 954857686116761644) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 137999715434518) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1026904285038542872) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 8043645209526441345082) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209366475784230) (lf 1130512369127571492) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3195211) (lf 91270471270436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 116557292929035) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 13691076684) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 1126034062429536434) (lf 16443490398) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10805715085) (lf 102258474024967) (lf 10805715085) (lf 10805715085)) (node (lf 12819259559) (lf 1026932871938015272) (lf 12819259559) (lf 12819259559)) (node (lf 1646745) (lf 1130525561388253192) (lf 1646745) (lf 1646745)) (node (lf 17249018049) (lf 12349145096) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194820755) (lf 125351439925259) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421873) (lf 1144008871808679980) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 138003608223766) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 999887084514967574) (lf 3195179) (lf 3195179))) (node (node (lf 29140078338083) (lf 15435874344) (lf 29140078338083) (lf 29140078338083)) (node (lf 56629748359235) (lf 8412697184591615311930) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076801099) (lf 1103492970520854566) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342685) (lf 96768432144426) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 111063962566726) (lf 1106053)) (node (lf 10847144907794593103878) (lf 13690830900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 9150611986836148224064) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 1130534359763107882) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (node (lf 1679561) (lf 1026940568922259546) (lf 1679561) (lf 1679561)) (node (lf 2056315) (lf 81372987424776) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 918836587625283642) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 954857684640104492) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 1103490769752735756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 87970325725196) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 83566373699608) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1026932871938015284) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 130854232637462) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 9371927884122838220872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 138003608961118) (lf 1958065) (lf 1958065))) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 137998105485324) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 7010483398720960593928) (lf 2105581) (lf 2105581))) (node (node (lf 10256524826167014998022) (lf 109958276907019) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 7527172396562072010796) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869901) (lf 1103478675661520916) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 111060070252556) (lf 3227925) (lf 3227925))) (node (node (lf 106113677910169) (lf 8412580072309605793816) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412128323) (lf 1144034160575987764) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 16845635616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 7231916398394055458848) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 119860189937736) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 9150593979034708475980) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 1130534361507938372) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 15436177510) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 918836583665713192) (lf 1466531) (lf 1466531)) (node (lf 1827027) (lf 1103475376321282056) (lf 1827027) (lf 1827027)) (node (lf 14093884496544365527102) (lf 6494019600652427411464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805780617) (lf 1026940568519524363) (lf 10805780617) (lf 10805780617)) (node (lf 17114325179) (lf 981879283881033772) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 134701985955862) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321))) (node (node (lf 6644129827) (lf 1116976278525526040) (lf 6644129827) (lf 6644129827)) (node (lf 125908377247941) (lf 8043681238323460374586) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 16845668388) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 7453277329477995986980) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79790579942186610048679940) (lf 10200743947) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695947) (lf 9150593983432754987092) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 16846274670) (lf 958549) (lf 958549))) (node (node (lf 11879456905) (lf 837764098019508268) (lf 11879456905) (lf 11879456905)) (node (lf 12752191654) (lf 116555346772008) (lf 12752191654) (lf 12752191654)) (node (lf 16711852233) (lf 1130534357481406472) (lf 16711852233) (lf 16711852233)) (node (lf 3162371) (lf 7453367386077380771848) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 10200875032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 1035930175722176564) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587295) (lf 138004682096662) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 792723697592205334) (lf 3326251) (lf 3326251))) (node (node (lf 55528894308389) (lf 11543150636) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 9371927876426256826426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261412394) (lf 16845684774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3318163) (lf 111062083518506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15301640244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 9372062987713613070400) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324303) (lf 1130512369932877872) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 1138740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (node (lf 1843401) (lf 9150621008329054142554) (lf 1843401) (lf 1843401)) (node (lf 1007675) (lf 765686706262425608) (lf 1007675) (lf 1007675))) (node (node (lf 10182836929063844724740) (lf 1026922976333217803) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 1035922479140732972) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1130525561656688652) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7231871351402665394188) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 774702702281457688) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1144026463994478644) (lf 13624713411) (lf 13624713411)) (node (lf 106993846205060452603936802) (lf 1130496975696117792) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473723) (lf 14898937878) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 9150611991234194735176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958563) (lf 1130512370872401982) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 1116987273641295912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 87970057289736) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 1026932871938015243) (lf 1253401) (lf 1253401)) (node (lf 11732696719070832476190) (lf 8043699245025388494892) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12839366271999406669900) (lf 882786899080019988) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3277079) (lf 84672327663636) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745617040) (lf 8486421091800106762264) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042054213) (lf 125351439925300) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 891813892027105312) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 13422641224) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758931085) (lf 9371972922318135263308) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 16845946950) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1116994970222805032) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843413) (lf 138001058430984) (lf 1843413) (lf 1843413)) (node (lf 1153061709118423230) (lf 7010555456314998652936) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1269787) (lf 119856096428122) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1008900881645305900) (lf 17114325151) (lf 17114325151)) (node (lf 12913288357382577569822) (lf 16845832214) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 108861583835156) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 12482723880) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8265060181606887161914) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008761233574) (lf 1130496976098770982) (lf 127008761233574) (lf 127008761233574)) (node (lf 3473749) (lf 108862657576996) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379382255801213173892) (lf 954846692946640920) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 136353669906516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 6051162634893771505672) (lf 2007253) (lf 2007253))) (node (node (lf 1450129) (lf 94565113888779) (lf 1450129) (lf 1450129)) (node (lf 16711622809) (lf 119853881704488) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 1103469879031496716) (lf 16711950489) (lf 16711950489)) (node (lf 3227907) (lf 108860778528776) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 981890277923356724) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818524) (lf 1130496975293464602) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457325) (lf 11140382742) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1144016568390074426) (lf 15503843527) (lf 15503843527)) (node (lf 7315742821) (lf 792727001160351786) (lf 7315742821) (lf 7315742821)) (node (lf 3490145) (lf 130853695766576) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 17046683700) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 918844282260521032) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 16443113520) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552868493) (lf 12886007872) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 16643981418) (lf 12819226795) (lf 12819226795)) (node (lf 1008919579920498832) (lf 9150612004428334268512) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1007725) (lf 909801896485765128) (lf 1007725) (lf 1007725))) (node (node (lf 117108257235077) (lf 102263910383674) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224218816401005428890) (lf 7084387488397454164012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1130534357749841932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 7231916387398939181068) (lf 3162383) (lf 3162383))) (node (node (lf 53328528793625) (lf 774702705905336344) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161600707) (lf 1035944469373550644) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 138001058627616) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 12349292570) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 123158187999296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132458688525) (lf 8412670172889455689804) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 16845881406) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 15033171979) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 116553870114856) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 137997836271624) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1810621) (lf 7453223270889304653832) (lf 1810621) (lf 1810621))) (node (node (lf 18143619751945) (lf 1117004867103031372) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117051) (lf 9150503889449974857772) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 137999044263958) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 87970862596116) (lf 3522841) (lf 3522841))) (node (node (lf 8265006124671624741008) (lf 9371900836136794882072) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289283) (lf 1144040757645852724) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 101166076616740) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 7231979448788838760480) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9372062994310682837068) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 16443326538) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 17046683659) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461588500) (lf 918844280247222312) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843401) (lf 1103490769484300296) (lf 1843401) (lf 1843401)) (node (lf 17249067233) (lf 96766150443016) (lf 17249067233) (lf 17249067233))) (node (node (lf 10404368998033136959498) (lf 1026943867054456843) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028272) (lf 9150611975841031946284) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 138001863180310) (lf 17114603743) (lf 17114603743)) (node (lf 3424553) (lf 720660604922314774) (lf 3424553) (lf 3424553))) (node (node (lf 12013887651) (lf 14227767336) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9150503897146556252218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084363) (lf 138001058676774) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 12349390886) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 1035911486239457304) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1117009263874359380) (lf 16040714439) (lf 16040714439)) (node (lf 1684415537923154022) (lf 7231754255613330292744) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 3422724115) (lf 109960223064116) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 1117015860944044072) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189259) (lf 1130494775330652172) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 738667307118805004) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1144019866924613684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 138001058578458) (lf 1843423) (lf 1843423)) (node (lf 3178801) (lf 909823886718533654) (lf 3178801) (lf 3178801))) (node (node (lf 125355399856260) (lf 125355869110316) (lf 125355399856260) (lf 125355399856260)) (node (lf 180324806475784) (lf 9150503900445091135552) (lf 180324806475784) (lf 180324806475784)) (node (lf 7315693613) (lf 1103489672254357546) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 13557497930) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c01282449c231a6c23284691c36416c70b4d0ba0b6394a1d3c3a721d2431c1728d0b1bf535fe34d869908d640e47034d3381f2040c8688d769a1739bc17282a300c61aac352869d0d3202147088d0b070e0d6405e8177032e064c6ab8d9f2222435c09b813900ea010c6994d0b9c2239bc1d382e521d20a8c0c78d7f1a1538b60378001025935fe6ab80631afe0604081805b01ba092c14580851c5a03d406a845f0f0538b604788f90bd238b26bfd0b91afd1e0642387809c230b9470850ad808601d284fc69b1a0636dc6bb8e051c0e094485643a785ca0e9c1518e6f213e442c0bb81970326063c87f5113a22602da887c8350e6943fe04490ff1b823844887804b00c601d409b9111850a355c6cf8d7f00b6040c071812d2222444e39a88350e45443e6e08d5721af335c02d828501c2367c6bf9111027a040c86b510b8546427c1d381d10112018c06a82170cb611c42e94783816e1c8c37c873502690ad605b8727056a1bfe37f8782a20f441c6c481891a7d441e0c081851acd44162f48d629b83020c0428d769aa70744378c04b03f50e9e151808921fe018c73786ab0d4e1a7434c865f0cba09cc88586f106b20d6c172909f01aa42e46a990ab021a37046fd8d571c2235fc14581810106117c044865d0cb6016c85980e119ae01042378471014e412c22b83a6a20735dc0c08d4c9b8338448818dc0a15702248555103849237ea880c8450e61354e17291050082440a378c6ab0d4e0a8c04490ff04e639bc05e8177032e064c0c7910d010a0a2c6a986f105ca440402080a29aa7018c6dd8d471ae6364c6e580e308d6436c09b8139027a34ac664804900e91bc673782a3011243fc886828b010a063c0c9819702ee02f435586a704e61a6c3788d9b1af6354c70e846b220e334c02080a7089e386c2f4850715ed436e02d90daa20f016c01980df027a42be03780b7215e1c2a378ce6f0546022487f910d038e063c0c9819702ee034435586a704e6092417286f101121a6c05680e3220e43146d346f185160214887877f0de21c7c888cd571c5e016c23580b6a21f0a2c159510d85ca37ea885c015220944264128746a20f0a2c042869b08ca17a45a782310ece1bd439080b701c635c42838da8a20b1aac35382a3011243fc13982e5213e028a881cdc12203384410f8cd6a13f1aac352869d0d3202f4073909ea1ff1a740ec8244a1fb0d6487dc36905d943e6140805d016e1c8c37c8757041143268648754a1ef060409650f585460bb2879c2b120aa0822878c8450ea943be0308074a1db211c3a150eb8206141c0af50e98d561a9c34e827704f6023414f90e4a1cf09ec872c1d30489438e4238720a1c3063c34e869905320dbc1ac474b8e9606b286fc0bd0585437634e8699031e0dac1ac50db8206436605b90d78e46435637c90d38e6a04ba868c19302e9433e39b88250eb14336096806f21971cc4864c8450e151cb6423872ca18f1a74101c08d040543162278432a08b023c82250c3a0b61352860c14d217f010403a50bd90b6203e426880ea1771d6c05b86ff0e4d080e14f824083fb07f400a8202a1731a7434d90b7811605c285ac1cb041142ce15890b1816e1dfc857c8450e3d42b628389faa157012405150a98d36119c23190a79cb2416c73250a58d361a6455c8aad131a152c2718aae80f7018403d50a38996049a850c0630546074410b509f870e0d6284ec6a70cb6194c02280470b75408e33c86cb20461a0a84dc54b0aed426600b9097805207ea84ac04720751c2642b87091093212435141758d3a1a6c0458174a04b19e4812508381a20d6236ac6dd0c421b520eed0830f21076e0ed81dd0ccd424e25e87d90d0e1c1e3838840a12319ec341508f8cf2421a83dd07b0f21423641c908b909a1e1a382c83b0e0a1eb41af47a98e121ea2844c1a706c1421e34886cc8f131e241b087050f59421642b908390b21e12840c2db208f1a8c8238788a0ff181c36047d5907a1f5283ec6990da91cf6383873c8fbb21643ee507b90b220da83cd0730ccd41de41e8788a0eb0b0415d80d4a0e7009401385a2a0e30784150823ea0df0a7c11e506d853a08fa835c57720d320ec41e87f4a0cf1b6c34650658026009c1ec506383aa074c82950618636414c04681d3053e08fa82fc06101de01d282ec1070241416e0478477073a10da82cc121004a07fa82bc2b320ab1d54422877e863f1a74192831ea0a71a7418f479d908a1e72828c3270d81413e06080d1037141364128736a097031c066802aa0931a8c4019047907a213a0ebc1d503ae199a822c479086d410e0a884faa083120406a47e981da01840a68074838321143f441bb838202f40dd503f8d321a745fb458b8b161614360503d99ca141c673442f811e0e5c217440388e20194201839507f140ee03080f1081e01e281cc1910b0240de2398570a06b0184078840f00ed10be225846f085d405e351835f109621343d54703909e1c143c4884b0e0620e480b50338d461f74818c859109140be1508240a05b19ac34285ab205720e4400c84d100140a612a86a30eee20ac42850278a821b02286c6950a5e106c28844998a561432243c48709320352812c6850d96408e41b902190b2215a80fc10b02dd40763358688a03712a4255802aa03319ac80bc6870c860b62341c66b0d05) (ReplayFast.packedGroup 6 0x1a3c34e8c1317ea0cb43c8465393d207bc0f1869d0ca60b1c88f8bf08ca727a43388d8b00ce18ec690868922b220ec41e87ad107221343c9878703de07ac0f2821f03c60bcc09b80590ca6196c353869d05b6429406f892706be0cb42db8bf0a2a71a748b7511f8cb6194c35385b6924f1a3c34e892717960c1c1818289046205f43b388470e9a06aa852c68f0d3a35041b180fb124e2f2c183830322e60a248a946898c76362c0338d2105ee0bcc4f486990d3a2fdc60a8bc3195a19c416390a5223e0b6410f83630d121ec288fcd8b00ce18ec690869917860bdc65686710f1e1a263d988430d11429634789e91b16019c31d8d210d321a745fb82f3182a2f0c3c8865f214a0bc410282c70ce20d7488f82d90f161d8641587610441447e4f486991786194c32d86a722a91e4616390570606087c3c850a58d1e0cac172819320ae429410f821b0532376a690c65f02aa42cc175463b9b16022c34d869d0c7645e409f813d223e348287cd0f90c5518ee6c5917b032a064c31d835b0d3227448be91811ab6359c363915d1add460634e8d8b01161a6c4d8917f81f205ca8bec69913a236846d486c722ba36c28bdd0b91b1545ce0c48187211e0c0c8b8c85b138b21343c949b180b2037c0bd81ab025a443c3a746cd904a1daa343c13f1a8118ee6c589e922f645c44d8863b06be087c8b989a68c771a744d6869913a21a3c3d587ad0f62213441e87b30f2620ec43083030c76190c36689c50d0e273a8bdd179027e04f48998d20a2f3350409d8d25a26634928b8c6990d3a45c238ec76d0fde1c726b9cd7322ef03a413482c2a2eb453c3d651738d1e1a6434e89d1135a26c41969056a2e327444d6832d136145be0ec829d048945b650d916b930e044c53a516987fa360a37ec76d001a1fbc37e46858d0a459e3518839109a212a8b2c82b0ec1458e32e84d4a2c3004c0b9515f904a1c92856c0bd019242b28aec6ab0d4a18bc1c1515b87e61352849c66b094614b484947078e0e1f62834d0690af1456633c8684a18343046ed47df909a1f7a8abc6110ba945560f181ef0b6e32aa4e2c69b0d3227444e0854b09c227128a9c231025a443c3b451518c2218d28a7c83d10751f4e42687d2a28319c416382da8f53197c178479186be1ea43c8513f858e0b6289ece3908ca390a381c7030d4544d60c690b8a267022c34d869d223f04140b9485790b2215c84750dd9aee17a46c34d2b9a5638ca81ed03d1981434626a8d958d361a6481c4d4788ea0352699c05b1c0e34cc0c481349a570aa469590c1054e351c86e90d105ca35246ca911f199a04f44b8511f8086427a885c46708c644d2868c2a721ba0b9486850f98ba21352868cd491b2a43e469650b3820a43426a3c2a91a56430419582f70c22351a695c32b1b6e184469582f71a8d429634c869d2215415e33891329a8f1a3c34c89ef140e281433890249a57415c6db82a721ba0aa484f8043008a44fc4b8913d1a5604e46a3509f80c2450282bd1511b6e0a9c86e90c72256427c00990d11b8242948599057043a450c6628cbf009e32ec87cc13912e14296863909f002643446e08db722a20a9c86e86990d3a04dc852509fa18e36dc8a882a721ba1a6434e909f21f2434409b8dc1214b4294885c2f306b14296895914f032e431c82b90a51c0d43e6863909f21a237046db82a721ba44ac8a890b3229e415a859ccd11b2e353410e813d1319415e153828100ba1a640e590f908be18ac2df90572215427e6db82a721ba44ac8a88281040a0174863869b0d32009400f8027216602f406881970c5610dc2df8193014637040fd9143213e1a6c5568ab52162107c88f50b3804e007c0128db7054e437489591510502081402e90c70d361a6434e835906b607ec8a18aad156a238c859845f083e18ac21b85bf223e38128a8cdb7054e437434d869d02ee42dc8935133858e44ca8a7c21d19d5449e8938d3f02f235028a6c5db20b6447a691c12d020603ec691514b8462449605b90e30ecd1d9642287649b6f0aa48924cfd9b6e33f468151498d36381482d8e02a28f072c2e0820ea28b040c3c15143843208746644db784a2092c6db514181e201d289fc041008a43a467c8d9304a244f610c89d2a25b1d3c387c8350e1d448e34d8ce520b6338286bc05d043a448a860c3a721ae430434d86991a9244b40bd81891b2a40e46f550d78d3a01fc04180851aea375c0c990d6a183035c07180e11b2a333403090c0a25b0e9c6a4912d1cde44dc1428782a277016c0975139827a06aa89bc69b08ca11a489acde920b637923c1c05b0f05430607080dd199a430467f512d81f2040c896513385b20774181513190b21e42897c0f50b1206fa896d0d11ae9344634d808f20b610cc2278d10a257038c0708cc4a25319c416c908d0d09449e0bd81811ae11e063b387810565449635386a50c6933f61248cfca24700c403751218cbe43741764717908e1c5a858d0b1056540c632886a3206220b2384c7090d991be63358709211d1bd6043805d0e421c8c37a86f90e861d5c105800702bd447e6f48ce52216038482b511d82f202dc04a911b8e3e211438a5119940228640f88a90a18b11bc862511788ca11a472851158e4602da888c8350f711ef63ad87ef0f79442e0e5820aa18b022434d90c4a1ff0e3c1f850d782ea)) (q (ReplayFast.packedGroup 6 0x465a284c69b224211ac2844d0b85fa1a1c106917b1b8205dc02c80b70e4a20943d18336995f040c0ae46c59b8205dc34d865d1b2e35dc6bf8191016e381c39288250fda465469241cd9b8205dc6c581cd1b2e35fc0e7d1451a9907360bb80bd01861a6c17e903f0d8a1b1c0e681cf0ece211c39080b72242142623481911a15093682d8e5c839f1a7411982af15a9073634d869d17d61a3c23285030a1202dc39088470ece1f1c11a82330016073c0e68247049609342129031087202a46575199a2f637046c0d0f91b0238ec6ad810302ee46643c150d58206435220fc6a50d4e107c31a51a3827a348288bd1171cb211847324d538e3e02da20fc41f236a092c123820d234a468c6a98d1aa34b107c8da824b041a034406786990c561744343917b1b8205dc02c8e57234a346c23090c51cc146d610691a1a2f6382a20fc20d22f6382c353820d0d5645ec8da8277218a034406786990c5617440cd86871b8205dc02c827f2342065c71f841f06ba36146c384610569107e13f86a50d4e0834355917b236a09dc862819b0d0e37040bb80590d361a741c18e3f06ba0bf415a8bc71796107c73051b5841a066c8bd86870d561a9434e8d2b070638fc6c58e0b23670d7417e8b1ea36346b41418dfca34b45ec705827f016e1c7c422877f234a38fc8d7c2e51c65468610686871c660b940cc519b81c218bc6cd51998d36118c2338e3920b638da6f0d199051e0a446f051999be60a347214d0b9a1639728cbd1a11c8d465636385070aad464601a8094a17717a45f54d6ba176082a106c20d1ad5463e06780c30d3a070c0e582451a99448634d846508d2465a82ac5e91bf90ade82a82b6a1f306440cb8da0841b43e410680cf1c7e44846d7517f909a20bc32850f98cbe38b619582f09b1336240c88d709b77052c09049b180b2086c019806e841b083409e89b10d0e362a4d8c103136135ce17e83329a0f040c041918e8eb343543a2420d86b637bc3438d8b02ee18546b9813d01be01640418d210e621cdc42288250e161c943ac820d1a0e36ec017821b00dd185609e80df043a0a04389420d80b204f40bb8d210e6e20943ac8731108a1c2c06f80d1019e1a6430a8e2d0e2601bc14780030066373c10685bf0c5538b610d91949b9f383c8bc8dd28c2b016409e81771a421cdc412876b0eb21c9404180df01a202f4067869903960a1c05b820f0b7e0b0c3158247046208bc8c8861505fa065c7214d73827a037c0bb80cf00b235cc0418d210e621cdc42288250e161c943ac8e2d043a086c6dd91771b9d36ee0bb80d1019e1a646dd81cb050e02dc1078e110b7e18ac7124e2d827a037c0bb80d1019e016434c871300de0a04143828f000600cc6dd820d230616fc3158e0e9ae704f406f868702ee033c6b9871305020a1c6bd91831aed35ce34380cf043a086c6b98d7a8d0f466c0ca80d1019e1a648bd8e2d21f21a1c2358467215218ac2e88e56a1f31a6c32e8085010e34968618e048d0f45ec0c68195032605dc02c86871bfa365c06f90f91a4a02da87cd17b01a2033c34c865d052243e47074d259ad606348bd917f1b2d1a1e6b5818d23321a1c09e8d24a33346646b5819302ee034406780c90186016434d869d02e6009401380f9086e04b439b88250e4a1eec05b82890516085c71c8e430b7e174487f8e36a333063403380df225603648cc8d9aa35b0a2413f8e12a333055c31d818d01be33e486291991b4d38b68bd8d6b031a06540c9817700b238ec6d48e0701be02141448e2d016e45fe39188350e6a45fa716c19501a2030c34d869d235638b472e51ab81a2033c34c846108ca394c73591a98ba218aa8cdd19b1bdd442e34d910aa34f0a4470751998bd246628d2c35d056d468e10f8dcea3430ff41f6519f8b7e085a866c6c70c3d38b621b802702e51c4e02c87130fde1d6c104800700064332389c0590e261ce4716519d88d642a28cdc1930cbe081417851998c5e36c28cbcda720b636928cacdcf22f2382a8c9c8250f4545fe0bb80c300b21a6c34e813d22fe04b28c8c2870396021434c87250eb202dc10785bf0c2a18ac8548e6aa31f0574690918da21e1d12871c00d016e438c379518b8fde1db26ddc69d1b7637e4872c08d21c946268c48d8ea2f3074c8bc518985fa383a8c3c1d304ed46161c182f88f7f1e9c3df518381121a7412f8240a237446c05b51818096098c8bec1d303f5348e34d869d1a4604b4045917ea2f702348a951798d3a023412d82428d0f04ec343512da25a06aa8b9c36905e145be09e89b0a2c318bc2ea515d85fa05728acc05901b2024c03891558e1e1c62690c10302591e4617e822e8f0f1a6434e876183261a2614c83588ca70214117463b8cbe362c31d82f1032645ea31dc9e90ca61a246c591350f22019c31d8d2105e61e1c102876121491e1e335821d1bde42946d782e5107238fc426835d0f0e1a745e5913f16f9429633591588ec31d8441f417181161a6c34e8297058602f40b84927855e0d8a41dc08b0d361a748b046898d12362a329cd8b0ca61a2689a86888ca7249c33589e9043e362c033869d22b220ec41e87ad214a18ec3298d2105e62dc45be911f865a0d7a852d1351b15249e6c591350f211e4e14a82448f23362c033863b0f22348417b8bc08f231a2431d8d8b00ce348417b82f313d2) (ReplayFast.packedGroup 6 0x380c8a48e071c1e108c36384390aaa15cc203849e8e531ca405b450986660734343820d22f637040bb80d1019e016434d8509031e06445e691050e6e093417e80b70e421c9442388250e861e8c6bf8d5f20b632bc853cd670a0e358a6c0ce6b0a0e36026afd17b0e6e0bf472c91891ca51426199820d02ee0344067869b214e065c8828d5f232a1d6482d86c5227a0bf48ae841f0a1145766b784651ac5107e02c841e8eb3065c1998687041a45ec6e0817700b236946b0915d020604f43ac5195a2f6380c3629168a20b4414144828b1c6e1b147215105a2f637f470186c51c9d357e853819706661a1c106917b1b8205dc06880cf00b21a6c05b8721108e1d0c3b3915d20b61b1481f8d5f02ba001c0818235220a35ba6afd0a7207e1c8c41a8735032e05dc0ad82fd1abe368281fc723106a1cd481f515d9ac2380c71b810322b914262848db0a2d345242328e0ea1f3393c8cc50a786660734343820d22f637040bb80590e6e09348538e6f051602dc39188350e6a43e46b391a31b5143e6106917b06661cdc34390a71cde0a2c0e6824d1b8205dc34d850722d2416c6d390f91ac545a61998687041a45ec6e081771b4a358487cc13d21b5429e106868703320b9419980d1019e1b14715424d8d3618bc8ce8e53235609326c0c69b214d2f3634d8e371c76416c2838e388e6f45242838e0686671a1c106917b1b8205dc02c8d7f1b020ccc6c78d7722d20a2c05b4333866635fc106917b0d361a7419a8bcd0e6e2fac6c481971bfa390c8ca8d258bd238e239bc335179a0ccc0bb80590e6e065c87c841f1ab51cde19a8d811afe1a1c106917b1b8205dc02c8e6f1a4a02dc1458737232f040c6a64d25866a34925e6c3331b0235fc343820d22f637040bb8059232e2f3405b919f1b112f361998687041a45ec6e081770e42211c3a1815f02062f346ad5197866636046bf8687041a45ec6e0817700b2056c8cb80b70e6e467e0cb91999bfa0a2c7214737841a45ec0bb80d10186016434d8e6f0516365c6a68e070a0e395c7028737086e20941c483970f760fac1fe8e00a32f0ccc0bb8723106a1cd4692819721f2357e72b8d5a9a4b1c8c41a8735041a1a1c0bb805903320b946cf91a31b02083406880cf0192030c34d8d670a0e358c21b8d25072e357a8cac687041a45ec6e08d8102ee01641998d7f1c8637f414580b701a2033c06480c30d3610dc69283971c69355e72b8d56a3231b1c2ab51898d8e0cda8b4cd811afe083434380d1019e0324061869b0c7610dc69283971b05448621c84329caf016409e812e9a43034405e80c30d3610cc0528d130a0e345a199c687041a45ec6e08d8102ee01646bf8e4f016e1c9441287ed0e4620d439a8d210c760ccc7078e051cae40fa199cd7f1a4218ec343820d22f637046c0817700b2393c05b8721108e1d9c17e9121045e091c19951219afe08341f180cf0192070c32d85d3042d0cce6bf8d210c760bf4343820d22f637046c0817700b2393c05b8725104a1e8c0e680bd019e0b0c1ad8332a1ff0d6c16150dd995e359a31dc20d22f61a1c31d90dd1b1d42a62f48428a07f08348bd8d970d0e35dc0bb805923463532732c69b0d321b1c2838a849caf05dc0c891951c0d393e14491a69a4336046bf8687041a45ec6e0817701a2033c06480c300b21a6c20a8433086e112c86284391a42383c70082911a4a02da690c0291a4236be2a38d8987c6458a692c723106a1ee41c4802900b20ff48cf83ec9a431a1c106917b1b8236040bb8059051202dc39188350f72033c0648d210322467c6924d218d0e08348bd8dc11b0205dc02c8289016e1c7c42287151a42368c8c88cf89a430a246c08687041a45ec6e080591a42357c6798d3f006a4472690c687041a45ec6e08d8102ee016414480b70e4620d439a871f108a1c2c09e8d211b0600d41fe80709b0335fc2348e6e9aff18bc0e64d0ba1f238ec0c78da89a0f0b947174bcd85ca355a362c6992351108614482fd0012002c0b18421046907360e68e20883f04f4683433587c619740c884d4839b1a1c106917b1b8205dc06880cf0186016434d8699039a18ac2df85d1066a0a0c20f81910d8a02dc39188350f72395c87f8e6107e20e2421b46c59cae119c734441f883e36ba19ac41f1b5e063c71f41cd883e1a1c106917b1b820e9c8d88d81039a08348bd83a72362107c3438dc102ee016435586990d4a1a743628509016e0cd43918d711b2e0e0c41a82fd179a2f2c3dc85e91afd14262328508866b064420f820d074e45ec8d881cd0d8a1a1c6e0817700b202dc39288250f460cd43638d891ae6381a19ac687041a45ec6e083a7236205dc02c80b70e4a20943d181cd06691b16343820d22f637040bb80591b6246240c88e6b215202dc39288250f460cca0e6c20d22f60e9c8d8841f0d0e37040bb80d10186016434d9199039a363c6d89189032235bc7358103215202dc3908723108e20d43a187b902c6141c732905b086e39641c4839707d60ff472741cd80b21a1c106841f074e45ec8d891991b8205dc06880c30d36073436285e90a1202dc39188350f7235fc6858d8720b610dc6c28389072e45a41f54d7f8a12034406180590d361b1c3098d250322369c82d84371b4a0e241cb83ed07fa368a692c0d10186016434d8e5d20b610dc7298389072e))) (q (q (ReplayFast.packedGroup 6 0x1c8442387c71b6639466fe8e6f0a12443471c4db38106016405b8721108e1d0c20f90c11a2d368e82a8e389a4b0a5c8bd8063083e01a434d869d1b4a36cc6928da305fa2fac48985e91ad639426d2c69b0d3a394c7038e6b20b60bf485d8e5c9b271c8442387c71be645ec6c9824d883e020c7358e07049a443472e4d619ac2468c6d2510d871e42a2378c6f11c0d441624084d49a2f1c9441287ed083e464468b50fd8306061471d4df380d2197c34c869d1be61ea2158c2b11c0d367e034869905321a741ac836921c2367a85ac2872169415634d808d20aa255a3aac69b08be1d52869c6c71c87390c70350c185fa0582851c7b7108e1f1a81fc08d052a0352219c08f0865391e34d86990d3a394c72c86c717de256c17e8e031c870a5434e808d048238be15f80d49c57107c34d86990d3a394c6f28e590d8e2fbc17e8e0322f2371c10d8af899ff375c3ad8cfe9c2f34343ad8dfc9be70a6487e47558d3201a43aa474b8e6221143a54de38d361a6481c8da09bc3055c8934ddf8d3610de04784369bb70a141478dda9b9f018c14b80d49b371a6c34c90391b3533e634d86992072365c3ad8cf89b97383c3ad8d1e815f196c34c80ae9a831d0c3b38d408d8b0a943624db389a639626a0c2fd0512060c04185e91a8102be14d80ae891b023c34d8479086e0e5c34c80690ae210cc20a832b0d561a948a48e0108d20ff4707863b2072123414d8d97070637e41ae8a36883f364c20f4da389a6380a6c9c4731aff01a46bdc69b0d321d52696c08d0e42211c379871f108a1c2c04180590d3a091400a80250386074c6d98033043e0034037807301fa04dc1fe8d2d2146378a6b5c47d1ac703dc06a4d5f811a454c1784d33a28a35ba68bc723106a1d5c707808d22a637cc1958de100b2373c10d81c5041104be1f18461025d341e150820c8eff1a6c34c806909021d562bf8570825f04bc70246f19cd61d541458469010601640e586f10b82341c6b5424d849a020c0c1877e849b0364126477f9cd60a2c34d905b1ca611a40478059016e1c7c42287150efe3874862846f195e345a3bfc69b20b61dfc7358e5308d20a2c02c80b70e4620d43dc8d331cd6394c23480591bd617041f74d07843a38723bfc69b20b6394c1fe842f1c8d107e20f8e688eb70a548c147559a0e37aa378c0690d321a7414c86f106b10ac6041806900b21a6434e808d22a60a7c8638deb048a0d64123828f0386074c1ad8dcb043608243ad87550fde2114393877f016e0ac40bc8e1d21c236a26a0c235000e0572657c24b195d34ce0348d25852e1422657d1210df91fae8608dde8a13023c34d846f01ee142421b441f8d36107c82d91628e6f1cd46998d4c8dfb00bc04b463b811e11ec34d863a856f087415b90b48de30da4717463b886e007431d420d8d3a0234122801b04191a1e6898277049646ca31dc69b011e0ccc219420d8d561a9c34e808d0482091406a81d30419142600e80d4883f141c7304335849234aa199c49501a90836075827a839b1a7404682a1048a00a434d847b086d04be23a865b0d3202348a982a1015f175c31540698d0e073407080d900d235ec67a90c50c5e18ea034c1cd01b2038410680d1019e1a6c34e80af031e06441998d11066a106420f80691c76397473582fd217501a620f8335039a036406883331a2202bc0c7869b0d321a742848beb17de01a43638d2480d314240bb8687041a45ec6e08335015e063c20f80cf01a20734070833308321cdc3a288350e6a35bc0818e5900b21a6c34e812f080e01a45e74509815e063c20f82fd1c7d107e06780d1041a07340708333083245ec70780af031e37f40c88e070d8e35340818e03066a02c40bb80590d361a642ab84070fd630bc41a806921a51066362862f1c2d0cd619980d1039a03646888e61015e141c0c88e6886670cd4057424da18a345a057c1cd01be083405782e51b3d02be0e680df01b233e48628da7041a45ec6cb824d1b6217a434d869d1b4202bc17e838d17d6368c20c845717b902be0e680df01b233e48628da7041a45ec6cb824d1b6217a40708d9b015e1a1c6e08da105fa350408183331b26074413486f08667016401981c70dfa08d2126c1cd01be466a0e6c20d0d0e0344067869b066607346c2905b0d8a18ea0e6c333039a1a1c106917b1b8205dc06880cf00b2142420f818f0322441412680b70e42211c3a1815f1ac6465a39bcd6f0e6e390a3accd611c0638dc39bc10305fa058a20fc50906661a1c106917b1b8205dc06880cf00b21a6c34c869d0e6e065c8828caf0eb2416c6af8d630e86211c39080b722ba44f417e8bef17d6107c30b8db09ac7057c0b0810305fa356a6afc0cf01a208341998197220a1a1c8bd8dc102ee01648b4903f016d355e6ad8d63084242a2657c0cf01a2083439b86c50eb11cde106917b0e6e35fc06780d106664414737828b22191cde6bf820d039a0ccc12685090d0e45ec6e0817700b202dc39b82e51cde1a1c106917b1b8205dc02c80b70e42211c3e385090d3632bc6af905b1aae002408190a91ac5355e6cf8687041a45ec6e0817700b202dc39188350e6a355a6afc3331c5532be106917b1bf51cde39088470f8e1d0c6e0817701a202f434d816102be002439b82fd1c6e390c82d90a91c711cde39288250fda1c8442387c71bfa) (ReplayFast.packedGroup 6 0x6643918d6308e213523a1c46308ca39aa39bd17b1c9e43f46e0869d0e6e39ac70385e905fa246c89282328e6f45ec72790fd1b82141c0cc87231af634ca391c29722f6018c6c48da51b5d0fae077829722f6018c355865b0d4a0e041f583e30ba6085c00a82f300e91b1623f86c48e430234817471f808e40d237ac2a10c551bc6030804500f11a1e0348cd1207a35ec673463b8d361a745e38bcb0a0e17a47354555811a1aac353869d21ce0902284c555016e457c3f6422f85fa020c3b38d41045e092c68f448d9c0a386c355869b0d321a9c34e82771a26092c06e8b23045e2ca43b388470e4202dc2a790391cb9109e7028e1b0d561a9c34e8686883f1c9405b4419808a1fa220bc069198210f481d8d8287d71a6c34e83eb05fa28a434e8d810bd228c21f5ce0f1cca381a1d3c06919de399467342b787e601e2158c0f708e20352126c0f7041b11cc06a41cfa236025a0b1c3e30d362f3454040d7a1f61e1a035c0d71add01a603490b900d6362a097d1ad236237e206bc5e91a9901ae09780e11c4201ac09780df1b3d01ae09780e101be107c0e7816300d6366c4ab8e1c80d7058c034841f039e1a6c3d482970a12035c7378e390bd22bdc041841f025e02c40b181cf01ae39bc03487a9052e018c6d18d930a1238e488687c9106a1ee41c7805900d60faa06bc16305fa01a420f812f01ae1ea434e869b1226373c238847322c5058e0b18069083e04bc06c81cf01be33e470b820d00c645ec14b8e071b5e11c48b1420d825e036467f80df19f2073c6e58069083e035c34d8699041a093472380651c861b1c4ae80d5052a382a126c69b0cb61a641f185c10bb625448698c98841b107c0e7869b0cb61a6423885db1c56170464c86c71cd1073e3178163825e0384710412f883e01a4126816308be02d409781cf1cde0e9c1588469226e08348b4821d0831073e0978163049a01a434c869d054e0d641ad81cf0c7646bc05a845f1afe105c15b910b1bd5105e70d84631c39073e153845f00d2073c31d8e0508c635fc703412f82c6093420f86ab0d361a64352869d025e105c8ce82b1084e0bf45f58bef0c2e39ac81c83831b620d745e3442782c6105c8ce87551c75105e097816308be01a43d480630d8a0a9431d84171c6e118471c441788be01a431d841f0d361a7417e8e6117d6244c20b80d5092a2f52097c1630cbe04bc73784691abe45a2158ce111c4904be0b1824d00d2073c6fe812f2292118c3bf8e06825f119c097848d1c0d073e22f8d0682c7093420f8d1702c6073c73783a70de20ac43f5841980b2019c34d865b0d321a745688af915ee184c11485e9229a2bd2158c24d02c6073c1d386f11cde345c20f808302ae01a402c869b0cb61a64158820d1bae087457c8af70c262bd42ed83e32292440c37a80b68563058c12681cf074e1bc4737808300b211cc20c80b7030a0ac220cc0690d32058c34e80d306b20d6c68b847108e609340e783a70de21c8c41a8737083234b46f2441980b2087420c41cf82c646bc6f78d17039e09fc034869902c61a74153835906b60ade02c82b6839f01a40b1824d08ea083470541639a2e093420f808300b21a6c69287a922f646c405b8721108e1d0c3b387c71a36073c38f81631cde38dc82d8e3920aa17a48548427001610e411882470496343407580a882c736948d88d2501061a6c34e82fd1226058c00380fd020608bc123824b049234446ab8d3c8e3f073c68d8d250106016468b824d0f5245ec8d880b70e42211c3e3871f108a1c5420f869b1ac239bc8868e39011e43142378caf1a1935860e78d1b1a4a020c02c8d17049a1ea48bd91b1016e1c8c41a87b90e42211c3b38743083e1a6c34c869d05fa2fac5f7891302c6002400380fd045e091c12582491a7a184c1f84d3d9a7a347c6e9804f1ac1073e3d4917b1a4a345c12691b122f6020c0e74d1b9a4a020c02c8d17049a1ea48bd91b1016e1c8442387670e86468471f82a500c6107c04180690d361a7417e891302c6001c117824b08ea03540758d1a9ac303ac0514d2d81a611bc696838f1bd134960c181791bc643f2106c29f0419345e1268e208fd708743f549579c2635ec71246f19bb639ba20cc0d3018e1a7412282410386091c879424d883e01a434d8699055237cc0318297049a117c37884191cde03dc06a895d0c2e255a378c29707c614243179116849b09346f090e11b2a43f2126cdf3052e45ec031841f00d21a6c1268d2521c21bc407b88b901a91bc604180590de2345c14580b70e4620d439a84711ac134961268df3052e45ec03182a9083e01a46d284191b4634946b18dae9b4739bc07b85091b4603526b1c69b0d3a358a6d7c69b0d32383c6fe86c701ee257406a4da588e611d43788d171b2635ec6d24d9388e238da6bdc69b0d321a7417e86c717dd345e23a84711cb11bc62388e02849b37cc8bd8069049a345c3178daf1af61bc268bc24d1be645ec68b8daf08e61bc268bc3e30cba4412126cdf3052e45ec20f808300d2016431790f9016e1c8442387c71ca2364c04180591be645ec14b824d0c5e43e405b8063083e01a434d869d1a2e358e17e89131ac509366f9917b010601646d9847521f202dc12684731c75093639088470f8e11d46f9917b08e609326d9cdf3052e45ec20f808300d2016423a90f9016e)) (q (ReplayFast.packedGroup 6 0x148e34d85228a4b1a6c292451f8d36147a1fcc06507f101de030807680fb018403e40a581120292051c089014502a604480a88b6b19d42da45bd8cea16f22dcc6750b7116ee33a85ba899b19dc266407980c201e2343c6730d190c8634e8320863b1a7418e43198d3a0c6231dc08b203d05be045816e82db022c0b64173811605ca293c69b0a4d00e620a8038874f02341d3450380d2448a27ac06919cd12360348ce4888301a4670443f80d23372214c06919a510860348cd0883301a4666441780d233221f5c06919890e4e0348cbe872301a465d438580d232da1bec06919810bfe36f86c0856f182c3604175a25a01ba0b8c08301fa05720a6c78b10561dda097c0e121ad035e1938272815f183c13940998ae212b429240758d9a1d1a035c3850d660df201cc0ad0cbe035c32f82ed015a438414c808706561a6c34786990d3a0da41ac91270186032405e819700d602646c580af22f21d6c86383a7048e005401c8075025e0bdc5408aa1153e299c28385031a42110437c40af8d3a02b414c869906d20d6405e80c9018602bc0a6804100f2123c052414d8d3a02b414c869906d20d6405e82c30d561a9c13c804502a6417a057c099015a1a7414c869906d20d640cb8069207a1a6c540409980d602b434e82990d320da41ac8197017a032406190e1224e0534043832b015e45e43ad90c7074e091c00a8039025e01d409b81471a461cc439a8845106a1c543a280991ae243ac6854099848e021c0b88cf5082e02620b8c0870206057c690841b0133036c04c403980d23304662903d199232dc081803901b6024c0af8715016f21143a040af815a1a7414c869906d20d6406880bd019202dc0b881750bd208b4737863b0c560adc05741759bae0a3c0ba41718d3a02b414c869906d20d6405e90e1224e02dc161806b032e03240b885e902eb18bc7374171810e35dc6cb8e0708c605c40a990be82e31aac35382791a06011482f80db026e436a05bc069083101ae056869d05321a641b48359032e02f40a682a9010e0cac34d868f1a9234fc658918f1ace429c23182c3048e02dc6a6806b050e30241188c9b17d61da43b682ff06be20d43f787ab0eae1f2c426820f085220bc33e83910726194205bc069015a32fc34e82990d320da41ac81971a7e429c65880c305520cac34d868f0eb60e9c6798015025e28f452f8441087e405a035c62f00d502b605b822f015a20ec030848d017a0faa097c6a90d4e40ec22e40b7815a44d405b80ad00d21ea48bd812f02ea356c66c8e391b42384c02d817b02e2021c0718d3501f604e4246819509ea43620bac0ad00d210840ba8ce4884302dc3d4917b025e02b4210817582a605d227ac4632355123685c80ac8843021c0348cd3225632fc662805b030e44cc65d80fb027242e40ca8ce708c643620bac83b00c201d405e90b882e304140a390ad02e904b607d8139025902de05691350f5202b405b8e2700d2336441d806301de05c205bc65f016e0baa20cccd10c5e17a467740b78f5202dc07780ad1076018c0b8c15300e902de3d4829722f6018c05680690d3233946628cbf19a2021c0be805b051218bc67784650bd2106467386c7084205c460a82470c3a20844138829106a1fbc3d387350e4e1dbc05b82310346001c09644218bd201a465f8cc50d320bcc4e88139226632ea20cc08b032a09321d3c69d0f2508be0348cd682c707bc816414d80b601746a440ad9b16058c71381630f5202b41178e1300d23364076917b1bfa38e403186ab0d521a9c0a6841900ea370c1398041008e092468687431c6908be0348cd901da45ec03186ab0d4e1c943918279008201d40a68e2682c702b43d480630d0e058c1d380ed029a01f40dd84f505f1058e056868701da1d5417e87a922f61cdc097818300c61aac35286a70d3a0d6c1bf814d083201d4139804102c635cc3cf8847045e386c67e89f0845f35047128dd3038e08ba0b1c6870f52018c05680ed0d4a1cdc355837f029a01d484e8041002a01f41fd86a722f61064139835b0eaa0bf409781831b820a94362821702c616fc6ca8d730f421e943d188350fde20943dc87490ed643742108dc9038e1232210c1830842118c28383ed0eb11a1e05687a922f61a1c362865d21a11d5605687a922f61cdc0318dfb00d233440768e051bf21aac35486a7029a106403a82730082011c6818cfd1c021d0e22e843d13ed1cde05687a922f6018c355865f0d4e03cc31787370e4a1c8c13c804100ea0534175472381e60a5c39182c28e6f45ec343c0690d361a6467790390d0d1c9620c83a68e470ddc1d3442780520f7a1d3c65f05d502b671f86a50d5602b41c187a922f601a43918ce51b4e109c0208063074d1c8e3d4823322f6018c70582fd074e18ee354869b0d4e1a74020804708ba28a4518841b14490e9e07883ea815b18bc05687a9052e018c32d823301de0e9c2e98217002a0fae2098078874f11cc07786a90d4e102403c80110082011c6b5845d0ac2127a119c06919d5058e34e805f11ce245447681ed1b8d02b63d4917b015a38e46fe862f1cde17a40b18d891c6d066605b8725104a1fb42a940ad9cc243f43d4829722f637043178e4f074e03bc1f582c3048e1d0c39b80ad033239ac6d48e070bd20bf4119863b0ed2068c86a8d6683330a5c031865d0a0e) (q (ReplayFast.packedGroup 6 0x217a6d7c53f0d8136a63718686825704140b641258256004c0924da7873a0fe26d2c7a71021368e16e8da18c9a16ba6cfc6050d810f8630486c087af0f5c00b83e09b371b8c3604d97872e0f626cac77f0e85364e2a5852b0af1362e2fb8d0a9b131f4c40085a91b07192c25d4d81894e13326bfc32d060935ee1e784cc9ae717ec2f7c8490eb217ba6b8c7370ede17c21ccc6610b6e16d4029839907b11dc63ac87709adf0f3c2dd4d6b8f2a41dc8a04d6786560c6a6b1c59d005535862a5850e9abf020c0438cf509461f846adc7d50979355e14f83589aa71bac3604d4d8fe61fd43e9914f097a19043414d3f9a7e0b6a6a4c3a90b5135062ce859b005534fe32186829a7b129c28f4d35895a1482699c2b91c5d34b619286c099eb14b467a4d258c520352691d17506c134863bd82569a3f0c2c3604d1b8ede1cda68bc849058e44c41834d138ad21a32688c2c7060d34360e9823e9a17021c0428cf89a0f453c4084d038fc233fe8a7868299fb127406a4cf98b2217c267ac4a30a2133ce04384650f4933be04480e701a933ae00981fa99cf14f42924ce5809a0292670c04f03fd214e07a8852841b064407a820c99bb00dc02d80db012633660968cd7a2021c52669c67503fd334629c854102de004c0524ccd80820292664c01902dd33162b38cc1895a147a65fc60f08b932ee28c863a8e9b024c3a681ac996f199c0eb802b0b360802658c35d02fa05d2657c18722752f3625685390ab2147a5e3c105164706340b64af582da42dc085851e8f0309243c04ad1882601f24abc5cb0ccd25462d18666873f0e841cf866686f70e6c1ec437586f60dd4360491b88e20fe248ac6270d1d050e0c78142901b071440689b091db0dcc36048e78dbe157c34645818b0206fa0a3c0ef0086051a42cc52b0e6918c631986310d812156069849e90a716040de48518a861b02427c2cd20a5213619e80d4908f0a644234835832e20d2425c1ad0ea21bea423c197049921160d680950e9b1c5c3a6483d87360f7241dc5350d4520d615390408e5f1cbc38c4833858e0c02418c0f10de120be0eb81fe905b11c424f482b8e1604ba137c26f04da1b02414c45901491c96887872486db0db417c482786da1b02401c8030e1520961ca83d8904300a41ed4147828e43ba0dbd13b231a057a0a1c143036d207600d81fa9037075c1004819a1921c9a409c39507f11fae0c087ea901b1c2c878820884eb00dc049427184ea1af4138480ba09216ba402d10f0f65200e88087b2814f03ac22b80a68ffb0e541ee47f980921f423fbc045213d1fc638c910f22751fbe07a81b88f0309fc0e3878104610e6e1cd83990ccd1fb636f855f0d1d1fae385910122751fa63a187930aed1f9e07a849e8fcb11143ecc77d0e851f4607580a28f7b1ef41f64135820604d23e7c46b2199073e04081ce8e131a4438447cd81b644723c8c0850f211f2604390a88f8f11ac8c847c580be451a3e1c08122b11f0634890248f73013c82c47b58d3a4182096c17b02590ac603282b08f6705ec72b461582f6185237ec0810df91ec634b90568f531a44811407380b201ca037c05900dd01c602c80708be71a4c2f945ef8d2617ba2f8c6930be117b634985ec8bd71a4c2f5450f8d2a143a285c6950a1516b633685ac8b5f19b42d7415d81060572104c05d0411025e04080968137020404d4231810a08c20afc08302bd0fb602f83ec812702040494425810e10921f8c05f07e10fbe02f83ee82c3020c0b0420f80ba083a105c05d041504d602d81348263016c098413380b604ca211c08708450256040809485bb19c416e42db8ce20b6a16fc67105bd12fe33784be898719bc26144c18cde130225ec66f09790b6633882d8846b021411a46c98d221b22180c6970601144634a851089331a5424c43078d2e0c1a182c69706090c0e34b8302897719bc25d46cb8d221b2a367c6910d9d16c633685b08b5319b42d445ab8cda16aa3afc83d0ebd1e9e41e88028e8321343a04773909a1dca37bc8350ded1cbe41a872e8cff211433f4597908a165a3d2c8451aa51bbe42286ee8f47211440e47a1908a1f12149c7b305251e7e3d987b08f371ecc3cd478f8f661e3a3bdc7b30ef51d8e3d987628e7f1ecc39f47938ff21fda3c3c7f90fc91dfe3fc87d88efb1fe43e747778ff21f0a3b7c82b10251db6415880a8ed720ac3e6476790561f023adc82b10091cc642c873088db2164236475990b22032301c7a70c0514de3d385368eaf1e9c3f847558fde209a3a9c8250fd91d4641287508de7211c3794747908e1ed23a2c8470ea51a8e42a86a28e87214c351474190961a8a39bc8510d451cd642786a28cff20cc33f465190621942398c82d0ca1180e40d86028e03206430145978ffa165a29bc7e70a6d11b63e8846c85271df4149400d8e02003237dc6fb00191bde37b800c8de71bcc00646ef8dde00320bac0df00b205d2393c05d21691c96081805b21ed05c60bc81708e4719c489f46d58d321b5237cc08d20e11b66046906c8daf023483746d38ce6419a366c04f20b902ae04480aa814f022405345b78cea16da218c08f086110d60478434842f018c10b4245811a091211ec08d047908fe046823e848302341204243811a090a362c6990db10c6e34e831a8d1f1a64369468d8d321b5a290c69b0a41) (ReplayFast.packedGroup 6 0x18bc8b18ff30c2a3f0230cc06300ca17647f18f950c5e458c7fa86151f850fa62f3814507d218623e0c6eb21ed18660328f9500c63f8c808910300ae052c8b18fc301be04f443f888310c6424433d8837108240843c985770a5621e42b48885211e1b2430c8dca87d3179c0a283fb2206018c02b83fd128e25947f08e492016052c8b18fc101be04f4465888310c617041f48dcb201a40143e086d1110925962f3814507f6440c8d14947a3463e4a2f3c14507f6440c06680bb00c646e41fe8f471eb63d5424f844b08ae10e47ac8efd010e11841c7802f01b20fc48de8f5d051e1704212896b0bbe179c6a6901d128e20e41e788010b5225928decf3500c63d1c8ddc62f1e9a0874140914d236e3cfa8a6c057229a05ec85750a3a1160b7a1f8c38f08c2033406485bf229215c427e90a307e146e60328f56a36f05448b14f89805e42ba0a2cf531f1205148b14f8987f6440c8db81371f120ff427d8f8789963e1c09e8fb4a36f46dc4364ffb9ff60ff47fe51b789ba46ca8dac0651ff946ce00c800f025146c601787f10129367e33a8d9ea35f16448d6d0fb203946ae2528d7b8a8635ea8d4c6790d91220635085290a6221dc25284cd079e21f42d485911101469e13582c29b970a346e551a5803a003c303860507b5468e0a584cb09f546862e088caa147428c211519f865a423a8c8c0cd003a46428cec019001e0482664c0c91991466e41c9199a1160b628cbc1ef0e45427684e901ca32b032405d8137037e457a397c0950e5e04628c8c60708614576369915ca31f18142da50a98bfe42a28c6c1270372457e030915e8dcf0bd4373518b8c1a1b027edc11309853f16032806300c23b247e2821f1fb5462682e82d8a2bf3cc48af8e8b00c23a6609c8e98a2bf3cc40308eac9e63457c09e813f1e61457e79c813b1ec1440e8af813722c6136c8819189027e04ec7b45189a2be136c09b91632306440c8a68f3ea20704dc8c1806122063a3a8c1c019001e049a8bcc13d1f7145a606680bb0c0e127a8b1c0c9017606e28afc4e910d9457606580c900c60bbc17686e7059a0d628acc35f0f3e21828a9c2191dbd453609e813f1e69452603280630c4217628a3c71b1d6d451619f913f86460e0a89ed10310d944de3c9857aa26b408c8a0512d869e0b341784f8980ca01847c48ee3027a3eda893c06500c644962cc85d69cd31ae473450cba19604ca48ac245047e0b343e5c32506351e4602080e500ed1c7682583f888ff11fc1fc471b9f6208747d5461b8dba2452212c4250c361d543e5400385fa092c001815d0002001c38e40038e9244248c5871b0f22000c049512383160a448c4471d84fe1c7209ac1810269448625783a50ccd447629e842b198906de0c08103027206da88dc0e500f1445e1ea804f0b75348e691901ca227199c886c47b074a10c2885c7370ede17aa3f1c76f0fc537061918dc0a20b285c4c1811314e1440e4498113115d43f603182170042035287dc839100216a287cc5910b2a314287bc69d06461b02879c6210d1d43ae3008444a1cf129433350cd8bfa4332828c6ed20a14386021807a9b470edc6d184bf0c96193c2d7905d05b5368e3eb87db0eb61e3c6d150dd876e436e2c885a8a1af139c86950d58c82190c8174e6b868a39aa869c4ad0a3e43466d384d4a19b0ed42d450c9876e3622862c5990b69365e2db85b500a6365a860c52b0a96142a85fc3bd079a00aa055c04d0155411e33890468dcf1b9c34350bba0ee0b6285cc7410c8e12f285acfe91e4e092c7f850ad865641f2854c1ed0b61429e6f585788ca3194484fc77f097524f6300893ca0ab14e482a509d9072422c8a050718cee354a837c2db20db1e3c421868291f317e447c506781120044046802103fe09e2830c089011a09dc138860d1ca5417e2d5905d8eb61e2a732c3270112023415e8e64a08f411c39150599072422c39150578b2216aa82ac08f01161574291493d8bf624f2820c60d03fd40f625184bca03f023c045853b203d40ee4388897022622ca81cc06d1d1140d620d85f0a05f12f4812c2db20471e3c3ed501f894e149273ac011004207ea737c02f00dd39ae370868c9cd3334c13c4e658c1209da730c7370eb616a272ec76f0bd939662cc86669caf09e4729c011004207fa728cd1b0bd9393e047808b1c8f12b42b485269c8712b42924e3f805e01c48aa86fc9c770c9c15e83869c73128c71bcd5b0e6938d66ca84ba9c5f0a740ec821695db0a5c7124ae195da2b941da8ae09c57077c0f086669c4f199c0f090529c4b074410b4e2180ba07143774e1d88ca0e3c2e083f087df17041f74e1b886210dc70bc53d1a69384e04384630f49384606e80e31ce9383e33e86ca81e703cc705c18f01a9381e079819101a93816022807690af215c41b4e03a0561a0a700c5910b5d37f66f480d50116414a6fdc47f0d1d37e626983a10d1e172c1fc471d84961c726f9c04f024d1c76049871d0ca537be0c0810302b937ae3c987428c3b17a430e4de9811a0a7c06a4de58de61c326f1c70d0e2e024a6f0c05b21b1376e029802a9baf1b7c3474dd38b3e199a6e7c27f038e09241184da788ee369a6e5c17b222604ca36bc3150dad35362988d4d0aed372611383189b8f135c26f83d89b8741dc3d64dc1867236ce16683189b63163c2d5485f8f26))))) (q (q (q (ReplayFast.packedGroup 6 0x43c4710913b07ce02cc1054e498fa612ea0dbc507036d33ce140894781c63782443c6dd0d811ece3c987ae800b00140008137021e39248af400580c20014773436f806e03ec0bd87f1202100161fd80cd0176019400280d901be3fec7938fbb08ae162424f400580ca3fec1fd80cd01760074007836f1ffe112c002436f828a1ecc00080631fbe04bc7f889b11faa3e3407d803100de015c0438461071e0dbc3998caf1ff2221c0968fba910f032405d8589110d0dbe7c680631fbe032c05d80570de645341038fe921b2096c0bd818705863eec1b78ff88f670514000803107f6033406580bb00ca018c02b801b0e1a1c5c7fd8fdf1f1a1ecc2c480fb093e10e422584571ffe3c9c1c78097229a091c11f8fe8910303ec89d47b380c20004087815507f61c3438b814507fa00c406680bb128e127c43d843908ae33cc3d985472206353441c884110021e4c440857699e73d848088f04928f1c443a885730afe1ecc7b08f8b02fe06b23d9c0010e16440407d87b3103a3ee23d9c7b30001051603281451ff9221e1b781bc812b00c438b8094905702ec0078457014905167ad8144903b062489d480584ce1bfa1f4c18707d105160a280651f85110607d84408f6703ec4014441900604ba0d5c0c9017600640078f87014505160a2817b00ca3e520a2c145000200c41fd80cd0176019440e849f087206ac3d98441100a1c648088f2c900b019402b8f95221e04b2220c0cd01760fec8b4849f00ca113c22c8e5500ca018422086c10c6218b4809828f027e037c0328057201e3fd4679882a8f6701940318fe2835706ac1fd80cd0176207424f8439028a0004018806500c61ecc7ba8f1901f6404440287188f6706ac1fd80cd0176207424f843922d2051400087b300ca46d410e821b110e3fd41338fd6910f1afc35c806500c2110437f82b31f991ece09f80df00620194037870b0e1a440438b90111e121ce607d87b283570fec40e9169028a000409f80df00621ce4388875103560d6c75e88870d7e1ae4359806500c211044a38eb29d7b032c05d91a69d6740f40328fc504363f3239cc6bf0d721acc03280610882032c05d806f236a251c39c8379234d1ce681e80650e71116e2c1845a9d030194007801b19a6371240ec145000204fc271886c8e733f144d88fcc8dff003c40e42b3819602ec1bc82c2828b019403080010176003c7718e9d01f63d6c759813902f644ec887874f05661bfc06d81451d011bfe2b9806100ca3a740bd813903590ace03080651d3a00047718f5b1d6605ec07d813922761ce437f873307f601840328eb3019a02ec24f82b3006e00f474084571dd90ace21c871700c2019474e80fb00c63b2402b90111d02115c776844f05663bd4768838d22990ace05d800f0146091c031806500c23b248b1825f1d7a3b6c10c828101c60aca8b1c0bb001e098c051514d810a072c3795111806e404606d80949eb70544724c0c9017616240dc4e1d861605b26ddc01d001e14fc8084947801e006c13781fa928300dc06d872e91d319842664001800223a40308019001e36ec74748ed8a86129426648e98002250222dc5870d82116c7ad461985020a1c767414589220292000c145000201947fd8065128e3d5a0a2c00100ca3fec00083fd028a052c7aa414580020ff48ce8f54800300041fd801d001e033405d80059b8e127a000c0050032003c30c8491028a0004474437986f223b23dbc28f039d0006724843908ce018c02b8f471e6a112c22b81891eb23bf4043802f01b21edc70e8f5d0c5e3d3410e82810002453409b91631e7d1ede06c808700c63d1c065805700361edc8888717222a1bf41438247047e3d2a383c7072039454e032906d8cc21352474c8e900093d462a384d491d323a48dc400580ca41b40028f50a1ef1e3c16f4005800a25060308ee6800b051423383fb003a003c83683d908ae112c03180571ea63ffc7c68fdf1e4e021c0c480d9000a3fc40008137128100160318fdf1f1a007400783d908963ffc02b862f2006460c1478e1d026e0012836c4cb1ea53d468d98f508003038410e82810f4a3784385800100dd203610d880ca07b0aa410e8fc490af215c85250118a820f627c3c32502d93d6e05d800f0149258e00e800f0cee19d41ee4335866a1082483c03909190fc6296903c828b051448383f092c341b48a049418996460a474c4cb11d1241e26b91b291d3052c8c146198996052c091414587e205141fd910312c63d6c30c89610cf61a0c41c908b0fa640441fe88e9120e13ec43d91631f0d241e26e8941097e193c16d8906a02340441f8461987e21864808c061128e3b9a30cc3fb00ca007400786191ff6132c89383dc91d3052c4744f5b87e246cc7ad814509ba23a27adc3f100ca01844a38ee290d30fec06680bb093d0fc68dc814507f6033405d80631c920ff47aa8f531e8e3cd47ad857f10d2127c21c844b08ae3d6477e846107e200bc06c89610b8246ec7ae48e990f601b44744dcb89c2440a0a2c573028a372c72440058f7644448269115000a44ea724c0611d1d372e2b9919d028a01840a58ee69aa716442fb85aa9a9b4074441496b8b3216da4b2d1531d991dde3bb8840928f052c8ce45e7864e354a1f4c28d0e2505162f3814507d2186603180650bb20fec88191a3029618641fe89471fc2) (ReplayFast.packedGroup 6 0x406450f4553a0a6096c3da44559d6e3a1c7508cdd1d1d11061dc83b715bd04be017812e81cb0394666442593ee27fc1dc89f88847129c29043e7832a04aa159c667073608f62d0802a828b076436c412f81b2378c03740b7816e04bc4f781ef13fd04be0f581ed142d02de4e989e503e2275204ac017024101862fe85a880af19ec2c790fb0d0500162fe902c800300041598095028a0fec1f383fd084a21a400280610726019403191690d8218b47bb8f990bb24682002c4551f25000604a814500c200041fe8ea08003001415991b700c202540a2800107f6033406580bb00c6015c00d812f1d2a3a4c11e8e9b093e20ac21c844b1ce23a7c01b8461071e404438a80b70f42108c27e8cc91d2203f40bc87cd02ba0a1c17d82451d2d04be7ad8f931ed20fec41580cd0176127c21c803100c6037c09f8f0b1eee404438c870f136204bc7b888051f010ace04a8005028a00041fd83e707fa110435e82b2888310942c1858700c20e4c36091a51f2510964b18d5c856715fc2c482b3084a05fc7cb4425819200647b3818503163d7c70e8f62856716247b483fd05663e4c4158f0a856704fc06f86b90062160c2b980610726018c42281ad0e9a10e43a782470e1e01bc15986ff084a087410f8f6a884b0ff400e800f1b8e3dea1f3c061012a3a8211ec0cb00c2006c042808101063a5c7388e9104ca0c3c11e41ab8a86133204ac001012a0f9c0d5810f07f6033405d910309f612942668543093d100629684a309750f9e002800107ce100409d80611eb63ada200c09510d90f9e1d48095000203ec002810f07f6018409c817b07ce15cc21284fb1a9a131c41c883f227620043b3904d0e2211048d5887d0466100401880df00de42a443982f90c1e0c9c838444187ce15cc4344425812a136c89e800087cf000409c809510f613840008139012a21ec1fd817b075203ec0a2801d001e220c26b83dd10ee44ec39d8757084a0f9c34184670aa620e429684a31c91109633d912710fd0f9e1fd8095000204e444184d710ee007400783dd1b76218c0bd83a901f605143418839107e20dc3e9876720420f9c44290870d9211a41488de101be10021f3c0650abe449c26a90d3094221e429684ba86f300dc42241ab89ae44f2059c37905f102560008005012a06ac059420b8e0a40720d5c1ab07f6054409b83e70872082a1b7cdeb0af9082e030836f1d6d06ae030882b1d0d02ce04a800502a204dc00080fb028a0fec06680bb00c202cc212844102f606ac24f8439089e082c73f87f12221082e1fd80cd0176127c227843902f603ec030803d04161c5c8088e8688b7195c26a41ab826e05440d5844101f615cc2bf84ed103a00f439c817b00c210e4227845b0162119c4228e8488b7018422d836f1cf9116e0bd80fb00c6018407188451cf2116c742481d82f6018c0308ec71db23bc414080e308ce3782147c583051d10960a28095035602cc0028151026e000407d806300c2015c212886708c20e3c40e8ec71d623b64140817b01c6436240ec0fb00c6018402b803d103a3a9c7558eaf0502061c65790d90e663844379914d038a3aa48c08ea4903b00f407d806300c2015c0bd881d1dae3b0c657828d0e664364379914d01b607147678e7d23023aea40ec0fb00c601844328ec505062072432c0fb10c9219e0308ef8884b051404a81ab016600140a88137000203ec065806300c2015c00d84251d6a3b2c7778edd02f60e2c01e80e3041643b438b86f3229a07147698ebf10ce1b5c11e8ea305f637ba433c24704c6024c741486582f633ca40ec17b128d1d2e0fd85ba8e7322bc1d988a6884b05140028095035602cc0a88137000203ec212445b831233ca212c061088205ec22d842501c63b7a22dc06300c23b7c1408ecc8883018475b442588c237820d5c0cd00c2007404381ab1bbe12320d5c425010e01840d5844f1df106ae0d583fb019a02ec030849f10ca13b422d88670766336a212c08100c23a1a147c5870d8106ae0418081010a03240308019035639cc73d830f02d906ae04180870176018400781ab014a113c751420b8e6644ea059c095028a019403180610c5e176477d88cb0b823b3204ac00502a205141fe820b012a20ac7e04095841600140a880631f56082c0a283fd000200c4002815101f602547e0806902a204dc1fd8963234a0f9c22a8f0f01663e94318826705650256105800502a20004147809501b20384786409587f60f9c21c8151026e02547d843e7819a02ec00e800f093e13b41ec40959e1e04bc04a870c851f082c0a283fd000a05447e0420b828a0ff4000813707f6033405d820b0b06127c21c845508b21d2a105c14507fa00040348137000a0fec06680cb0176006c105844107ce127c8b484390e7220ac227881d0c5e18cc7259009201a1b04230838f0b820a3c212826b0bd208fc7f5481d90563fca39cc3fb019a02ec24f843907fa1ce43a5c17b01be03ec8d88f2a8e730fec06680bb093e10e48b4844101be00c403489630e721ccc82687170e2240444d88f210c620acc1338f1487cf037c09b801d001e15cc2bf84ed07ce12441ec43e782f603ec3a5881d2015082e0a283fd00020fec2718031019a02ec0318057093e10e41058f1b19b24042105c0cd0176127c03184571fc102ce0e2821b010203644d8870b2202)) (q (ReplayFast.packedGroup 6 0x129426e886703be078476c86a515bd3d8675386829ebf423480e4f2b8d220dba78cc239011e36ec0668f5b20363c62433c08f005604844334f199b76150c11c8f5b019a416c26e8f2b1e313d6e00b887a9e33048478c4f2ba0b63a8278cc08f099a0e5c750802a9e1f13740904e4982de034421b4e019c021e52278c66b0cda2ee21e2c543078a13c408284cc9b77129c2a185211b76041422584cc9b77150c34d8677094e1484787808f1b7610b47158e489e231b6c3464f0f885610b4047816b1ce2129c00784f11aed24c6000893092470004491492d800224b2278c543078a133427881209ce305ac11c8325094e150c6af802b013e0f4426680f71ce13c360128027048a034c21b4f0b83260d62784c0f100f13c1608782da819b007406646e58ce61b943604ef58ce2089c6ae4cf98bee33e2778c2f91b79033606684369ddf1a4c2ca867b22fe37ba0eec1dd10653bb619690a520f620ca76cc7e30c6a0a542378ed89dc7450484690a490f7121421b47e388f60a8476c463790f618dc31c85f10fc6144243dc8491a421f7443d4edf886e3b761d283970b69378614a8de09db707840e985b69db3091401484369a0719e46818ea49daf380442e4ed3a10a1b2a6a6c6831072422c3e98d4c9da3193c25e4ecba33640726adcd210e6a192c6ad4ec999fe2042763c6930ce235743a08d21152a20e431f86829d8b20e480e4ec38e821cd441c90771a7d3afe89084369d7b36542604eb5a0663a92759c8111d5f41dc16f4eab8226262a754c5951a410976242825c9d4f428c41c4ea589464302751c4b10ccd2e0e6ae8b829d3f291c5248e9f14853a8625884d49d3f184c3d44e9b822625da74bc66102193a56258810c9d27152c42b4e9180a607fa742c3531ce5097612e8e83886e0e8c8614d9b8ce6366a73cc01703fd39ce36e868c8bcf0c9411b808f0dd60af42428437003a009c739844d0d3a179c32c8495109a1f2a739c31502de06341c14e71809e09ea688cd1103ba1c8a12ec53d04ba34d2734c5950c2617ca724c2451c77032c0154e2187a638760fc85ba9c03453c8524deb8cd619bc5d14d71831a03526b0c599089616d2462c839214918ce089898084bb113c12e88c50c6534863498d70918b112c29e848f1b0e16d2319c8c50d66055c11384150dd618cc36e827b03c6348420a866f1bd638046ae8d61145a38466b98a969c0319bc6b08a31154235ce19687b0918b112c359842b085a023c4628d7322a616d247fc00111fd35ce11c816b1abe00ac07b81f904f524066839090918b10ac113808f082a23144808d72918b19bc2158227011e105424a88c51abd37be41c86829bd719bc50d8d5d142d35de00088a4918b23146ae88d29aeb130c5d0d02305bd24ae000892a92932e745d089438cda3572480c9011292250c3388d5c84bb35d4225844f0a7a123c34d825d0cea1b041308d870b7509766dd851d0d3635dc35c825c9aef1a6c36086551b8e434c8b08d769ac329045108d611489378e0d3897284bb38ac12e82451bc30a8431a4dc783b20a741224dbb802a004c12280cf02d9363e08281289b0f16648694d85831a06f26bbc27b03a607fa6bac51d0856023c66c8d73892a357a6b0c5f71a2d357e11b816901a934866af867114ea1a4c6908a709abf2e745d08b710cda34826aec6931a4317dc6904d4d897a193c16d4d178d2e345a690c5911ae1346e5508d0b8d2233ce33c868499b3019426a4ccda2ce40725b8c6970d262dc22f7c6930bdd332634886931785000e14180028e9b036c3a6437981b60de265dc6b51cd11b662fb86d8995f17dc86e4adf8cee439a1f7c46907dd03ce14c80f28f9314ac6b0414381ce050a3e3c4650f91062e0c587c68f8b0a2c3e247c3805e1f0a4d8c6eb1c75251e2fb8e0092770384708492f81d6029243cc52d1abd214e0c888529053039c414412d80b604b237ec0d90df90736041869b010e361c82d8d85010a35dc8bd8d75039a363c32d887891f31a6c34e8173004e42dc0688437032602b2478d12b0f0520ae370882a91d7180447c48e38dba43ca020c041223522160ca8cba90cb1b6c83e4779814a013444242578102021446a888f10ca231a054c0a904ae020404386090c0a22543bc81fd1e251de630286090ef1232e2198431094e219e1cb84cc84af095c0548081010a2254304860503fa1de47884771802a005c11f80d30861095e44a8609028a095c3b884391196034c1508431073a219a465c1450ee210e411f8029086211ec23b88678d2617d404380850bb2233443385950be102a644a80eb015121ee325851081531dc421c8609015121ce290866520a51de643d81ef03d623d212bc7710bea021c040808510e618144b381f104ae1de43be844907720ed44a584d9125d229e04180851a21221600b80491b0210d243fc0bf018208fc014843090fb120415080d490f723ac0f888e290f317042ed88cc90e7182447b48698d221cda433c6711a351dc630287710c0e24da3b8c6070ee1219668581f11a42205a3b8c6090bea020404288f103e224ec12b87711a15218e16682e8908b1a4c6b9482b868a41f240ec1ed0bfe36c2402c025002607fa3f8c0eb01511f3624081970da215c23b3c5691a691ce636f868c8dff013c09445878a5a161a36cc3b91c01161e29a8a5e8b07) (q (ReplayFast.packedGroup 6 0x1d6c4a383b7224f123c52c4dbf8bee1a4c33789fd0a621cdc3ad8caf1b7d3b1e2fb86930cde285429887370eb6123c6578a0c9b4319bc5438a9513fe14c437185fb1a531a1c50b82f7016e07f48828d289abf109402b8d5f0922449a25ccec70d0620e4400908b05be0b6425c8da0a24f2a4c5458aa1140614c434885ff1d8d446e2478a509b7f123c4fa4d5f9b7e109402b84911abd444e41c88012225357e6af85f70d263b1c2988a8f13fa19e40f8868310722004845894709720b7a6afc6930cde2a1c54b89ff0a62357a6dfcdbf1435444e05b85aa9b7f109402b8a17092227bc6df910b8a6228526dfc66f1ece07b44ea4d2985be1e3c3518dbf1a520bdc09250fb828a218a39fc7db0e7e050287bc5f71d852dfe332832096f72dec5bf4d5f8cf217ec3424425a0e210926aec5351abd109602b90c300ae10946ae89f9142229c40f88a5d0a6629bc53c8a750d4243cc2708a76a1e7164433c902c9abb14d450790c3210a14d45358a671aba13845344d5d8a6a298c33c853513ee07c42c886a12059109602b842514f228444fc8d5d218629c26aec41514ea17ec34886710e6e1dbc7428a731f2e3b643088d36884b015c6ae842514ce2a8450190f321862a4a879c60103e2439e1dc86911b0719bc3a187350efe1e9c6c185ae884b015c8618424a1bb29a45518a9b0bf23da286cc66f153a19ec34247e594d63a14532442580ae435421286930cde365439b876f082a1f942248a97152a3a14339846f152210c41d18fb88fcb1a4c6ca87370ede3e5c20a8a6314d611bc76c8e850862184453283a50ba510966ca866f082a27dc21287e4a1ab1a4c6ca8ec69abb27bc6ae90c38e9614526aeca1b199210545078a1708930ee42fc866f0e861cd46ae877d0f4e112412786d89ff743dc3514f698e6e1dbc7424d5f8cde357a69bcd370ba52ce62fb8b388e9700a400b874a9d0b165430985ea9bc317ec2fc8b0c9abf0ee43f2c6930fc933f614b8c5381ee0b0a5aec323059a0ce418d4b3d96ba17fc2fe8b3c96bb2d743008c52967317ec2fc8b3890e7378411f474b874a0e5c3a5405799fa10ac02b8529064a023c6af887302d23a144578f689d0b14c4192808f092222f47b44d5f99fa10ac02b8529011e125474288af1abd3a1602b853119fa023c29484950856124445e8d5f9abe34d267ec0571ff639cc742835119fa428e8428a5d0a6629ba842c5350a6229827fdc69d064a015c2948d9b210a3fec8618a7714760c9452e8a790a66428c53750c38d3a0c942948d9b0a6a14c45308a6b14d228e4851cb830cf2196418c832b0d06210c3cf835f055209cc13b849d211b012c052508580ae1054113908514ea29742998a6f170619d4538859119f220443d390cd092e2932842c69d064a14a46cd85350a6229845338a6b14d22e0c33c867514c63b2467c507b81d609da7ccc80710121e3c3bf8f9905b941c636e8bb6a07b0aa41394cfd811e186c218801d19f940462fc85f717f9353686a8d4c9f8b17e42fb8b8e80af015c12e8f971f893fee15e8ff384e609dc497c04b125d3f3625684d49f8b0b3418f851d09a92dee3098b7a9f33193c2604f958bf217dc62a4f9380c240ac8524ec78cde33326cac5f90bee298a6adc3a50b4534de1d285149a37023c85f85b50b7a0e940fc802a80af015c63fc25d18f711bc612cedd08612f0e2cc85b70b6a07e41cb904b08612ef60ab8d3497071ba429c8d2c95df12d40b58520929307bc6d845ef867e39ca28ac46f0861015e113825d064a10542f7851511c625245c1894300ae31fc6208c7b0b1e19ec00281ef15dd015e4a18a67077217f402b8a9e970b1e343c7877f0d46191c260405791c6250c02b8a989707238c5c2894992923e4c3378b8312862e4c5de83b90bfa015a28ac6dd0d3a19cc3468d9b0d1e0c4428a9112976f0d3c3464b83971e2edc6ca8bb48bdf089c12e8f97082a2e0c3388bc30bde250c6208c810bfa1a443a1877d18e631fc2728c25076a1112639c691187f19e475445ef8ce230fc63a8d950bf231cc69085ef0b1a18442e94bc39706089c12e84151ab6250c3388d1b09ca0f5c274812522d6299c1dc85fd1a6e2f0a68dc9430ce2299c2fe8d1b153d356e5c1822704ba10543388b8509d244145318a930d26356a5c2cb8515253aa633886849b2b17e47544d5b8bf2356a5e1cd9509852e1653185f91d8d2e0e113825d082a33244a4866f178613945c184e91292286c3378b851aba1d0c5c791050efe0ecc2614bc3882a09741138f93129219bc6648f971f2a2edc5e18b930cf217f43424f959f323e546ae86110b1a16542e98bb49f731a741668dd29f332e142f74f97873a11dc2184f959a422e162fc8943171d2e0e5c18b849f272ee44a18bc09f0f184c707484f82de213a741c5f70e8133661a6831884bb336412e80d11d050976192825d109e336482d8ea102dd114e192869d0dd60af41398277090a114c13784370cb2009c18f83191eeb064c0b74f6b864a1a747ba4f0d9a663c340fb827299b3097429e832510e6147466c8f6a9eeb113c31882769ed7023c12e842b0a7a0c9443981691ed334cc22782769ecf1a4c2c885f71ec741242d54f198bee342a786cd330056028413b4ed98d2616442fb910a9a5b1a746964dbb8d32199a0f0cdbb1e323c347ad80cd0a86) (ReplayFast.packedGroup 6 0x33404783510d890d4e36e80cd011e1a3430d835186a20d4c1994d6182ba015c648c61b08652ece82490da969714b429a8b8a82bb015c0ae86071b09057602b8c9f02ba015c6b08bb3169632425d9c05702ba10545d98aa10d2235843378a8b1502280c5498ea50bfe40ca25ec11309792ece02b815d150214b45d94d618a5a14c46444d1b8bfa0ee46c147ff876e12ea0aec15d00ae346c6488c9f0dc61a0420a8d850ffe3b1c6df903922c51ffe349866f150e2a5c53e89ff0a621ffa68dc15d0dc619cc02b8d2d1b0a14a412e415d80ae327c0ae44b9940a12e454a4d03952e12e45034c7f80a60f725d9c057169709746c247498bf217dc62b415d80ae05743a48c90902f19ec75447498e920572364c6130cfa1b223a4c0570e923abc63f474980ae0334298825d0e911d562518d828e9310d40148027074a346c6cb44499286089c6e0415d9c6a015c20a815d08921d5429686930cde1d2440b85f710921f747528a8c8e9314b46818bb30e922d4a3aac7550d4214c46458b4b1ac232123aaca830eaa2ece2fb8c728eab2d343a4c5fb18e511266d1844906c61a4c33787491d6a2eca3a4cd03142911266d183630d2619bc6798bac82bb105450f90d91546128c6b186930cde0bec54b85f71db2250c224873510920a2c088914f0fba142c67a846b030a05743a487552122187a86ccd630d2619bc64e8c9316a217dc86ac1f10e0540e6296853114f538d602b8d8500ae38d412e8eaf8a5a29ea71ac53104b9368e2968531174d361623784329ac714b42988c8c9abb044c6a64c9f88de12442194c918e9611bc21b48178d2619bc64f8b5f19221ffe2fd8eb4897307c47b344498d2619bc87b405780ae1abc5db844914ea12e402b844914f210543028a710c1227e40f885f50b22181c52e8d5d0a6629bc24b8a4d076a16bc3ff87591d0a17ac40b8a729abb18145388671082a3b646ae861314e535763028a710ce2105440b8ed8925720443d38db089732844224c05708921aec35786b50c0e12e23b8c6af0d1912e634e868d0c361a3c218910d0746148418986668893015c30386050c1217d42248aa11526286c5018a6703e214d48734449882a1a4c49584b90a6a11243b84d29a04a130a3b8c0570c0a182430384b90a6a19bc35785f521aa34a454a44b992561dc402b86050c0e298c0f886930cde17d425c82df1b461e3c52586a3092e421240bc611102d12e6089897b097213a453444b994c607c453586930cf212e2495cd631256015c2fa84151ab924ae49580569ac7015c304860513fd34de0f78ab89257181c30489f68ee334dc3498057082a1dc44958607141d1dc63028a168a3b1a740478b5d1b8214743b88e2b1f7200aa69bc0570c1227ba683c5350e6d24ae29a8448902f181c7cb8d368ef7023c2478495125603523afc3530d191cbe68385ea8b071b043b3830b0d19015e8388056884b1b7434743638bee17ec58a4057884a14f457780570d3a160c6b18675091e1f045268a3b14f229d44fc85fb142222bc33a842d0872023c20a8d5f03c6112c2da90c50cc2198c5398cb71d0a00b4408881713be41dc3af879f0ef60abc12c82df05b208941b180ff01be01b43974d63884a12442c184250a7a015c5088d6313f229c40f884950ce61f0451d8a6f1a6a3614274897d034e07f47d24d638b0629d402b8583142227e42fd8a7914e229dc6b0c1f121e5357e2de85b707a6358a2c1c4250922015c2128d5f011e14f457786750f8219bc216869d082a160c51f8a45149227cc44f85310d2617ec39b876f1d0a12b488d8a428b07358402b84251abe023c29e8aef0cea10b434e84150b06366c71a90390d4214c445e8a8b095a34d4274830d0c66199c2ce859900563abc54450398d221a74212853d1b36015c0478aef091e19d43e0866f085a10542568d35061a13a43338125037616742cc915300560f4c2de81e3008a40e44fe8a8b0c6617ec7fd50398cde40e486c916b130e069c79f50d98d2217ec39b836f0ede069c7428984a07327d44b889d30226069c81c4e358cde281c5478aa10bf614c434984e913161ed60d3836e8b07358402b84251abe023c29e8aef091e10b420a85830f6a1a8429888bd151a2a2c33c86831072422c4078e85151216644b585b503c60f4c16c802b0c9a084c8ab85ea8f6b14f43da86910cde14f4577842d0d3a023c20a8a9f11b228142fd87370ede3a1454d85990b6a0f4c01582d31c691ed63da869d1a6a0c3471a47b58cf2353408986911d5243642fd87b5130d43666a6811312e21ed63da90d68b0719bc5038a8f15462a8429886930bf61a8c39a90d90f1e453c4b581e30b0535862128d5f1992287c2488057084a27bc50d85fb0cde105450a85310e6e1dbc7428d611431459e16682eca29b1e7c4934eaf87a63a142de881103c63aba88dc59912d616d40eb83d300551ed616686750d3a16644b587b50a3a199a71ac67509f612b472c90d69abf10942488d5e9b43249c4f54d838cde38d26afc42500ae357c5498a1b15162a8450185310d2207c42ff8d83076e123c52b4d5f9abe109402b8da11d8e36fc0f8914d22c614c454681f10bee1a1c17b86331b46446a8b1c1f10bee1a4c33786a30e6e1e3c3ad8947076e123c52c868705be0bdc8afc11312f145362fb86930cde1b8c54685310e6e)))) (q (q (ReplayFast.packedGroup 6 0x10923f2c057094e14ec57788a50c0a430c302853b0cee105469682570dba1e1c33c8ec90f0e1a843f28e850a662a225e1c60502d20c947388f0c913f015c253889f091e058c1e7894721a12e0e34e86dd1a3e1a324a3c6052189227e0b180570a762bbc44f8605128e430c34986050a7619dc69682570dba31cc7548b458cf62a724a3c6052186015c29d8aef113e181433b84151a5a095c36e8a191202287a44fc6050cee10542fc85fb13ee0c9469682570dba299425c8a6b0d06184c41c8837101e40847348e0f044e0cac6d944b98cf219ec62c42578c0a25ac0fb8bc282c7015c253853b15de058c12b8a1d09721a8454a8925082a14ec2538491140a07c42c889470bd6227c4084947811e18442128aa3151a28140f888d9148e14ec57784a70cee1a744a387ab09ba06ec4c481a706c21b1c7d182cd0c6e32da492c8a50ef112e60b18257143a19c425c489fa0ee1e9c44f48cb834e262212bc16311962494350805704ae14ec5778b45091e0bec20a8b831d8a164429d84a71002422c407894719f217ac0f481f103e60a2c44689f50ca61da486d83a9075a133437b810f05960b6a5c1cb830d06424433c8a9111c62a5a5c1c4a70a7614841e286a1107202dc407908b0a762bbc25386770d3a023c20a82df05b2043c32682c5099a17ac1e88611084a2a5c74282b31521251e29d84a7128d2bee0f58afa968b129c29d88a50e9216443508b830a6627f40f88b4500092e0e4fb81f11705251e400908b113f251c44f82de970740b45a2c6431d95249602b84a70a762bbc49286770a76181c2c18a1f142e1644350911321492496452877a9197058c4658b490cd61a4c39a9077229e2d144924b498bee17ec4ff45838d3a1b742c14b45a12231cc80c81f12232238c503492598e63aa480c8a970cf6238c88c48cb8cd6058c349841506c61cd48a788cb1432238c8528a1e91971a4c33588490eb23a148388a1e914b11bc2188029003a005c2768866913f0ea408784cc90bb417c16f416382c6015c29d84a70a4210ac21686090a7619dc253808f078a1d7e7388f6a878b003c00083c511490e96166834b0631058e30480570a7619dc69686dd17062bbc1d281630ebe1de6534853315191d7e33b86930ce23e544248759094e1a7420a82cd0ef2089c3af8aa31d0a2a6a3f0cca71d0a328a3afc2cd064a14ec25386770d3a3ee433384310b4203043af904a8ef319c4690858d0ccd058e1d2816300ad1d26543853314c5058e33b86091706058c3a48a3f0e9714cc51c47498a762bbc3048163082a0c9433b8d2d0dba29243a482cd094e1a74047889f1d5e290c7dc866708621684060802b0ef218dc77a82788e93404416686710a7619dc19284a70d261a740478415124a21243ac8e85181a3ee433384310b1a16840608d2100561de4113874a82c7182429d86771a5a1b745c187490cf21f84350885d150e16440b189e290bb1a8433c853314c616440b189dc8fc319e433886931b2a1a123a4c7490f0f2a3c2998a6a8e931d241668671064a1a4c20a87350e8241dc3d58a971286089c18c832b06be0aa4139827703c61de416f80c1021e232a1d2c0570cee18245c1877b09e20e923bdca150a66283a3afc7790e9718dc13c43a59f8a015c1d28a168c6f14ec25385e780a6013c26643a58b221a4c39a87a7141e433426c8a0c82bb152c3f0885d0f92423c0ab8d6680af057402b8a7482e318143a5405782e2015c237843707460e942264453855e405a226c6730d3a0b34333417180ae300c0b885ef0d26057402b905b082a2d145a48671092211346338c8318ee31bc2fb8786889b015c3038453019a023c31b847b086e00a4013875f092a11342f386590f811d7e19180cf06760a840b7831c8c6f015c3038453092217bc191869302ba033482d808f082a11bc24a844d086e1f0401483a50cb2179c19d83190636089c0a281570bb61dec3af85fb0c6e14ac6388c6b1d5e31b22f3c32301aa08fc19e831888a7181c2f3845296932d140b885ef02ba015c5cc8deb17462e945ce8491173614ac78c4b4580ae36125a1c6710e811dee5a18b491d5e2d123afcc3f18c10d462a58e3482e305c40ae80570dba32441a8847b0c521d7c3bd481f903e29b21a8c46f06a11c16382868282e3015c0b88c038c0a11bc76f4c019dba10d212ec5f91c6905c602b8c9f02ba3ad402b825d02e2301c6028c030cf23002701d06b214930060ae8057180214ac2fb867119e71a4c34241718bee19c4349905b082a05c46338c8318de1e1e29587430f0e430425084d498c70b3419041718b2217dc17d841518c629b40b88c710cf240b40f78aea82e316442fb86710d2614ac6908ed9051633cc0b8481f8a5629ba0b8c6710e861e1c3a087ab0e6a41dc2df86850c8205c428585490c3d05c64119193103e43b432086430a16144416d912302e20d8263cc5f71c06436a631c5f70ce21a4c61f8ec718fa31b433c852b1d5130fe6348eaf18c5097602b815d1d6a3614303869318c231e463b8c6b0a5630fc2fd825d16853b1e2fb86930cf61a0c41c880f0e823a142958c709d6b05745084eaf8bee24064808e849d4b0ed47c94e359d0a42f43644dbf8bfe1d026d1c1f10009358e1db86c521b535861db8caf0d8b427c403435383e207bc553415d80ae05741a98d6086a3) (ReplayFast.packedGroup 6 0xcac7884f0d822640941f84f058766360a77ac053212e0f62764c1451d8f0b9418c4eb58d221a4c6564eb38a6215dc3f987d321713abe3a0885b0d9d3aa625686669d4f11e42184ea58a8e15da738c11307e139660e386f70ed2194a724c1d3192137861f985d29b93151c3464db38c0a25aa6d8c6050b6d368e251841b0faf0ecc25d84450ed61f5a5c9d06b0d052cd659a86010bf22d1a59acc410bf62cd258ccde117262c626d0c4a30931359e00a802907b1356e3208d829a3f19d472c4c058d263012645c5310a5a322a681c2af06bd33fe169831898cf14ac6334cf38cd633325c9c601172532de299852b1715329e18d831d011a0b4a652c08b011a0c72169c2d305aa00aa64fc671210121ee43d845c99230a5411f4c7186321be433348878cea18144434c6d8cf241ba5b3cb670bf217ec5a04b6796ce180462e4b6596ca17e42fd8b3e96cb2d943008c5a987f12843278c3e98d718146cd4c61a2b21b2a62cc1eb05b131461668dc889ff42946858837204213fc3644c3f9e0a1332603c1d703f5301634886951935300e166834f06311d5634a875495df370419c90fa914b14cc533489f872e10d2224c6db0d1d109685283c5a05a20e43269198819b190c8c44005800a327c00280cd1b090c2608781e19d4e4072066c1631436015c00285430c0e19dc34e80cd0dba1b0436e869d0c360c22066c16300ae00146028a9f00ae001421286071eb603340b18449082a227c0f083c515420c942a184cd021e19e44528f61125b07bc4f4489f82c62a2a212c6710892058c02b8005180a227c6568c9b194a32ac2128b670d2a14ac86a489f953e2a2c44f852b150122961668679191e33fc0ae4449800a300a066c0cd011e112411c901a800b015c29d8005094e2bbc24888a4800b301c002442596ce17fc655400582c6286c02b8163084a14ec33b892d0dba30fc0028c4f8c1234b2002ca9f11c62a4c5018a67153207c42c7867b000930fe3028d2d218524b60b18057084a14ec577892d153e2a2c5508a9314ce1a4433c85fd189d24b661f83cb125a0e5c04783d500561674253869d0cee0b4c3334c4f8a663aa2624c6050b7930fe253853b099a3c3c30286370b79303682e8db0913f31cc3afca930bfe280a212c16300ae129c29d8521091e24b42158169011e125406a875f0c5210923afc0570a76129c2908163091e24b43af844b099a043c60689471542286c5498a03113e2a7a3afc42b085a181c29d8677011e1d7a606c0570a76112c0b1808f085a2bbc60684a70a76112c26684dd024200546ad82578d3a095a606c4a70a76133426e853b091e24b43038aef024218dc6af4c0789b6015a602c0cd0a8611bc21b8029004e005c1d184f310cd058e02b84db02c52f0e0f881ef155d2e0e37186250bb22d6614b8634885f10bc297852b189d10be64585331891058e0b1842f1b092d362a586c8968b1684333442f80ae058c21784a910f52cee0f881ef156d0f161e783c495ff2a342958a82957b2e342978ba6828301b40a04aad8bf2283a4f3d05306360a7c11f442f8a8611bc2178437099a009c00b8f0e925728542958a12924b19dc30385430f81227e33c81f11ec112ae0f88aac8893199425584491eea0c7a427c52b13c11dc62fd8b4c8d0b28f42958a3e8a3b19ac34244498cca12a42558e4906410f161928607072e114421b827901a220144274309886e1a34184912084af0b3456f416384ae015c29d81630cee1f043038605082a2a5426b87790891095e02b853b02c619dc3e083c50c0a19ac12b851d142e3c6450f451d82c6095c02b86770a761f042fa851d0cf2160e3358cf28a3b14ec33b87c1078a1814304866b1a05095e02b853b0cee1f041e286070c0a095c50b877b0b22125c28e8a0d1d4a287a28ec0570a7619dc3e0860704ae181450b8591078a18242fa8b97161a19e43418839100216ac0f68abc84af015c29d86770f820f143038605232218245778257092e14742fa84150b061dc444f8591124a07c488c89f51d0a369486649258b2219e4002489f92022a423b8ca97153a281c2c8867b1b45095e02b853b0cee1f041e286070c0a464430485f515de10543a487870a3a1dc429989fd04ae2a223b8ca6513ee095e0f882568b0717d487c84b90ee2227c62885831675227e2fa841512011f961cb85148ee312e487c8c571682160e0f8902c878b0cfc3b8425792563a120b1c057094e14ec5778163078a160c4928a1d0c0a1a4c33b84150ce21f8469682570dba43723f0c6052185160e1e28a1d00ae129c29d8521091e10ac21683c502c62bbc047858312622f0a2c1c5830ce20f3c4a38693082a281454d85fb0b2a21243ac8e850bd630145514583894e14ec290842b085a2bbc047858311b22f0a2c1ca47094e14ec1e784cd021e10542c19071128e2a6c50286a11546279c71a87ab0aea36822c1c53b079e129c26684910d42043c4a3841516b2160c7598ca30b2a17ac60287e08b0707ac57f43c582c6015c253853b0a422bbc0478415113e1f94216842b0b060f1429d8605079e129c266810f128e1a8429086771706279c41c86830cf22d124f3c9472116203c16f8c071d0a28040f589e6980f281c0f589ec878b129c1e28bc28b0714ec1e789470d42181433b84151432424441c880f1d0a160c50f4c058c22)) (q (ReplayFast.packedGroup 6 0x3a72670c27f083d10960e88ce0836719e42ff8424835f06bc1a2907d00d606cc31352338cee1a6c29d86c0889311244238864a463152c8d4522f806e036c0498601222148b63388a1ca4571aec35f8276a453377c1cb80aca44f182c2de5225811a0a84692407381b201ca80ac2a104893f967f2900f0b824052911cb01159207c455b4bb983d607b45dc4f1b843a3c6a910c03300e1487e0ed8216a43b0094090521b851a1e921f6c38f08c20fb290cc4150a3d48560099214a42f06540b65215804e0f6a568c0f115a1484e30685b4a4232a244c281a71485483e0218126837f03b40df520d81ee102403c520b94922a3c0d3898aa41311ac2bb40d78c12035a1e2c5390aba1482066c3c50c7e03321e2c3c50d05481e3918b20a40b47cc87b82eca407014c10051f38b3e0fd42eb50cd8fa61fcc2be41af835e0d0c0354f9586460c741c1818d1a493c662c8875b0ede47cc2d54e5d864e0af48664ca98e82429c3d585471e320d823ecc227049e1f6262dc66d1cb91bee7ca8ca90bfa316a1c6c38d007e1bea472c08d011209c4472418983122202900c0fd02f2057a8ffd11119ae04b28fdd1fb0f55108e29d84229b9337242bc51fd865637228bcc5311a993e2e29987408af721043c981a90af53b967c591791dc947ee4e291f9858e0c0a834d069212147de256856909a947d633182ec8e631a5c1638730987f422c34b82c70e621d042948c3e9bcb379403951f3a072078c1138272a3e3182437582bd0c6947be33182f0a3db23a42dd50498ba245322f5c5f70bd540e62fb9048910f1a64443481fa072207a710c60f1c41436e2fb90da9adf182c6b7427581b609d20a1c36b02852e6629c8b98a3b318348ec51cb8d22472a8e7c691239d13c633884f08f9f0a443e74dbf8cda36fa42fc57710be421a8f5c52f0e69048e8328122a11f238c310908f0da9351e84b86d49a4b03d46a346278c4e34922b1c5630c350a6e14d8e06868f0d241a380d4a02340448cc51e99b820ce412d8382a3cf011c03d51e58112023c22e51e38116023c29251e1a1ee3a8a65bc3f70c46174a55eccb7157903762cd83c30b69000e06e8002a3bf16f42db859b07b11d5629687549c77031471d51dd8cc60baa876d0ed0e19476e03d822ea3b316740fb85b6a3af371c8eb85d49db73b6c12251d78c4a09128eac8550489474e21980ac9e6316746d84ed384f209ec15c82449d330cb476987229d1708a412a4b998ab234d25c4cfd51e4e093c7f44b4b96962e642978b889a573cc47568e991d150e162148d2b0709474616391c2a39f1a5c3498bf6a3971a5434b8bee97cb0f0c25484cc97af472c5f2852f17ad473630085fb17b9472e295853317a947263219086a38f09244195193844e20ca7e7c08b011a414a7e4c32d23253c4e1968d028fb33c4c7e7824b1f911f5e29887d7088a191c3ec4c83811e320a8e2c197063546f634d91bca3870cb41814335885202b419a8416a38314c42be51bf8172031416151bda1ee3aa204cc0990a4546ee0b88430a18f034c86351b984520c027d1c0bd1f4546de8ac9163a2c618d28dad16322b146ce02985b4a1bf033c86f50c781820b0a695d0c71a56092c2104fc58cc607547e24855817e2152675c02519d5320e1cb802a98bf317c6414c9d857a09ea62fccad187a317c6d18c9ca3631bac15e82730706469e14f824497832f0458d433584060cd26efcddf01591e263c482d8a34b27148bf8505060537ae3388deaa3430bb4175919d8546085a8cdc2a70c5511f623e83f8a3330cb41b051939a06370c39151919d4e14928acd1590c69460e87b86668f6b14cc3da422183d608828b4c1eb0e450d6605f80bd06b1455e1968c1297832dcc1148bc0a1ef0b3c8ab40cb80c6032c87b40a7809a029a8b1c0bf018218aa777c66b1ddd456623a849ea2af0b44015515388e6127a8a6c2a5042d448e17c822e96fb069c299857c96f72dec5be4bf397ea184c5f94da38bf2368a88dcee71fe208747ef5119a17e444e25882d10ccd328e3e682f0992f1b3c7078c970a96328a87dc2c71d95345e3388d16a1f30cb41804eb38cde3aca0eec723065a077282cd059214943de064835905dd43ce2b084d49daf3b5c8d4484d86762132873c4b3086121760f8885ca1bb0edc5d9442583e210926fec48b093a37f22f5c5910bd543661a786d4a1ab0d3c4734c818d221a4c64050a9877242a2868c55f11c542a61db8c2089270ed485444838926120c06a50cd8dd60e0a861c10f193d033606685aaa183199c11ec59f047942f61df84cca0bf17fc33681f10e6a1e9c83b82df05b2043c326905f099940ae2fb902aa17312b4673509f8a6219b466650978dba1884471908f908e18d282bc6dd20f940ae341902b20ad41fe36e907e9a6f07c469b44ab83de12aa840c2d513cd34de69b8b1ca0e3044c768c735193e1f54768505f875216ba825c6071b3541262c885ec9c4f1a7471389e697671a4c5d9498f83da263a819c3b7080140968c490569cbb1cdc2c88e5ca0334224808cdc305b52cf620d844496732ce459e4f678cda3d9a36cc6930cde412436c4d29822634a27e2c5b51f73014c0fd4c718d3a31c27d1c0d1093d342e3358d0a9f27069c8a686a29eeb11e42194901895e199a27fc4ff12013dae34a8693188d3d6e3278c589e33) (q (ReplayFast.packedGroup 6 0x1c633982f91a11002e21c82690e32096c65d801b01e619cc15e82470f6e397c21e8dff0c5e3934005813705f238a2005c5e9051600bc040805900e21c2c3b287a10f461e9442982310c3a391400585510f8d1ede35b86770cae015e2188ea7086a034402b816d0a411c661348cfb071a0af438c8137048e1f0a38cc6731de109d602686750cee09d2134c2691b99006e15c82bd0036037c06c8d9122ee33da213c051025109d61cb9242803736ac1c6862f0caa0ae415e801b0baa174c20382471b9a45dc0e88cd3005a013c70d80710e1a1c5c68c82751a71006e00d8aed1b99006e213838d0c5e0ae415e8dcd22ee096c65d87b70e32006c0078cd28f6f246c7258e6d1bda382472a838b08d21f142e087bc8e3318bc2138dcd04b60af415c917719760164123848f091210c43f581771c9639b468c8e5f1bda00d421e84650f6d109e33a8719084e3a446e644278cea19dc00a84268fd719d435c82bf0c1234cc81f80891cad1c66304848f08ae49f412d8dcc81f3123c1ee40f3857a19cc07982f902961c62079d2830026006400f82bf01e634cc07c80d91a12121405240f99aaa4a0c15e82bf0cea20146de80f30032007c69987eb1b3a04f407c880325111fae24581bc81e71c6433b80f3026e0492079c0d12506006400f87190cea20146de81051afa349c0798d9d01be355407c87eb2511349e32c82ea8e33349c33982bd0e320be433a88051b7a4a1433a8677220a25cc6a1c1ef12dd349e94182bd0ce61c6417c87cfa50a04ec6aa4719a50619d440280f90cb2195c09b928702ee04340c687cf1a4e350c6c880312276037c8268711071a1c623e7c2b9004a4a1c32c8657021a064c941818d05e2085c2df8195026e03e4317838d0f9e1c2c91080df1b551f3e0bb91010f4644ec6b68d590f9e3592943c2b9250d4a261c69220a50f006400f86570562093426a52858ce60be46985283857e33a4009841300f11bf637e8cb492c743bc940471980e204fc6d5438d871a392c32a87190c5e174c1fd86750d7219dc304896307ae115c91d927d011a196432b82f124ff211c26a527d8cea1ae433b8279197631fa91dce2f15da09e238cc719071a0fec33a86b90cee0ae430482471c9633a41eb923b24fa18bc02c843908960054008802d00a634647368e5f056209e406c8465048a05dc0e7834d052238f21c6c673057a091c941805907fa395471882f9029605446b48d391b5603ec0968cdd209a346412f82691c12373493f8085038e0e3472f52838e3233a2940c67305f2335293fc44f1f2d32ee01480171975386e33981371c360be46aa4e1b8ce619dc09b813d05f236742c484fa8dfb1ccc38b80d10186019435b82b90c12091c21c845d012e1bf41ce80db198608340c68e1a8e330fec15f824700f201f4021927e813701e403e8137005a010c020927309c620b421c8d3125021c6404d8d08a503443c4408d54a4ff010468c8d391ad233740a78daaa4fb013491d461d8516187293dcfd51fbe086c7734f1b930a29cc0898a189d0f3c8478d8e868a27065428990b688ab115438d52799d56287a93bcfc503f93e067c0896ea4eb14c44ef4f8193c6069c4ec4f778ae2026406a4f4d82a62b4238dcf4d1d1e08747a3445588aa3ec47908cdd1f01115622a871b1e36087466e8f76a2df04240b64abb95760d4c56d50ff8bfa2cba392c103027a037c01787250126091c87f916e8e4b1c9438c527381de054c03e527181de011c03c520387ba00a4901526f8b32188447184d30ba522ae29788aaa4db030c05c8e6503790c76047808d01160c7419086bf0cca1492933c60b24cd49ae20d8942a4d322cc29a85311156124446052678a860f3c8f249139226244420d891e926b1a5434b89129267499c49a852b1265499e2978533129949961638f0ca0230be417540998d36031c061808f011602627a1c24f04963d0a7e7c34511cd3b663368ed89d773ecc09e8f849cfb0b1c8084e7b859a3f3a18fc08d01160b3418f4e779cf63aec73b82491cf93aee125824f1d75498e3028634a4c30234045834f18c53b3e26583dc9d7302340458323063939ee73d8eb904a23b3a92fc4ad0a4d357e3058d5ea4bb18246cd48e98a860f3c4748d6ea4b728ac2988a26a42f009c2598ce7242e147a92cca770a622a3292bc6a123c149562988a70a4a728a42968a2685ff1a6417f5251945214ac515524f805605ac653524d8a6628aa70ec60d07aa3872925c27901d202928fdc59d03ee35ba8aac5690d1d412619691fb23312f0e8aa86fc976307448244b538bfa0332098c0fb02612c4e54b81ef13d92b0e5618bb103da2c4a57dcbc315f62d4a924c1ef13c5491e0f789eaa48b193416c4def8bfe37ba921c45107bd4906075845719c948fe002851e976717dc5d9523d8ada186a91dc6750cee1ff291cca770226287223fc4d509b211fa638c1ef20b117be0c885ee8a2f0c5c4428c7087470e8c28b8436a46f043c84e523587ce147a856c611215937be0f880cc9b1336246f74821802a2082369c6d305ca134c2ec4de18c4237828f0c1ef0199471630685b6a11f47840154fdd8dba1814847429b89020a6a7e3c56f0d193a760ca91c492cb14f428f468b8d162594760468b8d16087410d8fd08d173f1c10f8fdc80bf016402f436d8d160db202fc05b00be) (ReplayFast.packedGroup 6 0x3776400858d0b510bfe2a082fe9bb70b341a782ea9b9f16646b74dbd8a6a3c12696c60f1a5936be33a918a8f7f11d43df4af38cee2bca6cec3cf128d206e31b881a90070c9c37588029b23014c9014d7d9d763b826b6cfbd1f1e04f47744d658102016406c8f8896470b340848b228b8b165430985c4984719b43378c229ab309ec138832520293556042914a9927014476741c39926070c780412380a2132c0914d3189960492151c2eb05da0a8c90f4d278cde38da14dc29b0d1934760ed914c9a2b0ce416682ea9a1308147164cf783de336a676c56919c714f486b4cdf85ae470c07e87c79066470c3e38dce99b719c439b86a30eb61e3c6674cd58bfe07c4400908b199f49142d54575865a342c8528857108615d46674ccd865a333442b4ccf8f3e4662666c5470aea34d40ab9048999714c43389070998f07f40ff8609230d330e2998576997b198c16882cf217e463a65dc113147532e639182df0226289a65ac5f721b932ae33a8e212379326e2a68e0299330d1c04d8626992f0f1c913429b8dc20e041bf829b20f910de23c843695c305b40b981950a3d11062208ae115cd324e04881c31eda09447bc4ae3804a00a46b38d5f07b92b86570844107662b8a220c44115c13236144828d1f4d191639a86450b51322e37a919b0631321e2fe85f9195532161938609246531a691a8e4298b7039c625c0490149311629d8c051542136c551866b0a8629ac2fc85291999174e0f785d305bd30be27284db1b2d2fbe022807a975f065c36a4ba783de2d4616391289683150c8254af98c0e1ba48134af38dd236ba4e1c5fd0bee311a4aec5f718b5256e3389016929b370419c85ad9c5e0bc20d5c3d1035511fe322902c87df0b9c23f867b190e1b541738af305ce11fc4a6867b190e22f44ad85ad05ce11fc1ab8355129a22f42fe8c45092a0fba4adc2e7174e0b9c23f894d0cf6321c45e91e10b5b3f7464242e788fe0b9c3f6447f85ce19e4321863f191a11fc6498baf15f207bc16c878b0eb616b42d58c690bfa30bc2478c4a8ba741742d6447f968219e433d8c990b322be433a895d12b6138c4e185d307ee0fcc617806d1b66251c84a847f1dcd2d0633c867b193216642ea42e78cf22d046468679175e184433d8c990c46326c6458db3128e014c0f185990cea25744ad86430c7e0b9c24b82d90f161dbc23f91f321ee325c01581f716a217ec2f6822917de1a7412b849106f5325e7519095046511fe171821305ca48a423f42e78cf219ec64c8c9b191636cc4a380530b3219d44ae895b1c66325c10985d105ce11fe751847e85cf199416682d105ce43cc5f7901502da0bf67fc8fe905fa3e7a64bc67912ba19ec64c895b2409322e33c8baf192619e457c85f70c8607bc8124c69876e135c6344437872e10da637c63d19e5319e0a282f0968319ec3108a7e8adf15bc26a4095804e02524dfc1131429269e53689638226284a411d16b134d1ede3db8f211e2a092478e4803857a0dfa3f5c4a70cf213341d48c788fcb18342dd47cf81c642c23e3c07502bd1f166458c6718dd1f0e35886af0fa21172174c66305d11efe1538e0a8f7b04dc0928d2a8f03038c3c047b78f6e3f9c1278fd08f6f09441258fca8f47074457681fd1f72251a3d0c4e505f11e0614291148ea705fc709471985a23a5237ec2450f9608fa30fc5cf0ccd17362e686668c3b1f2c0a283208aa338ac12244098812187a107c20f219e04d2268c0850512445223fc39b1bb50e8e23c83a288e3112c3f244098ea6208a1f7d23d01a901c63498070871f1b2c33c8c96871b17fc2fe8b408717129423f427589a2199a134c0df2271070e0e1824f04923c0a0e1ceff04963dba0a7d279137d03ce87b82ea816325c44fc811313dd026e36e8fc680e31a5434b8bea8083038c3c0400b857a002c02080712502330c0a8800b19aa01c615e838d008236740a78ad0808301040cd800b057a01c404d86590ce60bac17c815319d1026e03184710fd605dc203800b057e091c05882e50136101c016817700160afc15e9281197a055409b84e30266012402886fd105902c690682e519a901c6317804100c6002c32a86590d72195c15f82b9057a18242e98aed247638bc10b8089002a070c4b1807124fe0baa038c153029632f466f805f198e333c65c803b010a03ec09687330de60e2c1c78cdb04ea338a020c00b057a0104665838d1bb901060798677057a091c02080b100e20e346aa8cdd04d20524907438d8ce6054c17c4269a50a054c698407180e2054c68440b18162002c15e9281197a337c09b817b02661cec3df862f071a0fbc67640b18082002c33982bd048e02c417c8269197a32d466e814b197109a632a82bf0c5e11c420485d500f2005c1fc40b18cb20bb2020c00b19d2104c020400b816236ac6b480df00160af43398e3105f204dc0bd838d21964882058c2bd0ce638c40a882f880374404440400b84d21c6412d8cbb0cea19dc304800b24fa014c24783de801719d438c8e5304d2006c15c838d001602c43178d1d08d611a468a8e81041902c61c6800b01620af4079801b0e321544134825b1976091c71f84390f6e18bc429861d1cc611ac72d461d88ca10f4726400b84d2346415e80f30e32154412380d9001638fa2a8c6730cee04dc17c8df30f9d002e134800b1a31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47420b3c9ab095a1afc28f83251a6a13541ce806502ae1d9c8f183271f2e1e8427490d702ce185416290f722de02840678dfb0b9609c42fb81e314360b643c78843203a32b45fa8d731825172e25683250d7e34d426a851f1f2e01941ce91e313561e8486b861521ee02840a5815309d2055c3b38327145a172c1d4805503c6285c708899120b2303a30ac6b90d56187c17845cb864e12b419286bf1a6a1e840b3814b02a2054c86b813709aa147c35584430ece26ac0ab91e30d721acc35e8247136a12b45a28f9702ae172c31a89570ba24054225844f22de24ec0bb86151f7e3ac48a38f651f5232343894615936e3c5c78386151cfd26de66e8a4106ba3e424dacf970b96112c2278faf1ef647fc78f4167895a1ae435586bf0f42435c5a28d350296054c26a851f1f2e11dc1ce806523c609ac13381671a651e8625683250d7e34d426a851f1f2e1aac19381d50ece11dc1ce806502ae478c35c86b30d7a04943d090d3136a2d1488285cb04d6099c699927302cf059c015844b00a9172e7cb839d00ca18d42e585d10896113c7a691bd00aa1c6c0f18ac513422c0c6b98ada8f430c9c3d049b58bee286c19283270bee28c48b591410f0a44c48fc8aa1065a29124d5c3250d7e34d43b383270d661af43b08f0b054e18d24d0cad30bee2b523b3c4ad0d7e1ae4359856922aa1d9c28f847b221a13542478df8932330442fb8c148f73069c51546cd9a9a1026513811312e907862568c570ad24554790876683ab136c0f0911d0d7e0c9426c84ad0d721acc0ea85690ece37e426a41d5864e0c944d080cb0d561ae435f81e11d161b3425691e3135607540d5802b21ee03cc176810d042a3c2a0eac9ab13421afc19284d909ba0754256832718d21ee420489b4921f187c1764409921e438408785bf09fa134c4c88d351dca04ac0c982ef11a617446b686c7031611ac1488408936b078419383251342032c35f911d095a478c26a856b1a6626d42278270936b355c6e382ee93570c9c19289a101961aac35c86bf03c21364745911d0d9a1acc25691e30d7a434c151856b21ee028431b89a99a663c524d0c4dd064e0be24c8c9910bee286c4e789ad1dc627424c8c9a51392272c77189aa91a704dc26b81bb1afa4384469490f83762f1c5cc48d39e9e3ecc09c8f848d9b12b416781db05d9078626c84db03aa110c2568325064e1afc77484d709ba06ec36684cd021e29a4469890f24162e5c7e085a703c1243e8528839211628948a08b75171a3a544d048d3936a2ff45ec8c571d2a3132366c32703aa1afc19286cd09ae13740dd844309b63ba4265839707b6011c17c8d2b134226d44de89bb135231c44c846cd895a31a457092150999075626e832708861b341e786bf064a136c26c8ee907860f5425691e30d72135c26581d50a8e234c5358a6910ae28e4196890f2379234e2a383cf07aa166403d88d3137226f44dd89b71c27184c76b48d3864e06ec17c8d2a83ab1afc26c8d870d7e34d469e86cd079e0f0c1ea84d9095a1ae435586bd09aa199c08481d48d9b1afc26d84ad099a137419384ad0d721aac35e85bd0b6a1b342cc82f90545110e25683250d7e1af421c8eff0886037426e88d3099a31a47cb8ea709a9234e77f844307aa1af406e86bf064a136c21c8ee9064e1ae435582f911a5330e7098a8a91a712b48f180cb237a43dc2cc82a2898728dc0d38a5088873bfc2fc832511a613a40928a1b22d6110c261878d228228c2261c5f90d421dfc2618a7488871afc35c86ab0d661af41d484431e0216f2469cf051dfe17e421c84ad064a1afc35e88d3128e3a6478e8cc30b7a078c2da859b0a2a416428f856915413c86886851e9d3317e454f4cdf8cfa3a62469c8d3087212b419286bf20ca2b841cb8056830b0b1c19691c3223e467c0c28cde99871a846a6901d022621044ba879321ae151c2ac8cc314553c761928c4917c2078c87d48d39dfe47642fc8439095a1afc8f186b30d7a10348c789471892198c2cd8267093618d44698515229a147c41a82f09e2b356431a42dda0460b72782c5f914353c0e1968856880b135420285b48ecf12b42b487670d1a36ec0c9916e9e0309bc77e4eff8bfa3bc62fc8a929dd312b42b48d3d1dc33e5c26a4dfb8cb2197c332855083ab198c03283db190607542db456d8ada37ea767c6630cbe199471591d695c32b842924ebb821205ca3dfc0f50f7d171633e85c49d2b069c705494d85a225323ffc5310ffd3a2e21692169c7f17ec745426982f609a22c0c1910b01060e71f86d48007060c0014c858dd63212173c57305cd3a462a190bc870b43a41c240d7857a035a039c02f00e532763048c9c9a7b14ec69e4e818d2e469227fc66b09fd1f5e33787d69cdb18248d84e6383a64752328c66f0ca1396e3048ed29caf17dc8124d638a62358a726c695213d1b662fe86d8970b19bc5c24e45864e47a271fd149212d0cd634e83349c731a6c7544c9d864e32726d1c52d1b452d161678b449c67039c6724e2d8cd619c45d64e0781ce0292228c2971c0d0dc6026839708a20f6a1b3c36706e21b02714c51b2089386e1508d0c9c27261c0d38a449b1314cc1dc8d889c1746648ba90a49c1315a4869429b8dc20a6a576c21715da16742db4e038c4220aa663c609057a331c64e4dff9c5e0c626f9c66f1c71) (ReplayFast.packedGroup 6 0xb426c84e700ca496455180630ece2a8c3488b730e262e8a032c4ad064a135401684e70816136419381bb02ae032c3b3801d00ca482c17c81250f7a053c79c40658d224294685883924b6015c2ba85cb09722e6a031c6910ce221248988a4723a228ca016c6bf064a434c25684d5064e1d9c35c86ab0d661af4031832522de2c8c0bb8193019612b426a80650d7e147c1ce8f9723c6198c65584f121ee028401686b921a60c947678439064e1d9c8e7824708960ccc30885d505c63eec27e85d1012e04cc7c640978e661cec38b8757012e3c940c58f22812f036c04b45d1826e13ec568920b11a61b1c7724333814200b4162843901960c9c1928767003a091c367876109f604dc2e8815302960b8c02a81e304ce451c38d8e8706f20ccc16c878f10861a8c2989259214a29e2199ca1d0666287a2e8c2ef0ba23e3c7de8f290266036c66b80968ec30284065832709ba18dc17c82710c5e400a367c327064a1d9c065801d0d9e137431b82f91f0209c43178fbc8d9f278c93a8741107227ac85289ec8d971ae4355890e88871ec45e84333941215d450541678d661af419940cb864a13843b3832501960074193816714120c9c192801d0196059c26d8a351456289c3488ccb09d225d20b3c6bd0d2e136c0b38a1109721eac274847682cf136c27e84e90ce21a5c0b38a5d147629bc3da897c82cf0b1c3388697210a411c42486a3193e1d8481091310f3e044478d81131d5619f44bb832d0e121b2c88f919902fe184c3e340cb803a12b419283270d7e1acc35e84db09d213848e780cb02ce110c389876100ae14c454786330f4245043c2908b204244c43d591d1223e055c15485210a8e45443674761858e19bc82386a3193e078c3cf81131d5625ac4bb9105233207bc7c0471389721eac23bc973143e285423b8a0a897319bc88587408887284433884430d461e7c53c8a3b14de25f423bc32d2111110e02b82c714f229bc4be87a1034e1e240f1896b13be07bc5384167944e496c504866f08123b42065c6b309b613a41938325003a139435f84e1223a12b48f186bd21a6151c2b5910308ee390c20a8d330c6a113c30886f504e2078c8e780cb0972110a065d1cf0ec2110c06581671972411c0898eb30f0a1e843898a888f43015c196925a8ec3286c71a8a188e27408470744b9943e29e46658a8e88ef138435f832509ca434c881856b223a12b48f186b90d5608c48b7866708ee09b422b922688ef476428d86bf197e16cc35986bd1351115633182a2888726144c38e35131508c68b7907902d9078616381ef1cad059e53a8e3514e5032e5188e35145d015e51d8531147d007600e84e50196059c2a383250ece110c193805683ab178411840cb891e0072031c61512ae1d8431a4057947229ac0658a68803b018c00e805709d2061654f85f71529015e35f832500ae3a2c00e816709a615ac2b385590ece075425691e3064e1acc35e8247024a13ec0dd910315a234cc31a84950c2220d47bb8b83054a0a8417890f7014211541388f811342078c0c285f714362c1456e8cdf160d06168828adb160639f4562405780c600740b384d30d7e0c942b585670ab21d9c0ea8443095a478c35c86ab14d206145a291030d7e478c19286b30d7a2e0c699863501aa03ac6ac81ff100a005c02b8ae0830b440c69987a080c7018c0b38559064a151c3b386a1064a0c9c25c40cb9e062892031c01d0d7e0c940b3856b0ace151c3b38443095a478c27e83270d721acc35e81e10196198c0c288571dae0cac30882f100c60cce6998634830b264454b85f7143606141638bf683c328e41998f0303c217dc62e4333945a17dc5ee40cb82ce134c2b58567095a1afc8f185d700c60854199401d82ce134c19285590a8e1d9c35084ad064e1aac23b80cb003a12e468f859905c6175a25cc42709722a3c835901c8973215c76b832d1462184c5174427949229147098a42803b1af435586b90d7e0c9c192844303aa1d9c0b3801d084e15642a386a1095a478c4988cab0b322a345238a3315362a8c33e832d10bd109e5348a39084e289200ec4ad064a1afc35c8029003a009c00b859b15c2320c49d8e38884f151c213859909721a0c41b9021233e29aa213c4ad2226365c57040cb83aa059c2ac847709f61afc192856b0ece110c25691e3064e1ae435580cb0e26198c8b782cf05a2390c49d8397084e320c655804702aa066c5348a39144a382c535493b8cc61af42da47139a3e0a8a23bc6bf064a12b435e8477004e166c7458c2f15c111de0ea84e9024a059c2ac91030d7e0c942b585670ece12b48f186b90d561acc35e847721ee46f46a08d1f0b3a043428d871304de099c2d9845d0f431acc35e91b68e271acc35e85bd23be34cc22b8f1488ef1afc1928167095a004c0fc8ae11d4e0f4c9134167895a1afc8f186ab0d7a147c26a8065073a059c38984e508ee434a389c1671356101625686bf0a3e13541ce806523c61aac35e840508ef347c4b581f921ed101625686bf0a3e135423b839d064e1af41fc90d7080a0be48ee416782ce1acc19286bf1a6a26ac34382eb058a055c3b384fd064e1c4c2fb8a1b0f422a7c0c2ca1b203a20e441b884321162714810879f05b60b64518818503de2c1a3d0c5f71322304c5e58c7115b91c4e5168a41142e2a5454b85cb9c02)) (q (ReplayFast.packedGroup 6 0x2a2a135c6bf094a133435c83d517ca43dc6dd810d1a8104c6016832514560c9400e802d24a20c9c510813109ba1acc4ba81a7145209ac2bc90690fea1fec517914f0f3e42948448a350656188483e426b8a8e152c51a868d0656348a098c32514120c94205801d1452128c0168a2b24a204c4511826b07521c1c25d426b8d2a0c9435e848f144a09ac51685fd1c9909ae8628a2f146209962fc881682630c9420589d7003a28a42518899113600b451581150222102409b86bf064e288492886b90d561af480e88390fa612ec3ff83a907660eac5168947144a28bc5188eef058a0b2416b86f70de61da4399813104ca11742378ebe84cb091c132826d04d63dbc7b682ad0ca5102e1928a26880b440409643e7a4823562199c2150c4a1752181c21505e106660cc85b4847b49e453c41a381e2125c378419d8cc63a5a0cccd4103f216f20bbc0c521ee05da016c4e3005905de87a80f282cf0364737415b88ca1e0a065c29705e101964be84a30a5a1a544e287df0e820c0428585e5104500b62b9801d064a091c27084df09ae37ac01680cb0d8605dc0ce86790d06066441c884312fe25f44ba886f10d625e403289c50fa61e7c0c58401022a0b1c19690591c16447c0ad83ab01c6059a0ceca8300c629dc0c58a32833319e43418839211632e40cc92530d9a289a0ccc6790d06210c3cf8839138a422c163832d2282172c7058f03223e0c043d48113134e05640d1854f0a020a140e388ad1d0231cc2f18d5482ef284c50e8a11141a19e434188390fa610041d98491141d05861b087ab0f5a422c8a78d3e8197135c26f84e1003a1acc6bb80cb1426287c50e8a11141a157c347868d054e0584849867b11c628620b0ca1102c2225c41c87d308020ecc50783570905032e27084df1aee00b426b801d064a1acc0bb8a79144e29dc459855f0d1e1a3416382a70656066406586831072210c84589c50f3e0b64180835f03c6089c154827108ea03ac1ab80d4819719ec065419992c219ec4718a7282ef15cc0bb8a8312fe28a41f7896312c105de29681770d9a28ca0bbc18b02ee018a0c5d13507e105de163852d0ae635347558115022604442af868d10de21ac4bc832b02c220e4421908b0fa61e7c16c840106c20d7c1d580e3138a059e181830102b2071c4254161a122032e4718f1a805b135c270801d064e28f451d8a47141625dc2968d5c803b0c9419380cb0ece007426b802d02c229245238a21141625dc1638cbb18d90586271801c805b0074271832509ae2e640ab85730ece13f4016816100ca059c20481130b9629e20b0c02d003a138c1928b9902ae15cc3b384fd00ca05840b3ca1f1412225444890a5065a3c0c70588430f5211ac0ce81a30f3e0664142911e82c30c943b3801d1732055c01680cb0d7e135c26f85590d72058453c8a3514b60b1c8a0878b0f0a1d6c8988aa1060632bc1958405152d05868528c6d0b9620e432782c5144e288c3e984bf076e38e46c38a2c80cb262c4b985cb12e900b606586bf064a007426b84e309be2e642ac8327095a135486982f90059018e91c8988805b0494365916f164602f403e8d2b1311007606583250ece0074031802d15461d9c5478a3514f21a5c2988cf2805b018c35f84ad005a14842a380cb064e0c943b3801d00ca1374905866b095a2a3c50f8a351492262c34b87b514d62a840b0810f099a46ac1d491af152d05868a091370f1901963b38aa280c700b4065832700c6291c03286bf01960c9400e86b90d5628cc25685210a8e48b472191e309ba058446c87791d162a341968415143a262454f82c7203238d40878a9b03562d1443390f7021905863488a8d1196429a032c6bf095a14841938325003a032c2a384fd1bd61a4492c8849226228cc5238065065a3abc38486410c860c041458a8d01061d043f990a7241206840d488d714ee107c71b91092401018e34886bf095a00b42908547064e0074335806302c2059c02b87e882cf018c19383251442058403186bf095a00b47218327064a1d9c00e8167021e133426c83971a161d2c6bb81ab0d7e12b4290854723c61ae487b91bd084e043411e416780c60c9c7718a0a82c3018c1938a3e80c71afc256802d0a42151c192806302c23c0c5b6416180c60c9400e814f8aea2822031c6bf095a00b4290854701960c9c19284fd00c6053c2988ccd144e226444d8a31214a3b5c42b857b0522185c198841f09ba44240dd897502c2069c17c8f9a829f1afc256802d0a42151c78183251455018e00e8c72805b0c9400e84ad0d7e478c0ab802d0a8e159c2b583e702da0064031866b029e1a440bb874110b646a4308816682ef0c9c19286bf02ee28545158a3f233e45c48e841778cf212b429981771472015c26691ab0752290463c8a4482ef14c40bb8a0914223a5426e897282ef14cc33c84ad199a496c51284cd23560ea45168c791461053e03186b90d5612b4192802d0ad645bc333858d07ce1d9c00e86bf029e1e1c547853114f213348d583a9235a2a5a0a7c3250ece28d4031801d012f1a5c6794063864a032c3b38aa3064a00b42a3815701960c9c00e806280cb0cb434888490e1244c432191c280c7018c26e8a33148e287482488cb1519018e3488deb24b21d04424885b226228cc523832d2392470a016c32502ae032c1938767003a) (q (ReplayFast.packedGroup 6 0xa4c156852b1466262452c84dd14ee128c16b87f3083a2a8c75288e2883b14ac84d42d7a1161f4c39187ff03c636cc54a42ad834e0ab41b0832b0daa0b5c3f987d31ce2102426d8a3323322a8a204ca27233229e216bc52b0af90ab629587ab0f5e1f4c3c98e711b2615e42a388e31546136c53c4293943a282444b889309d225cc0d38d47143e11dc3d98d92845728845058a47058e282c27489771e1a058626d8a3a82b30e542b683f8807705640b0803b2139081e3358ec282c300b41928a2b003a0c94016925102b200ec0b083251a9a289a0b0c325064e288400e8325005a056401d86b3145249440b087b909ba25d20b0c1610656081c83782db0cf21e342048a34840f190c34188410f2615e46c985470d1a28d20afc67b1755056600e8a13005a28541928a09064e282c49583e5143e056416b897282b33b1401d801d14261f4c1f884dd142104560c78fc680770454016868108ca00ec27d413182e6042c013841c807700ec08a801d1426284409b802d0076119400e892b064e04c43598a0b112a283450a889113aa0f9480e8a1f10722104421815f083e1f4c3c980fd02b206a4200803d0756045c39586ef0aee151c2a4868d0d1e1e941958611055a08ac103829282bf00ec016801d125604c434b86b319e6407441c89c50fbe33d40af8da088cb00ec00e8a130076139c4b9803b005a04542738465003a24ac09883271416069c1f2841f143d11965cd89bf1345057e2a3868d06560c142f28a1a822b1aac35f8325003a00b4087803b022a057a20ecebb216e03440ca84d5032618541fc415f894a1afc26683a91256286c50b866b1765045626c88ff094a13345f283d5112e0c0201dc10f003a0c9419386bf0d5600ec08a815f094a133426c8be507aa228c4918301894a43dc56f8d1f1a82067485b80d1032a09b61fc84d482bf0c9c01d8a3b064e007401d8a3d094600b408a868502620b1c34b86bd02be078c2de896b0b6e0ea4521858d0cf619420afc327003a00ec51e84a3005a04542d2868502620b1c34b8723208e41643c2878d0f1e29243ee91310efe210c2008683075219ec0af8a42822b00ec0988327148227640f790fa80770074016803b09b2207c09886970cd604544ef830114e619ec341883921161d0439181e303de09b2180c8af11660074016881f04ca29c467b826b8bee29d208ac01d005a00ec26c881f0262045413542d7834e107a136ca71192e29d42fc8a5c83931fcc3d581a70816422208ac115007604c4163801d096e14c408984e712fe25bc16b8f1b1d8a128c16386970cd6422c4e287d30fbe1d04391840103de0ea40afc6bd218a11b208ac131058e1a5c335802d003a091c08a815f11762a3c19686791c163c0c85287a90a9e41642e581791072210c28089c50e823a043cf83010392177488f827f01c635520afc15f2039099635c86ab0d7a476486285992231057e098801d005a04541f2852b007621043c9857d005a0c9c273920a822b0b1c45a88b714f62a141968e0b1e0642942a685cb034206a441c884301fa10740af403b82620b1c00e826d0076044408a8265065a382c78190a50a9a172c1f281a1035220e4421808302be22d420ec9c50f3e44241808ce1223d099652d8a850946099454b84a3203a3b2c41c81e30fa610041d487e50b322a847778a9c84cb1c1c3ff4115807635dc00e802d021e099426e881f02620b1c34b8115149e40747658cf31072078c400841d08ca120e53e81ef13c1119600e8a81003a29fc45c8d77064a1ae43558eef0bf2128452f923d084e0f041e983f921ee15bc33390b7033a3502213c6bd0b79107645c8a81195e3f7453e4115807635dc08a8111003a00b4087826509ba207c09882c70d2e128c80e8ecb19e620e40f189c50fa61f7c45384010752169c20e83ab07661194213846d0b321f92236ca930daa238c1958547060217942854465a03a078c41c866b048e19ec777917f0b1a07243f288c30dee1c02213c01d064a1afc35e88cf152229943f286610b36167448d887b0ade028485b819d0055107652987e514ae16647778a54807709b413284dd0262007453683e5007629e21f2c54b1e0500ee136901d10861e7c42087931072271409882c71d9600ec41b801d005a099426e881f0d2e33cc4588a4d115a29b409b8247083e06840d48427065647e4180835f01fa071c13f81190e561d9437787a503aa10742a483e508d9109e00e802d103e1acc752868c883f407442087930d66348c205d1fd0af110263c98dc884db099426e802d14de00b413284dd003a207c098826b858e1a5c53d84a3203a33cc41c87d308023b2c1d481e30b4e2a1c3f28a8b0b323bbc544426584ca043c340802d09f61afc25284cd064e00b40dd82f923ce34aa132cd7704d604c41638697021e007435f86ab12fe14ac136898304ca25f416b8f1b0b32407441c8ecb0fa6078c20083a90fc90b5e2518eef130d099643884a5099a2f948d583d512f643dc68f898504ca261a136cd431d9509ae0168633117a04c434b810f003a0c9419386bf0d5629bc4608a7b094a1334135826d150e0f545f283cf21ee298468f852f2422205c2fc8a8a84db00b409882c724923b2a135c6bf094a13341d488c1117a1acc7058a8f1a460cac7e3907d216e18845449091107220041358a8721b6) (ReplayFast.packedGroup 6 0x182149ca4d0e02293c50684e905251c6e8cb905d10390b7629684a302260b7425e47018e022932389c5ff13e91c065298a4f0e021c262fb8a568e0f091480a829f20f91c0629686cb19e62962369c62111c61b4c36a45d18836174237bc67b0a391bc680590090a0e3e82367c3d5222e1332086c2d502191b3661390a9186d1b2e3498a568bab28340f88a52824f15746eb40c9862a42da05dc2130ba9003e6e5800e8033044c4b0400f9aee006400782f3024d006626c84970d95003e24b80c90176006400786cd026e13648c646cd89ce21b2365c8bd11b244f445785311a9a224a26fc53b1b01049e365812709be440c17c46cb89c2137c17c81268d8f116436046859436194e2fc851c8ca31a548f546398c1e09ea25bc5fd1b11049e09384b709be18e443b44b7896e049c43a84df89ce35da25bcd7709be139c25b913c89bf45746bb812709ce137c44191791179049e09b8d770032003c31c812709be465231cc4d91aed185e14f8dfa8c2b2e1416d86490c9e3af22f2c59d03a216da2f1c3570135177664c834720ad174686d85a79b4a17aa2bed255150d15ee57d8ac28af300041394413811635c2022c04508263c222b7c3250631153e80d84cc8a432404847450f8d36199c259c4b5096600aa285c04b03fd12e629989e289331a4434b8bf888db052c6984465a40243b40c2441f82de0c8220ec47b086104360b584b50219102e046887c8627064c189916e86c319dc428430186460c6213fc0051a7909c68068feb0bd24022137cd37159607b40f78b1c84cb29dc29a8a6883333d0c77e41858062037c09f806e82c3021413f9114826318340cc91d9217d01960328c550c022d7a032c5ff0bfa2cfa01dc1ef181a465a016c55d0e710076168810c80030c9435f86ab003a00b401d806504ca05840008aff151a28cc34b82c7026229dc137818504e2069c26e898884e3043c8a0908b0f561e343c98a8d15fe1acc73e836108162a8a0c2c18509b2129426688d911ba2f941ea830084df2a3433887430f2609bc54a8c9f021e13748d5898916fa29a2137c6710e6a1e9c54d90c30b1e12946a484cc82630004192803b14661a5c016801d15fe0994098826f152a33dc4f5426f82620004192803b14661a5c016801d15fe099413781e3208d09be1328671000200ec016832514661a5c00e8aff02621cd43ea841c826304c43c9877f000200ec00e8a83005a2a3457f86bf0d721aac35986bd04e209bc54f85f914d210041d4845d10f615dc82d84af1ea109c6000803b04e22a54098877f083b00ec000801d15061af420083a90b7909c6098877f003a000401d8a83094600b454685fd0ffe449c5344131800200ec0c2878d0f3209940008325007628cc16382d903c6102420f810f000200ec46c88dd003a0c9435f86bd091e04c413887e50b36067443d80a11a8109c6000803b005a2a34132801d1506128c46c88dd064a28cc57f80650d660ea41e983c1097643dc3e987f3083a2a8c91e827120fa0bc431491d9042d09c6195835506ae20cc06a8d33044e027c138441f800200ec1928a3304ca107c3c69140883f00ec00e800115061dfc1f844099d3229a216bc67d0a96421a149c97924ca288a000c4e905ae0a4c00e802d0d660c9426d881f02c2099419381bb08ca107c1fd8001144e25f40d3806d0812422c8a08cb903c607bc8828c4923ce3ada204c1a70f560724204400184ca058419284db05260b5c232801d024a107c00083fb08da25d443882c709321f6c3c782d903c607bc09889831b62166c0ce89871abe368c4bd4499864a09940b084db05260b5c2328125083e11b443884a300020fec20087ff0752260c00e83250d7a16d40cc847782620672236c1a700da39c4089873e88cb275c4b7926513bd107e20f84651e1a0b1c2728a2288cb1394526441f89ca25e216bc1610526007401684db04ca0c9c2748a6d037604944bf81a702263cfa149c01d005a0c941328a7b09b628ac537818b09d218ca0b0c01d064e28f4193803b05260584523429380760c9c5238327064a099451084e91d36062a136c6950d2e2daa132c02d142a09942728a0d09b6284400e8a130946224c44b832704da282c0ab892b0d7a13a40928973034e43343ff84bb142e0ea42da819d033109b61328065005a0074192832704da282c274897309ca151c0858a15034e06ec7ce426d84ca00b4193826d142a13a44b981a7141509b6132802d003a0c94149410b82e642dc085802701a209b2149c92b142a286c0388a1305261fcc2bc42ad8cda2eca149c9c50fbe368424c850f0c72193c3a085e5060e136c5b4426580762872115c195216d019600e806500762a0c11584e912fd08ae00e806513c200ec54184e5149e0c9c51e802d14f6284c1928a29058e04dc0d3806d037608ac53e81ef1cae2a02115c13709ca1af44b584db024a2fbc4d38e8880cb00ec016801d064a1af40328a2b142a2a34274898113c608ac543896b218a136c0f183a9103e29bc4df8d7484570b1c0f78e571515019635e8327064a00b401d822b052614ac34a806509ca28cc46e88d904ca2a541569247208d0ab62fe848f14d1019635e8327064a00b401d822b052619c415682d709d2136c4ba8871030625f4163898b0316152c19680650fe6107216bc6bd064a00ec193802d0456)))) (q (q (ReplayFast.packedGroup 6 0x11fa3ecc0210fb11ec630b87b08177168405d40c9832603222c0c53d1d1503d607a85808acb1b7c2b246178b3626d2188c3110c2d12a62548e90874f1aac353827b074e09e2611c671187d145e18a85168f8b1f1462f4c1f8d263942322c66d0c89307602c90ae95db19ac916495d80b237923edceb90fb506be37581ae8faf0ecc3eb484b864e39b214bc29715d9208e349895c88ff1a7c23f47d9802a212a18ec31d1045024604887d898371a5c82347e98bee358a36cc5350db1164e65287e8875b0eb42c985a8982b06343b44c11998617dc607ca411306069c5434c0d9bc628525fec6e9189d2fe63048af288f3403480983fd1df50f168038eeb07fa4012095c9230862034409584788627199418983c497ef0ea486d4437815a416c21b84d497cb473c6794bdd8a5629f25e3ca810a5e299a5d9c6970d2628c25d1c6af0d6609ca544c10f09bd29ce5398531151129862958a609737284429a8a0e973329d429a8a66972f0f2c6244b9382d226f429186651d3926f60b485248f670c9c30489bd01ad0596192802700261fa43d9823702ca03525c6c0050a452e16836918e95ab1a5c3498ad4970705ac4f34b7d82d642025b9ca790a6a29aa5b6ca3b0a6a28e225cc4b913b92da6538853514c51d7e5a4875e914b22945454b078d262a8251fca3f13bd2bae583927515d52bd629c8af496c70d1c8cd4b5981ce09da599d07b22b12cbe5ac8b2f0bf22cca5acc5fb0c02307a1b0c60f06c10c4e2ae83130e712cc6252853b0a3e1494467856b22dd2c8e53e852f14c519063208b1d8c8e12ea583c53113c52a3e2988a8e960b26f41394afb869e107a57ac6610aba3c8409349d99c5e2762571d10b14212b6e15282f095a7178c1aa88bc95970d544d44ac386aa178c4d4435586aa18a482b4a518ad23302525ce850a8e486251fc53513b928862d9852093b3085c14b827293a307ac82c49cf8cf62d8a413c365104d0f9e8ec83e70b79232e46580ac9397065c2b849c9842e45345ac440d8c0a10342de49bf9d4e00124ded08d04ed26ee3da8ade9373196c22a49ab8cc626aa4dbcbef23ce16f24dac3c1231d26ae7e285b68f7f47c43df88029353125424280d4915f030406881bc870b0e1445789068acb0d5c2b2868c934f4294421879f107227141969059238e447a4d1c5f908363da24d0c61120ad26468399112930b17f47c5497782ae385a4abc2cd12ad258e29c86c092af37fc17844138dd611d4317849b08260e0a438c69710e124ee25284d488f3108c23c89229263181c31a4923894e14ec634490f895a15ac26a490189562b0247fc0bd018215c246cc327198d235e16688d38672319c6e048cf8cee1a6c25386669197241c1c248bd891222f2461c34b069a0352460c00104f122f624d80d4916709cc2858276915f0b94117436386c6286a451c65114d9226633085cf09a91cfe39f8a52912719e4295854b1725224635d86b10c69206e253881a9107065c06a487d9cd6120441548778a5a29f243ac7231b86447a2ebc2130bad0a6e1a2829a903719dc34d881a90e31a4c5f8484786860352257c4af108d1c063808a4c8337364c195819b1cb921b623590b090d717dc78c48679c56090a3b0c2cd032a187417845d58bfe3e4a118c23109b6296452987130ec20d1436a8a5713ea29542ea867b20551d864158629068a39ac732820d1cb91c4e52c876110da219c19287130ec221b44338325166217ec61a48678bea1b74118869906c21cfc36e82310bea1a641b08c1b0bf230d23b0c6dd04621a64529886d0bea219c435876090cf1a6436e85fd0bea219c525486d94a628348f089da90d70ca41b0486780020d8242fc22920710a6e179829a90a329442998a4a8e77405413b45dd8e82072204dc33f1d720c8c370923d01360a4c39d80f5070512d61608293a47a1772118ca4d046212d4149454f895a48fa149ca530e1213a4149400f801e153a205c00f0815104e00784128a1f003c28744b3801e12ca290c00f0a41114600784508263003c0984177801e05da3dfc00f0f7d0a6e007829a909b003c65e484b801e2b8a423c00f2181177600785dc81e7003c0794835801e460a411c00f249d1ffe0078d408ff7003c7bb41af801e06ba3fac00f1fb9112600784488fe7003c91247e9801e33fa1a3c00f068d1f760078d248c4f003c31347db801e3e523e3c00f19051ef6007884c8f73003c6fe47b5801e43da169c00f05a51ece0078ca68f63003c6af42b3801e0aca3d7c00f217d1eb6007903e8f4b003c6f44799801e34ca3b4c00f19dd0836007820c8ecf003c41a474b801e211a126c00f04991cee007907481ab003c06a4487801e121a015c00f005508c652c8231096a308c52987010e121b2c39a914f2122436452a45278c12060a25ad0d504610a4e3658a0d14a2332c4bc423185261cec3398699096a14f425685691e22238c1188ee10a4d12d63a582928463064c0b684b504611d5e2ae83c521ce148a39dc2930e7614f43a5c5690e951cee52682930e761d5c529856911c61b2c611873f0e6a453c3b38c230d9a2ecc61d4767a12230740308c308ec317fc87f47578526157429c874b91c6434a39fc5fd0bee307a39dc53514951c062988a508d8b2bd429146419b06190428e44b78ad239aa030c535077212dc31f86410d8a) (ReplayFast.packedGroup 6 0x473c8518cf315b22c646138a6113a22d9a120c06b1b8232440cecd67199501ae6d9806a81db04ac26f406b833a01ac2b084d701da183419382730dd6200c1c38ccb234d03b6179860d064e09ec3f3884b2482332a035c19d0b721b3c076834500d6135c0dc82eb05de0b3c10b40ed8cea06742dc86eb0fc21b3c63e86051b1203b419a845504821fc45c4847a88ab129422a8b308d9f13740ce46bd859a2f0a2dcc2f3033a19d430286eb0fc231f46c486bd0d320d541a289cf0d7e2b840388675094a487c17886630b721b3c1e187b51266350a4e7c34506aa1a6433a82f30dd6129490f8d9323de16e235ec60518fa19d41798d890dd61f840ce8da106ca2b8435e424190aa090235ec47b239e35b435e810f203a20e48458ae919e61dec8a0925088f711ec33c89ce9adb1aac33a812307aa11dc6b68db095c31afc30284a715c200941688b209b430bcc3758c7d0fce36841c147e7a09e1f9a6d0c19d0fc20cac375860505e619d42528d930b72196c2cd86c1188a215c2a38d97923613526c9d1e7098e0cd46cf4d898dd61a74191833916ba0e0c6a6c18d0b1531f626b819c88f7473c23d8c270a392ba658c8a610bf618048b48ae8977f0ce48d3419d833a3cc48d086631b610676340819d0b0b0bcc27d45619b8208e4306832306720b344ec82f0833b18145df86ed0cea16ec32d86630b3a31f40ce832704e641448d385850705067633a8bbf0b76198c32d8661054636245df85bb0cc631f417981251a9a067485b8561021535365df8fcf024a16ec2cd859d0fe2127403e8055005649a447588e19a16238263ec6ed06460ce41bf8323178730dc6c34bbf893a339464e8b379f9e362460283a9166e2dcc2718bbf0cf61a0c41c87d317852efe78d8c7d1a9a2efa59bc679214a20e43e98b369b1314e42ac90d2870f0c9c13d8e33070d2b6651f8d7115b1361e166833905e1160e2c18a1a9b03126c6728c48984f309c50140ef81de09ea6becd0b143d35de306827a81db479c03e90e101da1af41c3412b812a04aa56ccd0b19e61a5c56c4bc39316287c7ed8a7882cf2f0c0b34d758d9621446794195832a0352320d0a30c82342c53c4d73947e190465e4d7193ba18044e94b1d963a1d02625c93d189602fc1224d6d91ca1ffa4b1c6e912c530de7178ec6966f1b1461b8b3508022cdc2fc8b4e89771a8425d8b349ac72d9c6794b2193920bc2573c6ed12c52ac633c8691214a147441c8ab11b7e17f45544a6194c247345904ab1956218045734d5fa49a2892472c0c3011a02e406280c721fa43bc4724d59893a03526aac08d11cb02244724d498a7a35025f6cbdf08362fb2472c7b70d1623926a3cdad19e5350e4758cf29a831a6483f4c0b97fe304c20d8c0a92a3075c4a84d3f8d3238ac383406193ca278c4ef806113b9116630480bf05720a7c582845904ed34f60f68cde9a6f3e947b8813d1d8134d607b849e988f06e41c14c37966a18042fd8401188d2f765ee8a86949712b46dd487b94961b22366c8f30d99202e336880a904312c461b47218d2e1a4c5fa468d90420e6c2d142038e42080c83e4193a16e064c0ca868c8ff31fe443d46c58cd6147434185879732161c8a786c49a6706647a04cff8aca189a1c6c38d19fd03e601180f923c911de88984d908ed349631f8cde951f2a3c53c4d2393f214b44fd47cf88d61f3a68dca47034e2a3267fcc570c022d8266ccda71a7a0e7c23e4c2d819e08fc66c4c219876308420d8c2c838714d468d413b838604ec73b4ce18c02298a63bc49d1c0931567568ce11f6924f6925827291e733fc62a8c7691d724f447588f298ab0ecc1db8c5499ff0ed41db8c4299f323ec114892099df14c44be49638d36258a670c3fd1f6d337e3368f6299bb1a546f94cd78cca456a0bdc17b072512be75184af0055186e01383dc886710cc7ba861a85633e8c1584ccda2861062665c6050b3a16ea3dfc7bf13611fbe2a1845c8603035c80a91f085770aec1b4823f0601162e2c587ee8f7f39943df4cbf87fa3f8a0dcc0bf019e06e265ecd0b15e109c665f827107fa32f2663c25b1c91169e2d38d52806300c40178efc997f3be476a85e91df532f6809900f0bd23fb265dc0f100f932d63368cb49377467417648ab8ffe26ea1aec35d025a3dca451c8ab11711d5e299852f14f51b164518a5c88f727dc29789fa886328942978a2882db159429c802d0aba049c362847b08621d5c013816c9973284c2968a1090ef278429689de805b0d3c016442390ee29c21cbc4a708460e5c2924cad843e3072655c5fd1a15047693388e91ade047408f87fe994f29d42988a8a8c8b1a0c41c914f10021912260c64b0981003e47483cf23f607e40074965800a12b44b24279811a022413c4ca58bf633ca451c5f911453266304906697b317e45ec45eb9b1617ac67c828b1cb1323680a831120f92c862fc8b208d7b1afc35e91ec9907407c4994c73941e14bc5094c6d89222da2189c3130ccd108e2539191084531a6574865115ed317e8228004989b182405f82bf1bf609ca61fc69319e50d4e1a98abb03da2c2a61bd0731b7530d63bd87409863180429a83b30c8130be8af8a0c984f17e44fb4a61a39a2c924daca6114bd06be17981ae8adb15b46fc4165803e05923b0c34d0ec11cc6338873083ab0a2c0ea447f8c7a)) (q (ReplayFast.packedGroup 6 0x31ca37bc5fd19e50e3650d85fd092635f43bd8c73143e04ae1c684ed02550c4e33b83128c8b19dc2188d5f0627129c57a83128c870ea426b87870eae2a2477146418bfa47842c182070752043c32084df239633ca320c5fd0b060ee465e44938bfa2e6c68584930b0719ac322863f0c7a398228bcf05171d11de5fb84de88df17fc2fe8b0c840f081c31e864920dd103e3ab89b483bf077c64643978a760e5a1f3c69313450e3e30683e6871b14ec3f54293857a1eca0dac01111c9018603081b5193a39940758292836b01841ba838d036a380c59c840f071e12e456a846f1bde205c559446f8dee2b1a1c7cb391c0647843bd8b71071e1bdc58b440f9c0639ac41583231cf637045ae8761129a189c28b887f02de1adc528438f83da15621c6c06106ea06d41c68e0313ca1d2459c838f10e219ac28e86a30c8619ec3c78c5916b50e3e2c1867b17690e36735882b064639ec6e08b5d0536145c33b8125220a34e20dacfcf00c1066e41c88370752308a030c06103360e3c53589ed0bfa47820cdc061081d039629a81b480c303941c7838d06ea035c64e82270fc21f9c0cd8061190a11dc2fe87e513b901863208060833742944208793107227142378c85150e28b453e819b10651f9e11b833916ba39748278c1488ef342c23b84b880c301843f2cc7114491f861c686cf85e61efa2adc2f30672200a22acd95152506d62fe8b4281cb0e3c1c680d7193a138c0da855b01ca1b3c22a89dc8d9f19e44bd86cf022600647b081ef159d1b3e5e98c7115c903962ad838d071e035c64e81b501ca1824852914f064e19ac2fe864115e6321422a8d8518d2123420d89e08c8317f42c3d1e1147e342a2adc38d071e035c64e84e3036a0dd4237845513c911be8828ee3145906d611b833916ba3974703818d036a1da40098cd108de05bc5fe855b0cae147a249c3b917490e3e1c78a1e88ab0c9c30482bd01ae32745798dc701ca3334214438f871a0e3c249877b08a9124e1938609057a035c64e80e509262bcc8bd8429082e106410c89d489272e6c22accab141d0e3e1ba8a16871b0dd422a838f09260e346f791e11571156623f8d250a39124e50f838f88aa0dd424981b30ab22aa459c838e8ab306cc4e985fd03660e3a249c4550c82124c85285871071124e22a85590c82283c85288391002275424986bd89d62832320cb0d0bfa0e3c552455988aa0dd42ac458597220ee45cf45598b0a15640d9838f0bfa27da2acc4bb214a20e43488dbf13dd11561ba8a9706ea27fc85288390d2219ac2ac8b3909ae11522dccdef143d161e348877b1b7d161651f8ab08ac30ee42d8455996d2338468544bba4ae2e6a23bcd0b23c22af222ac7490e81103e1ba8a96871f47844f743819a162a5a16bc53507660b5a1bacdb300d50d9e0f5867b16a10ba61788c371bb502760248c4a80d7027426e8db100d619d434082f905810b5e33582d710721a0c31e8d5a85af1f4c58e41238cb616ea04ec12300021834798809d13b21a0403582f922ce000433a8e5b0112039411782c10fca0dd41c04241869e255a04ec1230002183479884e3071e09041ab834f0dba221c3838e5b0a8a24f40449155013a189a120c4e321460904035812309c60ba4798838f06560d9c16b438f800218344ec82f112ae198c6268e5b19ca1f9216bd01d106e408434082d70bf229ac5328613071d0b5e5458aa115320b5c5404387955a286a1c0c6750fca01342904367800218344ec83671cb60e0433182f10656469c81e820a8703000433a87e51c720dd66268ce486cf00043068675059a0c7c8b389571c720cac1a6859b041626fc0a582a9021a09ec13987ff013a0c543d2856724bd0ba651c85f91489048e174812300d6428c1ba83671a1606ec9058d4686eb2cd458c83751aba25ea1bacb190bf218046ae899e85d3181433a806b06ea125c17483358cd640742c3833486eb258c2ac8bcd000a0ca2091c40d09c60ba4851812306cf1b7467983350d2e1a4c2b48bb714610cd667986950d262a02174cb35165e407441c8c270fa617ec6188a66848331bc28e8d0b160d048e62484e30752407441c908b0fa6048c3208b190976193c62c8c26824735c46b940f381a6420a035cdb300d62e5c17480f302460da419c834100d618146c082bd1db60902160c6611371048e079806b06820d0c30286eb18923cc44e488bd081e3552079c06b172e03cc85181230b3225ac8e285f511ae2ecc679412382461b843028db11e62198c590412385d203cc851806b0cea18146d88d811e620b043318c9d02460aec6c442e989ce01aa160c6050dd636c479889c905d109060928b8901623d4a079c49700d501f61ea83c3115501ae6d9806b057a01ac302807d068a36c414b91ee80fb115403582c100fa181412086750b0a2bbc0918529045e0d9c1ba80f282470e1c5f240f388aa01ac12086eb0ac2161457783870cea0cd41c083d507861aac09180f308ee22ac64188e081e7407c07945858dd6181433a836906e648cc6c28c05015a1b0429485850b7219e46b145b9870e14722c2c3730d79158626b8240870f3d7c1c3447b85e6345222ac4dd0481109e0a282ee848301ac15e8240866b109c1c0424198922cdc6b3845508f6090419a447b868a20ac8a682e91b61115659b86810b090e1e5748c26866b) (q (ReplayFast.packedGroup 6 0x1a6c85192690cea329c12c8a73128e166430b91d907a612cc41a4259903e1a6c851852900ce412c92c8887151e429441c880f1b3e1bac35085950c261ea42f6832b18a21e82112c1b30af9088692b8aea8437182c339869b218a16643e88ea880cf2b8c10d806714e6088457581eb055e428c247870104b21d7441c8225212201b492c8da905ee12ea12cc06714e62bac11090a3091e07ac1578439103e14a435087732116203c12c8c5905be0b2c1bc8861194e3824256887b151d0de6157879f0ec6340c4938225027e05f44a0853106f108860338057064e0c8c571925b15d60b1c2d48a7318b21e3c42190910441019e0338057064e0c8c57185b51c062a3a2dad25b0b521b9c92c905903d62baa110c6e724b1019e033821b800216a2033caeb048e0d6c19486ab0afa07f42da853115c61a848f0925903d60abc66a875d0f560894110835f00ce0814195886305ee0494319821a8b6b091c1ad85b506511aae123835b06520b3435c881f0b3238e22dacae303d60b341238a6f15c60d6c35c881f0d4238e42cc857d03fa478453b84e9037633bc0d38fa48aab30bc526421b9e8a3a3c10d8f4687d7196c710860d0b6a0f1c22b86ab07d601e493880bf0aaa09da1f5c44b070b0e14056417b82f60faa0a8c1510375185633786149347474c3604997846e09da260c77f0981077e3758dc703be0bc24c7c6750b761a9c3334883805e00dc747486d88e6220a3e7c66d0f9d066634c8274827704ec0cc8d328e0b005490e44bda44612f45dc8b3b163512f65808bb916bd0b6e0cb87a4851714c408981c921161f4c16d864f09790536157814c81c70cb45d38e0b1dda37bc3d488570e0a038c0bf828b10d905360f58e3f029a45a20eeca1d154628cc0ee8a46931b30f45fd832d17a126160fc81f700550c861949277064126063028c7a92f73fd477b821d1fc524ce72e83270fcd039e073908c920330e461e861318750d4e1a98abb16f207ac59548e5834e32a2470c053009a3b4a311c6230bb522ee33c851c87cf14bc1f348a58cde341a43fc1e3183521c63388ffa831f063c0c88f108a2b448428a461b8026186a435cc2d02de279a224c62f089101ae474806a8fdf33e44b643cd9aae1a2413b43bd879a0ef43f787ae90cb46748a68864909f183476943199c5e467418c484b8f6a00ac29088f90e31205e8ec802b03f21ec23ffc7b505451fbe3978177042d1fae306859d03ee16ea3f3cb5916091f96253869b0cee18dc60347e18b6a16dc02985208fa30f041e987b48f9f19bc3388b9c8f673e642d847878cda26123b4c6910d2e2ca23abc1ef1ecd16a62d489fc8957286c0f7875683db240425581ed16211d5e50d81f11569066677e819904a23d222f5c5eb131a07bc4cb472f85a20bb204ac09509511c4e89084348def09dc13d81d3177d1af62ff86bc8dbf1da413b46bd83e2337a322c04b0fa1190e715893c8c831f443f745eb83e2263a2d4c53113f11406280919e86a716941a94587811a022413b435786ae26a22c2c01100460f748f24583819e034431544bb99de2602249c6650a4110ee0148e7880c307f403043b18bfe34f21c6c66d0bfe07c481443358b4a02da189c2bd10d618448f842fb909e278a16bc9fb0a5627f20cdc02d03c62d4a016c375005a298c095c12b0336135c01683750e9230fc54942078d2a33ca095c2d7005a0dd45b482fb045a081c095910485f700b41ba845485af00b41ba8b690336285c10384e32209066e01683751de104ae016837514e20b5c2738d74813b00041944097813a3b4a016c097005a066c09582fb23c212e42c182070752043c26f8f6b19e504ae016812a85f700b4507419b89ae025e01680972146299c0b6c6930bee33ca04bc19b012e1a845b9816d0669025e0cd802d012e43545354097805a299c2fb8096833700b40cd86a10b0e2e6a0cdcd0b025717dc5334097812e2892016c02d0256066c1a7869d0bfa0bec29983130ef647844f143138a5e14cc2fe86df06260b9c83e8bc709761a0c308859108761cba17dc02d033617f403083750d02160c1da84d90e2508b661f8a1a805b04ac0cd822d0a5e14d4851802d14d908b61168b9b0256066c1a785fd0b06286c349851d0cf61b542c2419b82560b342fe819b0a6614bc1c6849305f612ec3d983b089772f1c1f78c7887632a8485288391bba233a17dc5fd019a07cc6f7853305f60ea41da83b1087612ec2d487870eae229445d8679214a137c41c810f101e41bc16585ea8b5319dc2948bfc897727f427589f4892717f450f877b18e6429441c8801092616a42c688ce89270ed435e438d897628fa0cdc19b071a17f41038583021e0ea426f8477980a33ca1c6c5fd1af9066e24985fd1a1647842c183b915e104ae2fe838d02561a6432086430a5e19140cd8757114a407484e8839021e200423b419b82da0b9c5e3868318f216440cd46438c820e342fe82070b06043c1d484df00e233ca320c12b0c8214bc29a90a302da29b2320c38d045b17f48f085830772277a095c38d00c208b4320812b0c861bdc3d9cc790cf2135c3c346f789ae2292095ca350862357c0958a30845b17f437b91e10c8237bc29a8b9916e6289c45688b10cf23bb41968e0b045a215c3d4870502fe1f3a37bc5fd16da342c524438d96e20e3437b877b02da) (ReplayFast.packedGroup 6 0x1ba431a919b128e000424886050cea2bcc13b831106f509be1938e5d057a24bc37b4193847647640d1849109c615fc2c486050dd215cc868848b1392309473586c30c0a0be41aa8bb71dce3eec8008fdf1ffe064c76d805902fe037c23180871f3e3fa428382870a1108ee248837503c615fc374823b21a22edc3478071093a33fc47582d50cf6228c28e423b892e12441ba8317061e1814374849106ea09bc6e084e309ae0dd40f1831d180a08ec33d86831072422c190830b0d8a2cd40898b18864308f416f8a1e863b08ec4b8897f1316261c2fd84fe861f12441ba8497061e0c5e4a384d71de90c3e24b81a304661ba4248857f061e367c19484d7059a181433a83990cce166c6cb430f8d7e181433a828e861b46cc2db41a3892e12443028675061a068c2db8c490cb6198c02384ed06f50c3624b8c770e3e3122185d0a51072422c16f8c731632342a181c613153d0b564a9890b127224642978c1a85a72fb45fa429d9236100c1d085ba84ff2e545e283e7175908ee5178a1920b22a7211cc6010e69084619e913e81f329ac5078a251dda28e204fc1e30059000e7fc8f9f1fd23fc40018f26800b001400a80f90d66027c1668c2d0a7a1ba436e8099042212144d488c318ce0e92108c0bf017a26a2002c211013e03e400287c2842314f407c86e90dba026410883d1077e027c359830300560b4c13f8e9d223a12543fd823b0749084610882d50472005400b847101f21ba429e86dd01321acc3568b930c5a26a41d290b907c60a7418b85d90b4638e2181c02516f90b5604f80f90dd214f436e80990d660f1c1e083d305a60b543ec8b830f610b5629e80f90dd21b7404c83d30782027c359917d0b26121416a400581f21ba436e86b30d5a027c0024211a12a0c0a002c0050a7a02641084303813e03e436e86eb0dc61acc4b285470472005400b83d300a60f2402682cd06160c6423e83031fc63bdc7eb8f2d05f212f41a9816901b204dc42b832f10190c2e88e856b01f21ba429e86dd013212544d4821511860bc2181c47d1ff908e616680f90d5a1a6c1cd853d01f21ba436e8099013e1acc4b286ad042214f407c86e90dba02642568ce702d600ac356869b1c721674247883c842312b42168e2905a6389a07cc53d0a9e03e404f853d0c0e084411c805303f607f433a84ad0d36075a108c53d0d3603e404f860703fa367c33a87c12132023c71483a303fa49dc13783211a3e12ec108426f83a621ca11cc64508b903e607c823901f2181c6d885bd0cc211c4673423982d6022c3d8416984de2c0c5b081eb177503e611c8169000a10b4714842b01f2318c16ac495118508463a5863482d308e407c853d04221254067816905aa21b429140f98c0e14f407c42118a7a26a4108830f1c860c341858302861f08e41d242118d3614f43038e430422196418686c0830317ac0c042118c0e125424289a911860bc410889c881f3004480f80f885ab05a45bf89bc8473027c11c8607000a21cc11d808d063908e6303853d0d3608e4360830f1c8508e632b853d0a3e26f424284950f5a102c498409f8472181c29e83250d360b543608d9f19322e4c04f82371351027e0058659064a326430382770ade027c24288c285ab14f419286e90dba0b5435682390132107c04f8b9312ca146c1d287fa8a3714f411c8cc485ab08e429e86dd0dd20264356841f064a2e4c04f8237198a035211cc965064a181c29e869b0a3610ac16a82390d810b5619286591d3a17b43e542398856259404782390ad61e6211cc2d5085a259428d808f064a181c11c9063130a22cc11b831d8ad626a211cc32504f62e8c050823900550b564b2842d0856146c192802500260b5418e8e9d0bdb414c24a87a4883f14f41928b930c0e1a6c3188997135110460d491c087cf0f9c50d43f3869e0b3420f435786aa1b741ab907c87db19842d984cc877b0cb43d441df857a1824193834510fa39ac1aa8e5d0322077c36f4181933626940f5899282b7150401641278aba049c153873880e70ef4039884d05d901ce1de8fdf08220fec045808d00fe02240478f271dce3fa47ff8f9f01b20a1c039911b0c5e3e3480181810206056a039c81900e50ef61fd83bd0b7e0fcc2f6808b011e3ffc7fe8f9f07da1eec82681351f1917b633a83bd0b3210340e88411045e444c3d78946877b103471280c503a20ef48c7840d214247722dac08d011225b449f8e4f12b24984460841b0fde3fba2d4c68b1a3a3fdc77d821f1fb115f60008d76882315f42088c488afb139c3fb44bb89021b448cd44b3862a469a202c4050e150de6248802c8597120406a42599a7634e4360422583d63f22110c56911c5058e37b837e80cf0d5406a4057903e1a6c851852900ce412c92c82210b52015c547888704b1015e11085a9103e1a6c851852900ce412c92c90a50cf220dc81080570a8e421c0b187a10dd62b8c6cf822482c7207c34d90a30a52019c8259259044216a40b182598afa37bc571416380ae0b3440f869b214614a4033904b24b219e485288372042151c843832b0636221468f8ca70d9229ca02bc81f0a52329c02b81631981015e40f869b214614a4033904b24b24294421879f044216a492d825900ae3c4c5754259844216d45714221a146207c12c857d0d3614a4033904b24b208845714259903e))))) (q (q (q (ReplayFast.packedGroup 6 0xbe40778cf318220772017c2cf03fe012c0f182cd058a22cc0178163044e03e20bcc2cf059a00040338707057e22ca074c4a5012e0b3c0ff85e709ba2fbc729817709ae039c52c817905620b8472e82f8812f0b340bb82cf0002129407484cd0c12025a074c4dd059a05dc26b802d14b2039c16780010d763b4c13c879102f2097c07482b105260be2158c1dd136206f20eecc5510aa0ac20bcc6bb09ae0b3c166865f0002129433b88b310aa1542077c73f0462294c4bc855901dd05660ac84dd024223b20bbc177059e0b440bc80890056197c03e843b077e0b340008c4d014905e61678177059a00042658e5b02f246ac2548e530f6905e633b865f0002131c0bb84dd09b60b3c16887c7059a198c5988e5b02f21b0436e86eb03fe0b44166865f000201f406182f9079a14d20bcc2cf208105de16782cd0002014c18b40e781ce137426b86631c3a18240dd82bd02f1056600084a50c1e02840d5804f1da5039e26b81590cbe00040bb8361059e0b34073860909ba06e46fd81ff127905e616782cd0cbe00042528677116606e42a840e783ba197c000817706c20b4416686630c1a01f42dd80e706160bcc1bb81b902f10c2e331860d03ba0b4432f807d0b7600040bb836101ce0af40b141dda4da197c00081770cee14fc1f041778cbe00043578af30dd6056626e81ba81df2fec4c68b871866069c3c440778f2203bc03b40f983ba407467980f9107217f484582d9142d05266068a0a804f136426d8013004e137403d84d703762014168867703ee0be40a4817705d63a840ac802d037a3eea0acc19702b10b560318f38858704ec0138013003e009433a85b3109507de1688025061640420decd1b131104ee09d8d3082b3007c4d4414989620b44397822f0c3d04ee23682d1003e009c258801309ce324c0a48675045e347c3ff40f78cea1f4451040798a0e285202ec15923ee01e416a805d037a1b74302806701ee03ac0fb83f906ea03c43fa85e30d3219d431a86111b62198433186f90b5204ec16186e713d504ee26d84dd156e25bc265813a87f31a64029909919d601f41ec41f78d3219d4000857d1b5e07dc91585b30fc20b3438342c38dba1a6483285451b3e2bec19441bd80ba1fd41aa81bd050f085c7128cca837b06f4178805d02b21fd414384bb17090a1e02e806701ee18140e7c6dd0c6906f6331918e82b301743fa923d0dba0b540ac83f90b36463a0bccdfb04ed01e6561805d8bc60d5416a808b00420234008801f0046022404780b90ade10e493385870586091c03c81bd0252163c81d8f3f1dfa3a3c7ac8f371e96037c6618179110617a402e86211eb9017638e82171e8e3d5c02e8461050e073a2c7c08924c20b0c000860500423b4c0f184e911ba498480e88392116225c391889c8587161c05c8011004218141aa82d500f239d4161896b042e355217ec089011a022c17e90b511dd161e7328e03068a00843028355042e39d48f785b68adf02e491e849f05ab139416a83450abb01cc27382f88a9f16646f042d595a61b5482b8605091e0b5447580010c5e161a16acad309ca393c93089350a9e08ac04782d5121a21fc2da42d5845624d41ba81e30a3a19ec16a454f8456498448c8921123e244433d86528a6b023c046808b05fa244c7ff43b18d46327c3c782c705be2b5c0f58b268597163c1d8419183220b2a285c1d10a150c6e3de831a8a6314c465a43dd87ae0f7402686388a5f017490d40a38146029400080ae8a47044c5d042bb859a0aec577451ba28228aa04ac0950ff1063e0c7912e837f063c0df42199f4a3eac10c8fb08a131a8c405878f2489141e3918a2a89ff354c50d44e382fe11ac3c044c18b1e1af2243c5350e81019e91e85e300cd12167ad8dbc82bb177c0ae447d800a150c04a91ab079e1fe2238d1a705e111760f782df0ba613043c644438ce2256c60d86a30552078c3cd919304e510b62fb88ba8857277c08989d483030604391426184c226fa201c52f08050f9e33b83e6883f041c37f440b8b42175a007d267001d08ae6418056806700cc656410b8456042a160c6550581100e2fc8b3c87cf1a6c66c43d18d3a166433a860d23b20c3416684ae879319ac38143c78006294a1e0c6b1236a22421d1c80502dd05960098475057a0c9c72e816510521cea1bdc5f920690d4e50d86931d0501460288c48867b217c85691b886130c2426f43218c2e205a18ec09f01990c5e0268e5a801f150c0074311864e0af459941278aba238c2b29055024e121c29c8e08861f39541fe8e4a86170be44dd428f88862e1a137cfc31f820ff475b42679ade0dd2095c439025509860028c5e84771b848a241a38a8234b20c9c4a70731000e24886750c0a000c4b18bcd0002122c8dd4105a34e2c12017c2e12309000e2708003092200bc302849118f6000c27181a3020a135c09280631d190416302849118f6000c2718589020a135c09280631e79041624884e30006181463d8989027e04f426b81251e6500be54f8a83083629a2001c4e3034615fc24885890c0a15cc1ba82330476091c0fc826f05f23b9c7dd900102fe064c497802f1ea604940908af3020a099c1308002805f3c9c0178fbb027e1d320c9c49106ea08ec3028675034608cc0c98267051d064e2488375034608cc11d892f091618140c981f9092e) (ReplayFast.packedGroup 6 0x223c157888881df136c46d400f91b6136c44a88db001e22dc45880fb01cf13a443740a9914e2252007c895001e056446d88df1136049c36d8325117e03bc081923306c2039c05440ef81da22840ac88df024e22fc46d86db11620a2c0b1400f912a03bc00788b10226058e0bb886e801f05640b188df112a03bc08788a70f2a41dc4e28127117e236c36d84f310de0724073800f118e465c444417789d2236a0acc1590106021c042889b11aa05dc30487970ede362c73488c7119a25ac0f18d11112905de0768083010a226c6bf88a082b3056446a832502ee236c081925d0a7222fa0bbc1770bf222a20bbc4ad11b6021c04281770be21634226417781ce021c04088150efa111c454416381da22820acc32511b6040c29e904a82870a546294135832e1fea081c8f9039903ee089887881df35ac45340ed8dce236a073c533115101de07380770b71039e8528839100206cc12385a5016e13fa03bcdef00ee17fc060822d048e14a402b877b0cee00141948d40818324ac1038a1280ef37bc41586111436407441c880f2072217c1138dc1141101a619d81b9227d016e1a08846809b25cc8a089748097146c50a404980022fe2023c6770a86350201fd18704f500be12d91a7188e0912015c609057a24ca014c4d9004f137433b84a5005e00e4013802900562fbc119402b88762542014c4dd004e00e426d802f0002129433b802915be075c015803f0026135c31b85e700961aec0238d8702e60af437b88b31cba06e448a404785f247d201fc4a50cee00a401c882f004d00ae2528039004e00a4017867715be00fc35d85cd005608540eb81ff0022060c8f8853f09ba136c17c853b005e24ec47f886d05d500fe0148677004e12940eb80390bce07fa014c4dd004e00e4252865b0d5200a40238623007e10942664047804e137425286a900722fbc1178047084a0b9491484cc808f00a4017869b0cb6176c26b8ca3127500fe34d865b01823814117862305ca10da014c0690d521a6c34c84dd004e12941f183f507ee416c6ef802909ae13344e590b3039a2fbc88383930a0608bc27a837d05ca118c08188cb0832241c13181430c3223c42144029894a009c35485e700720f6c6ef869b20b613745f7822f05ca115c465402789ba136401784a50cee00a401f8027008e13343548b45009a361c1804047804e00fc01784a50cee011c1098049009b17348f840498d3a0c02023c03f004e00e401484a523e6011c0d5845711b1011e1ed804d1939009e30484db0052135c01388ed008d009e26b84db004e150c023c1bb005a06f417c8fba804f000413c803f005e00e426d84a50cee011c13d8791009a012435280270565012689186c0808f000401c8677008e1e441b880490d8208bc48382e50159012601f8039009a00bc25286770d4a374c22b83da808f00fc33b8047000218c2023c8c10cb645ec8b0403f805200e401784a50cee011c30788ed095200fc56f85a31c56115c460403f805200fa023c001005e00a426b803909b6129433b86090092133426f802d0d52011c56f899101ce005c1d088551f46162c03b893d02de15445ae81bd04dd011e118804714a501260148039005e00fc33b868d15bd011e26f802d10a230ec61089011db100fe00084a50d4e1aa411984cd008e01da014c609005100ae1cf81db0c3e168a014c03909b600bc00084a50cee00a400a80170092230476983a704ae168c015861f23ea0bc45df82f8805700a400a800100923b4c13d88c1046e09e449d8761049900a60008279007e00a402d84a5005e19dc56f803903b6168c2e6802b23e2009a02dc02f05e200fc56f91f5000219dc264836d0d8100a6017803f15be000433b80290b3e1324360805b23ea00bc00080ec80b7000401f802f15be167c01489d8807f000403b84cb09ae105c21f8393007e016c0778389226607341be813502061ccc37981c5038e10648bd842081df1a6c34c84a501de03ec82280ad08e6272a07dc22f0d36129426a838b20b602b46db82e5120e10a2077c393045e1a6c2df80ef09aa416c05682e521661064483837d038a10a4140820e81df1a6c32d84d3208a02b417287cd0bb503b64ec836d05e100e601784a50072347c56f84dd01de000430680ed0b3a136c17c89d901ae361c23840ef805e00e456f85b309b203b42cd84a51a3e136c17c80ef09be03ec732898481f7253407cc10b0e3103be07684db05f200e400084c90dd636ba076c02f0072129468f8677054503a605c80c7093d0146090804f00a100e632d8e1d09b213748ed803909ae137426c865b1c3a136c01780ed015a0b941f5869900f6123407483931196106448380872166316c214837d02f644ac14081030f0636dc22f919a81db0fac34d860d180100e626b84dd09b2196c70e83eb0d36136c01785bf00f600e444f8946807308bc34e80ad091a0b9401c8393083210a414080e9234642cc3f5837d234e083c0e5842081d308bc05682e50832123401c842905020e4c043869b072203ec17c836b02f644ac3c18db708c6328c27a40e78b46254400a8642805f198c0bb9213005d025e5ff8c13182e302c12e402f89b61364017817705a20b3c1668158805f13740bb84d701ce0b3c16682c500021294076840f00e2025c0f181ff1ca62fbc2f386bb0d6203a40bc802f057a)) (q (ReplayFast.packedGroup 6 0x18240c18699142629fc54080f70bee2d041928a290076278207bc6c3013e29ec540853114d903b627080290d3200042a2925c813f2a1404f80da81cf17bc11d40bb8176286a06dca4f09ca2a0a05dcc891812319414589c081531b7431482b90c69027e05480bb013e2e041188bcf18320dd400181e3185214cc60d85f91855027e06d809f120a2e2c5d4826d0fea000c5d58abd0cf61a1204fc0db013e2f9c5ea80030a9e2f5c5f4867b00e2194c5f5409f813e43ea06dc0db16d6066c5ea40db8d2e036c4e1831c81b72e2c2fe80db05ce31cc28e40db971617f44828077157a2c4428e852702bd02a605480bb891e293a054c0a902f202d60fe802c81530c946019261059a0d3c29385ac81031a0c41c908b0e4628a201bc3a316b90026004824f04a237d2004cdb5049636e2003c13f01b600dc0bf812f030a1c3438887170e5a1d44888922f035a14cc07380070102118c3eb8143049e0022040c081017605fc097803702ea0d6c1238d6504fa0aac07b81188013039c0c2870d0e2e48bc0bf80db0e221d440d691110a6604bc01b8175000e1cb4385879d00b202d42a684630a921f5c232811b1a2e051419b80a8800f003c07380bb02fe036c0c287110ea206b43868717222214cc91787450e5a1c2c097803702ea1c3c076811702360024003810101fe19bc4528d8303861db421e81f5020602a412582ab108a3074233854d21e208240ac410382fe43c43ce8059196240a426884670a9a040c114872702b305642e4863f0b8d05662cb8cf30cfe40c2076c17f01b606143888751035a020407380bb0e1a1c5c8888533245e1cb43a3870b0f3a04bc01b817506b61c3c02c86710e6e1dac0a280a901ee0564076824f0512134460d854d066d03b6338838d2052079c07641598a66091c875875304fa04666298f8281db03b40048111077503b600780ed0231051600786710e6e1dac11c907701b600dc12882ab02860b643a9811105921114076c3af0ddd020600780e702fe036c0c287110ea206b43868717222214cc917872d0e1604bc01b817500b203b412882ab0ea6050c04088a50fae1e3c3b58445075e051408b895d05920b620a2c11113b6139c4b941438232046c07f8671217608e2076c03702fe05d40c2870d0e5a1c5c888922f01b61c443a881ad0a66039c054862f01d903de202818481db05fc06d81850e1a1c5c88884390e16440438780ed01ee119c231812d1efe3e5c7be40f7a202016426881891ef103b600781850e1a1c5c888843902fe036c385805901da0a3429783e90ea6119c7bf8f7d073a1072076c17f030a1c2c880812f006e05d41ae82470289039e05d817f01b60614385879d006e05d41ad812f048e03b465880f7028618bc0ac814501cd05661f48d50828718bc34b86911bee040e144833681ef1a4c34b8765048e388c0a18e0d049e0a246e882350f46072c6f840ed8d2a119405d81850e164404097824701da0944125812d1a8a352c70d81d31b1a1b5c72040ed82fe036c0c2812f006e05d41af87ab0ee602ec3868717245e1c2c0e090f122020d6c07686950d221c9c12a880d016a155a076c18901ce35441238cfc81cf37643178df08177003c0bf80db030a1c443a881ad0e1a1c5c8888533245e1cb438581c1006e05d4387805908d6138c6b2829101521a4434a855681530d7c3cf895b0102046a049c7150e56024c888922f0d461e3c054810101fe36f462c811a815304642428116810f14f415b408588e60652041c2f9024a06ec0de82d4810319bc41d407f83720832007c8d5010201fc007809f01cd020603f800f010602046c5408380fe003c054807711ee0214007901d10721f7c4e28083010e33d44aa800501d902a6054883902ed02a63ef89c50a8201fc0078083010e286c0768def000a23dc4aa8bfd19ea19dc4a540858052252a03fc8d5001e01fc040c811229e407203fc00f015205640bd88cd0d2619ac0418087010a02ec03f8969126e42942fc88390be227143ef858d0c9635fc2868917129e0b344678487128901fe0438081010a19d42cc8db3066603dc34e82cd00fe1c4c7f78f2f04c6343207bc087010a43944c08fee80ff1a6c3028599061a251c6d9867500fe021c04282cd0736143c4df81d31fdd02ee007815902f623340418087010a02ec2c6863f0c9619343418839211627143ef80f71b3a000c6d9805703c6144418382d91206001447e40f78152020c043808512d243e448b8005129e33d412b89448177003c0ac817b119a021c04285f10be617ec30880bb12d223d446281030c0e02a40418087010a27143ef8d7f122e0c94002894f19ea1f244a28af312bd02ee303807f0b3236cc4a38103061a02ec07b417b810e021473488de82b305e40bd88cd02ee20e440789c5010e02144b381590b2a0d3c4d085f282f743640bb8839138a056403f87f482f3000c02e40a9815205de80e800e82e30b8c76440a9914220e4054880f118e362c46a41599212229c48b40a982b202a20b1c17104c1056619c8dc1059a03bc63340fb867237041918cc71a1a0dfc179806881df19d45ae83390c0a0c8c34e8e5d0ab63532054c89b1072271405440ed9436229c48e40e79aa636946c5400f801e236c0408085111e03bc458889501da22240f582530eea41dc16f811301cd03b607688a1001e) (q (ReplayFast.packedGroup 6 0x57c04b8582802f022400b86e7010e18144d58179000619d405680050a7a026410d8e390b3a016a044c6e70dc613940438605135605e400180bd011202b4863869b0326347c05340ad802e000c81b40a78dc6000c302849f1a6a458a00bc6e7014e021c863860509ca005c8df8da9135602b4178829918a502b633a82970bca0b9444c8ddf0fc1029e2728605010e13a44d586e315a205e431a8089012e11d48cd8adb0c55025e0438605135619d48628db30b32029c22583d303f60e1413a840a8113021c3028089218a36cc26d8ef4811305e430286e30c6a11d400188550c55005e00b909901ba185c8ef4087810e16642cd866109ca246c04b408780021b8c33a84db01121a6c04380ac811300ac0018da905ee06ec26d860d0b6e04949099095003a0b0c05681730642022405c80c520c240ec77e8f351e7e3a3c3928f36815b1834909830d09ca0e644128097803e1352047d08b0d2e1c8c61a407380061a0402e804500060074335802900a10116204801d00522874519801d0e42000c02b802b0c1a011402e8aa280a3015c8e7901d06ea20e40f1908b0e820e1c3918a310bf22892022ca4700470cb40008442803f47643068051003e030c06780d1032e15ac76f80ad0cea1f841788599042d007e0bc80510006007c2cc8cb70ae21a6c07b401f8052183400e800123b2007c2de88e11da6103422b91de803f05e40008051003a4764015860d03f2011400f8023011204041e682f0808b05e4015801d00a218348ec805b008a371c238405b8dc627241788689097618d2022c1f903c605e400080510a8e00748ec802b0006183433a802900ae016c8ce80451392085c14b914d0d4a02fc06982770a422c142b89241089e123c330859b01c6339c0ab8073011e2634551847904e2455c5f9408f878a0a3a02dc0030052015c015817903c600040288547003a1834178832b01e60d6434484bb079a272c58288912482185c227848f1236390c418815700b601ce80e88391082422c3c9857700f1016e54d828f13d625ec0ac85c108f1014600081790c1a198c18692130cca00ac00180510116008c04780c3018e15c40148ce707b213942ae40518c1a198c2db81e3061a484c1628547003a00ac001805109d201cc42680290f6a1f441718deb104a3b747319125020a2c1415482b9012e1e64315890f00b5025e6f585470ace120402dc05b1536025c3e28fe504fe21d4169407380a21834331830d242616dc32f801d23b200ac00184e705a20c8403e81291cc601cc17781970d1202ba039c04502aa22bc22887e680a300ac02882f900e6000c08140518c1a198c18692130cbe000c3718c6b09ca1a1c3da87d105c647cc1e082bf22a500761668165064a3a7400e8003005647640bc8e7b0d3a18341e8831908e603d42b8879919160014256889118f614946cd816b05f204c402889b7223634ac4b7401d82ca03bc00e83251cf60c948ec83d11c5e0e9410b40ef8056214a00ec01d02a6459a00ec4e902ca05e48ec802b0c1a064426984cf09ce1374892819502960c7c16682f1065604342de868b05520074190837501dd007616682f1003a4192086c67523b21834166869d063e1f842cd834b02ca05e40018985021a23fc4364195864a49ec88d815503f2107c6c7855283230594269912502f213a40b28547064a255c19589eb10ae27b20b2c69d23b200ac3068675063e0b343f0859b0b3205944c28ea10322139c48d419183ee139448d4165a3b219d430682cd0d3a0c7c3f085990b36198426a840d1235041615f924104ed029630983bc80b7015c23b80a500b502be1ac8104814b407441c89c521160b6450d80a516f6184c2f090f916dd00761958325003a12cc05782a901de082c74f8a4481df2a6c551867d06062a8c6308a46814b3b5c50a854b16ee0ef45b5405ba03a20e48458a1f0e4628d2017cb05202a0054052803e805700ac37583271cca183433a91d923e211d401781310936123c02d8164805f1efc07791f105e6476415e86eb064e000c0c8802f071d06463068327057a09dc37580030cea0654188416582ca268a015c6eb064e399430686750d361b04015845903220d0c45e41918dd6183433a83270d36021c00183110dd6183433a83270d361b040158459010e3214077819c80571bac193869b0cea021c001802b10aa00ac37583270d3619d40438e5d000639947d1814280571bac193869b0cea021c0158e5d1cca126c4c091f10542104c0c8925e833b469c872819c83371bac193860d0cea00b464e819587d61b1a0c4cf4d228d060e34a8858830314a402b86e504c903b60f880ec82f719c42ee4177993e193c6934175a47a1b7406a86270c6a0a6483e415f98a618d205ec0bd21be45620accfe1197e3b320a2c973030225d205ac00501690186248806082871f748f8413f8c6e22aa097c3c90c7a192489440e38b9e246a007c00f01c500ce00780328237003c871400d801e003208cc00f0e51045e00782b4820700a427d41019c76085a07bc4ad1a3d03b62ff8cda817702ec37380ed237e112205dc6e701da169405d8b77162207f40f68101158102ee07681ed0da603dc404878f05b2193c36d86c30dce027c26d84e109d2015c05d8d6114d904061578fd081ff2ebc47140f79aa632545a7881d15ed03b607684911172) (ReplayFast.packedGroup 6 0x44542803f00b200ac5d484910dce2a0c0088c73171617f423b4059806a29ea01fc6790102078c0cd8482806b284c2b986e715060044542803508ee015c2078029124a0b5c01f81b317b9014e3508691085a1dc201fc6e71506004454286790102078c035802c806b1a843738a8300222a143488a81085a17ec53e802b13f500ce53e91e105f500c60898a6c803702ec00b8a7c8017321c62b8d5318b90026003805d0dba0d3c73982cd20ae1b543b08009005a002c410825700521be41f9400b800e14ec627881a80130d3c739876124c22b2a003ce311e9a006c004800700161adc35686b50c6a11cc24b849b0061006e32c82f100161ad435686350012125c24d800708e61adc32c82a50062006c04681d9010a1bf200dc0070c22151c00586b90d6a014c1398dcd0cea19cc33b84bd00ba006a018c6d1054e04d200dced702d10026674800709a6002405e86750cee0f5c1874009817a0c3c21c8007001619d43398677001238542bf845709f6343c09b801b02ce091c1288d911b89006e0058e15043e00fc6e24009892219cc33b86750d6a1adc2c284fb026e001c00586ad092a112c22b80cb0c6a387c6b48e5f0ece118471e8283030e00cc01f8dcc800f399c06e8e3100161adc33a86590d7219cc33b865701a6001c1eb861b0896124428f84d523460e543fe807f002a21ac0b980091b3238646978d4f036e35e2004c0dd0cee19d40038e310cae19cc1eb849109aa0e5463f845708961ff400a800b0d7201fc30d86b70a3e196406991a310d6090c0048ce9006213ec09b80cb0872399c6d5817f006a01bc0b3870b19e2006c77e4035843e3732003c0dd19d2392c00386770cea02f424883fd00161ab435a80350c6a3954220821d043e37b45d88dcc806b002c70f400781ba02f46748e311cce392c06986730cee195c02b84d509f604dc0a58dab00b220b407580df006a1adc35c86ad0cd21ad412c8cb31ad2001c68c40599c620374339867709f6052c35b86b90d5a1ad412c8e6702fe0374339867709f604dc6748059030a1c2c88088811ad101666b48439025a1ccc887871722223464005844f1c3e399c0bf8ce901be016410e821f1b9a19d48c0850b1baa379c2318160800f04b4003910101250376203845a81b340743bb83fe80a7002c33a86b90d6a07440294009801600246828cfb04923402069c6730cee162482140cb8016038406c8d0480a722cc0fe403f80a6002c33a86b90cee1ad40fe843b19a60f7c22b803e8017032c005865922e60bb2065c20500160d6c15486731c620da41bb82f31c7a36ac6b4817d019626244b78133203a443c41f874f22ca09a411140cb8d6e1ae435686b5027a04e4674814704b1002e32c800b0532032a005c00b18a502f606984e10179034e06984db0179034e05e80d305ee25e417a8151024a15542618f3e81a736a405e40d18d4225240f79188817b296405e80d1078e19ac365901d10721c243a040d1941a296406980d114a5034e00180bd81ba015c01480d314a6037402b8a59203a20e48458a0d10a227d48d5810f017a0b7a06eca5901ba19ac365901d10721d0452b85fb13e903760698a53003a295c01580dd01c7137408140dd941a296402e901d1072422c52d8a230e46078c6d98a37014a2952069ca590cd61b2c80e914f01a61c2439a40d381a62962007c679001d034e50680d1a4ae276a063c4d700b902f60f589da813729d402e8a9f1436026c274916a81371b6c50d85a500ae026c11883b708ba2bf456e828b09d2265204dc4f9198604940dd8f3e80bb026c05e805700ba1a4c05c892d1435017604d80bd0b4a407441c908b00ba015c33587410bee1d7c50d89e903de465c16c8a31058a0d3c19282e8817b05e480e88371072017404d80570cd629c45498a91150e285c34985950cf645e43a09105169236546768a1714fa128c3988a2d064a090202ec0bd0136017205ec09b00ae19ac80e8839017a2a4c46486930e8236543108356817b407441c809b00ae19ac1a980bd0136015c53a875713bd02f680e88390fa6200405e8231206632bc1108a80817b123c01681e3013602f4062d01d1072015c061c66b01721d0205ecb391ca6149a05cc69f0d2604bc50d40af9a4632e46f784228137124404d409d997209b43a0409b824e027465c802d03c6026c80e883921aa2c64056409da1aa00b40f18127015e3d7c04e40af805a078c04d8003167204ba056c66b0e8204bc136409d96961c8c218409b8022000c04d8c9924c2027204dc3550ac615946ac4099885625ba04ac5fb18b2286a035c60b1b9e04742a1806b079e0252008c1790132136400840998132026c25b86c300220fec04f86950cd6015c80e81df107202a63af8740814f15ec03c4099892e004203fcc7f07b9004600883270c12326415e91f1015211d4010807f1cba0d241a389a9093a00b47318ff280ff004430480a9064e3264370811502850086370833f0fb608ec07387f280234074735883921163f3c0088021013206bc03f8323197607f40a280b71a6d026673583450dc20a6c03f8382804312d4008c82b068a380c010801124c2080431782fd05e606d204bce4723ee45bc2b68a4a811328c42fd89f0810f286c2fd89ee80b7015c0588ca522d9005e04386e30c0a05e437384e909ca26dc0448017019e)))) (q (q (ReplayFast.packedGroup 6 0x78c06b822710660cac40182f300524412008c00d002228b4685800d24aa2f742ba8c85148100460068d0b0e9200145ee400b801a145c005905917b22fc2004c17900ba1a640048491005a01240fe400982f20024008901d1072422c02e8029014d004602e8029203a453c33580410032060c0bc805d00222ce42a1811e80830174008853b0fca00b40bc80b50239003e020817913da0104007801d008d003e02380610142224c0074061801e15cc25c89d313ba18046854047801a27944ea8047203a20e484589d7006f1c8c0f18036808f011c4ea800f0ae6015c4eb80610cf24164685896103c6043c04c8375111627a42fd89d31b66007c1908ce301f1018602e89ec808f27544eb901d1072422c39181e3192e0dd2007c00f008300344f24037806e0dd2007c00313c500360238041203a20e4400800f03c6354c0068c4108fe407441c800d0cd617f45a981328083003c80e88391002078c0988d53001a299a007c02d001b19ac80e88390fa6123c05e800d001e011c02e8005003240cc13590c919021d02007c00f0052003c006852901be015a006c00f00520034038901d1072200424780bd195e289a006c071203a20e403b86a1001e0104066880121b60ea424780bd195e07a40f983ad00c21a6c27e89c5211610e48a0810f09be017402b8093147622b4006914101fa474453c400d80ae15cc29b800c80ef05b4038c041203a20e48458a31125a1c8a030c047203a20e4845804100c21c8c0f787d3091e02f400c903300ba2bc480e88390082018484580770e4607bc038842d13d101de020901d1072422c030872303de011c43b4061801e00a480e88390fa6123c05e8019206601c402e8be117c617dc92988ba808f00a40074041a03a20fc007860f143601dc18980770082011c02e40418082285480e8839100213fc50d85f70b4a03040028060808301dc50d85f7001e183c2a080f501be010203bc001001d0186505814f0251010680e88390cd600a404e400f801e1694020806100ed0106501901d1072200419a8d52801f031c2b9807713de031c020901d1072032c34b8787027202a4194854301ca15cc03b89f3111a003c50340cb8152031c2b9807713e10106063857300ee02a44f880c70ae601dc02e8a07018e15cc03b80a9203a20e4335805d0ed2015c3a085f713de407441c908b018e15cc03b82c70e4631c402089f2818f04ac06385a50ebd031e09b80a90652407441b9021107204d409e81f1018e032c33587690e82271400c89f1058e27cc5038501238504f609b80a90652407441c866b0196135c04e40cb8d36032a09ad01d1072422c4008134826f407441c908b100200b40f1847f027217f42d585b10c9a0ee416c8137173636fc5874139805a078c23f901d1072422c40080a90b4a04e42d5864d05b22c346df8c7310362e6a09cc5ff240e11ba09bc3b509d602f2054d01d1072422c40085a5015200b459c81e3026b333c27f40a9826a124400c8695203a20e42d2866b00ee0b5c05441358b4a02d2099cb9b0e8104c62fe8560825b0b448d0412b80ee27f2094cb13143d047e004811d8652039208cc3b3017904561cb84de8143001400c40938c1e15040494097802a02844274007800e025a086c0071a9102ce00380b2820b001c2d44103800e0662080c0070a2903de00387e081eb001c4b140ef800e2b9a073c0071a7d03960038d4081c3001c25740df800e2ff206ec007104d036e003886681a7001c17f40cb800e2be205dc007243d02be0039112813f001c3e04093800e4142042c00703ad01fe003866680b319b42ea4053946a1b24517403f800e198424940358a7a0062019c66b171e145c328403187860f543da4019803200cc541401b876e02f200cc035203a20e4018801900ba2a14348801b14fa29b4072849114bd00c600d8031003232e402e801b08ee17f42488b8a8033006c2768053005a078c01f801912e62d4c4d9404190861e7c41c89c52332447c02090f880a7124400d4019803200fe01f801a8063000c5d44019942600c405e84d9000e014c018809f036627ec00d857307de29b46ae80190a522ff492940538062036a01ac003003500c6019801b0ae6284c54183ef0d0620e43e98035006229b4837864f097e0edc01fc00314f900d626b801a8067138400dca1300660164019801714fa27840f7801b150a1a4401a805310e100d653d803f00fe25fc0d3803313c200d40dd803109de02f40368ad11d6d020627280bc8037006c019407f89d200ca02cc4db00ad00fe01a8a3c806700d451e8a7b150600fc716901d107200cc3028a29003a058c0bc8c0500b21d0454085fb13f501ae00e81630c0a11f41e791ab023e190202cc057081e0f3c8d58641009e01aa019c03f1452284c00480590d4200ca02ccc05203a20e4716874114fa014e2fb8a80807f284c01f81e300a500fe01f80538e461e3c421901d150500fe541812b005a120c2d280371b66015c02e901d150a326c421832d1c1615d44d387a90f3e22d453f835f034206a430982850c06046201bd23711d100d601a8a7b000600fc01b86e715060044542805308ee135c057403f942600dc3738a8300222a140018b4f0366323a01bc0590dda00fc01b806f800e068a01bc03f00b21bb45ae86e7150600b4722818d000600da01fc6e71506) (ReplayFast.packedGroup 6 0x9c015801d0012021c00c80791046250c30884151122390a043c02b003a0024013800f044e13f4043926b00b500ae013802b011b02f4017c005003201f40078693003a00a400484f10bee1cd43ea800920660042015c48f001e007400485910bee13c418a829f011a089c0138079001e307c69086111122126c4368b8d0032106c02d4027869a0c9406f8459059a1ee2010c609064e00bc0778019004e00840158e65057a1bac8f884911fe6122c24e809d07ae0a8406a81b10706084406482db0fc61bc2035d0db100e1df43bf8403206601aa017c6cf004e008427d4027804e008624791f101820c9c73282bd0c12122424d8b631cba1f9c017823700421bd2060c6eb0c12126c8f886251cca122406a82bd091e0c9c01787bd0422104c1068cd7063500260048a94817300240c040838012020a022c009008902de0048988816b00241d840b3801206f2056c009153502a600484bc814b00245e040a180121bea04ec0090d99026600488f2812b002424c409380120992032c00900c9018e0048062811f002475a408980122d92043c009085d01f60048afe80f300243bc4077801224fa03ac009121901ce00488dc80e30024494406b8012310a030c009167d017e0048b9480bb00244f5405b801229a2029c009151901460048a04809b002447d404b80122f7a024c009164d011e004892080830024523403d801228ca01cc009154500ce0048ab6805b002450e401380122b22008c00914ed003e0048a9e801b18441ab400b8d3a0b3403f4009801600cc004859904ce00e46758e75128e4254119807c801300cc009800b002200246e0800d00d60dd2006c637005645f2004c033001600e40198011203a20dc810802d00160024007803d06ea325c0068581123624ec2a38a07153a287c1b38040807b00cc80f869b001633ac84c813e8023006480e8837204200b4004800f007a0124023901d1072422c8a7866b002217ec0c1807903d62852023c8d7002501060298a30807b004c015800a806f009409640338026002c80e8839211600b402b800f006600dc8b481eb01720b7c015901d1072015c01e805b1b820ce41798426806f00cc00580130056407441b9021107e1db441c908b005a015c004803714061a4c020803d0e460b1c0f18db3140e280433c85950d92184c77785c30a8e12841f184d48083002c004801300561bac80e8837204200b407d80051b66012400c403d8cd602243a040378dd600ac80e8839211619ac1ba81e301f61c8c8e78a610e8100ce009800b0056407441c802d00ae00243358cc9010e1d02009c009007a004c50f8a09001600b4020901d10861e7c0098a15010e007c50d8839138a282c1de911f07ca18442f082a9003222445de8d7e80270024005802d008200f40078681008e00cc004800b005a010401e8037001e011c1f591d9003e1a8480e88372042012c5158a35113a289c51883211aba004c1688975009a1664070404d80a6152c026404b80161814004800f005a010401e8037008e407441c908b0e46078c2de83a91b66450400f87d3009608f453c8401009b338c00c404b8012002c020803d203a20e4845872303c6003c0238db10cc616346d981e5048e20fc3b688370d0219e4398804b148a290c74f8d090b89012e80e8839211645047058f030b960ef47768505240201d40ea4047a03a20e4845808922d21c8c50181e31b6627cc50380a5140100de80e8839211619ac0398a61163200dc028403d808200b40058009001e0074023803d184e17ec3008a66807b0074350901d10861e7c4208793106e408441c87d32116123c00280bd003210041f883a9007a0eac4a38087022201242fd8095148a23445508a8b059210446818c9b065e0cc408d40499406281c4fe8b4d1401011e005801d0082011c03589f90bf629d2023c2cd0016007434e8041203a20e4845837516322cd40f182df021e2b7c675859d07da1f9435f886a8083407441c8009005a002c3358041008e0dd40f18e7519d6031404780491abe103c3bd869d00fa0c22024d01d018620e2023c009203a20e4335804708ee1d0400291ce808f002c004802d203a20e4845914f0cd6015c8d5806b021e012c0c18019001a287c01b8a348083407441c86810cd600748e7874100ae00ce26c80e2805b000c00540119406286c8b48a30801b002c01c84a709b202f46bd810f0c160f3c29d869b214a210439e883f22ca20e4845800f0d02137465d87e51ade373c382866307ce01ac121804b009a05040d3819f034a01b416084d500be0be405980dd0a8e0bc442b8ed7040a0a1c1488223017e42ac73b80d908d2045a005c00d0016002454b875f1a1600440168b2309222f72016c00d103600b40028a2d142e02dc82c401180120034008838100120044019800d18d900ce02b800d07010046005800d13fe17ec549400b8012002c0068a968017002c0068a9280170004304801101ea00cc1bc81e300121244852883910020034591800b015900ce00886e90c1242948a7800d064a037c03780f50a52056c00c81e3006636540974011801a2a1c85288372042453c00680111b2a01045168325059a001400c815d246101066ca90a5106e408441c89c5001a010452083bd065a467c2f08e93060a151c4bb80188083429441c89c52116003450b90592282)) (q (ReplayFast.packedGroup 6 0x1a54294807500e1002e26d800b0052129401d8050801700b401484a50016163403b810f00a200242ff885c80ef129426d84cd001213c41d4800700ee17fc002803b0016163401681f10b5e1d6c4348038807700140168007012a00ea03bc4db0052014203ac4d9004d018e24b84d700c613dc0018021015207f424883d7013a0bcc7e9406389ae138403140718cda1422036c00903de00b2035c3fd0179019e03680bc80c313f421a405f89fa42da02cc4fd02e5006629d8018809b14e400c404b8d360062024c1f9012d00fe32e803e808f19c405a4045808a028201dd05f0011001601d84d7000900ee0498491000b011c03e807900ae003c2538d7b021e00ec35080051b3a00f449180ad082a3a144089077228200b2023c07900fa0014004803d00ba00b40f0800e8077001c01c402f89d22b42013c3b501790036391803c800f009c36e807f000e006401d80170dce1a1c17b800d1436011c04d802e808f1b74013807100fe001c00c803b002e1b9c34382f7001a00a426d8a1b00b200be02f8c74801b1b7401d868705ee1b9c00b802f06aa01c4013800d008e38940a88c0f03122792023c6dd00761a1c17b86e7004e06ec00680470dba00ec34382f70dce005c017835500e2009c34c8c0f13ca086405d886505c6198438281031e7e441427784c504de02f2023c6dd00761a1c17b86e7002e00bc01381bf008e303c10c89e4808f0d54038869901761b7401d868705ca133c739400d8b2217dc336807f00761b74343802f000e0d54013800d0c1218d43088f4d008e01241138dc721ca307c34582fa8093009c50a807f00761b9c51582c70dba1a1c17b802f0c12063c7a6800700321a541aa8071009215e40f18e251836451c17d4049a4223e040688cf6808f1b742fb866d00761a1c17b86e7000e006434a8071004e14ac0c1836f0f4e48440a489491f0100362c885f70cda01fc36e803b0d0e0bdc3738017005e001c00c869500e2009c0fe81b50092012c03b8229142a25cc29588e5008e307c0068b7480971a54025852b142a2abc5aa82c701a1012e33686a30e6a1e3c3d380a7009623945858aa712922cb2025c97312de25244ce404980fe00ec00b81fd0bee1b7434382f70dce001c00c8695004e28ac4ba852b00922c7c0bd8b08809301fc01d80710dba1a1c17b802f036a2b0c0038019004e28ac2958695008e2b3c1658bda808f001c00c86950cda17dc42487590e861df42c8802f0872106c1bd84330122111a01dc00700321a5403f8071004e02b40bc8009009a011c01d8a2b009214ac260403b8dba003c0bc8009009a011c03b85f700e202b401d8032808f001c00c8027142a14ac026807f014a1b740bc8047001e00242fb84f100e202b42ca8c1f1286184420d835700950136017804d0bc605e4004800f000e00641aa89a9117a02f4014806a809b0004830402f82f2001c00c807f00e2009c36e807500ce0134373868705ee00bc02c8a7100be02040898061031628aa040c97512de266c0a689ae80c33c3414582c71791017e5f89265138d016602b869500be12ac02c8ab512de2bf456e85ff02f5016602b8695010201845928bcb00b226b2030c2c70e461e2c3ad8061168e3c344cf40618bfe207403089cc810328ac650871b16ad017e02b805f03de02045158a6f058e01dc16e8998810317dc34a8061208e25d2030c69502f628ec2918e7080bf17dc02b869512de017c16380771e1a2aaa02fca2b02f62b32017c6dd004e1b9c34382f70f9e015c00380190d2a28541b18a1b12e6017c017808080bf2b1458a8f9316f100be34a805f094600ba02fca3b161e016455f404d80ce0132025c061009601dc02f4067857e000464c806680eb00a426d804d8012001c013800f015201f47b340078ad2001c30386bb14a23e5c7e64047801e0024026804700ee01d2003c179000e01fc36e9155000212b4317810d01ce3fca003c07f06aa01c436e8699040645542f18e4f1a2612b4308862f135222f40ba80eb01e207f408280870d0e001c1708100810f1edc019407f80e21b7434c912d06aa05e41a782cd176e18743b0807f0a3202ea03fc16f0c760424839807e80ef07c4391878b0f0a1dbc89882c7067901ae04e806a80e31b541a286dd0c4201c493180770c1218d203bc0771b5202a40fe8fd480ef021c36980a9001e0be426e808c80e3026427282a9010e1b541958027018208ac03a8077001e19c434985f9068a405c03840998132030636a874b11c50266043802701d1021e36a8087053203fc04c800124de32644d440998daa0d1436e86070daa021c14c862102bd021e3038621039d00be2968d60804f1244270805b09c2049c00c800f0836138400780030012125c3f680270c22169a013c00f017a169409387ed09ae00643088027092202642e8805f03e20182013c0bd21a2049c00c84d70abe239c2d286090002009c069810b086602641eb86f0805710e420a841b0032248c08a402780520c94304802b018209cc154802f004e0cac007801d0142021a060c1e3005e003c00e808d8012016c36c8010805f123c05e8027005d00ae013800f0056001400c808d003a002400884a3018202f43f480528183123c015408d89b20232015c01d014200ac154800f004e0cac043c0210d2613c403c9017008100ae0078315044e) (q (ReplayFast.packedGroup 5 0x4c005805714360ab400d8a10804b05dc3238649205d008e005897c802b04646944005802a004c0024015802e0052001c02f00050016002815080430014607401f89d2000a00ed04b0005005e3718002802b1a1c001401389c2000a008c0170005003e00d845c801b000c00b8a168013139400140058dce000e005802d00ba003c010800303d60142001c003001e00840098057001a306c01e400380ba000c0368011005a00340018009001e018c24b800500361eca007c041001e00b402880070072004c014400f800e009404a802d0c120014006803d004600e2006c00f001a1804028400d801a016a007c045001b003400485f7001d00360018015004200342738082801b003c00a91d90c2e00040168007003a012401085f5003e00ac42d908b001a078c13c8db30f62489c4ec87b51d42204c07982f08057005400e803d002a0084003801d23b2185c000804907d600e4020832d00e61ed401f8d1f1f0e02b2014c03d044a0172012c01d011e0014004800f0bee00b467b805c8033013406f4013859a234c0094015801e17ec0284013805a0014028800700721a4400980ed0011004e166802d00a2010402e80070072004c19582f105d61a7430281710c3a1acc04585e51392166407b40138d2219c400284530bf6003a005c00b002e1374021800b0052005400983cb079e0f0c8f384d7015603a400c804b00c20e1200cc6eb001618141e184a5006222ac68f8025006e131c4e480dd05e1004e0058605094a00a400580150076135c02185bb0b3a166405680130d620064032802a8027002c2528029002a00ec2dd85990cc6011c002800f0d2602dc02184d9099a01ec08781210dd6027c6cf803701b6004c1b9836500ce0bc414380bf014600ca023c6a7024500ee67581fb0242021435484cc802b002c023800b07aa251c056802909ae005402186eb00ca12942f38019005700ec2a18019000e0224622800f00b6014c0158350808f0f5462440339cee0142009c0330bf6011c00940438016016426b84dd00aa010c027805f0016016402a804f172d017e05981bb07aa18144a382f91f6a3ab414e806b1f6d015626e8ad10016016426e84d72356136401480b303760f543f8885500aa251c17c8e2518a63f7c7d68ead043a017202cc00b00b246ac26b84dd00520014059800700a2016c02980390c022bb47954059801600a42528f0f020e04ec02c859919d6263a02ccf0f09ba07da005c4db001500ee35486b100760194289805900be135408480af05e2033c2e780ba80cb11ec6e082bb00d208fa01dc3390686017a005c00b0a8600a40328009005a014402d81f10032) (ReplayFast.packedGroup 3 0x24008801f0016001400083d70016001c52e802313be009c03380031de5001e0058125001a001c009800f12dd001e00d800d02263d52002c00b00020f5c0068a7116d2007c882812514c6260c08c8015000a185479d82c70c020084516801713fd000600f800b0002004c0029105024a008479f40018026002c003800d00ae000453a8c810bee33dc4ef4001801a003c4f4800b0036015c00686930bee01c4012875503e2012c01a801d003e0004058400f8016015c0078757003e45aa00bc01700161824538869d064a006403780b908aa3372006c00d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35139 : (runProg 6 (evenMask 217) (s35139,get4 s35139 0) p35139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h75 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z4932 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5609,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u62 Z2792 62),Z6464,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4034 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5785 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6724,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),(R Z4274 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1469 u30 30),(R Z5181 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2299,Z6054,Z2299,Z2299⟩,⟨Z3327,(R Z6905 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4744 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5355 u90 90),Z1655,Z1655⟩,⟨(R u104 Z2489 104),Z6260,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R (R (R Z7246 u52 52) u75 75) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4966 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1888,Z5661,Z1888,Z1888⟩,⟨(R u120 Z2856 120),(R (R Z6528 u52 52) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z292,(R (R Z4071 u14 14) u78 78),Z292,Z292⟩,⟨(R u71 Z1171 71),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5843 u117 117),Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R (R (R Z6762 u52 52) u75 75) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4416,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1499,Z5224,Z1499,Z1499⟩,⟨Z2344,(R Z6104 u75 75),Z2344,Z2344⟩,⟨Z3384,(R (R Z6990 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z768,(R Z4788 u90 90),Z768,Z768⟩,⟨(R u65 Z1701 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6316,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R (R Z7375 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R (R Z4985 u14 14) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1934,(R Z5713 u117 117),Z1934,Z1934⟩,⟨(R u57 Z2940 57),Z6599,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4096 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R (R Z5080 u84 84) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2161,Z5968,Z2161,Z2161⟩,⟨(R u126 Z3210 126),(R (R Z6804 u52 52) u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4562,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 Z1584 91),Z5267,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2388 126),(R Z6176 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7083,Z3441,Z3441⟩⟩,⟨⟨(R Z810 u78 78),(R Z4879 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1744,(R (R Z5413 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,⟨Z3656,(R (R Z7466 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5005 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R (R Z6668 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4120 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1368 91),(R Z5128 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6004,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3294 126),(R Z6839 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4654,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5302,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z6208 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R (R Z7192 u28 28) u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5547 u117 117),Z1764,Z1764⟩,⟨Z2723,Z6416,Z2723,Z2723⟩,⟨Z3737,(R (R Z7610 u52 52) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R (R Z7806 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 Z1851 104),(R Z5628 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6486 u52 52) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4051 u14 14) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5819 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6733,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R Z5194 u90 90),Z1474,Z1474⟩,⟨Z2313,(R Z6062 u28 28),Z2313,Z2313⟩,⟨Z3341,(R Z6910 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4749 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5363 u90 90),Z1659,Z1659⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6284,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3566,(R (R Z7250 u28 28) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4971 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1897,Z5680,Z1897,Z1897⟩,⟨(R u120 Z2860 120),(R Z6538 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4079 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1182,(R Z5062 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6781,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4464,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5234,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2348,Z6115,Z2348,Z2348⟩,⟨Z3390,(R Z7000 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z778,Z4815,Z778,Z778⟩,⟨Z1712,(R Z5391 u90 90),Z1712,Z1712⟩,⟨(R Z2581 u52 52),Z6340,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,Z7415,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z4990 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1949,Z5730,Z1949,Z1949⟩,⟨(R u57 Z2944 57),(R (R Z6621 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4100 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2175 108),Z5976,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3232 u64 64),Z6811,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4574 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1589,Z5276,Z1589,Z1589⟩,⟨Z2403,(R Z6184 u75 75),Z2403,Z2403⟩,⟨Z3447,Z7107,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z821 1),Z4892,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1751,Z5515,Z1751,Z1751⟩,⟨(R Z2638 u52 52),Z6380,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3665,Z7506,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,⟨Z1114,(R (R Z5010 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,(R (R Z6704 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5144 u84 84) u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z6022 u52 52) u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6847 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z641,Z4691,Z641,Z641⟩,⟨Z1637,(R Z5330 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2439 107),(R (R (R Z6226 u52 52) u75 75) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3521,(R (R (R Z7200 u52 52) u75 75) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z873,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z873,Z873⟩,⟨Z1771,Z5561,Z1771,Z1771⟩,⟨Z2735,Z6428,Z2735,Z2735⟩,⟨Z3750,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R (R Z7830 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u108 Z1859 108),Z5642,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2825,(R Z6496 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R (R Z4057 u14 14) u78 78) u90 90),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5826,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6748 u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z450,Z4380,Z450,Z450⟩,⟨Z1484,(R Z5200 u90 90),Z1484,Z1484⟩,⟨Z2320,Z6076,Z2320,Z2320⟩,⟨Z3355,Z6947,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R Z4757 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1677 1),(R Z5368 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z6294,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z7257 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1046,Z1046⟩,⟨(R Z1920 u117 117),Z5688,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4083 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,(R Z5067 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5886 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),Z6785,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4506,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1563,Z5252,Z1563,Z1563⟩,⟨(R u62 Z2360 62),(R Z6130 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R (R Z7043 u28 28) u75 75),Z3422,Z3422⟩⟩,⟨⟨Z794,(R Z4834 u117 117),Z794,Z794⟩,⟨Z1718,(R Z5397 u90 90),Z1718,Z1718⟩,⟨(R Z2586 u52 52),Z6348,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,(R (R Z7442 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z4995 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z6632,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4105 u14 14) u78 78) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5107 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5984,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3257,Z6822,Z3257,Z3257⟩⟩,⟨⟨(R u108 Z591 108),Z4630,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1594,Z5291,Z1594,Z1594⟩,⟨Z2417,(R Z6191 u75 75),Z2417,Z2417⟩,⟨Z3472,(R Z7130 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),(R Z4900 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5530,Z1756,Z1756⟩,⟨Z2658,Z6399,Z2658,Z2658⟩,⟨Z3680,(R (R Z7520 u52 52) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3976 u14 14) u78 78),Z163,Z163⟩,⟨Z1123,(R (R Z5015 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5773,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6714 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4211,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5156 u84 84),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u108 Z2283 108),(R Z6034 u75 75),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3318,Z6860,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4734 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1641,(R (R Z5336 u90 90) u117 117),Z1641,Z1641⟩,⟨Z2451,Z6236,Z2451,Z2451⟩,⟨Z3527,(R (R (R Z7213 u52 52) u75 75) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z882,(R (R Z4923 u14 14) u78 78),Z882,Z882⟩,⟨(R Z1791 u43 43),(R Z5573 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2744,Z6447,Z2744,Z2744⟩,⟨Z3757,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R (R (R Z4947 u14 14) u78 78) u90 90),Z971,Z971⟩,⟨Z1876,Z5655,Z1876,Z1876⟩,⟨Z2842,Z6510,Z2842,Z2842⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4065 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2074 104),Z5831,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6754 u28 28) u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4404,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1495,(R (R Z5204 u90 90) u117 117),Z1495,Z1495⟩,⟨Z2334,(R (R Z6094 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3375,Z6964,Z3375,Z3375⟩⟩,⟨⟨(R Z754 u75 75),Z4777,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1694 65),(R Z5374 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6306,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R (R Z7292 u52 52) u75 75) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z4980 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z6580,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4092 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5072 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R u126 Z3206 126),Z6794,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨(R u91 Z1580 91),Z5262,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2377 126),(R (R Z6162 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7072 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z806 u78 78),(R Z4855 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z6358,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3645,(R Z7450 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5000 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z1965 104),Z5746,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4114 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5114 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5996,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3263 u123 123),Z6831,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨Z1603,Z5296,Z1603,Z1603⟩,⟨(R u107 Z2428 107),(R Z6198 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R (R Z7161 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R (R Z2664 u116 116) u123 123),Z6407,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3713,(R (R Z7566 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4018,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5020 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5778,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6718,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5171 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2288 108),Z6044,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3322,(R (R Z6872 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4739 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R Z5346 u90 90),Z1650,Z1650⟩,⟨(R (R Z2477 u44 44) u64 64),Z6250,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3533,(R Z7227 u75 75),Z3533,Z3533⟩⟩,⟨⟨Z909,(R (R Z4927 u14 14) u78 78),Z909,Z909⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨(R u62 Z2780 62),Z6452,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3763,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4933 u14 14) u78 78) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z5610,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2795 u56 56),Z6468,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5034 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2058 104),Z5788,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6725,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5182 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2304,Z6056,Z2304,Z2304⟩,⟨Z3331,(R Z6906 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4745 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5357 u90 90),Z1656,Z1656⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6264,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3550,(R Z7247 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4967 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1893,Z5666,Z1893,Z1893⟩,⟨(R u120 Z2857 120),Z6531,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4072 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6773,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4422,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1530 126),Z5227,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨Z3385,(R Z6992 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z775,(R Z4792 u90 90),Z775,Z775⟩,⟨(R u65 Z1703 65),(R Z5380 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6320,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z7408,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R (R Z4986 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4097 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5081 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u44 44),Z5970,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3211,Z6807,Z3211,Z3211⟩⟩,⟨⟨Z584,Z4566,Z584,Z584⟩,⟨(R u91 Z1585 91),Z5271,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2391 126),(R Z6178 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩,⟨⟨Z811,Z4882,Z811,Z811⟩,⟨Z1746,(R (R Z5414 u90 90) u117 117),Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6368,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,(R (R Z7472 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5006 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6670,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4123 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1369 91),(R Z5132 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6006,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z6212 u75 75),Z2435,Z2435⟩,⟨Z3515,(R Z7193 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z864,(R (R (R Z4914 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨Z2726,Z6420,Z2726,Z2726⟩,⟨Z3738,(R (R Z7616 u52 52) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R (R Z7815 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z940,(R (R (R Z4939 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨(R u108 Z1853 108),Z5630,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2815 126),(R (R Z6488 u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5821,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u108 Z3116 108),(R Z6738 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4296 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,(R Z5195 u90 90),Z1476,Z1476⟩,⟨Z2316,(R Z6064 u28 28),Z2316,Z2316⟩,⟨Z3351,(R (R (R Z6915 u52 52) u75 75) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4750 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5365 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2500 104),(R (R Z6288 u52 52) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3568,(R (R Z7254 u28 28) u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R (R Z4972 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1899,(R Z5683 u117 117),Z1899,Z1899⟩,⟨(R Z2877 u117 117),(R Z6544 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4080 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1184,(R Z5063 u84 84),Z1184,Z1184⟩,⟨(R u121 Z2119 121),(R Z5859 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z6782,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4474,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6116,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,(R (R Z7014 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z779 u14 14),Z4820,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1714,(R Z5392 u90 90),Z1714,Z1714⟩,⟨(R Z2582 u52 52),(R (R Z6342 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,(R (R Z7421 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z4991 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u104 Z1951 104),Z5731,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4102 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2177 108),Z5978,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3233 u64 64),Z6812,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4575 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u91 Z1590 91),Z5285,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,(R Z6187 u75 75),Z2404,Z2404⟩,⟨Z3469,(R (R Z7116 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R Z5517 u117 117),Z1752,Z1752⟩,⟨Z2651,Z6392,Z2651,Z2651⟩,⟨Z3668,(R (R Z7510 u52 52) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3973 u14 14) u78 78),Z160,Z160⟩,⟨Z1116,(R (R Z5011 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4167 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5150 u84 84),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u108 Z2279 108),(R (R Z6024 u52 52) u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6854 u52 52) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1638,(R Z5332 u90 90),Z1638,Z1638⟩,⟨(R u107 Z2440 107),(R (R (R Z6228 u52 52) u75 75) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,(R Z7202 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z875,(R (R (R Z4919 u14 14) u78 78) u84 84),Z875,Z875⟩,⟨(R Z1787 u43 43),(R Z5562 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2740,Z6440,Z2740,Z2740⟩,⟨Z3753,(R (R Z7665 u52 52) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R (R Z7832 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5648 u117 117),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2836,Z6500,Z2836,Z2836⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1151,(R (R (R Z5043 u14 14) u78 78) u117 117),Z1151,Z1151⟩,⟨(R u104 Z2071 104),Z5827,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6749 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z456,Z4392,Z456,Z456⟩,⟨Z1485,(R Z5201 u90 90),Z1485,Z1485⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨Z3357,Z6953,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),(R Z4762 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2515 57),Z6296,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R (R (R Z7270 u52 52) u75 75) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3850,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R (R Z4977 u14 14) u78 78),Z1047,Z1047⟩,⟨(R Z1921 u117 117),Z5691,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4084 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R Z5068 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),(R (R Z5947 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6786,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4524,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1574 u27 27),(R Z5254 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2362 62),(R Z6132 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z7047 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z801,Z4851,Z801,Z801⟩,⟨Z1723,(R Z5401 u90 90),Z1723,Z1723⟩,⟨Z2596,Z6352,Z2596,Z2596⟩,⟨Z3620,(R Z7444 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R (R Z4996 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,(R Z5739 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4106 u14 14) u78 78) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5109 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5988,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3258 u123 123),Z6823,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u108 Z592 108),Z4632,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1595,Z5292,Z1595,Z1595⟩,⟨(R Z2423 u43 43),(R Z6192 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5532,Z1757,Z1757⟩,⟨(R (R Z2660 u116 116) u123 123),Z6400,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3708,(R Z7523 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,⟨Z1124,(R (R Z5016 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5774,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6715,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1426 91),(R Z5165 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2284 108),(R Z6036 u75 75),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3319,(R (R Z6861 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1643,(R Z5338 u90 90),Z1643,Z1643⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3528,(R Z7216 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z884,(R (R Z4924 u14 14) u78 78),Z884,Z884⟩,⟨(R u107 Z1799 107),Z5579,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2745,Z6448,Z2745,Z2745⟩,⟨Z3759,(R (R Z7710 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z973,Z973⟩,⟨Z1879,Z5657,Z1879,Z1879⟩,⟨(R Z2848 u56 56),Z6512,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4067 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z5049 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5834 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6756 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4405 u117 117),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1496,(R Z5206 u90 90),Z1496,Z1496⟩,⟨Z2336,(R (R Z6096 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3376,(R (R Z6969 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4778,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5375 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7297 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R (R Z4981 u14 14) u78 78),Z1060,Z1060⟩,⟨Z1929,(R Z5703 u117 117),Z1929,Z1929⟩,⟨(R u57 Z2937 57),Z6592,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4093 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R Z5075 u84 84) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2157 u44 44),Z5960,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3207 126),Z6795,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,(R Z4539 u117 117),Z548,Z548⟩,⟨Z1581,Z5263,Z1581,Z1581⟩,⟨(R u126 Z2380 126),(R (R Z6164 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7074,Z3430,Z3430⟩⟩,⟨⟨(R Z807 u78 78),Z4857,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1736,(R Z5407 u90 90),Z1736,Z1736⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z3647,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5001 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u104 Z1966 104),(R Z5748 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),Z6662,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4115 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5121 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5998,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3291 126),Z6832,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z618,Z4646,Z618,Z618⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨Z2429,(R Z6200 u75 75),Z2429,Z2429⟩,⟨Z3505,(R (R Z7170 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R Z2665 u123 123),Z6408,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3715,Z7581,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4022,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5029 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R Z5779 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5172 u84 84),Z1447,Z1447⟩,⟨(R u108 Z2294 108),Z6046,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3323,(R (R Z6883 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4740 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5347 u90 90),Z1652,Z1652⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6252,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3534,(R Z7240 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4929 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z6456 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3764,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7774 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4935 u14 14) u78 78),Z917,Z917⟩,⟨(R u108 Z1846 108),Z5615,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6472,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5035 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5817,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6728,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4284 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R (R Z5183 u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2308,Z6058,Z2308,Z2308⟩,⟨Z3333,(R (R Z6907 u28 28) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4746 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R (R Z5359 u90 90) u117 117),Z1657,Z1657⟩,⟨(R u104 Z2495 104),Z6268,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3563,(R (R Z7248 u28 28) u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4968 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1894,(R Z5668 u117 117),Z1894,Z1894⟩,⟨(R u120 Z2858 120),Z6532,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4074 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5849 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),Z6779,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4446,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5231 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6112,Z2346,Z2346⟩,⟨Z3386,(R Z6998 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z776,(R Z4793 u90 90),Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5381 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6324,Z2560,Z2560⟩,⟨Z3611,(R (R Z7409 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1945 u40 40),Z5725,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2942 57),Z6618,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4098 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5082 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z5972,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3229,Z6809,Z3229,Z3229⟩⟩,⟨⟨(R u108 Z585 108),Z4567,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u91 Z1586 91),Z5272,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2396 u78 78),(R Z6179 u75 75),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3445,(R (R Z7093 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R Z4885 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,(R Z5417 u90 90),Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z6374,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z5007 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5764 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6672,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4124 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1372 91),(R Z5138 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6008,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z637,Z4674,Z637,Z637⟩,⟨Z1633,(R Z5308 u117 117),Z1633,Z1633⟩,⟨Z2437,(R Z6222 u75 75),Z2437,Z2437⟩,⟨Z3517,(R Z7194 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z866,(R (R (R Z4915 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨Z1766,Z5559,Z1766,Z1766⟩,⟨Z2729,Z6424,Z2729,Z2729⟩,⟨Z3739,(R (R Z7621 u52 52) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R (R Z7817 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5638,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 Z2816 126),Z6491,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4053 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5040 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2067 104),Z5822,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z3119 u116 116) u123 123),Z6742,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4308 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1479,(R Z5197 u90 90),Z1479,Z1479⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3352,Z6935,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4751 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5366 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6291,Z2507,Z2507⟩,⟨Z3569,(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨Z1038,(R (R Z4973 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6548 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4081 u14 14) u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1187,(R Z5065 u84 84),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5871 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6783 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4498 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1557,Z5242,Z1557,Z1557⟩,⟨(R u62 Z2354 62),Z6120,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R (R Z7020 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u14 14),(R Z4822 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1715,(R Z5395 u90 90),Z1715,Z1715⟩,⟨(R Z2584 u52 52),(R (R Z6343 u52 52) u116 116),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R Z7434 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1080,(R (R Z4992 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u104 Z1952 104),Z5732,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),Z6626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4103 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5102 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨(R Z3234 u64 64),(R (R Z6816 u52 52) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z589,Z4624,Z589,Z589⟩,⟨(R u91 Z1591 91),Z5286,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2409,(R Z6188 u75 75),Z2409,Z2409⟩,⟨Z3470,(R (R Z7126 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z828 1),(R Z4894 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1754,Z5520,Z1754,Z1754⟩,⟨Z2652,(R (R Z6394 u52 52) u116 116),Z2652,Z2652⟩,⟨Z3675,Z7515,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3974 u14 14) u78 78),Z161,Z161⟩,⟨Z1119,(R (R Z5013 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1998 u40 40),Z5769,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6710 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4197,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5151 u84 84),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u108 Z2281 108),Z6026,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3306 126),Z6856,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4716 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1639,(R Z5333 u90 90),Z1639,Z1639⟩,⟨(R u107 Z2444 107),(R Z6230 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3524,(R Z7203 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z877,(R (R (R Z4920 u14 14) u78 78) u84 84),Z877,Z877⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2741,(R (R Z6442 u52 52) u116 116),Z2741,Z2741⟩,⟨Z3754,(R (R Z7671 u52 52) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R (R Z7842 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z5649 u117 117),Z1871,Z1871⟩,⟨Z2837,Z6506,Z2837,Z2837⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z5045 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5828 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6751 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,Z4397,Z460,Z460⟩,⟨Z1487,(R Z5202 u90 90),Z1487,Z1487⟩,⟨Z2326,Z6090,Z2326,Z2326⟩,⟨Z3372,(R (R Z6957 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4764 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5371 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R (R (R Z7276 u52 52) u75 75) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z4978 u14 14) u78 78),Z1049,Z1049⟩,⟨(R Z1922 u117 117),(R Z5694 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6572,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4089 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R (R Z5069 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6787,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4528,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1578 u27 27),Z5258,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2365 62),Z6136,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R (R (R Z7051 u52 52) u75 75) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z804,Z4853,Z804,Z804⟩,⟨Z1724,(R Z5403 u90 90),Z1724,Z1724⟩,⟨(R Z2607 u116 116),Z6354,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3633,(R Z7445 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R Z1098 u30 30),(R (R Z4997 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 Z1961 104),Z5741,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2951 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R (R Z5111 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z5990 u28 28),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R Z3259 u123 123),(R (R Z6827 u52 52) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4635 u117 117),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u91 Z1597 91),Z5293,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2425,(R (R Z6194 u28 28) u75 75),Z2425,Z2425⟩,⟨Z3498,(R (R Z7150 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5534,Z1758,Z1758⟩,⟨(R (R Z2661 u116 116) u123 123),Z6402,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3710,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3986 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1125,Z1125⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5775 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6716,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4231,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1427 91),(R Z5167 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2285 108),Z6040,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3320,Z6863,Z3320,Z3320⟩⟩,⟨⟨Z651,(R (R Z4737 u14 14) u78 78),Z651,Z651⟩,⟨Z1646,(R Z5341 u90 90),Z1646,Z1646⟩,⟨Z2458,Z6244,Z2458,Z2458⟩,⟨Z3530,(R Z7220 u75 75),Z3530,Z3530⟩⟩,⟨⟨Z888,(R (R Z4925 u14 14) u78 78),Z888,Z888⟩,⟨(R u107 Z1805 107),(R Z5582 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2772,Z6450,Z2772,Z2772⟩,⟨Z3760,(R (R Z7716 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4950 u14 14) u78 78) u90 90),Z976,Z976⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨(R Z2849 u56 56),Z6524,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z285,(R (R Z4068 u14 14) u78 78),Z285,Z285⟩,⟨(R u71 Z1167 71),(R (R Z5050 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5837,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6757 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z470,(R Z4407 u117 117),Z470,Z470⟩,⟨Z1497,(R Z5207 u90 90),Z1497,Z1497⟩,⟨Z2339,Z6098,Z2339,Z2339⟩,⟨Z3378,(R (R Z6980 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z764,Z4779,Z764,Z764⟩,⟨(R u65 Z1698 65),(R Z5376 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6310 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,(R (R Z7305 u52 52) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z4983 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R (R Z6594 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4094 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),(R (R Z5077 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2159 u44 44),(R Z5962 u75 75),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3208 126),Z6799,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,(R Z4540 u117 117),Z551,Z551⟩,⟨Z1582,(R Z5264 u117 117),Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7076,Z3437,Z3437⟩⟩,⟨⟨(R Z808 u78 78),Z4858,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1741,(R (R Z5408 u90 90) u117 117),Z1741,Z1741⟩,⟨(R Z2612 u116 116),(R Z6362 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3649,(R Z7452 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R (R Z5002 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1975,(R Z5749 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4116 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R (R Z5123 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6000,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6833,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4648,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1614,(R Z5299 u117 117),Z1614,Z1614⟩,⟨Z2430,(R Z6202 u75 75),Z2430,Z2430⟩,⟨Z3509,(R (R Z7172 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5538 u117 117),Z1762,Z1762⟩,⟨Z2720,(R Z6410 u28 28),Z2720,Z2720⟩,⟨Z3733,(R (R Z7586 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4026,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,(R (R Z5030 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5782,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6720,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5174 u84 84) u117 117),Z1461,Z1461⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3325,(R (R Z6899 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4741 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R (R Z5348 u90 90) u117 117),Z1653,Z1653⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z6254 u28 28),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3543,(R Z7241 u75 75),Z3543,Z3543⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4930 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z6460,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3765,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R (R Z7780 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z918,(R (R Z4936 u14 14) u78 78),Z918,Z918⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5616,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6484,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4050 u14 14) u78 78) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5036 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2061 104),Z5818,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6729 u52 52) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4286 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R (R Z5189 u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3337,(R Z6909 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5361 u90 90),Z1658,Z1658⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6272,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3564,(R (R Z7249 u28 28) u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4969 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1895,Z5670,Z1895,Z1895⟩,⟨(R u120 Z2859 120),(R Z6536 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z296,(R (R Z4078 u14 14) u78 78),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5060 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z6780,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4455 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1541 126),Z5233,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,Z6114,Z2347,Z2347⟩,⟨Z3388,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z777,(R (R Z4795 u90 90) u117 117),Z777,Z777⟩,⟨Z1706,(R Z5390 u90 90),Z1706,Z1706⟩,⟨Z2579,Z6328,Z2579,Z2579⟩,⟨Z3613,Z7411,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4989 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z1948 u40 40),(R Z5728 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2943 57),Z6620,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4099 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2173 108),Z5974,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨Z586,Z4570,Z586,Z586⟩,⟨Z1588,(R Z5273 u117 117),Z1588,Z1588⟩,⟨Z2401,(R Z6180 u75 75),Z2401,Z2401⟩,⟨Z3446,(R (R Z7105 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5513,Z1750,Z1750⟩,⟨(R Z2636 u52 52),Z6376,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3663,(R (R Z7499 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,⟨Z1113,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z6702 u52 52) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4133 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1378 91),(R Z5142 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6020,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3303 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z638,(R Z4679 u117 117),Z638,Z638⟩,⟨Z1634,(R Z5309 u117 117),Z1634,Z1634⟩,⟨(R u107 Z2438 107),(R Z6224 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7199 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z869,(R (R (R Z4916 u14 14) u78 78) u84 84),Z869,Z869⟩,⟨Z1768,Z5560,Z1768,Z1768⟩,⟨Z2731,Z6426,Z2731,Z2731⟩,⟨Z3749,(R (R Z7641 u52 52) u116 116),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z7821 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1857 104),Z5641,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2818 126),Z6492,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4055 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5824 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3124,(R (R Z6746 u52 52) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z440,Z4378,Z440,Z440⟩,⟨Z1481,(R Z5198 u90 90),Z1481,Z1481⟩,⟨Z2319,Z6074,Z2319,Z2319⟩,⟨Z3353,(R (R Z6944 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4752 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5367 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R (R Z7256 u28 28) u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z4974 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1919,Z5686,Z1919,Z1919⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6560 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4082 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5878,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z6784,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4499 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1562,Z5247,Z1562,Z1562⟩,⟨(R u62 Z2356 62),Z6126,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R (R Z7025 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z790,Z4832,Z790,Z790⟩,⟨Z1717,(R Z5396 u90 90),Z1717,Z1717⟩,⟨Z2585,(R (R Z6344 u52 52) u116 116),Z2585,Z2585⟩,⟨Z3618,Z7436,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z4994 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u104 Z1954 104),Z5736,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),Z6628,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4104 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5104 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5982,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3235 u64 64),Z6818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u108 Z590 108),Z4627,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u91 Z1592 91),(R Z5288 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2415,(R Z6190 u75 75),Z2415,Z2415⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z830 1),(R Z4899 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1755,Z5524,Z1755,Z1755⟩,⟨Z2655,(R (R Z6396 u52 52) u116 116),Z2655,Z2655⟩,⟨Z3677,Z7516,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3975 u14 14) u78 78),Z162,Z162⟩,⟨Z1121,(R (R Z5014 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5772,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6712 u52 52) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4200,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R Z5153 u84 84) u117 117),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u108 Z2282 108),Z6028,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1640,(R Z5335 u90 90),Z1640,Z1640⟩,⟨(R u107 Z2446 107),(R Z6232 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3525,(R Z7204 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z879,(R (R (R Z4921 u14 14) u78 78) u90 90),Z879,Z879⟩,⟨(R Z1790 u43 43),Z5565,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2743,(R (R Z6444 u52 52) u116 116),Z2743,Z2743⟩,⟨Z3756,(R (R Z7676 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1874,Z5652,Z1874,Z1874⟩,⟨Z2839,Z6508,Z2839,Z2839⟩⟩,⟨⟨Z270,(R (R (R Z4060 u14 14) u78 78) u90 90),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R Z5046 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5830,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6752 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4399,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1490,(R Z5203 u90 90),Z1490,Z1490⟩,⟨Z2332,Z6092,Z2332,Z2332⟩,⟨Z3373,Z6963,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4768 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5372 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2530,Z6304,Z2530,Z2530⟩,⟨Z3594,(R (R (R Z7290 u52 52) u75 75) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z4979 u14 14) u78 78),Z1051,Z1051⟩,⟨(R Z1923 u117 117),Z5696,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2935 57),Z6576,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4091 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R Z5071 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R (R Z6791 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4531,Z546,Z546⟩,⟨(R Z1579 u27 27),Z5260,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2370 u14 14),Z6139,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3427,(R (R Z7066 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z805 u78 78),Z4854,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1726,(R (R Z5404 u90 90) u117 117),Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3644,(R Z7446 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R (R Z4998 u14 14) u78 78) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z1963 104),Z5742,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2952 121),(R (R Z6648 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R (R Z4113 u14 14) u78 78),Z334,Z334⟩,⟨Z1296,(R Z5113 u84 84),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5992 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3260 u123 123),Z6830,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z599,(R Z4636 u117 117),Z599,Z599⟩,⟨(R u91 Z1598 91),(R Z5294 u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2427 u43 43),(R (R Z6196 u28 28) u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,(R (R Z7156 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨(R (R Z2663 u116 116) u123 123),Z6404,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3712,(R (R Z7550 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z189,Z4010,Z189,Z189⟩,⟨Z1126,(R (R Z5019 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6717,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4239 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1430 91),(R (R Z5168 u84 84) u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2287 108),Z6042,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3321,(R (R Z6867 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R Z4738 u14 14) u78 78),Z705,Z705⟩,⟨Z1649,(R Z5344 u90 90),Z1649,Z1649⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6248,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3531,(R (R (R Z7225 u52 52) u75 75) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R Z4926 u14 14) u78 78),Z897,Z897⟩,⟨(R u107 Z1808 107),(R Z5583 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2777 62),Z6451,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3762,(R (R Z7732 u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z4951 u14 14) u78 78) u90 90),Z982,Z982⟩,⟨Z1885,(R Z5659 u117 117),Z1885,Z1885⟩,⟨(R Z2850 u56 56),(R (R Z6526 u52 52) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4070 u14 14) u78 78),Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2078 104),Z5841,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 Z3181 62),(R Z6758 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z481,(R Z4408 u117 117),Z481,Z481⟩,⟨Z1498,Z5222,Z1498,Z1498⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3382,Z6984,Z3382,Z3382⟩⟩,⟨⟨Z765,(R Z4780 u117 117),Z765,Z765⟩,⟨(R u65 Z1700 65),(R Z5377 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z6312 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z4984 u14 14) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1933,Z5711,Z1933,Z1933⟩,⟨(R u57 Z2939 57),(R (R Z6596 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4095 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R (R Z5078 u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2160 u44 44),(R Z5964 u75 75),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3209 126),Z6800,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1583,Z5266,Z1583,Z1583⟩,⟨(R u126 Z2386 126),(R Z6172 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3439,(R (R Z7080 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z809,Z4867,Z809,Z809⟩,⟨Z1743,(R Z5411 u90 90),Z1743,Z1743⟩,⟨Z2613,(R Z6363 u28 28),Z2613,Z2613⟩,⟨Z3651,Z7453,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5004 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4119 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5127 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6002,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3293 126),(R (R Z6837 u52 52) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4651,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6204 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3510,(R Z7173 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨Z2722,(R Z6412 u28 28),Z2722,Z2722⟩,⟨Z3735,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5031 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5784 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3043 u27 27) u43 43),Z6723,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4266 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1464,(R Z5176 u84 84),Z1464,Z1464⟩,⟨Z2297,Z6052,Z2297,Z2297⟩,⟨Z3326,(R Z6903 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4743 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5351 u90 90),Z1654,Z1654⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6256 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3545,(R Z7242 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4931 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5606,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u62 Z2790 62),Z6462,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35139 ok35139)
