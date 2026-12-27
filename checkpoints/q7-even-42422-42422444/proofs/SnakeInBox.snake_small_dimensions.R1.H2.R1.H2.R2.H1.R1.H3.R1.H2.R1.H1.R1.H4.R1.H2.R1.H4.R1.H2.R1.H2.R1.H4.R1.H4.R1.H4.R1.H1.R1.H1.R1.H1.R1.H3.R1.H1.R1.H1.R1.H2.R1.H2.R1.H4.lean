import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 7896026204447548293148) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061658411016) (lf 1117015860944044084) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 136355549855972) (lf 855774093314916360) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293049477) (lf 131950724382772) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1080976068271767610) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 819749693805658136) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564863632) (lf 954857684640104492) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865689) (lf 8855401037858544992332) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 7969714098252183502870) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 1080980466318344216) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 954863182198259764) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 1103489671851704356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 7969786163542802956324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 85765799510027) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 1080949679992553500) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1026920777309962294) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 972874282441244680) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433745) (lf 125351036928011) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 100059450884136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1008926169741606970) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 828744804740546580) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 116553870114840) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 918828887084318764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 123152416636952) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272032) (lf 126450682773556) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 134703328395332) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 9329000488) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 8855355975473992138780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 8855392018564662329398) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 122052099571720) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1117015862219309152) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 918839882200645672) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 1117024657037197370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510730430) (lf 6125057704176870785044) (lf 16510730430) (lf 16510730430))) (node (node (lf 48930482233353) (lf 105557411708952) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 8486511197877514797142) (lf 14832853197) (lf 14832853197)) (node (lf 3244337) (lf 828753601236353050) (lf 3244337) (lf 3244337))) (node (node (lf 53328528793629) (lf 1026906483658653724) (lf 53328528793629) (lf 53328528793629)) (node (lf 6778626117) (lf 981896874993221684) (lf 6778626117) (lf 6778626117)) (node (lf 15369789605) (lf 738671705165299720) (lf 15369789605) (lf 15369789605)) (node (lf 3457383) (lf 972878685991010346) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 112155286732811) (lf 221195) (lf 221195)) (node (lf 1333091880732491784) (lf 9150566931048665137180) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465229) (lf 954868679756480570) (lf 5436465229) (lf 5436465229)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1008892084880637976) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 981902372551442472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 972878684514615316) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 1080969471201902616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576050203) (lf 963864885371519020) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 9150666047623862812768) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 882793493264105504) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 819740897712701468) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 1008923970718318644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 972859988789870600) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 999906881764573252) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 9328558104) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 819740901202378780) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1117018059967332404) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964580) (lf 972867685371379720) (lf 16644964580) (lf 16644964580))) (node (node (lf 6346382602072256233604) (lf 100064886734902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 100059182432296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134419) (lf 1008922871206674490) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7453250294686092181516) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 981896876067078220) (lf 8120901657) (lf 8120901657)) (node (lf 3195163) (lf 7969732112650693017622) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 1026938369496236056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 1026920777309929524) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315872) (lf 1103489671985922086) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063)))) (node (node (node (lf 873787397950750852) (lf 1080949681804935196) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125355399856260) (lf 7896071240443822080028) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 1116992771199549494) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929839) (lf 118759604551688) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 7114014731) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1026920777309929512) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 1117012562409111610) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 828747003763834900) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117659959222418) (lf 125351036878872) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107957927) (lf 1008900880973905964) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 8486484175180238897236) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375401) (lf 7969903249436533407766) (lf 3375401) (lf 3375401))) (node (node (lf 10805829787) (lf 1117018059967332376) (lf 10805829787) (lf 10805829787)) (node (lf 1614019) (lf 918839882200645684) (lf 1614019) (lf 1614019)) (node (lf 15369789635) (lf 666609712007053320) (lf 15369789635) (lf 15369789635)) (node (lf 3473761) (lf 1071957877524906022) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 13221798021) (lf 13221798021)) (node (lf 100067236438178) (lf 8412670146501176623132) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465227) (lf 8486466144289054965814) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 5682263784414951669772) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 136348770959466) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 8855355995265201438784) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421438472) (lf 119852807700504) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651826838) (lf 8412634126500250615852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 8855464093750886432854) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 6125057710773940551712) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777233) (lf 6715389547731715719196) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 112157300195380) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 855765297221763080) (lf 15906676901) (lf 15906676901)) (node (lf 3441003) (lf 972878686393663536) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1269899) (lf 119852807651339) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 1026926274868150330) (lf 7584096337) (lf 7584096337)) (node (lf 2007251) (lf 6493929530858903093260) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1080949679992307736) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 8855473088855513284672) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 882786896194338836) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 981896874993221656) (lf 18143888236557) (lf 18143888236557)) (node (lf 483373) (lf 8412697176895033917484) (lf 483373) (lf 483373)) (node (lf 15101321423) (lf 16443179016) (lf 15101321423) (lf 15101321423)) (node (lf 3490121) (lf 972865486348484640) (lf 3490121) (lf 3490121))) (node (node (lf 8265006124671624773776) (lf 954848888547082268) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503909071) (lf 1080981565829988404) (lf 15503909071) (lf 15503909071)) (node (lf 16577781927) (lf 101165404733448) (lf 16577781927) (lf 16577781927)) (node (lf 3424627) (lf 7969876249829001691198) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 105557411430411) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 918820090991296540) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 131948912394292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 91264834125832) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980775231620) (lf 112159514787898) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 116553870114856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1080980466318344250) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 1026915279751708696) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187621) (lf 1116987273641361452) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930389) (lf 9150593979034708475980) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7969759134248457289750) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489035404) (lf 1117010363385823256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 1116992771199516724) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1103489672254357546) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359067) (lf 909817290051633188) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 3489988619) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546787) (lf 864776897476165660) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920055308) (lf 7896125297933001785398) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503516619794991923246) (lf 972881979022753800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837191354318986) (lf 981896878281670732) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3154468903) (lf 112155286781992) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1080987063388209210) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7969687075554907602964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 136347495333912) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 1080958476085575724) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 9150593983432754987092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 828750302701420570) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 85765396955164) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 1008911876090232884) (lf 1663171) (lf 1663171)) (node (lf 1035953273856082082) (lf 792710503452475400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391845) (lf 909818389563260966) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 94565113888779) (lf 319495) (lf 319495)) (node (lf 1035927981531652258) (lf 9150539909450900865052) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 8855446061760190873654) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 6272559594774731063308) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 85765396856856) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026932871938015272) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 8855392024062220468288) (lf 14564384919) (lf 14564384919)) (node (lf 3482023) (lf 7969741118750436147220) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 7114014744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 7896161321232462676012) (lf 136352328261814) (lf 136352328261814)) (node (lf 8265136760400524181660) (lf 1008926170412744794) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424567) (lf 6494001599448057430048) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 7822194192156302082076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 981901273039798324) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 720658405899026440) (lf 1892455) (lf 1892455)) (node (lf 3260783) (lf 909823887121399856) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42334217805837) (lf 123154631229492) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742090) (lf 1116978477548781596) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 3892641816) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 1080987063388209192) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 8265096220299510841420) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 999880487445594132) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 1080976068271767576) (lf 2214830101) (lf 2214830101)) (node (lf 532509) (lf 8486511174787770613804) (lf 532509) (lf 532509)) (node (lf 122610245099679) (lf 134702523580428) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375437) (lf 7010510435711887654948) (lf 3375437) (lf 3375437))) (node (node (lf 2617548835) (lf 1026906483658752028) (lf 2617548835) (lf 2617548835)) (node (lf 15436792014) (lf 1035947767908483124) (lf 15436792014) (lf 15436792014)) (node (lf 135805726941351) (lf 792721498568917000) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 972885277557784644) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1008892084880883740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 918834384642457654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 972870983906312200) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 117657073008698) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 125351036878888) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 1026938369496236090) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023639) (lf 7969903243938975268876) (lf 2023639) (lf 2023639))) (node (node (lf 84023517438318590189256710) (lf 100059182432280) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 8855473095452583051340) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195173) (lf 101165136740374) (lf 3195173) (lf 3195173))) (node (node (lf 4228128799) (lf 1080983764853276696) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 117653516009524) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095008) (lf 134704671424600) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490139) (lf 828759099599880230) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 112155286634507) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 8043699236229295472668) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 9150503894947532996662) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 111056043720712) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 123151745237032) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 1080989262411497530) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16376496348) (lf 7453205263087864905748) (lf 16376496348) (lf 16376496348))) (node (node (lf 48929945346057) (lf 981884780365135896) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 8412580083304722071596) (lf 105015642841239) (lf 105015642841239)) (node (lf 990912328639266970) (lf 8412697199984778100822) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 6125057707475405668378) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 918820090991149084) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 1080969471201902644) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 76971182751752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2751668233) (lf 3892740107) (lf 2751668233) (lf 2751668233)) (node (lf 26940786647049) (lf 8486466129995403804700) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 918820090991050776) (lf 5570224147) (lf 5570224147)) (node (lf 62125695672361) (lf 981901273039798312) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134423) (lf 8265123235300205346880) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 792714903646765076) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 981890277923356696) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644571321) (lf 8855392013067104190508) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 1026943867457142880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 909828290536620064) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 8412490002516081475612) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276964839618) (lf 116555346772020) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1612353545167495206) (lf 101165136265224) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3375473) (lf 972881985465417790) (lf 3375473) (lf 3375473)))) (node (node (node (lf 95117487743109) (lf 7113965575) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 864785690750451752) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1008918473160097850) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 7231844329804901122060) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122309) (lf 125351036780568) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080969475564880044) (lf 819749693805723692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 8043744298613848326220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 7969687076654419230742) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 1008922871206674456) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 9150611975841031946284) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 134702523662358) (lf 14967038111) (lf 14967038111)) (node (lf 3178833) (lf 7010528450110397169700) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 1116978477548339228) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 1026943867054456884) (lf 5973254153) (lf 5973254153)) (node (lf 16711999717) (lf 972865486348091400) (lf 16711999717) (lf 16711999717)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 9328607239) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 8043600157037493141532) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1035953265466703924) (lf 1663051) (lf 1663051)) (node (lf 16108011748) (lf 882795691481792520) (lf 16108011748) (lf 16108011748))) (node (node (lf 112710479093893) (lf 136347495333899) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703013) (lf 1026915279751708712) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 1117004865827602490) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 94561892663320) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466419) (lf 963864884029063212) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 8265123241897275113548) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 6272631657866327261206) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682645) (lf 1117009263874179096) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691372703) (lf 963870381587218484) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 134701180911652) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 882806693040783396) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 85771235573788) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1116978477548388380) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1035927976698921014) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 107764488110088) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 125353654517818) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 918834384642424872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 1026940568519524410) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7010438369321756573716) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 117653515960344) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 954857684640153644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 8486466160781729382484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 882787995705966614) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1080987063388209176) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 7114014772) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 1103500669115629636) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 101166210482214) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 136348770959400) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 9150503880653881835548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 9150539923744552026166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713616) (lf 999917870841004040) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 1080989262411497483) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 981890277923356712) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419557713788950) (lf 7822338327135587500096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16510599358) (lf 6272631656766815633428) (lf 16510599358) (lf 16510599358))) (node (node (lf 10330573015638421454868) (lf 112155286781976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1008923971389489238) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 882806692369694746) (lf 3309873) (lf 3309873))) (node (node (lf 53328528793625) (lf 1080949679992406044) (lf 53328528793625) (lf 53328528793625)) (node (lf 6778691653) (lf 1008918473160097844) (lf 6778691653) (lf 6778691653)) (node (lf 130307497681061) (lf 747678904554258440) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539303) (lf 882806693846089776) (lf 3539303) (lf 3539303)))) (node (node (node (lf 352267) (lf 112159514787892) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 963875879145439290) (lf 6510223437) (lf 6510223437)) (node (lf 1666396739890462770) (lf 8781316788803793485836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 1026906483658555416) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1008923970718318632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 8855446067257749012544) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 1071957876316946452) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 1116998268757737496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11584834533905444192282) (lf 8855401020266358947884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195679) (lf 8855473108646722584676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408201) (lf 7969876233336327274528) (lf 3408201) (lf 3408201))) (node (node (lf 864779649745649808) (lf 85765799706652) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276964839556) (lf 1026938369496236084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1958119) (lf 738675003700232200) (lf 1958119) (lf 1958119)) (node (lf 3506545) (lf 111063023091786) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3892510731) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 8855256896282189807644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 126450951569460) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1071946878649925640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 3892740136) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1026937269984591930) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969759128750899150860) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 963864884028997656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 8412724216084984234060) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084564) (lf 1035945568885194776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292335) (lf 1035927976698888244) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 134701315129382) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408215) (lf 999900283352629284) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 8043645207327418089526) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 122058139484168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433759) (lf 9329000506) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1035927976698888232) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 1026943867054456890) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924184) (lf 7231817312605183361044) (lf 25233924184) (lf 25233924184))) (node (node (lf 117659959279767) (lf 126450682724376) (lf 117659959279767) (lf 117659959279767)) (node (lf 101717107957911) (lf 1026915279751823404) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 8855419056655101018196) (lf 122610379350227) (lf 122610379350227)) (node (lf 3408169) (lf 8191264178321450680342) (lf 3408169) (lf 3408169))) (node (node (lf 10805829783) (lf 1080990361923141656) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 954868679756480564) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 738667307118723080) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 7453367402570055188518) (lf 3490145) (lf 3490145)))) (node (node (node (lf 882795696851353733) (lf 94567328596012) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 126455515504802) (lf 8486457122796149047324) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 9150548930943806783542) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 5903624713299868942348) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456909) (lf 1117024658312331376) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 954875276826345512) (lf 12819226791) (lf 12819226791)) (node (lf 14967054551) (lf 9150503900445091135552) (lf 14967054551) (lf 14967054551)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 123151745237016) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 918828889097732140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 8855473100950141190230) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 6493992592248802672672) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 774704901707366428) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 1080976068271767604) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 882786895388639240) (lf 15369543845) (lf 15369543845)) (node (lf 3457387) (lf 7453367408067613327408) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1400971) (lf 119856096297012) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 9150611967044938924060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223377) (lf 1035933474257109050) (lf 6510223377) (lf 6510223377)) (node (lf 2007219) (lf 7969669056758351577100) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1116978477548142616) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 119853881704488) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 1080969471202246720) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 7969876226739257507860) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1008918473160097816) (lf 15944730714125) (lf 15944730714125)) (node (lf 483357) (lf 8486484153190006341676) (lf 483357) (lf 483357)) (node (lf 15101321375) (lf 134704670638088) (lf 15101321375) (lf 15101321375)) (node (lf 3162443) (lf 999887084515360800) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453079184) (lf 963856087936040988) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14362984642) (lf 1117010363385823284) (lf 14362984642) (lf 14362984642)) (node (lf 1892519) (lf 972862187813158920) (lf 1892519) (lf 1892519)) (node (lf 3506547) (lf 972881979022901310) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807421963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 954848888547131420) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 136347495776308) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 972868784883023880) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 116553870163979) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 117653515960360) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 1117009263874179130) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 909828289194442764) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238650343447) (lf 94565113888792) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187605) (lf 819749694074175532) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454570708) (lf 8486529206778466173004) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 7969786155846221561878) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 105557411708980) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 134702926594110) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391835) (lf 972867685371740196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 9328558120) (lf 4630585349) (lf 4630585349)) (node (lf 56627600613411) (lf 8855301932278463594524) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 909834881834975240) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1026932871938015243) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 116553870164008) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1117015860944044090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 6051252713483388846100) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346069) (lf 918834384642424856) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 1116987273641410604) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 8855464092651374805076) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 7231844337501482516506) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 819740897712603164) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 1026926274868150324) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 101164465094664) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 972868784883367974) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2751537157) (lf 1080958476085461003) (lf 2751537157) (lf 2751537157)) (node (lf 26940786663461) (lf 8043744272225569259548) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 9150593966940080570422) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 6493920523659648335884) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 819740897712504856) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 1080976068271767592) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 9150539929242110165056) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 6494019607249497178132) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 131948912001048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 8043735273822407524396) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8855464095949909688410) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 828753601639006240) (lf 3473719) (lf 3473719))) (node (node (lf 87046201075363972919820304) (lf 7895981168451274506268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 1008922871206674484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353545167495266) (lf 738672804676943880) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3285391) (lf 972874282441506864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 80999653353768227677749252) (lf 125351036878859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 94561490010152) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 954875276826345530) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 105557411561496) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 1117015860944044072) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 8486457149184428113996) (lf 5973401625) (lf 5973401625)) (node (lf 3326223) (lf 8191327227616722354196) (lf 3326223) (lf 3326223))) (node (node (lf 2214830093) (lf 1117004865827602456) (lf 2214830093) (lf 2214830093)) (node (lf 434221) (lf 8855446056262632734764) (lf 434221) (lf 434221)) (node (lf 14967070927) (lf 1103489670241091596) (lf 14967070927) (lf 14967070927)) (node (lf 3391821) (lf 747687703466000420) (lf 3391821) (lf 3391821))) (node (node (lf 2885984291) (lf 1035913683047710748) (lf 2885984291) (lf 2885984291)) (node (lf 126458200178882) (lf 119853881704500) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911015) (lf 101165807435784) (lf 16040911015) (lf 16040911015)) (node (lf 3424633) (lf 999906875724660804) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 85765396856839) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1026906483658801180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 954863182198292534) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 101166881308680) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 119852807700491) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 7113965608) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 117654858416186) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023607) (lf 5903633724897170210836) (lf 2023607) (lf 2023607))) (node (node (lf 84023517546408279848181766) (lf 3892740120) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007638) (lf 9150666036628746534988) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227941) (lf 972878684648833046) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 119852807700532) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958062240) (lf 134705074077790) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162463) (lf 7969786164642314584102) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483200005) (lf 119856096297000) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 8265060165114212745244) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464516) (lf 7896161326730020814902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 972888576092618760) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1117012563684425818) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7114014760) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1117018059967332410) (lf 1761367) (lf 1761367)) (node (lf 16577716415) (lf 720657309608706068) (lf 16577716415) (lf 16577716415))) (node (node (lf 18143619751945) (lf 1008906378532012056) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 864785693569187884) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 8855419057754612645974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522861) (lf 6272631660065350516762) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 954848888546983964) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1116998268757737524) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 972854491231649800) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 7453277332776530870314) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79790579942186610048679940) (lf 9328607284) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 963856089278496796) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1827023) (lf 1080963973644107830) (lf 1827023) (lf 1827023)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1008922871206674472) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716439) (lf 8486484164185122619456) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 7969786154746709934100) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1008911876090232856) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341787) (lf 8265105209906579554348) (lf 4228341787) (lf 4228341787)) (node (lf 12913153249393488019486) (lf 8855464099248444571744) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277119) (lf 101165807829024) (lf 3277119) (lf 3277119))) (node (node (lf 106113677893777) (lf 8486276978811053899804) (lf 106113677893777) (lf 106113677893777)) (node (lf 954875284410613892) (lf 1080980466318344244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911075) (lf 855766396733407240) (lf 16040911075) (lf 16040911075)) (node (lf 3408241) (lf 909834889216999492) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 7113965579) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703019) (lf 954857684640038952) (lf 3288703019) (lf 3288703019)) (node (lf 5839151123) (lf 1026932871938015290) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 7453205258689818394636) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 131948911853592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 94561892728876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 8265105227498765598796) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 6051252714582900473878) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682651) (lf 1026937269984591896) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356244535) (lf 100059450884148) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265145767599913156766) (lf 134702523695130) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342673) (lf 7969759141945038684196) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 819740897981153308) (lf 11476967587) (lf 11476967587)) (node (lf 5973352457) (lf 1035951066443415604) (lf 5973352457) (lf 5973352457)) (node (lf 16712081639) (lf 765702099425329160) (lf 16712081639) (lf 16712081639)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 85763786211339) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 125351439925300) (lf 58829174317131) (lf 58829174317131)) (node (lf 16644882660) (lf 909817289648668680) (lf 16644882660) (lf 16644882660))) (node (node (lf 112711552835717) (lf 136348770959412) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 1080958476085461032) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 963886874261880890) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 747674509326467084) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 864785690750451736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 981879282806980652) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 8412697194487219961932) (lf 6510288921) (lf 6510288921)) (node (lf 3490073) (lf 6493992586751244533782) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 981902372551442456) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575607) (lf 981884780365135924) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 1103500666968145956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 909828290805055524) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 954848888546885643) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 7527136358968959959068) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 100062672142390) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 111063023042568) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 126450682773515) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 981884780365135912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785989) (lf 1035947767908483130) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307161176) (lf 675621313334919188) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100066162565266) (lf 119852807651352) (lf 100066162565266) (lf 100066162565266)) (node (lf 11437512784544503480342) (lf 963864884029112364) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 9150548947436481200212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7969876227838769135638) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1117015860944044056) (lf 6375596055) (lf 6375596055)) (node (lf 106115221553312) (lf 131948912001076) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 1103503967650562116) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 972878685722574886) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 8265105215404137693238) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 202317723713584) (lf 1071975465952673800) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1008911876090232872) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856315822102) (lf 8043699256020504772672) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 15973728446) (lf 6493992585651732906004) (lf 15973728446) (lf 15973728446))) (node (node (lf 10330573011789929414664) (lf 116553870163992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 8855446079352376918102) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 101165405175834) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 1116978477548240924) (lf 35736342732825) (lf 35736342732825)) (node (lf 5704818693) (lf 1026932871938015284) (lf 5704818693) (lf 5704818693)) (node (lf 125909316706469) (lf 792714901499052040) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 909828291610361904) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1008892085552283676) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 981890277923356730) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 6051207673089068548108) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 1035913683047514136) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 1117010363385823272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973401685) (lf 9150593972437638709312) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7969849205141493235732) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 954875276826345496) (lf 1286173) (lf 1286173)) (node (lf 532539) (lf 9150548925446248644652) (lf 532539) (lf 532539)) (node (lf 123710025162959) (lf 134700912082952) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424585) (lf 8191237162221244547104) (lf 3424585) (lf 3424585))) (node (node (lf 1008894837821505680) (lf 864776894657495068) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843523) (lf 1035945568885194804) (lf 15503843523) (lf 15503843523)) (node (lf 16040911015) (lf 747682203089190920) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 118759604551760) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 9328607256) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1080990361923141684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 101166210138120) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 105557411708939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 105557411659816) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1035944469373550650) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 828759097855049740) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 981879282806915096) (lf 116558702747780) (lf 116558702747780)) (node (lf 12282388627) (lf 94565113954348) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 8486511192379956658252) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 7969741119849947774998) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084556) (lf 117654858416152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292319) (lf 100062672109620) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212121) (lf 1103500667102363686) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424599) (lf 882795692287361060) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 8265006121918684200988) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104460) (lf 8855301946572114755638) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143666798638) (lf 130854232637448) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695903) (lf 136347495383051) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 100062672109608) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1035951066443415610) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 7453178241490100633620) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870386419851410) (lf 7113965592) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091751) (lf 1035922479140782124) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 9150566961834990714964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 972859988790345750) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 136347495776280) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 963875879145439284) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 747674506507681800) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 882796791798988838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 918828887084204043) (lf 73735) (lf 73735)) (node (lf 126456052375714) (lf 954848890023739420) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 8412697182392592056374) (lf 7449747535) (lf 7449747535)) (node (lf 16175194349) (lf 6051198665889813790732) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879587985) (lf 85764591550488) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 981896874993221672) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 8043735284817523802176) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 125351036928024) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 8855355984270085161004) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 8412724223781565628506) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 828752502127362080) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293657) (lf 7084324429206577840156) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 1117004865827602484) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 81369229328392) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 882802289357127728) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1663115) (lf 123151745187847) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 8855473069064303984668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 105560230330426) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 94560953106456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1117012562409111592) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 1116998268758081600) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 909808493958610964) (lf 3244303) (lf 3244303))) (node (node (lf 1946378261) (lf 1026932871938015256) (lf 1946378261) (lf 1946378261)) (node (lf 532533) (lf 8855419034664868462636) (lf 532533) (lf 532533)) (node (lf 122610245099727) (lf 1103463281961631756) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195211) (lf 6272640672762163413028) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453062800) (lf 981870486713958428) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15436726466) (lf 1008926169741606964) (lf 15436726466) (lf 15436726466)) (node (lf 16040911075) (lf 738678302235164680) (lf 16040911075) (lf 16040911075)) (node (lf 3252619) (lf 909834882237677636) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 123154631229464) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 963856087936090140) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 1117024657037197364) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 792726996127137800) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 116557561364538) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 119852807651368) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 981902372551442490) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 101164465651724) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 1080958476085461016) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 7822239236948668891180) (lf 3557072917) (lf 3557072917)) (node (lf 123159866687700) (lf 8855464088253328293964) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 1035947767908483096) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 112155286782004) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095064) (lf 134703329247300) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 100059182333963) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 8412634131997808754742) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 107757508788232) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957193) (lf 1026932874555457612) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 117653516009512) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1035953265466703930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 828750302298767380) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 954863182198259736) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867162) (lf 9150611997831264501844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 7453205266386399789082) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 85765799608348) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 1035933474257109044) (lf 1859779) (lf 1859779)) (node (lf 195719848542276) (lf 882782497342062600) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 999890383050244134) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1677860873) (lf 100059182432267) (lf 1677860873) (lf 1677860873)) (node (lf 22542605918217) (lf 8265105201110486532124) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 8486529194683838267446) (lf 1695947) (lf 1695947)) (node (lf 132507124990128) (lf 828743704692031500) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 85765799510040) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1117004865827602472) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 8043744292016778559552) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 7969759133148945661972) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 136347495383064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 8265096202707324796972) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 8855473103149164445786) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506487) (lf 7969741125347505913888) (lf 3506487) (lf 3506487))) (node (node (lf 106113677910173) (lf 8043555121041219354652) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 1026937269984591924) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 747680004065902600) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 999895880608383024) (lf 3309935) (lf 3309935)))) (node (node (node (lf 81000833945388945089052676) (lf 125353654517812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95668988559498) (lf 819749693805658152) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 963882476215304250) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 116553870016536) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 1117018059967332392) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 8855392030659290234956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 8781623037976501747732) (lf 3227925) (lf 3227925))) (node (node (lf 1946329101) (lf 963886874261880856) (lf 1946329101) (lf 1946329101)) (node (lf 434205) (lf 9150593961442522431532) (lf 434205) (lf 434205)) (node (lf 14967070879) (lf 134699570298892) (lf 14967070879) (lf 14967070879)) (node (lf 3457357) (lf 7969741127546529169444) (lf 3457357) (lf 3457357))) (node (node (lf 6644080675) (lf 85769020932124) (lf 6644080675) (lf 6644080675)) (node (lf 5973352517) (lf 1080983764853276724) (lf 5973352517) (lf 5973352517)) (node (lf 16577781927) (lf 882793492458504200) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 8191327254005001420868) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 85765396856843) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 1035913683047759900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 981897982156300426) (lf 981884780365168694) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 882802288551657480) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 119856096297018) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 131948911951912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 1080981565829988410) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 6124994653782087483412) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 105557411659800) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007636) (lf 8043744303011894837332) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260709) (lf 1071957876451164182) (lf 3260709) (lf 3260709))) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 123151745237044) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709823844512) (lf 134706147819630) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 8043735279319965663286) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 999910174259494920) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 1026943869671735392) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 131948912001064) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1117019159478976570) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040845503) (lf 7969714097152671875092) (lf 16040845503) (lf 16040845503))) (node (node (lf 48930482233365) (lf 1080963973643681816) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 8855301941074556616748) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 9150566962934502342742) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 6493992588950267789338) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104918) (lf 981870486713860124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704818755) (lf 954875276826345524) (lf 5704818755) (lf 5704818755)) (node (lf 15906676963) (lf 675621309442588680) (lf 15906676963) (lf 15906676963)) (node (lf 3408231) (lf 792726998274670634) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 105557411659787) (lf 1138699) (lf 1138699)) (node (lf 1333088032240467976) (lf 8855401011470265925660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1958095) (lf 9150666024534118629430) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 666609716033650700) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 963856087935844376) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 1026937269984591912) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038103) (lf 8855419045659984740416) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 882806691967041556) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1026926274868150296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3959840795) (lf 8412679162496524402732) (lf 3959840795) (lf 3959840795)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309887) (lf 972878685319921696) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938193) (lf 774704904928591900) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878448541828) (lf 1117009263874179124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 882787994900283400) (lf 1892579) (lf 1892579)) (node (lf 3441009) (lf 107764488208452) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479126669) (lf 9329000500) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 963864884028997672) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1035940071326974010) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 7969714092754625363980) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 136347495235608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 864785690750517292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901717) (lf 8412679180088710447180) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 1035944469373550616) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 864791188308672564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 134702523744288) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 828759099465662500) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 7527091322972686172188) (lf 12013838499) (lf 12013838499)) (node (lf 180325813190724) (lf 123152416636980) (lf 180325813190724) (lf 180325813190724)) (node (lf 16712081637) (lf 792723697592205320) (lf 16712081637) (lf 16712081637)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 2684551179) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8486322014807327686684) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 1080989262411497524) (lf 58829040083011) (lf 58829040083011)) (node (lf 16644964582) (lf 90165322481672) (lf 16644964582) (lf 16644964582))) (node (node (lf 112711552966797) (lf 100059450884107) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 1116987273641295912) (lf 3020201997) (lf 3020201997)) (node (lf 14430134467) (lf 981901273039798330) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 828755799320117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 918828887084204056) (lf 116558702747794) (lf 116558702747794)) (node (lf 3959857203) (lf 1008900880973856812) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 8486484170782192386124) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 828752501456273430) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 1008923970718318616) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 1008906378532012084) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 134702523793446) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 101166076264484) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 981870486713761803) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 7822284264148849655836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1080963973643714614) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 12348686344) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 126453166161978) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1080983764853276730) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 7969669061156398088212) (lf 25233924214) (lf 25233924214))) (node (node (lf 117658348609682) (lf 123151745187864) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015777091763) (lf 981879282807029804) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 8412697198885266473044) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 909809593470238742) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1080989262411497496) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 136347495383092) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1103512763743715396) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 999900283486847014) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 94567328546860) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 8043735265026314502172) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 8412679167994082541622) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 5534689831825006821388) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 131948912394251) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 1026926274868150312) (lf 12819226795) (lf 12819226795)) (node (lf 14564384979) (lf 8265060184905422045248) (lf 14564384979) (lf 14564384979)) (node (lf 135255903944894) (lf 828752501322055700) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10330573015638421454856) (lf 117653516009496) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 9150593984532266614870) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 972878684917268506) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777241) (lf 774704901304713244) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 1035940071326974004) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 101165002031112) (lf 15906676933) (lf 15906676933)) (node (lf 3391851) (lf 101166881570864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 117653515960331) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 8855446047466539712540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 1008911876090232890) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6272568601973985820684) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 85769020735512) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 1008926169741606952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 8855464081656258527296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 963882476215304216) (lf 18143888236565) (lf 18143888236565)) (node (lf 483381) (lf 8265123224305089069100) (lf 483381) (lf 483381)) (node (lf 15101321431) (lf 134701180551176) (lf 15101321431) (lf 15101321431)) (node (lf 3457353) (lf 909815091028377632) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453079196) (lf 918820090991247388) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503909059) (lf 117654858416180) (lf 15503909059) (lf 15503909059)) (node (lf 2023655) (lf 792718200033984520) (lf 2023655) (lf 2023655)) (node (lf 3391859) (lf 122058139484240) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 105557411430407) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 864776894657544220) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 1117019159478976564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 882796790993436680) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980976582794) (lf 105562444922938) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 112155286732840) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 116555346772026) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 7969786150348663422988) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1008900880973791256) (lf 1237015) (lf 1237015)) (node (lf 100067571941522) (lf 1080958476085526572) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930391) (lf 8855446073854818779212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 6494019608349008805910) (lf 3326235) (lf 3326235))) (node (node (lf 990878240020267148) (lf 1080981565829988376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 1080963973643681844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212065) (lf 134702523826218) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490135) (lf 7969876235535350530084) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 3489988615) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 7822338321638029361206) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503521126143398363182) (lf 882809985133166600) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695919) (lf 1080969473014235200) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 105557411708968) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 123152416636986) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 693635711844433940) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619768341) (lf 131948911951896) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 94565114003500) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 999881586957221910) (lf 3522857) (lf 3522857))) (node (node (lf 14966595743) (lf 774704900767809564) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 981890277923356724) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 765688905285599240) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 7969876236634862157862) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 126456052433063) (lf 8855392004271011168284) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989323) (lf 8855419040162426601526) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 6124985642184786214924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96767761850508) (lf 774704900767711256) (lf 96767761850508) (lf 96767761850508)) (node (lf 16040583343) (lf 1008918473160097832) (lf 16040583343) (lf 16040583343)) (node (lf 16577667287) (lf 8265096213702441074752) (lf 16577667287) (lf 16577667287)) (node (lf 3350935) (lf 747678907372978196) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 126450682773528) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886417590) (lf 9150503889449974857772) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 8486511200076538052698) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 7969732118148251156512) (lf 3408183) (lf 3408183))) (node (node (lf 87045020344130017658339344) (lf 7527046286976412385308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 963886874261880884) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 972858889278226440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 7969876242132420296752) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1155085) (lf 123151745187851) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 1080949679992946716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1080969471201902650) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 828747003226963980) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 3489988632) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1026943867054456872) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 8043735291414593568844) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 972858889278717972) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 1035940071326973976) (lf 18143888187405) (lf 18143888187405)) (node (lf 532525) (lf 8412724198492798189612) (lf 532525) (lf 532525)) (node (lf 14967070935) (lf 1103472078054785036) (lf 14967070935) (lf 14967070935)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 1335331) (lf 1008892084880834588) (lf 1335331) (lf 1335331)) (node (lf 15436792002) (lf 1026940568519524404) (lf 15436792002) (lf 15436792002)) (node (lf 15504007335) (lf 747685501624123400) (lf 15504007335) (lf 15504007335)) (node (lf 3375481) (lf 8191264203610218119236) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 85764591550475) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 981870486714007580) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 864791188308705334) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 101166478606344) (lf 16175177933) (lf 16175177933))) (node (node (lf 647199) (lf 117653516009483) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 123151745187880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 1008923970718318650) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023655) (lf 972878683977744396) (lf 2023655) (lf 2023655))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 7896026213243641315372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454570708) (lf 9150611993433217990732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 909828289865531414) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 119853881704472) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 116553870164020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764448) (lf 16443179088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473755) (lf 7969759143044550311974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 9328607272) (lf 2483134469) (lf 2483134469)) (node (lf 56628003282983) (lf 7822338307344378200092) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 8855355989767643299894) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 972885277557686280) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 112157300195339) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 119852807700520) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 125351439925306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 7231844334202947633172) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233367) (lf 963870381587218456) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802102669463) (lf 8043645201829859950636) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253801626) (lf 8855473099850629562452) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 7969714100451206758426) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 864776894657396764) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 105560230330420) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542244) (lf 909804095508938760) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 8191327237512327004198) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2751602697) (lf 100064886702132) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663433) (lf 8412679153700431380508) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 8855464076158700388406) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 864776894657298456) (lf 1812127763) (lf 1812127763)) (node (lf 26941055115281) (lf 963886874261880872) (lf 26941055115281) (lf 26941055115281)) (node (lf 122609976631447) (lf 963875880487796800) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 828759098391920660) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 954868679756480536) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 8412670155297269645356) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 8486529217773582450784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 882806692772347936) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 1035944469373550644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1612353544697692198) (lf 792716001010696200) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3342703) (lf 909831590682116158) (lf 3342703) (lf 3342703)))) (node (node (node (lf 81000834017446539126980612) (lf 126450682724363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 94561892663336) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 981896874993221690) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 123151745089560) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 136347495776296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 9150539935839179931724) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 828747003898052630) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 981901273039798296) (lf 88521223397525) (lf 88521223397525)) (node (lf 368669) (lf 8855464070661142249516) (lf 368669) (lf 368669)) (node (lf 14967038159) (lf 134702523645972) (lf 14967038159) (lf 14967038159)) (node (lf 3490125) (lf 828755800930730020) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 1080949679992504348) (lf 2886000675) (lf 2886000675)) (node (lf 5436383241) (lf 1117012562409111604) (lf 5436383241) (lf 5436383241)) (node (lf 16175128805) (lf 87966299193352) (lf 16175128805) (lf 16175128805)) (node (lf 3473785) (lf 999910174259544138) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335435) (lf 85771235524636) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 85769020981276) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 1008906378532044854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 96762392346632) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 123154631229498) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 136347495333928) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237843) (lf 1117010363385823290) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 6493929535256949604372) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 112155286732824) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 864785690750566444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7969849206241004863510) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1035951066443415576) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 125351036928052) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 1103492972534120516) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 918820093004709916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 8265096208204882935862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 118753162035208) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 1117015860944044043) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 136347495383080) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856315822162) (lf 136347495776314) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16510730462) (lf 8191075026037589147668) (lf 16510730462) (lf 16510730462))) (node (node (lf 48929945329673) (lf 1116992771199516696) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 9150449846254446313516) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 8412724221582542372950) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 7969732114849716273178) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 1008892084880736284) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 963882476215304244) (lf 5704884293) (lf 5704884293)) (node (lf 15369789637) (lf 720657306387382280) (lf 15369789637) (lf 15369789637)) (node (lf 3424615) (lf 7969786166841337839658) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 105562444922932) (lf 106507) (lf 106507)) (node (lf 1333091880732508168) (lf 8855419025868775440412) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040845519) (lf 918839882200645690) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 981870486713761816) (lf 12013707411) (lf 12013707411)) (node (lf 62125695639569) (lf 1117009263874179112) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 9150566950839874437184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 101165002522644) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615114) (lf 105560230330392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 3959775259) (lf 8486466138791496826924) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195727) (lf 9150621011627589025888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 1071957877122252832) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 8855211860285916020764) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276495052932) (lf 981902372551442484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007335) (lf 82468740972552) (lf 15504007335) (lf 15504007335)) (node (lf 3457393) (lf 972885284000301124) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552868493) (lf 131948911951883) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251173) (lf 981879282806915112) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 112157300195386) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 828752500785184780) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 94561490010136) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880016) (lf 918828887084269612) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5973385241) (lf 8486466156383682871372) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 720658409120333846) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 116555346771992) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 918834384642424884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 134702523777060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 7010555471708161441828) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 7822239228152575868956) (lf 15235063971) (lf 15235063971)) (node (lf 180325813190664) (lf 1080987063388209204) (lf 180325813190664) (lf 180325813190664)) (node (lf 136355549855972) (lf 101166075904008) (lf 136355549855972) (lf 136355549855972)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec358500980d240220aec06902b9056e034815a82c301a40b0510980d64422821c3b120851c5638a81ce8e631cc413450f7a1ee016a8acc1ab218d455e30d86b8a2ab06ac09250e18c3e0a7a73dce7b02d2059c72d4e7b9cf605ac75c4393855a030c1c982e08e67438439951538c3e10ea8a8c1af0b2207923aec79f0eb93f167e282571c49453e7d0831b1e2d1dbe3af876e945728ac1b28a16a29b085480b514b82d6272a898c1f922370b348a4501b835602c2377c06b2035026e377809aa1d743ac03b46fb8586446a376c04d0136013437687ed0df644c408b51498bca092a8a3c7e70f794336866809aa16f0ac485b476d8ffa1db28a2c06b057a02c220ec06d0839450e2688126a2830bcc058513f819a079286dc09b21b6046289ec0cb2279107e036841ea27b0afc0585139833e018489c513b86361c9a89cc0d7063643ca89bc0a305fd44d601680768de71bcc04d513386324402898c319049144be2f5824a8dd31ba404d512d8ba20fb285cd0b9047d0d4e35783528fcf1ffc3f38662a25717441f8512989760faa893c04d04aa00c402d51258db61d02872c3a907d5436609a80bd04ae0aac39350c5863202ac880437d8326027c055862f06fa18fc1c882fe8e4f013486c879f0e4e08f400780052189436602686df0dfe4392866d0d904851d6e3e9875a8e17437438546c98026026c86686c88e6f1e7c39b50d180d6434288bc1fb222d448e0dc84cd024d44860fd82a0a23f036c85d511d87460d6288dc65105fd43ae875809a8523010414881fb04451bae375809aa19f0d8404d90cf02a144661ce8358949b01ac526511780d60a2c13950f7a1ee073a88ac3970695099e1b08266a22711e42aa8524a22311cc24b510f80c6099a883d107174544361b48ba2a2170d9c5975109857a09d2883c365176d31b61b3836d18d91d663ff8758943f0d9c50f50f180ce032c14a90f08d9f1b3c3bd4a4d84020b1413a497f92fe24b45ec80f313e925fe4bf80f101ea29324bfc97f01ee239a882c2bf04911cb63f0872ca13f11cc280909ea207419c2c451018bd6093a3c9c7ff0f2543fe2c490670d511fce3fa87f28de31bc404d477f8ffe1dfa828c36715751cc6398905105c143f60ef83a2a1f70d9c4e550bb836e42ea87cc7fb0e611c8e3f68722a1ef1c5436dc7ed0db543d609a81cea1e7013c04d90db02391b8e3fe86e285c742cc17150bf8cc642fc3d750f180820222877c7fd0e65436686c8722a1db077c1d250e780a2439a875c6e90ff61b82367c09b0d9e1bca874c6ed0135439e0fb823ea1cb016c0018116a1c701cc17086e321c31ff439f50dfa1b6026a3a1c743013543763f686faa1b71bec86cc7ed0dd91d0e3779049022d1b3636687428def1fec37b50c1809e00c405e81352163016c04d90b10dad1c363e9870c8e3f430438f50d7833a045a86ac7fb0e3d1c263fe8708a1a70a84152806b058e43460fd8274a19f1c24866c7fd0dd5074638881d0a197030c864c1cf013642c4388415f80d2057a863c0db02491bf637e87d30e49431608b805b21871bdc860c7fb0dad42fe40087e4845b01ac116504180da410285ec6cd0e4d1f1e3ff87c6a1770cbc09250b98e4e026c36686f0845b0b1c1384225844a0064116416380d2058a85bc1f70479058e0718162a16b0b84859c09b0e7a42c63fd86e8a15f0b2c856c1f904911f7e0fc824a8da31b443ef50ab8036009c11150a980d2058a853c4df08b6408a852c6330d811d5e281846920d11b5636a8756a14719fc28686b0a143080c1028678a0e7153c839509f89321b4e3c286a90da61fe284ec1c70b11426e03e8444a1331a0c35250978fe21d163ff8744a12b1a2425f50938d2a19ec1a686b0a12307f4014508f8f0212623a6c8010e9942362c3877f0ffe1e92845c4730931422608a83208fd31fa433147818fea1e02843c68f0d811c163698704a10b01642798de0a1070e5c1cc86550d6e4206357859ca0ff1df43c8c8010f2141f606682f6a0f7077c2ce50798efa1e264008788a0ef0bd417680b0a0eb193435c507383b601f40c650718d1a13bc08a84c0a0df199c80e426d858e09b2836c2c504dd41ae2a5861b07a210ea834c6a50b0e419e3f987f50f4d4196272906388e2125a830c017004a0f6a82fc4dd09aa03b282ec0df0205416e1d89026a0b301b422a83b1083d415e06d8102a0ab177433c50538206008c11450518ff61cf2827c45b037213742bd504d814602b40f2504b87da1a741f550498fa61bf2823c3ed0bcf17742f38678a08b02a401441fd83fa07fc33c504388aa0faa820c457083d40fe357851ca07b117c058503b8a8e110281cc66d0ce6137a81bc1af0af540d6224846ca06706ac0f2479b8ff61e6a0f6c5470889079e0f6809f03cd40c630f86b8a05f19ec34786b0a05b02ac0f4502b819a0e7417f50298d1e1a5c2ff502780da115420c5025835e07942c786b8a0470ea41f650218c3e407e334901d8a9e1ae280dc2c904e140662048610a02f1a9c2db90158fe21ec63ff87b0a02719a4808c61f201f151c35c500d8812149a805c0e101d6062a804c0eb02b9401e28186aaa00b1a1c3545003a0060d941b88a20a00728cc1b58c6ea003120424180289fff080416282509ffb15547fdc4790a453fe6275846307f9344623284691a21) (ReplayFast.packedGroup 6 0x16e28bbc04922ed497e21284231cb1495e92b8356a3bf477c307525d8c8a496e36887f6a4af1a4c0d69256a4b3397c09c8e46a4af07ac2879255869e1ac2929c45d0d7d0c960648e5c863b0c7432d83248bdb132c1da86bf0bda0fb28aec39922b94746016842500e91ce6290840c8e170fec1fb8f24881f1d7c39c414f81aa04c43854011808a0422004c4510c160ad405d842500ea1b8487c8761081e1044004801123a2053c13552518182112486d524f8c1618b2926c06b058e02c2925c2cb0491492606980d71c91491e07490a8a1b7013c86d470b833a05443858118a48b01242e58228a487012401452418d3e19e291fc2ef0c3e01fc150473385520b84399910ea47b1904173523b8362038c0965239899648de22d83f0a42f115490b50df832e437c08d523583660b1c1c7523385320c06065808c85f30c0405082f8a4630e840c186b8a45f0a7c1509165830a4592916c54f010e0642915c373165148a6509837118c1489e2d085b6a44b11c42718498a4471eec3d752218a8a1ae290fc545096148762428534a43703740ad4107821a005c083521988fe12c290bc3b107d948562da83e38ee61f221ecc3d900360f8a909c6d10c954846021843507560f6a907c3c30b69483629f847f0965482e3bf87b10b6a197424b52098efe125a903c67d0d71481623f84b6a4071a841a2520188fa12d28ffc47d096547f61e885cea3f7077c1d047718f8a1dc28fcc7a50b0d47de030806523a611cc847d08f0f2947d63f886a8a3e7040425b51f18b5616a401451ef89f2125c1dd8444a3db11fc299514185d645028f5c6370161075e0ee81d7016147a6167863c914b0bc41d1487790ee0d9c45251e78eea1e5a8f2c2f10ca9478e032805f23b9475e032806323ad478635291df8fe61f228eec4670859476e0df83a2a3b3444c3ca87f30d51475e2d18612a3ab116431e51d388e6149a8e8c06508a21ba28e7c067019202c28e6c0170445472e2a790730162019c0c651c98a8214e28a3d1470ba91c4e0e7871300e5471e021808a86ff0d841bf41ed883a107c1d581eca38b011411451c38dee1b828e0c67d045146fe2a481908adb15b48dec4850a6546ee0d880e302b546e630f8442a36f1a6436051b5836204928d9c4850a7a157429951b181ba06a40bb815aa35f0ea426e917480ef02ec01c842900ed46b60ad815f01d614ca75cc131026a3ae28d5c5b10cf146a62a591a78cfe1ae28d2c067031d3cae793844b1e55468e2a686b8a3431a6c35f519f8ace165219bc32b066e453e1da83b30cf1433e03182b3219d3f5e8a78fd6a33b0eb41ed519b88fa12c23d9c7b30f2a148a8ccc6350d7d465e16080cd07360bda8cac4730a45459e0659166a3270b0c360471f83e2449c38f823ca323116c1f9518f87363d628c6c44b0dd1462e34c85670d85459e8788295008202342a79166a31306e40925187872e0e3a8c2c1b705820e5c197838ea3070b0c32882faa3030ad4874517f83760e3a8bec6170d7145ee30c82a2a07b06ec81e5179824e00941f547138dc61c4a8bbc3ad07bd0cfe19f83390cf140f6167903ca2eb116c1f551738a9612ca8b8c3df0c3640ea115c22b22df009c1ee516d8cf61ae20e8c6e903a145ae0b28102a2bf457c1c7516987520fca8b3c6b90c3608928b2c29b0d71458e2a586b8a2c31174811515f859e1afa8aec319069d44e634c86be8f231e4429143318fc2417408185c101c219e419886ad06a944d61c8838ea1d706540b3802f21ed438e1d483de875f061435c43ad875e0eb433c50d980b6430c86b50cd8d32159c35f50c18f56161a85cc2ab04a61ffa829c109100315340c647ff817200dc14287fa8ffb0efc24b43498d420d0a1a0c3410ce20d221bec45306f91cc615487308ff7017c87147f580be43aa3f6c05121711fae02890cc8fd3065c860426780c6099a3f2c2b722711f8602290528faf065c86c47d580be44d23e9c0450445016e026805a82a301840a8423d80a208f203bc05f00ed09a6031826882a701840a9415580c20552039c05f00e5103e032840e84830144120424580a2091211fc051047d090e0288242823b013c08e4119809e046208dc04f0235045e0278116881b0194206441180ca104203ac05f00e91efe233842a84d7018c13547b38fea1fa23d6c7f50f7d1e363fa878c8ecb1fd43b247518fea1d423b9c7f50f651dae3ff877280271fb4009471b8fda1c6a37ac7ed0de91ba63fd86e88ec31fec3b5474b8ec21d2a39dc7610e751cbe3b0872e8e0f1d8438347ab8f5a1eaa3ccc7ad0f311e3e3d6878e8f0b1eb43c247778f5a1dda3b4c7ad0ed11f2e3f087ca8f831f843e047758fc21dd23b3c7e10ecd1ed63f087b48d97200436547c590021f123ddc8010f751d7e3af87d68f431d7c3d0477b8ebe1dea3cfc79f0fa91e763e9879c8e2f1f4c38b47198ffa1c62331c7eb0cc51b2e3f2866280271b2c00950f7817a013487b515b858e09d285bc051216d435e06b804f21ad428e34990a2a0db01ac836426d80d609b282ec04520b9106603684188123019c048408d80ce023220dc06d083509d6035827484df01ac137427180d609c2139c06b04e512ce33f84b28117019c045408980ce0222047c067011d173e33e85ce897319fc25c44b58cfe12d2258c67f096112de33f84b68d63)) (q (ReplayFast.packedGroup 6 0x4c4602c8df2a61f095c12a8f7ca61b22748fc47a38f121e8a8b1c61722c541e6238930d20f241c2986c0f524494c2e15587eca61319cc33b820aa60f03a406f818aa28706c48a153058a860642981c1f1057208fa980c10902064bfe2a684b0a5fb41141f652fb88ba0fb297cc5eb0fbd4bde05680a303d54bd634d86c0a5d314b48545003a1420922674c19d01ae0472668c04f034a1bc2664c3b90cf1316e158824498b3011c1ee417d82fa486a59ec1a3023920a62a084150ad91ff63438ce90ace1ff44148c6f115f0db45d248299fae309a3fecce923161a1c1b587fd0a92282c1c290028ffb0dac1b2882906ce33a42b390cd23161a0c34387fd17720b3c7eb838918b218e497a47fd86ca33a48c586870ffa30dc1c28cc88ffb1a1c674918b06ca4bb462d86830cb2195c59e87c90f0213f43fe4829915e22044144c5b98820e146684b3da19a188c2b392e9167a3f5c7368c5aa5eb151c1c780b125e707842cc52f1831a46fc977c0dd21514bb62b3850b0b294bae0eb909699d31a146744ceb8f961e5a674cc9d06ce2fa259ed2e923164334167862319d222bc6168639071a02c46758c6f0c1a183c204840304ca332459e854700fe187c22052e9a19a188c8c592eb070a33748d992e919d54bae8668623189e46cc62d92e988061832973d2e725d2238c07a8a48a5d303c407b897aa5cf24a44f880f317a94b963f887b10b694b8e3269086a5c318cc96fc6970d7d4b7623e92bb8d4219e2948c3c3093a1e0c3c387b50e9616e490ac65f062d47061e1918f8b4616d284bc5490b313f5e34d83850d853f1624292170a653e161e085b49e2f3c5c3da85b70cae197c3539097062d3c5e3a387f7062e196c35348a7835a4932451c215062e1d1c3a487b50f0a16dc32e8498913b13dc44ac3c3241522260c6818b007e023242dc7770f6d20de2d192150c19200e2d187af0f8a1832364c6250b4a1832205c61f010e0a82203c0430121096e054823580420fb2118cf951f42182c7d441118ee61f7202ec05d041a2034444884b04ee215c94880a700da019c00e801500d6007c124883723820444187885b04520c1430e88ab05420b4411882350472229c2d3825b080b01646ec425b90b620344018067003a005408a811311321a7433c847d090a2254084889d01ea3954204840b1b8e02d401687f484633c2c12d8e0d02621cac3a2831682233c5c7d08e251fae3f1409a918e80bb203440188891096215c94880a700da019c02e806b003e0a8c30f861d049220dc44888ab1146044410a885a82233e147b78e7f1e0e37fc2038405046a08c40898111016a00b4364522f81de0c5a425d2bb245e212a96dd29311394b663be92d78f1213028b8c06d00ce008400a91710879429634b90a49d0f0a1474352d581de12628a3c239228d4b4e2328642a5a301b403485430a6d4b3e00f8248a59b0c3c33c52cb8a1e1ac295dc36925754af62a392bca593188c36252c78cc64b163c28496a587019c00e801500d204240c752c18c2a1ae295fc54f08813aa675a8ea902d23952700c53d1c01215e42b8354a57b185c7bc52bb86ce211a95cc067002a01ac00f822905454ade033806b05420a7430e9296a5531ed43a3529f80ce01ac178929ea5171adc150488180ce01a4440522f86e6216a7dec5450a1647fa7ddc4511eff18bc3cf86f0907b3dfc108821710793dfe419821310e93de6036806708813dc61098e898b4616da700c06d00d2158429b48818a92077c0c64857a522029c0368067002a01ac00f867b04924a2c79d839d0732077c42b8f7910b620cc7b88223108e3804109887510fa099444086b90a9e150c431886b08123a241428fba910321c4035861b0c2a218c440846705b23ef2700c06b1c013dc61ce806b1ee248ba7bccf3b073a19ec95b854d0d720dcc7b8836710953dc600a801f25523db630e82289cdb10243064e019cda3db41b08f711c02095c7bf4f6d9ef23c0c18d8f6ca56f019c00e801500d601a4084818f0d6e0a841b3837310954ad62048522a56713ec845485790ae2222955c67b08fa411a949c06d00d214fc955528ba5164a4c411528b86d64a2a844c68d21114ac623884e909314abe346811509d203cc260907909314ab62048612a0a71d2c3c34f3b80ce007400a806920a60622736c06700d601a47368f3b04fa3cf2955c47f0a714aa6033806b00d20a74151839d254f1adc0c652a5802a007c1114321821e0c822edc5db0cf14a8e033801500d6007c35c92a1a3820a8a94fc61905414a763da85b4a537029c04e82fea5330a8c94bc015003e08a294ac06d00d212142b7853aa5270d9c40f485786ce215a948c01d014a0492947c88f06da216a358c6930d61191e1688646a51b029c04e82faa5170dd442d4e7d82d639f2944c2c50402092a943d0c3022d4a1615f87dea507010c046528195ba0f045654209840e082433c527f80c60aa4378527d819a0e7417b527b81ae436a93cc41b083e150490e4ff580ca113c374411b8272046a2adc57f0ab53d967fa857f0b0a3d927facff50b063d8a93bc0cb051a023293ac1b302b549ce0669271835a02c2937c54708661ae2936c0cd24d706bc0584fdf9fbe0fdc7f24edd9dbe0fdc76e526988ba0fc2933c1ad05820e6c1c75265a02a1a9a931c48709b60ed433c52618b46) (q (ReplayFast.packedGroup 6 0x4d129f9c7850f6d478634191e10d914fc60d880e302b94fbe3308498a7db0dd41b68a34a7d727e41b88bbaa7d30dd452747cd8f9a1f229f3c7f10d554f963e393e38fb6190a9f0c4690c854ee62d18610946328c49dc4ee39dc6190476f53df9dba371a9eec11521094f6e2448678a7b31a3c8cc507f88e6474c83f8496a7af03dc07a88d6a7ab0dd45174fdf9fbe38a22bfc57f1de54f4e079909ea7a3006c11453cf88b21952369c6d309394f361b28b9e997f0d9c65f53cb85de0a92630d3cb06ce0db463053cb972e0d945d553c9815607aa9e3c58b278b419c35553318786419250fca1f26614f0e0248444a78308842e753bf835202c286fc04f21bd4ef607a80f711c10f8e1f185b6a777434415253899d7e4e224aec1c712b94ee64fa8371176d4ede0e688d0a76b0d541d053b386ce327a9d8cba506d627da9d7c0a1013e09d4011815aa75b1a3c36153ab86ce23529d4d39727470dd41b38a18a72f2e749cac36b13dd4b767b28ff386ce0dd45094f6593d20dac5cb4ef39d7a3bbc2c18ef2943f0dd450f4ebf86da0dd41b38a0e94630db41ba8a308aff13847f9857f0b0a3d9424a8ebe9fe74b747f985811ec127c65cf836b13e14e26974936586e20d944f1533197464bc61b589f4a5d327941b58b92a5bb125477885811d754ac62a492f08bdb133c2f650cf833e433a3fdc0b90ff51cc60318730a55f18549ca527988b249e2950c6b3254148f6063923c8ab7112c2ad437f85660dfa8b8c54722e149ce33f92dca36b0b04939514388e24aba875c13b21d5099e1598266918f080c9cb48c380924e2245bc03526c922ce2a7933090a706ac093485181c6450a427c0e323691f5605a87d48e4306d4974442f8bbe1c82216c42d085e0a22426c45f059202c23ccc45b09964392217c373109a1e64032805f10a2214c30a842f109d21463cc806500be187430c842f11852136463861910a120e623385868f9f0db41b3888c885b0a2421683671151191e36283a30c46191a216c36706e610b430e88488f9b1fcc353442d86ce1e64032805f00c61f3c30987cd0eee1194216482b83be425a3e7c5a311411e663cc861d0c361f3a3ccc7991166187c1b9884e8f9f0dcc426479986e61e6430f88b723ae168c3e487730c2220e23ccc85123ae168c3e487730c2220aa39dc0f52561184610a85b685131cec43f82890f32019402f861d0c3e18423ccc84505b220c239dc06500be185c30a861190f62184439842fa3ae1f343bb83c1085d0a2602f80630c2221fc30c8615108a21ec43991d70f9e1cec14482131061184643d87990f9e1cec9d1861110ed4e8e3cc87c70fb6189432246118f321f243b98611108a187430f887310c24e862d18f848c231844441883100be018c144821327411e6630893a311051846030806500c61e649d486110c464e9442a86870d4e1fc43ac887b0c4a184c43b865f0d2e1b041bc836310b1184603280630c2221ea9d4c7c90fe64ea4353868710a91e66030806510ba21ec9d587c90f9a1f1c3f987990fb61a9c32286590d021a1431188670d7e15bc2a9852910d14eae8eb88730c3a0dbc42253a98f8e1f6c32293a78c464e961c292f4a747019436491d710ee4e862fc8872a73f0afc127539d8426097491387b10e554e6e011801704514e661ef933907b94e5e194824ca72b1adc30b91ff07b14e4e0fc824ca723192c92d86aaa4af0e6492b439384f20e4a62dc1f718b54e3e2b7921ca4c30d9c1b2891ca45301140854f37a4520d941b58a269cfb0f1c9304e759cea39f479b538d8a8a12ca9c5c0cd0b354ba607592e8a7130a2c2e581fb044d4e1e23f85348feb02ec22687f4a70b19e41d693838b5e00a29c0cc0919770d9c65d537f8bc64bea836c20120d946868d0838e93b3038c85d49c193824dfc4e3821513b14dfe108821313e127064d789c1042e26c29bec2f70c320bfa9bdc0cd03c607ac17b82ff26f315249a747218cda199c33990a1057e092a38cc7190e414dde27484ef09ea34c2972c6830b424b943535345a68a1a9a9bac54f03214dce2a584b6a6e305e4045536f8c364db633e900ea6d71dfc3d2858aa41311cc90453698a3e15ea9b3c19102b91c4e18c9234816f02dc3894e7582de059c73a435386320d4a9b2c16f016e01d29b1c54722f94d8633984b6a6bf152c23e84b6a6bb496c321535b8ab21e843805335886e4cd2367c6cf08d94d069a083fca6b31a143545357817e095c15586e921b61b5c001805aa6ab07dc3f650e78562439a38fc2550e3d4d4e38c873ea6a30a14171534f8c321ae29a6c723047d4d2e30c86089b7338e42138db8a693185c304534784aa3e1a9a2c6cb0fdd4d0e3a3872d04b94d063b487f8a67f182430385a70b9d4cf615b913aa6773e4c12a8fb2a673152c8ff53379e2a04d47ab533588721ae2999c6f7022d4cc630f808708894cbe88186aaa4f7067493d532d8a7e1ae2995c47121294ca617883a4a64f04546ec53258c3a1ae2991c0f5093908ee89386d704761ba298cc30526314c8612982551c414c7e7848e09026a3d3a98ec257027e3b1298dcdd7026637127aacf0d026a3d5298cc5a1244e1a2c85f4efd825e376237ec6fd026a04ec75046fd9d6a04c477e411d848a1bf408e53179bbe04bc6e647a38f4641c298ac13502763a92989c5430d71) (ReplayFast.packedGroup 6 0x522c260814b0f16062c3bf92d49e2b1abc78a555b8ad21b12aacc47308f2349213dc62504f5555e2a684b2aaab267427a8d3ea3b7476c2c4555389da141c4c44d2189da3482aa8d07707494e0e34e86790b5b16b49c14a8186e62a02a4bc3bb292d08ae024822aa70b1a749c2554f8a0e13b4485554d84265502a32c5a328c9552e1b9890caa9313b427c8b50a5af4b5c3f7554780b237fa8ecc4ed23b1551616c82608ec31d84370427f8aee1afa13dc27b0fb61ec43e38e8904fe54aaa0ad4152a55405680a86aaaa87031c32082af05c555063529015a02a3a22a45c68d022a522aa9fc63720ee54f6a4c80b09cfb4fcc73e548ba91614923c8c7910f5d516607a9458a8e7085ca39553b81064dd2a9cc6390c0554de03680b0a58f0f0c963547b842a51eaa9ac14b03154c3627b930caa671da43db55318ee61e9aa97c50d23fd2db62a7948687c72db45fa42838a9a525213dc5a30c8a09ec14183e32a5554b60988f12aa57168c30753e3842623ba986c4692619227644e93e2aa530b2484355278b4a1a2c312952584721752a91d08708be4eb2a45d48b098133ae675860caa43009c2474b4586e62d12a8fc4090855512ea258bb2aa3b0dbc1b68b04aa37482c3b18400a88b13dca1c4b5396a62f4259dcb3b288954663479254a91b11e42aa948d2225545e8a783f2aa2b0f1c8889513a7e616ea962c3c725895446232842aaa1f062c0c6950d807e042296cc47125b1476634291d8aa17188c2a994468f9b1a0c3e686c88f2f1e543cb87f30f961a9c32b860eaa1302bc1649504aa0f0b749c85505a36e15ec362550381ce04a23d1c7a30b0d540623480591c7d53fe34b86c0a9fb0b6c16c8ac2a9f70eec99f54f988ce53de16c9390a9eb100c1dd843a930f139427f8986a9e713ac2828974a9e300640118108a11b0efc23184f7211a4442a77c2dd14fd53b6021818ea9d711e42aa9070a9d3102436447d98f761f62a73c457083553961df9064a9c71a1c5c554e18c461afaa6fc0f525655366a6c85cea9b7536c24b54dd833602daa6dc7750f05536635b818b031e032404654d788e64032a68c019004e0f6a920c67d0b4e4902a31c4ff2995477e8ef86a6967f2cfca314b35966a5342a6ac3050d0e0c7aa69c503199d5346580836f1755533ea668c0109ee2f72a66c50309fa2f4aa65c9a509ee260a9bbd4cb09ee140c4c193771a49532ea6684fd2995533668f84f11a61532e2728d46a3f3444c2aa91f8a9931074a63c45708b2511aa62c47920e15156a2a8afea9871694312860ea9831a1c3428b82a97f14142758922a97b11949ae54bb978215545df54b98a3612c2a5bd4b7124e13d45f054b78a0e13b449154b5857a2d9606582fa922f245c2778b649e53045479454b388be40daa58c47d283552be04e80a503d63ceaa56c50909e2261aa55c0a30af5469603491a4a4a3019492854a9815e028c17d54a7931a10244b354a58316063c06481eaa9471024a4d54a188be1b02a4fc0af0af54b0633e92c0a93b0f441d5841aa93715548fc8ffca933076c1d14b6d86e62db297ec5ab0b4e4bf2a4bc46f0961525623e850d0961524e22e83ea8a4f052c293549188e647baa47c61b203952363ca878d20e1522e3c68794a91300fc0444b3b86da2ceaa43c61722d92dae1b98b6a96e30dcc5b85485842e08545405463a8c62eeaa41c69f0b5e19e2a40c217042a2a1aa3fc059029151f62318586a8f7085c53f5479a02a1a92a3bc69d0cf151d61088aeea8e7084c54b54718a7e11fca24c049008a12da5a9c37316a52b7610b8adca3cb18648f25265a4ca463aa22d449161950e61e192c5a3824b143db4d3d88e234f24e6c9cd287129e610b821514f150e6a1c9444939b0db41ba89cca137153c84d5419a8321a92a37c0f5093151b627b83c3092d2cfe1b68b3ea8d701241ef546986e62d9aa33c3c7241551961099016967f0dcc59f546386de2c42a30cbaf06de2c12a2fc36d19c951760648088a8b7151c2ca4add84222b724f4cb0106ee27a2a2cc4ff252150cea1987b6a8af0ddc4f0545586de2ea2a28c4f128a21aa2a29c7bb0fdd51463fb87c10ba5513e2d08683202d5136182868b0d95512e1b98b38a8930dbc5db54478d1e1afa4e6c373139951164e3836f13c9510e34186a6999350f44f443b7876e3322a20c4e709f234faa1fc37715fd50e61b89438a87b0dcc4e84b3586da0dcc59a4b3b86e62ceaa1dc66f0a6950e61bb8afca86f0f6c2e754358082022aa19c785093950c61b688d6a85f2f741ba8a50a85b279c1b88ba894930dd4524542b8d361b0aa14c215136d509e1e39062a84b0ec422a841aa84711cc9a25421a8420dd41b38820a84320741b58858904b0dd4412541f81ee47daa0ec4f10d49506e34c8678a8331fc43c98ffca7db072c0e2899ca7d74fb49f5495d92ba28baa0bc5030a1226728f9c54b07a647caa0ac7c90ee6463aa09c4690b1550461b38c86a81f0db4637c36718dd50360ef92b0a3f31e4c8fc51ef89f247bc355540b86ca2e82a04cb9d06ca2ec2a03c367192531c61b38c70a80b0db4632c36718c9500e5cd8365175d50060a5818ca7ff0c1418b509f81ea427a666c36d19994ff61ac8d7ea7f71a1c35353f9804a006c08451ef8a9e1fc43bf91eea7ef151c8b653f586d627b29a2c5a50d06)))) (q (q (ReplayFast.packedGroup 6 0x5ade70481371ba55ad6127824b066a4282b59c02302055ac601083dcad5f035c08c56adab3a040ab55c1fd2389469e2a291a684df082413756a9808e040a892d12505c15a9e3518608ad4b096402d569f802e5a7ab51cb0f16630d9c59856a1836a056a91ec1b9025542ce15790b324791cce0f982790e655a7e01283dcab47009c01295a2ad3b11341429542ad3708041628248ad3359cc12780e701560492b4bd4a52d2b06ac0c5560981c65822b49c45507620fcab48c42f250a173ab47c453089a161ab46c4530c610c8e027805106455a2e30c829ead1314f42b08534ad0f036c0945685859a093ab41c1b702555a06168864aacff15542c4567d8aa614cab3dc54322d9106622b8418acf319dc33884deaca711941e08643022216d29f2c4230c854d069a086a48f97168c3da87cb2ca616da306d3e50c1959de0248e8eab6b15bcada56758352056ab39d0a1049959c60358067053a20b2b37c5eb204559b646383f32a2e009c19a824ca70f14fc9c3489d88d22272b35c2390bb159a61c28354accf04d47844fd99f4a0c6c7ec447b81a611ec26040d981b2034c24c56658ff24262b31c309063d4b5e96b9358acc31a6c1aa565f86320d52b2ec50322064262b2dc4f921fd496e92d86a6acb319d43368346acaf0c1c36556558f621f1c9139653aa560834131829eaca319d41a541ed883a185c0f6564f841209d291ec2af24790dfe0cf837ea373021c8dc51fd8c3647f29b2c36d26c9487629e921ca43314fc90c531d81b6214a976c54525d908ee028823a86fb0aec1be4fbb80ca3eea3a1c04f0e8510fe12a931c887b10fc35b843c8e4b1c9436e805b000a08fa93dc06124f5593617782e9016158b629e962cac97011c8308104ac931a3c35f82cf2759591e8308c70ac8b1ec42dd56438d2e18ec3605641808e0f6ab1fc16708463da2b1ec56b0b3158ee0f09632a3d718d48f55639882a14cab1bd6330d821b0c1d0839f2c6b0b0c936563387120e1c0585631870e1b0416190fcac5f07841d1562d8ac21662b15cee11c5204c478d5629854a0a8c1748274a79701ec9e5444380ce01b4221562780d201b429c56258242578426f562382420d1aae4d5c32b9120562818509102958860ef91beac3f11cc24d561d86ce2a82b0dc47f090642a29e4c0a1279158660d490a8ac2f06440c680dd002158562d58f76ac272f4c8888becac230a8c15282eb04e9580e1b38c88ac032a542048a8ea7b70d9457d521d8aba48725bac503152d245e48b8b749dfb02b481146fd8dfa37cc77e8dc6a70b11f49c24fbf879e3ee624084b69ef71a749ed4f778c2a5802743cfb91d0e3dda747c06d2c053a2e7458fbf1d1e0a047c04e8b9ef609e41428e8a9ef73a0413e8f7aac1f0d9c631560d86da0d941b78afaac170af413852bb890a4aeab03c0af2c0d58260d88126ac0f028c17b5605836642a28e6c0232399580e1d580289913140c27e8c88ab8b0dccae256018032009ca1b4ca997ee0d9c65455ffabf23af46e781351d4d57f60698118abf70bc415255f9abee378409d8f00abef04bc0988df8abeb0bc414f915b074557ce1b48b06a1d7095487555cbab962c42af8c60b04d157be31191e4abdb0d1c1a181b7024d57ae2a69001096157a623e851aabcf118caf2c3bf0861578e165824aabc3116c1f655df8cfa4c4aaeec36d1739576e90b843aabb302bc1f6555986c223c2822c543091a056482294e70a7141162a195970a6a106c0ac90449a7b05640144d2daab234f469655d782ae14d2ad3caf308c62b52772d5a71dc9575634f95c30cf1574e1b48abeab4b034c0cb90daa61f56946ff930f1edd52b628194acaba32f4c1b38c88ab9f0d1c0738678ab9b3f247c482791f81572e5d382651825572635093da96cf44445b355c38616570aae3c0ad07d9134e26984c90cf157161b38b28ab6b1214acb5573aae634c2ad2d5b52b49570e1868028ab830b34125535780a24d5aadfc1cd2b7b118c2c555bb87520f6aadccfa51f12518e12a8e289a63518ca6585051a6156de0ac8538ab6b09641298e0cab67118c20055b18ca20a7aad7c6a109120c3433c55ad8a9a400401480ff096556aead5836506da2a2aad5d5811519334e669836d299d56a633b8342a9a713e460d4cd3a9a6334c27b8ce4a9a713f4a6955a79e3e04c471854f389ee53caad2cf99261e386aad1c30f075931c6023810897772eec1b68365174d2eee6388bbaab43021c95f559f8a9245b2acec0df01c219e2acdc30d068546e62a791b8ab330d641a155978a8614caacac307060a307aac9c3651749564606e818cab1f118cac6c6af1fb955ee231957a9abf2bcc11c8d5eab1701ec0c6558983ae02c403d92b0ab0f0d9c6605585974a0d945dc558386ce2afaac0c367155d55fe11c8b7aaafb118c5e5557b877e13dc7f855798a921ae2abbc07b05de0a82ab6c48b0835349669284ff2ad9104e81d81ed08264102abac509124155ce27e8509121155c627e850912e955be278850912152d4627e84f116a1349669284f3130555b627289908c27098c2018612aad716542ce856903ad55a61d483eeaacf168c306556586e62a52ab1c1151e35558600a81092349557e02c8e08a917159ca45918aaabb18942e9529181ea4a42a45c5490a1e4b2c2cb81dd24ad4b56238868d022a) (ReplayFast.packedGroup 6 0x35ec6c489d101ea271a6c4c0f101e62c026bdc909119e03dc47f4d718a86575a58fc36d06e60d9c58f48cd8a9e10ea3cdd26112820db448d4779a66e388a36cd25f1dd115662ac8eed084e39722acc4290846396a24ac027040a3ddc1f0446d8d6a19ec33f85990a39053eb93867b05e20d640a74219a21e0d9c10c44618ad246620a7c461051a019cb60867b0cfe0bcc17582f10db21e6cb958d8f0ab235e423681e703d612540b28179035a36646bd8d930a2e0d8425d814e88db18fc6cb80c107f611b46cc455980ce406c0d592f72dea049a236c04d0afa16446cd844b119a1de42ac842108d923366cd81a500c61ba415982b51b26367422e91b48f3706046d346d98db21ad42ce867f2d821184a8682f10cf635f4b95813b1b12233436c86b50b3206d428c856525311b6623096c10cf619fc178950d2e56125428e8d988ab319f433f83f707b23652230c67b05e25c8c33d8d892d8219fc17880c107ee0fec6b884610ab20d64b998d9918e21464b9584d1026235e22acc67b0cfa181489385eb0cf65ca2230c3fb07ee19f433f82770dae1b643cd86e30faa10842318461084a0f646cf8da308aa416c82196e32532147c25d8da5032615626c4c67d0cf61864b96972f2e4a0fdc3288d890c095cce33d97329ae319ec1ac8d70ae4b0bc4b92573386b23652b92c67b2e470d646cb4da7807e042a6c4c6b504ee0a2cb928da1088a36446d382b52e4617aca1286e11b12367c87c81f72be15cc6023810aae5f0bc49fe572d85e20a549fec67b27f94a6633e82f30c3245048a2806725315b0633d82f106b25c9c01280170cfa19fc6cb83f707be3652466cd7b0cfa19fc6be96c102ce4b9c468821511995cae33d83591aed5ca61ac8d86ae4f0bc44d4c67b13515bc602196f0ae4b1ad433e867f07b2012422083ab07bd5c8e2228d73284a1f542128d9ea49f0ad49274a4b91ca292c07a89f2ae435c8cb90508f88e6423c2915723ae4607340e389b6ae472b140e289beae4323dc47981cb11995c7e074815a958f2a3453c8ac6adff0064b7f485f86ca0d9c42f571d88fa51da95cc6192571211e053809d00ce01ac17f82a0903f207c1ba971e903f211c40f4f3586ce208a758c4670b153ab623884e7093139ee30d971c9ce711cc0798498908f0ddc423486390d6207c431887d081239ca73ace751d6139ce036806700d239ec7568f3502de39ca400c06700d22002756c06d00ce01a473d8eacae3f0dcc40c571d8a960f44221517b80ce01ac8bd55618a8600749499560ae37154c7eb4ceb881233ac2915719a56e088ab8bc28104fa3b12b8ac61f20391fee01687fa9ef302a405292930a2214342bd4e158c363de26d7cdaf1c2a36ac13c8db09c2b09f41408dfc9bf712b41ef4daf9b5e37ec1428e14a6874d0c18b5713a42e1102b88c027004a0c3ab87c61922d95c362a692c0a6c3152c1e8936123f95a86012848b23925a842995479a8f2463ab85c4150abe14cab84c61d240d4f0630e83d727815c1e15197058196022ab81c5ab043e47f2b7ec56f227129ee33e8a7aadf3100cab356d59232532e49a80f711a5521633e867b0c1151d694f884aa543034c0d281189acb007c035801500ce4a84425424183e209541204b6f952e2fe41098b0695bb5214a3a8b6e94f70a541124a5195ba19f433f8a5114f52b7633e867f15b9294610a8b5691fb084c5804495892a142409f813d0cf619fc52888fd1a612946b7c8a5091fb19ec47e89a986b235a247ec1df1ac91256b7e867b126219fc4c180f711d6125427094cb0cf624c433e89a911fa085435a86b32e0641ecb6a57038cfa19fc6ca8d7f2e03012411496ff804e0f7ab7ec67f2dfa13f449056fd8cfe13f4b7e553dac9a54f2b7ec36712895bee0ef8596a17f42fc2da56f98cf6140407a80f313f15bde0fd9676addb0084b7656f5a3d64332b79c57723315bc633e867f21c5294633d867f17ba260c0788a50addf294407a89f8addb1ad433e867f0d660054036844107c142ce06390b2add71a7c1a555258d1654928efc5a50c4a477a9f2c62527ca1b22b74c07b05495b9e16887caadcb19fc8d156e38996410ab70c67f06860d1c0db95cf24e6049aac6d58d1fe13fb620490271fd945be00c916eadbf187415256dd88ca192a7e7c3f71f9d5b6e493836712955b662a583d109615726ae48028ac6b117cb1a56d78d3215e436156638472598ab6ad16d06b15b4e05f80c3018e37da9a9c0bf055207cc018827904b20b849a9821883a7160c0e956a58992400a892d6a504b24492996c67f26595b46342855520d15b3e29e854902b95b365958afb042a29dab65c47d23fe12c482bc04720ad1e4623985a3078e16d42048790ad93470427e9478ad8f3ef42a2850b2d7f011c2584f3188f24ad2737d6bf1e6239bab62c0dd01c214d2b61c54d096d5b0635a818aad7f05bc73755a98cde56a2b5ec63d08be1b0a799c2c904e93adeb1986c29cf319842614e719ce205ac0b38e789ce339c40b78f329d63397c75881691d793aae75581691d6d39be73b81671cdd3cc60b58f30ad772bd454f8217150d5ae610882131811496e92d864a96375ae45c4821116355ae610a821315f14b3e96780b0ad4b00c4b5256b7a39a040a6ebcdd7028204d47894dd7ad72375ab33d6b70282599ab5cc1371c41)) (q (ReplayFast.packedGroup 6 0xdf40aa826b01361e742fa84bb01c639240cf84dd09a2398472f855b1cb917d601283ee84d70394071845308a2398472d905f2d25055602a81550d3a1a7c09541559cc6038c724819f06f2103c727805100c20df40688025004609d472881f706c217d4135860b1cb63ddc04d870d02aa147c82086c68beb01841be80d10e6a43bc38686eb02aa114428f90591cb5103e20786da8bdf17bc2fa86788db7008c124437d8db60a9c01182490db61bb473182bb06f91bb636d82a70046452236dce4f05623944153862f804609d22f9c1a71d360cbc72b45f180aa049a102c5f11ada080c1028d952e5117c601383ee8abb0b0c8f580b105fe117c7eb400b83461b6c027833b28e6394436b800b0dd20adc72785f3251110be6b683f71cb20eb41fd8e5f085e17ac6ca83ee822f068c027833b0002000c01881171c9a437494285f31cc6136e22682bb21d1066672b81a70332398472580cd1cae068c723819f1c92038c0cc8e4b00aa0e7409381eb0aba42a21d9c2b52be1046e161863c80ab36a472e833b0236393c05683fb07ee397c72c902321ca1e642e885e3097613447308e631c8e0dfc02a82b92e5a49ec72b81b31c910e4e2688e46867703046d443339cc6396c1d8937e823f0ac4899411b9b52046c0558d6d023e01541d98e631caa0ccc127972f0be25a9208fc11f023606ac72580bd009a06e473081b71cae136c0c9805b0db60cecb4d8e5128e60dfe2258e5c8677103c08d411f823602ac0528d6d006200cc7268e5903f2092c124869f0676047c921411ba18a046a1bed25f1cad046e1c98e631c8e136c0c980ab1b5201541be80bd06fe397c3ef811b20921b7402d803125f239321c9d02b072636a4723813506fe18bc72f439383f2080472884db1c9606a40d68e491cae0d84b9c8e511c9a394c14e827914ed0df672581ad1cae06bc73081a91c9202ac1c9824b049240ac2e883191cc6435c22982bb0dfe1bb43ae879f017e0df21c9ce4b035a395c0d48e4909b60804aac8e5086ff36a426d80bd026a0dfc731902b03f208047268e510062016c36b86df0dee1b3486183931cad430e0c981b32e66492408c437f9b5204d405e819306fe43148618001000600c43a18e4d055e0ad4899ce53222f445c72850c3826a136c86280bd0326430c02d800b250d430e02a804d09b6064c05e90c521b242c472482bb0366395a3efcda909b602ac72f83b3097a39840da81af1c92392c05e92f9218a43640188e4c89b736a402c84da8eb706d436144db832602ac6d485eb0fbe092c944824f1c9a1d6c728831926aa398c03182b51c8e395419684db1cba392cb9180c1035249243a1502b81564522317cda9032607e472680310eb618bc72b81ad036e06cc0dd8e4b1c8e492473080bd097a016c86181188c5f36a40fc875b040239443178e4b03525564724462f840239446d481f90eb6393401880bd00b61b7c3668393872618ba3adce4d04b218beb9c8e5280ab01541d9ce5f24b205040d58e4a80ab0ecc02a8e4a876702b409a8e471caa1abc26890e507d6146c28c83b30a8a12da02ac75b009a06ac0d481ad1c8e392472b80551caa393c815862f01823972317c2bb00c2064c05686f30fca1d7c25d912b0c5d1d6e229837f1cc206e492c437f88a6114473096e31cb50df61be8e5280ab04d47258e55009e01540d68e57057606bc73084530352392403081930156026c379875b0ebe40ac31785d1049e4a2418c837f1ca140ae055863f2056394c86fc6411cb9136e05591331b5202f472b80ad015635b4b9b8e4d04b2394c72a97391cc60aec2f5824b251259b472884bb09b6018c730845321bd5ce605680ab0ca2179431e573781564be2b9ad69b00c63942376c0d700c2064c05586ecae67179425d80272deb11741f9477b856a398c1548e530bca5bd2096c1b702591c063bd8700ae5f09240118128a037033480d47d1a29e0fb2162ce630c82113406385d1054e02bc25d87d11c8e013c0d1972d1c9e0b14728927f0f3e18bab96c1a3009e0c6c08e90e921e61c8c0078244823b002c006811c8fa30f9c3e8572b9eee398ab94ce5f07f636a2b93ce5d0892112c2268e5b1cc2398c1d884dd29255bd60598da91cba033472596f51c9e02841259725804e028c1f657239ada11242258e5b1cc2136cb4956f580c604d40cb82b104aa1fa499e844b089a395c73086bd1cc55b0609a9135824a391a892c2a904f244d489255d7a4be17947ff547380c60acc874535584aa39541998e4ea4870eb492153378372049a94cc3971ca949860d6937a881f0ccc72a4269856a09a4207862aa4bf0cb472a513b80c64d52893ce51221f48d472450f5818e39727bbc44d1cb93c1615580510fda0b8c0f781f704ee09b47284ea99c8e496489d4e9b83263a6c725915501c604ac724819f1cae0e6492b80a1071d3a6e0ca884f1c911f4615d844d07d60fb425d84dd09a217447308e5f034e18bc2ad879d0fa117861b3910e8bb717842ed4e6f8c3a4cfa734c07b032139968f586549a6334c46d2c4fd0a12140c4bc4d9f8a02141c6974d9d963e2e4e1b4836f1725366e7378ea895df51cc5774d95899e131c33c44db89aa136c8504d93827204fc0a08e9a9adf360c6c084291add363e05e90f49b130d9c5904d7b9af60a0413c8e689af7399413e8f0493a3) (q (ReplayFast.packedGroup 6 0x36a404b81991c9e095c87a845d08aa398c72d864100ca09a41f785d103ee3c1472b42698976025c0cc8e4f055643d46d4804d046a115472d80650de61e8412b8e5d08ba398c32082e304ee116c73080af04ce39446b6855b1cbe131c267826e84cf397411a80970332393c1558da904ae43d4026913b24fe17443cf83f71cb20ea490b92fb1cb6398c30586410c5907de11a80970332393c1558da904ae43d407180550fd60c640fb42359cba0dfc73080970332393c15590f51b52095cb93823504ce395c22684491cc6396c036903c846b08d43cc85f0846b0dfc73041138632038c02a81132269067e30a8654833339740cc80af033e36a20ccc1991cb908162f78e54833317ac10240979b52394c04b8e4f0bd60b9a04bce5d1ca601541d98097089a11247318e5b058654da04bc097076612f472882b100c636a472a8e5d0676394c11a804d00aa43a43918c5b0632066473182c30df6215c05841999ca608d425e8e510562397419d8da9009a025c03190e90e46316c18c83b301c601540cc8e5b00da02c41608e5703ef0c6c89a41999ca608d425e8e510562397419d8da9009a025c03186f30ebe182c3184097876612f472881f71caa394c11a8055012e0664160839701621bec17f82f700da398c31f82771cb6182c13443b3897a39440fb82b11b52395472e833b1ca608d402680af088e116c22a845d1cc2396c73183b30bdf17cc0d28e468767182c03186f30de21d7c39b862b076618fc13b82fa897b36a42f782551c9a397425e8e528bdf397419d8e53046a015472a86eb228a17bc223845b08aa11747268e611cb6398c0f8806526060ae485e86f70fd91bae72a8e5d0676394c11a8da9009a015472880630562439c39190bd0dda1bac058844708b61bc473086f78be6334472346eb9ca201b441f86eb1cb51bb67288063067636a402682c30582398c72b819909b51bae2f18e630c1621022f7ce5d1ca636a425ec8c307270fdc72c42359cba08d437d8e63097a393c2e892171cb6114403282b91b52013407180551ada0cec1c982bd228a4df417b845b0516398472686b904aa07c401883fb1cbe17bc87490b10e4608f49bd83190beb5b0472545ef8336392c2c992f687270cec11a86fb1cc612f472785d1242e396c2288065057236a472881f707ee39641d4902307de5784b038e6104ee0ecc1fd87371cbe33441c94235897a393c2e885ef0c7e194417682f11cc6397415c833b00aa3ddc6d4804d046a485c22d8e5b1cc2019494c8e57034e1bcc3af924f2c1639422f7c5d10bde0bec05790230be3396472e83f71b5117be17485d10c0e015411a845b0bde117473145ef8c46511a11ac235016112f62e882e71b510df6850824a866b0abc874432981c617c2102c205225d0b9e9cf8e5d1caa0cd4194842e84cf391c0d18ea88487178c31e4241a4ea39220aac3a926fd046615f925f0491038e0718e47004a35b408c81a5033a3984724845b02a904660718e47048212f47278e550636395c6d482670486174418c837d00aa17bc08c91871ca504660718e470482395418d8e571b52090c2e8837d01a2009487a825705ce11742fa83991c9604d43929049023117d6121837d04ce17446d480e31c8e090418d8e570bde0c6402a838e85cf0df487a8267048617446d48257227639440718e4704820c6c72b83190bea3c1417380610722443a2fad0df1cc50b9e87a8f0505ce00349a687408bdf0b041638e531ca243d412b913a897b17ac12142678486178cb954119a2520462121c02507da090418c80e31c8e0df40688025004602bc051844708b611541288e611cb6397472781a500ca0cec18d8e571caa090c86d83ef24ae36a409a8e4a8487009425d83ee8483038c723837d01a20094133844708b611547308e5b1cba0694032833b21e612ec1f7826708b639840718e47088e069472e833b01a20df422a8e5b00ca43cc25e8e5f09761d0c02786f1217a17446d481351caa392c2f586af1c9e146c28c8c5b048609042c984831ca2095c72684b71186394a133ce5d004a0fac1338e6109965ca2207ce61099609ae1fd8e5e84cf0cec01283ed0ba20fac24484bb01c6391c1be80d11ada069422590f300c204747248e4f01d217ba0cfc3f72cde39620aac0e901d6411a071c0e3015e039c07280251ada411a071c0e31c9200940cf81550342398426e83ea82ab007402a819f016209ac72583250bea398c80d8e530c82113413380b302aa395c2078e4f01c6392403086eb1e0909ae2fa8e631eee038c72481950dd6099c00e8055033e02c4059840f1c9e0df4011826a8dd7067c012912c84d744ec13545f584ce007402a819f016202cc0aa8e57081e393c02880e31c920184073837d004a008c35e8e6103421bb472d844f1fea1bc439e90bd04ea394489d90b70ba20c6431e838f0c7e0e4483b82e71ca5067e0cf8267881e393c0aa8e571b52095c72a91851ca5067e3178e5101c63924073845b08aa1174730853b1cb6398c290860b15d505560aa80e701ca35b42ed802502aa17d40718e4900c20df40cf840f1c9e014437586f10e6e034401182751ca207dc867837704cd1bb620f841b0a8214d2375c6db1cc2113c72d92792de91b6e26e96f482ab05542fac33b1cb909ae13a8e5082ab398c0718e49033e103c727805100c2) (ReplayFast.packedGroup 6 0x12f602393f907bd10be0378d7b1e060a14787427d80de09f4743440fa29e0faa206c3bf25010ee61e192808767292c1d980f301ee24aa1d9c97d01e22f5a1c9c4450a82107c21e437f8d2e1b0a1a9d15f0d850ceeb43911f2dae049219ac3610e650cce22787388653063401f818a864b0114020818e83d3027405281e885cf0994a6142e38aca166a170c61926590b1606e82b783520572158c0c904db00fc045426ba29e0fba134c7731f09099e70d8fc707ee3f0a122c24504ce37c412a8f5084cf09641298dee848b3d2c6f682571e9109062338642847f0ee4813423d8f621d1490a85b68477152ca434235878e16d2102c3d326e5080e32c84988403187c15241f7870a462a0f7ccdb06ca32920d8c0250036040a0d1c1a301e603d44fb41a3949e03c45ed419982c6291c0788bd082c703cc07a89ec82a701b422b926a823f3c6476f81311c4d04760da90a8823358ac08c8ea1027e376208cc1390266371a08bc1b102c5044e178839e81c718742e740b389ce509a04cc54d2971025e33286b8812b2c641b98b8681270da45ce405ba13659dc22040558c3e5682019c2cf24e100ae08386fc801f032c020808d203a43c2005c0c30669001e22580bb084a14840a9870f0e1a1dbc373840d000e01d2002c0c52319000e6988ee08003000418c80330006393a000c005012e033c0198e4f000207dc72380970016395c0078e510ef639340fc8118801f002c72b80331c9e003c0fb8e471b5200147258135012e02cc07180550402024c72490d9005600c4726828b0445002e04b8e5d0066393c00781f71c8e36a40028e4b026a000404c809501660aec08b8e6300b61b5c0059332812749d413690a90a8639a2019ce5503ee391c6d480051c9604d404b80b3006639340188001056e395c1558e53072e003c0718055069e0c6486c8e4924ea4c14854403380020aac08f400f800236a40cc8e4f05560ae415b82b104aa394c7318e571ca2393472a83970ca20a2c17c40058002025c0668e53055a395c1548e51055e398c15595d71c9d00060008e5d089a11241994001801e0004727925f0007025c05091008003003c0fb8e471b52038c0d180011c9a024c36e87171caa000c1c883991c96065c6c787e902ca018412040039b5201540008e4d03e2025c05980a1001e068c04986d721aa08f418c80050006394c8928e51047e07dc7238033246a08ec0ce8e48800b07dc72380011c9a07c40d180930dae435411e8e55001e025c0598da9009a04d40898e4b0dd20e640024093800239340f88da90062068c00781f71c8e025c05980a300b604d472a8e4b064a03341fb8e531cb2024c872902309761744985915d023900060fb8e47012e36a40718001026a392c19283f71cb207bc85e820300c6019472896f71cb5080e6d4809703ee391c09a8e4b064a0fdc72c9259016633443cc8e6083df068c04b81f71c8e36a400081351c960c941fb8e59009207bc0078e55073249641a9823c83df36a41fb8e59012e027407181ef001b0ea4014400580c601840068e511c921c4c11e40018346003c0fb8e47012e02cc6d480031ca6080c1c880010dba1b7c10287170d9a392c170819706ee363a000c1a3012e02cc6d4805b01260004002420587323952101c1a3001e00cc0028093812e07dc72381971c960c940d28e611b520fdc72c83fb0f32397a002c0031ca6068c0fb8e47012e02cc0518da9009a43a485893570e46001425d912b047d00ce0fb8e47012e02cc6d4806300c2024c7288e490e261c9a001c1a3001e07dc7238097016636a40668e4b032e1c9c72a8319072e000c0318061224d000e0fb8e47012e033472581970166028c6d4804d2162000c01990db040639620d1c00f1b52095c12a8e531c9a39541cb81a31cb9080e25d90e48347025c051809d1b52038c6b683f71cb20fec2e580491cbe438c357902321ca0ea41ab95c32709003e0fb8e47012e02cc0518da9009a395c0d1800f1ca6033472e8e4b026a080c727831b0e3e08147264203801e394c11a8da905ce397488282030bd210ba007c2351b52003c12c825704d639340fc8e4e801f025c0598da9009a07dc7238e570346099c874872321ba1ba436b8235014609a472c82451c9e0c6c3f582c50ba2003c59e84bb22d1091611a81f71c8e395c0d18da9009a025c05982670dd21b5c13482451cb109a66d4803304d1099e11a8e5703ee391c04b80a101c6018c0328001001a394472d82671c9a07ecb3b8e5904d609a436b90d5058a42b472742c5863608f2135c097014236a412b82491c9d09a604b80b31b52038c02a83f700b60c942fa4267846a07dc7238e571b5209641338e4f063620d2133d735046b08d40cc8e4e848b025c051966e846b0c640fb8e471cae068c04b80b3014636a40268235267a1c7c12b8e4d1ca63974102c20521d21d0c391800f07ee091472c85d1204508d60fb8e47012e028c6d481351c960c941338da9012e07dc72392591cae02cc071805509761f94b968e490ba2056c854854309963f12102c063222d07de0fb8328812f025c11a845b040a398211ac2351cba36a4133c3f721ca396211ac0971cba36a40fb8e47034a103a0fbce5d1b52134413540979cba36a41c983a904ce39440358e5d012e01540fb83ed249a02c41f58e5705920b120fbce5d046a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b45fe8463077e10ac218849d2222100c0ba8bf32b6a27d2260c83f0c3211ec2608bd9112a301433e901d143d130633f854b157911ee0b68bfd0a0a24b2097c5411c9103ee11c825e807b11c434284f90d52596c3f887ef0ff21dfc3c487ab1d5a418c260847b0b0e00f40cb812f01f6031437a8714966701ec067478b82da2ff4277892c8acb1abc713455f8d5e3d6a25fc247041505b625f855f171a05b451844c388f242520b6c16d182624b425f84c3069a424c96585910a221594015455f89862ccc25d8565153612fc4fa816d1826130c2a9892d228604545ec851121091496346966a897f1e2c59d816d182619ec2a486b9153612fc608878b176e0b74261856717ce15845f984790abe154c30e861f180a2f2423283c10c961f6c3b587930862149403794008f17130c2b5816d18261524496878b0ace15942b0855f2152037484086fc9c9704546fdc6af1e3135ee18490888f1715240ef8329031a05b4609867b0986154c2b385610ad615a434786b917ce2fccb18892d239648cc1d1859d070a13842888b8d25aa2f6232bc5110965159626181b9024e0394073816d1826130c0dc8d7b17b22f9c33d878b0cae1a0434486791816169c60283c30aca4cc23c5c4c303721e2c09584c303724904093802523211e2e26181b9025630145f3816d1826130c0dc8d7b17b211c4087867b0aa61a54496867909d2167c260878b0f62483a6bdc511024e036c073938c82db287c26185530ac22fcc2b38be708f21a1441f86a70fe21e4c292814b02da2f642a285690ad621f4883964d03be0e8c0c6807b2c6505b67258bc9098615845f9856717ce11e4342855309ce1aa43f8877f0f26422c0598525180a05b433e89f50a9237ec35c81df1af5392e261856717ce1a14725867f0cfa2f6460284e70d521fc43bf93309c97151c724c6b90c3e20fa723c61f2dc938ce92e86a69c5b152483d4dfb88e6422c2928df181de54d26d4d04322a5365602c84009af71adc3598b3b1af618745e49467180935ee8188b3a99b706c41ee4aeb8a925bea461d6810749174e2d095248abf077c88344c3897e304446184e1098615142a485470a7a164c5ec89f517922fcc49680f321161dfc3f88aeb08ca2fcc4fa8bd9125a041c0798ef11dda3aec29081c51d5e2edc9f88fd71d4a2e3408a8be7231606cc0af44c399b6230c2618c130a1e2f9ca2386230a222f64270855f0ba62f24a7283bf1adb1e0c3b383fc8abf166466d88c30986304c2888bd9125a59249d684bf182221f4b1d91b525d62edc4fa810701e6157c76c4cdb9186130c609851117b2143c5f394470c464eb4b2484bf182221f42328599179235ec2e9c67b0be2302c3449157180a16841e185d3244616d2261c8c309c212fc6088cdb0b32130c5f3918b219a4bb41678bd908ca2f246ca85f11ada302c3c296649b2b21f46bdd63b25d628c26b6c45910522fcc88883bb078610ec30d8c048987230c66d8599125a1a1425d81bf0d46138425f8c110a3211943528bc90fe21fbc3fc87b10f121c146b68fd7171a04540a1814701de0fdc261846f0cba4dcc2da83d1180935b65db836f161a187cb728a3099b7336c5c68fd7220d336e25f8c111186138466d862326ba401268fd35d0d49336e46184e10d8a433496f8c0b21321fbc3a6892d18b72f9c1bc908906122e8a461c8c30b292d5e27a9562967b13fc7754b19a31600cc8664aeb8a8a2f6429e85472992107460985f108b2302c866909909ce2f9a568c36b174525e63579328897f12fc88348c38a92287a25fca1f097e20aa420c3c7284e15969f985b48abf0b7454d44bf897e159c5758be6897f12fc2b588c2897f25e460988410fde1e242a985650abe2f9c5f9868508f212fa461c8c315a2195443e907716312b4659e8ad109c225e460985530ac2159c3198bf317ce302c23c88410fde1e2484a4b3d92f2304c2a985450a92151c29e858d0b1e2f644fa8bc917e611cc2b38be709ce21043f8877f0f26418c7568ffb2c7e1492568cad11667159c5f34ad190fa16740d7897918261a145688bd90ac247ac5f981dd125a4f4c4fa4b19a2822cea575c979182613d44964ad18a8a19fc55ec8c30d7125e62b38978949717f460245d38b42174a4c3c07f082525e62fd92369187186441f48418ace4d645f3483fa21a2c320ffc1ff0b82471241ac0f709391fb61ec83df008640ea3f5cf5f1e3a04d471647e9a35a14da2b8c5711ae11f7e1088213180d1e8627895708f3b53cc4c3897909e6347a3bdc54b09611dbe25684bc8ebf011c6fd442f885e35ec733475d8b4e51da3a1c0cd03d51cf6b88914e8e735bf40aa92188e6f011c256906102111cd634a9093069a3f5c9d283850bf6448c1a2834106165702393c345068e0b2c1be47259ea63c2c09a8e0c8e47168411a471f8b6e1b0a389c47d23fe12c4387c04707520f72386c36d11fd1bfe1b38b328def1f743d695248de713dc28289088de303d45ab46ed89da5502375c4ed26b11b9e11282290c32448236fcfd11f22094c7d846dd87860f0467a46d786ce2af2366d5d3150d193eac38c148c6304d40cb90f68c5b193c35c462b899a48f22fad6332dae47aa2f9c5e52d0917c634b85690bdf18e435f45b787420e7cb1a86c08ab7056c0b081b50a65103671a84251c650ee61dc840d15a1) (ReplayFast.packedGroup 6 0x581208bd305022d406e09281ab1eb540163798b549ff70f1ca1982349ff313946b690649feb16847c24fc38d3615843614fb98716590a7dbd6d90ce647f27c8cf911f2f141427f8bd29f23249c27b89209eff05840af80252b8d3dde157968f21693d7e282947e9ea31a641d48e6107d93d2e233864a9e9306b4b6b4f1d802a5ac2787c5a52a493a8e0d683528fcb11243f24dc99b9204e47514dbd826e36f2782c0670539042e012801b02153c0e33a8673024203b2778cb7b13f603dc60d4eed8092172c8714335817e0cd20f8c1f303e23e5a0ccc19912ee03dc4924ea19dda3a8448d4eed81e203cc5cb4ed988fa487a757c0c903c5260e4c196ef01e603c45ee4983930623ac07b89309d530bfc14e4ea58cea1c9a512c37514493a867508a1301ea2352750c0f701e2251274dc9a312c2072c4744e678ade509462d4e638ce219ac33b964e94434ec41b38375144139862bb9252825b03940964e5f8ab614e272ece5d17320dac4f54e5d86ea0d9c50a4e5b86ce320a72cc67f22c5340e23484651a050cee06d833a9caf19fcb8e4e53882e5a826c7c1971b1d2e8e0118ba2971b02ac5c646578a8a195a728c28d2969367613b8d9c9c9f14f4b854e4d80ce44f2724c2f12d15349630c95fa9a3f151c9794c5b8a7e47b2158c18105610b160bb82c498271a64b794c1188fa5b1a602c0672dd92ff630c95f4866301141984bf3861a573a5f3c6192c212f66226954297931854a1b4bb78d0a51425d1c01720892e361c39508966704ccafb4b0d8f423492568c5a925f92a6e185948293eb0ea47dc492da6b657f2220d0430881225606491c690fb03249b8487b808a424243cc103020e011c90c483f833a5aba007c295001d1efe2a3859c8f1702e49a841a7834e3dfa2d6c10101fe16b23b2c2cb049d1d6628393c521390e561ca93c6825f04bc8834713aa663fe22dbc7830c46155e368824088f71434389414b8296162a215c6192dc90dee1bd8d7a839f15bc7e2416d8d1a168411c85d68297484c3d4412f88f62f240e7855302962f9c0978c13275a2e8c0b68bfd0aaa2fcc2ab92f0839f24b40b68bfd0856304423385b70b0e1ea436887a70f1a04bc609868f02962f9c1208623274a1b045c69071174611e41b58bf3039e27d22dbc14b0f162f9a0e7c12f1826150c8b6838702da2ff42158c1108ce1a3c33d887d0482192c0e7862305a22c3435f861d0ae658cc03d81db254e064429696ab2c9e0a722abc12f1826150c8b6816d17fa10ac608847b1792119c347814b17ce21f4275883f0c3a30142ab82410c96188c16886bf0ae658cc03d81db019d155e1e0816d17fa119c3ed87e30ed622543d587bf17b2161c201847f2cf911ee0978c130cf62b4459989f4839f10ac608864b05b22a6a097c47b274a2e340a58be70d0a05b45fe84ed085630441c8887910f604bc5e484670d4a1fdc3f787f90da21d343d582410c96161c2c5968f055e030c2a985570dd21b143888c5b17460dac0e7412f88f610ac608816d17fa052c5f384ed0d0a11a43ab96d10aa62fcc09786be88f7052c5f3868502da2ff4276842b1822188c2348d1e86c716cc300412f8cca04ba0a5c47b176e304c3b28e5113ea16dc34e814b17e620fc0b68bfd0c3e021cb72949117b1052e5db8c131ca227d43b2854f10fa1214414856f0a6a2e8c75b86c31fae052c1bc8b8d200a0c243f8875906c6393441f45b78b6e2a6a605c1db074916de5db8c13181642643f7874d0b6e2edc6098c0b21321fe43d586a102da2ff42158fd7274a0e142a996bd0586476a2dbcbb71826302c341887d171a1a6472786c306aa16da5dbce5113ea1d9433d8b338a9e39223b2ce5113ea10ac608816d17fa2f242338e5318262ccca23862304821f743b283fd07760efc5db4b339792394c609816d17fa10ac60884671ca227d443e85530aee161c3d486d10482192c31182d1210e58cc0ed8a9b05b22ccc5864e558d16598a729c16d17fa10ac60884670d561fdc3fc86d10f56161c2a9842b182205b45fe86990d7e188c1204e5182ca287a727c3792cc62e8a726c263247d1cd67eb8385069a424c2668735061a480a5dbc28317b12af631993a492f3440c9ac442b82da2ff441f82f10c3210ac5f3878b12f2229408981bf157a52640ea892d176e16243d387f30f1a4d64609834d2cf62e34a628bf2976f21f42a991eb0d892af641f8979022627d455e8553275a3f5c1aa4abd82da20fc4bc8113114a06fc2158be70f162ff42c487a70fe61e349ac8c13069a2e34496914320e22f6423c82e117e525e650f883f0c320bc443e897917e6150c35c86690cca2af42a99597279e3adc35f93cb2aee2cee0fd8f32957b05b441f86192cf6304c1708bd902ca10ac5f38391007a2ff2525c573233125e62158be70f1605b441f861907222ff42aa8a4b2cfe06fc8f293290d7a2af460985fb12f20d3454d85f318163edc11c8b8c957b05940b68bfd007a5b945ec4a4b88562f9c23c816d17fa15543d3878d070a2e34838892c885720fc30c842b17b25b9450f47158c320bc437395fa885711ec2158c13125a292c41f8619078617ec60585a10b6a1edc3c2849d222203cc5f9967b13e910ae23d842b180a22549f344c1870a0e7a215c47b08561fc484c85f7181510ae23d842b09822f22215c77f0ed6)) (q (ReplayFast.packedGroup 6 0x26da847c0f5211d57ee1df8d1496570d9c1b98b2a95072a0c1b98a98a93f02aca4f55f78ad202c28c8d6f523221afaaaed2892ab90416ace8104abeb01040228190abe30e2c31b92f4a9930f3ca6455ed8ace16628dec56f237957a61b989deabaf2c2c1b48ba0abab0dcc1b38b2caba72f2c097840917e92cc61b98b30a7df1aa43f8877f0e8a4fbc18b55cf86ce2acaad0c0e118e1562e055809f05f51b5e36b8a9cab0f02848e3555daaba092aab8c61d053d2b8e54e837513852b5e5718ad6a993169c1eb94c8aadb14f42b1c5630b3155aeaac81029ceb582473a4ac5958a0db454b5563975a0d945cc555d857e0a7aaadd60f175955663509624aa9350d4150554387ae47c2a9bce291dc204ec7ae55358b5240e29dfc69b071a4efaa99c36506da2e7aa96c99d09f225eaa95c53d0d71548600b808c88af4e1c22b8e5e82af07542a18157111115c624285709cbf11fc29f8e5f01ba14e20dec123037929dea90836706e629daa90ca8b06d229caa85d47b1529542604f90a8a9e70dac1bb8a76a9db19fc33c54e18cfe11fc33c54d5a97a00a2a64c67f20025752690cd211a5d2b5e56b84ed15b553161c580b098db31b409745ad8a9a19cc2d684b2a9873c6409a8e26a15b0a7c85682a0a97b5afc25954b98d6e167276ccc110a160f7476c45018a02248427a8bce8a03139c2808922a96b3f5c22f93a4a96718ec31c80b09ceb036c73a4bf397e657b29c1c4872705524607796c2a907142c76c52e389c238b2887c0870a9e0632841d10f010e4f4a293c54f0a4d19362a28511205e45b4326908325c51ece23c87b2a8ff0a840fe90aca8ef08241395473a29e411a4bcc4ed12f1261e2b48986a8cf146c906426584ca54aaa28c6332df950deb5e86c0a8671ebc3e2952aa85b11f49c154278d6e0a92816c0a12059468636281ad234150960d5812aa803028c05681e2a7e315dc05853e783b607541cc95232c8602c29e9c54d241a12cc241818e9df7599c9b88f4f02723bea9b8d6671bd93a4e39093709d230e6c81e4db9819e58ca6dbd3d31b6e10942118e909b6f3f6c2148e92881b10346dc8423085236da9e9ce951fc6109c7ee5371a6e21b0a9e7c84b2c654f1e2b5863d0d894f16b0290a9277f15ac3615205910201f441585690ad602c4b1996312cc247ea2f7c6990aee17ba0c7d205031d443e2a6920d096612e4241848107ba443c0219204a7631b0ca5986c0a71b0e8c9c2d66907494df6b0296d721514deeb0283a2a6e3316cb02535d896e57a4880535ba4262bac1d185690ad64d561c39588872b0e543255351ab460f72887d10f07b94d3606582fea67b213cb4b5333ae22103a98cc677081d4c2e2b592fd2c5e47aa981c5730d894bf617a92fc8beb304c2fa52fda0ee47acaad52f38a9255aa978c0cb011d4bae08a8f24a5ab1ef4a92529d8f8e1ef24bcc55512f1368e28c8da2a5331584b44956d0a6d4a1e2b0882aa50b0cbcb415281a84a56d27e2cfc50b29484e29e9212a4ff11c4962527b8c3e45b2905c3c724161e943ed88392a1609028fad46723e9488e2809222a4f30d341c293a50ca20e7a93ac2152631261e95e86170ad6450432a898723d549c6b8a8665029e49ae899840b24c307ec163c2751e660b1c3604527810e46e40c784030a4d497e287919ea4bb187c04382a2a4b31b44b738644a4af43441504837881220da605c71f071258dcb268c0aa49f0d9c0974791878e10243c8950b106d49262a992dea48f1a5c96f85f10d860b3c9755235a48e19e2914c0232a41488ea3393e69fb33f643c152158a7e1444909c5610b29483e2b086be9f8b3f1428c5205ac320642901c1a902ee078a6d3c0671b4e00a480091ed87961dea8efc39b24c1476ea5e86a49b6b036c093440d881a36d2829d05327fd47162d2955ca35b151428c51998a7a4b028c6c8390482461e2a994e0a30b13b4b684ecb9e9a3e2c2c18f869d8b37cc71585831c4d37167658dc504aa3b128b4c2d924b5458e6f0831b1c61457e29f9204a2bb54b476d4e9f9baa094c6e94dd7827e04e474f4137848a375c0a081372cce094c6ea51499b5e3a2c09c842ea28b1874b72513d822a3c0289dc6830c4a38ca89ac4ed12f144ce0438200a25b1874acf4fd98b424a7278dcfd91e3544ae2568c70a25315142ca51278c4a190a892c2591c25445e0ed958aa21f011ca76500988fe40224efc9df06ea2c3a886c2c71cc5441e23184691901440e7be86af1f0118ae3159683275944062a684b8a1f708e4a6a50f7871a5b5a2fac5f52c6646da87ad54916b6139c5aa50f389f22c023eac4250fa92dbe56e8b6ea1e301a49df50e98d6a1652859c44d21653f1e7e38e95018e3a327e3c0b901763f1a873c367164509e613c8e7ea11f102484750df8a8a12e286cd001096d1bb634286eca1ab19e4862c48d091600a2571c4e709f22b8a17ec0cd07360bf2861d2292e62173a101c77f040542f621b91c6a1631a0c8ef50ad808208a2512d42d06da289284ec36b06ce27e284cc4ad020d424622c841a909b01ac426508183665c7a838d337069540e6af09038a0bf0dd41b990faa093158496f493f834623a407b892e926f412482f893f09ce24da82fc4e90a02312a824c935187613d46215045ae2e000281ec6c12c6a1b0a08bc117031140ae0c481910a86) (q (ReplayFast.packedGroup 6 0x2ec4169890506e62472169ca250cfa1874abc8bb11022203c4798c6f02ca1a1c35287f90f561fdc368895b08d2192c32182d305be189c2c5906903364322637cbb106f631ba5d8cb1f17622894667c67d276d1b4e34386a301ea1b4c9ff83bb041a4cfa5d8d199199e2ec41bd95930d461a1c35287f90f561fdc396835727aa0b7428e805904be518c13053d5ada22a5a5d8cccf23320dec3518bb906ae2ec428e84691fc9333e1b693d52332289458f86870d4a1a8c3fb87c12b02549c9f6867d06ae55242d3869d0a3a5c547f2940f1dc203d466784631985503e33e93f92b3a590400880e2a7db1a8c1ab851700b238a29eac37b281d4ede30e9578a3332c7c8a28a249d1f0dec4574a25ad4e0dee7478a2506f539ce2858e28944b289435183571ce60db4a1493d506da4edc1b886870d4a1fdc3e08ebf233217dc4f951998b4a549431190cc9d7f1a8c28c93ed13d539ce34386a50fe21dfc75f89e5123a50a45d58e7323322ebaa14c615234d4f5e9eb8f36a5d3079c4f28bb1123a071c9884a2583ce185434386a50fee1f0435183570bee2894083851d1dc23d741d997210b4a08e4a928fa50c464e7c32a4a258d0e1a943fc87ab25d20db472c837111a20dc451295bf13dd4f361b693b786e226c2974cebf25d14d961b693b69d1f0dec74792718a924b02875c10101fe47c2747cb1f06f61a8c1ab970d21d63a3c30a867d0bee0d94960851d24e23e24b0a8be7049a061c1d78fa51c5254dc12a88f0a1d71a8c1bd970d06ae43ac747c51d1d1d43ae30a867d0bee4b0428e92711f1258545f3824d030e0ebc0bf8fa51c523b847ae90eb1e8d3a3e2e58fde80ab22cc747805495830dd44e0437b86f62b049e6836d15810dee1bd93650d0e1a943f887b123823cda9b2c6870d4a1fc472c96ee86f72c7c560837b06da1a1ca14437b86f61a1c35287f10f62463c1dd8ac10f8e11f4a41836d2d862c7c077947926ca512caa693a1123d55363fc8705039a3d7aa25d3a117854d969d08a8e86f72b041bd9364a7ab0dc4468437b95821a1c35287ef0e9a4f541b6956306f650a635287f10f621f1cb63437bad820dec57d954d15154f562158b1e95832b0434386a50fe21ec49ea8e8925d20dd4a144ac1958231a28a6c0592b652b0634386a50fe21ec4a2587c70b463a248c7820d0776184c34385a3158245349d08ba895834e84560544ba8963a2453cca79158e084c57e4b4788d22d1a49fc93f03462602b7bc469224d5bce3128240addf1ec49d08a24ad2b11a468553f18af24fc29ead3d517655506094812b004602ac13a5479aa82168ca3c820d0776184ab03c07b016148ee095923b2d0e5a52a9ac37321694fb65ab812b2d0e06aca9b4cfd975a0dd45144ce193d62794468837b13c528ce4b68cfd29d63412517ca33039a299a4aeca2f27da257467045ed9cc217b2923ce01248d158e29e85629ea3169ca9a49878ac2261a24acf512ad107e60fc849483a703140e955a18ce2581a253c4a72b410bf616082fc9cc31a647304e538a82394a5d1c025174504b619c812caddb060c2558106a2130a9488482a280b701f402d4fed8a3e3fb2b73c45d048539be2fb8e6e84fb0b4413e40058336001224ac0190929001e0d0800683a7066c0e951c58d124712b68c1cd28255b1e2d1918f1d124e84b6483bb041a184c5de56c186ca246a309d25d0c2646e2517ca2f11c6073453153b786e24edc4f7495789fa14244ab48d791ae0dc41b288d491af235c1b58940ad7f13f44a284f519095ac633793189cbf410c21d44579cbe106c056921b08ad581e33b96072d110f8602383e092cb0f0c1e08964ad5f18e4b1b56a58cf20eb42539640ad430f0c61756978106012a3c5c05f0f155a2e03e9374ad03140c28496da9cf3045473c9088ac431584b168ea39d461b0aac8c36906e62e922bbd1b70aee58caaaac1df0a925644b105533aa662e5e5808369172d54ce1b990e698df25841b6892e8a4f0eec29348af915e31bc5dc48af86ca22ba634d53318d20d9c5d95553aaa655520abc09f02ad2d961608b64acff01bc21852478ac2491a180c2950601596e095968303560e82a79c56723160e642cd4c3facb659fc4e34c3b987653cc61f4c3b89f213b461d567f86d2278aa1ec375287959f607b8eacacdf13e42738be0ac6b0dd4b1a89c891d30dd44744a0b86ea282a8f4d18b23d24332b35cbff09f22f6a623c6850d0e311ab33c6730cea19b40769665837206dc36156638af244e2a05d40b176955261b3836d18d53156343868318a954b66518555193153ce2738c44a8831864aa48e48a7b7304c2fa809f03b65542690d4411a414c2e35e930aa56b1c7c23083892c765542624c6831891440623992b4935f53cc4d783731361367e6cf952c9b3b440494193d296272c4c1b4836715f12c4e589837316f52cae5958b9f06d22c2258fcb1f1b3a4f6c57e456383b2158a0d3c453034d598664b84f51295596e1bb963f86d62beab1ac37328ad31263428687189158c6aa4829eac5f5754aeb562b81920a828eec40923b9589672f920cac23187c8d456078ac2581ab07c35523f52cc659895e8984f2e3c1b38c26ac0f420436155e9961e0da45d2542d8cfe50b268fd18b0ace347cb194cd3a2222fd24efc9df2bd20ddc4fb4a8d8d46334a4dbca8d06ea) (ReplayFast.packedGroup 6 0x245e5798916a6070e34a6252359f3626ba543c09f2955266e4cd840912e501c64e28ad500e22a1a316d0770c5a4c0a676d4331d11337e4eb89d5230a274a665cccb19da102466f51ab83fa46aa80cccb31926138c64f4c8dad363c32596d39f0745294e5298c19191a4b5459694f918f9323659794f918fd306660c8cac984b4fc475b435f8f261f1c1af94d68f4b1e943ed918c98334b54657430180820c0247bc61911ed174e72a85d306f2188c8db435f86be40622abc68727f6518c3fb8b290aae2c824b1cc1d1832258ca698c248e431c846464c1b8b4a51e2390cc8f19224b5460d45798af21c8491a550784120b1aa7ac3872c85451e1849146a8f3189420484670c19294e6128c1f18325bcc6114a4794a6291423c8a46a8a751e4b30529d8d924a74a9350678b4a419c72a52d5a7f6514ca934a558b46595496a437b86f6141c52a54d388124782529c47308e2294aa4bc555007951e628384ed128d295627a8a5499c310242aa87b287ff0ffc6704af3aa9e243c27a8b5a95af2b5c5798ae509c62b7aa31c2d91c6551361c4815a9b7336e41d153c79c8a0e8a6a1c0ab015a0e249e349a19a8613d44d05037873240dc361544b8786546aa07c485283506f605893f1071a06f29f6c1151e294f56b24863ca79b0efc4b6538f88ca5a529c1c4590d7d4c5e234846514750d1634d8345266e1b0a98ac511205d3aae9f892529ce339c47558000a3ab4c5498b475ba3121d6a377c6ef045a1b02761c51d1a6257fa6b8c1ad0d85135e24484d70eb742ec361415f82be06cc3ad4cfd8aea35c25e7ccfd18ed29a68228ec2946b4a545e7438b9f864efc2b08c6f0a7a0e2c8ea87e892c7534c60f41c5838a258c0e68a6892c7258c0e28a3484a302bc1285365885e04c46d749a5934a23aa8cdcf631ed20fdc6fc4d3589c2466c4c84d17831e54240464cf7ae0e0a7a672cce51a6a0efc1e18d1699cb0f041e18cf6838b071c0e28ce4934b26940e589629fd30fbcaf096789c633fa4718506ba0d637ca9b0c4eb12754c8630a85cea0ab11a461b4fcfabf634ca697cd2f077e342a678c3c1078633c27e6c47328713ebeaf083ed1c3f4c8426f4e1d926608e44b74e0f9c1e3eba57bcaf71c3a0fe41fd8fcc9c3b387c1fa8e1c95ef3f3c7104aed95da2bda7aad31f04aa3d527f4cfeb07ee3fa234ec69d20a91c4638881d29dcf08e447246d99ef64e0c01445598ab21b64773533b9b82094c6e15321815a431a578c02507bd2b4e578846308d22b4a578caf126231194567530d89621adc2e752e9a0560e8a385cf2d0e163782963c185074525ae96389a308ca25aa964c2c105f54b1e231846912e12646a568990885338dc6dd84291c7d4a667d281391e15383e7078e1107f23eb2707c3fb07ea383a925d6a118694496882924b07453e6e7cd93211c12095c7c04f9b9f3644947ba51f5a67609541fb8f8ea333011c1ef515da332095c8ae51999da204c47864fcf9f9e3f4a7d7ce131f5e0fdc7d9506ba0d63d6a8c3c2131c05391605080ab03c9200e4018e888c173864722860b1c75351e22d90e49323351c28284eb1321351e4d284f31a8d45ee30d91a8a1b348dc9349446a1975a0c91e86c295db2b542048aec8efb1eec3be4d1b88c6346a864c5a3258d42fe033806d087941ae1fb8f56848f091cb70506786f24b24a924ffb82e610c27fcc3c32a264cc27dfd5e3068d3e1e7c38e2704aa3e8a44ec89d230e4c3275fc4651d251bde37b82409d3316847fd4e93877e3fe2747d2172b6939ce8f895c324e5395ea2986a699c333849b04e17930e166269ec4831d2533f663a855518f1338673d83d10a96186c7df844500824364b8180890146107c83544f18a1213c44c44c99a77e1a6c29e8561241e1fa422c841b253200940ad4c6f8d36483a632c7b10f8e463ca7a9566982f44cc92e82bd2c9d2f3e8de938f082e34f2211c42308523a625d8c5032b7a419c8034bab8a263e925bec5cf0ce612d232ec65d093528b623295069453119c1208eb11072192cb4782af0336432a273c4e723e9149e0778526944f01ac03382a2944b0dd45d749e586ce317a4e6cc65175d26de30e95de91ef45ec8a096e90161204663d8c99194654b479846718ce23ccc88686c0901f11e4a26470dacde2f3c2768bd28b6b168c2da94970d951c162d190be87ff0f448af400b8026002a1bdc8e109da23721b0c503124d051e3cd8509028e31b2169c54f2581051e0a382d306da0d945bd42d3828e2df41b38c16828f051c16988d6828f051c74782d306c20dec34386a50fee1b443518357279a0b741b886450c460db48668ebe86f70b4c0a383610d0e1a943f7874d06e20db49768ce086c31a8c1ab81e7279a4d94988414785a6273474782d3144a0dec34386a50ff21c143f7874d0d460ffc0a3861d0d0e1a943f887450d460d5c4db810706c20dd45d580f30da701646e34361944e1b4c4f2414786ae26dc1b080591ce633f408a8145028e37640b3884f1bd10d864f2830500b239cc51481152112376442795411bd2385c1b08a0e87ff1a1c35287f70ece1a8c1ab89b725d20dd4516805908d20ffa1cac5a71cad0b7e0e28a2e85a728945d88c6f05a60b7c1b7c36f0e190b7e33e861d05be541cabc84692db50b7e30e867d0d0e1a943fb86d12af223dc234839485a7)))) (q (q (ReplayFast.packedGroup 6 0x70e0ba86870d4e1fc41ba81c30fee1f043bf867d08a626e451f83732a4e273c51e861d0b4e54ac0718a3907765312229c1750d0e0d9c1b98375105e272a0e1c68702ea070c1ba8053064328dc4178cc8838705d434386a706ea1fdc36887c10ece070c4dc8a3b147e0dcc27c9527139e28f430e85a70b9e0eec3ab93e11ee6154c31185e90d7d070e0ba86870d4e0dd418287ef0e9a0c8c3fc87ab0fee1b449c483910c52205c19084f904823d2c75888391452114c15780c3038654d2314c1750d0e0dd4029938907221a8c1b98629077620bc4eb957310630dcc5d8482f8d4e1fc43b593408c531a1c353837306ea1fe43d587f70da21f049c483910c52169c07184fd2a9e0efc5d846298c5229944ee84f901c619b48c64629aa4e07061b38a1c82eb1a1c35387f70da24e241c8812f28ae53ec0e092d502ea279c4f789f308ce090427c90690c4f188c9244175825e4e241c886870d4e515ca7d81c125aa1a9c02983770d46533c58585a702ea0eec07183bf287d05d63fc87ab0fe21dfc3b5849d02e205d40e49413178507262328430838304bc3fc87ab0fee1b44417883113620c84547837709f209047a58eb10c4e18a40e481c1216953eea2b812f0d0e1a9c3f8877f0ed653ecab189e7077e5532ab1c37706d61a8c99f861d15f553eea2b812f0d0e1a9c3f8877f0ed60eeca7d89e72a9b119427e91db20ca547c31189eb2dfa27b2a7dc3bb0d4e014c1bb87f10efe19f4a7d8aff0c3a13f4a958b7ca9f71a9c1bb87f106d61dac9a08afa96171a9c3f8876b178e4d04585545780a61a1c35387f10ed62ef44f493418c3a3dda505ca0b171d43ee1ba89fe9ff70ddc57c49d593d20dd41b9952b13a93a1648d836b11a127ee1ba836713f5306e4f0836b16f52a2e4d8836b1515275688889d496fb2ef48888bc0906b54ac41a49c7970e2e3c5bf8b8b025e306c5c2481bac6a162ea2b8af88643162c54b417386f20c8207dc89505622df2029c6a3271203ec0298e492d3605cc178881e80a7206cad98053138e140c1ba8a04938f014c40d95b31d0a140c4e34e8580a603ec40d95b30a063a126cac4671b293a1634386a70fe21dac30e8e851eef11946cac6a31b29014e02986ab0fee1d9c07d861d0d464cfc1eb8cf72d360eec40d81731eee3dcc1ba8a409ee711a4200939104b2095c7b94f779036014cad989c786ea28ea029c6ab0fe21dac07d861d27121a8c99f83bb103605ccad983911eee271c35587f90f561fdc3b387f10ed609dc02949c78d46314423289c69eef1a8c07d861d267e0eec40d8173271209dc1c88f7717631aac3fc87ab0fee1d9c3f8876b00a72ec4231947d080210c40cd805300b20dd405b4f77ab6603ec40d861d0d561fc474286870ed63ddc168846524b53dde35189db08ca3a161ba8a66903756cc40d8b7f13c22e1c5d881c71231337e30e86a3171e271e66f9390903756cc0b9938901f61a8c34386a70fe21dac40d89c72b021874351959308ca365692d8cdf85a2276a40dc173271203ec35189c71035272623191849037272434386a70ff21eac3fb86d10ece56cc0b980fb0c3a4e241c886a3267e0eec66f89f713ce207440d93171b2a28a266fc0fb0c3a1a8c99f83bb13921a1c66f8bcb08d24d0266fc0fb13921a1c5bac6a30c3a4cfc1dd86a70fe21dac5d884631ff5276e152806f29f610c24e4d5b3272d271e72482f12d36207e1aa930e82e705cc40f88c386ce26d240fc37502e5162e1ba89be82e756cc07d827727120e4433e8b75152e20bc41889b115122a3c355868708c61fe43d595bd038207240b98a9d1c920b8454a9185152611f434c950682e71aac3fc87ab08c64e447bb91da81f756ccab1817301f6230cad9858b2cc227249c482f50c2a118c40f8375265a17d466f458bab6605cc07d93890b1659520b9c37301f7230c97895b3135e03ec58389c715f22bfc2318bb113b617dc585939f047205cc74240fba8ae56cc46189af0d561fdc39682d113b617dc1bb89f301f6016446749dbabf659ba461d5b32ac659e446189c9aa9a273a461c8c32cf24e244d7963f2cc21aac3f7874d0bee2ec40df8375074627244ed837921f558feb1f89c6acf30dcc61f48c3935e56cc46196792ac659561b989df0d46595423483551fc959e6ab1966eace3140c583566f8d561fdc4ef86d12bbe11a43258f9304b238fa461d5b3135e4e24afd83730b1759844ef84e10d561fe43d587f70da21a8c234858b037e0d544615661ab6659561ba89d6abf7138435587f90f56277caef84690b1653dc4e381c7119d577e5ff8b0717861194a7b55cdac7a4bf27e4cf891c5209647e455b38cfa417c30e9220a0bf417c61f543d8362115a4f4d43d13d156a627e8bdaab27140c5ff55878a12233eac3837506e6233aac3c8ff06ee2342ac0c5031785558e281954faa9e275c1b989eeaa9f0ddc1ba8b06aa9b0ddc1ba8afea81f0c3ca074731ab9a3f047c48fc903e61cc241ad111106a2a524dec9bd222226eaaa0ccf704da028413a551bac52561c13a55098b9e534e30a860695672acc55b94c589fa4442a55c53d0a6924b60d2892ca5af1a1496b547980ce3e6c745967089af1a6cad484d7069541c634d90712855082e1058678a8c70b647c04ea980d6019c04e80a71d5150ce34d80ab071a50da105c20b2001) (ReplayFast.packedGroup 6 0x83c029814701f20c54005861d0d0e1a8c191863f267e1a9c3f8877f0ed618fc1dd86a315660d9c0e48a8e8647187433e86b90dae3494b0a818517f90c86190836706e65714aea8b2f2de62c82190c12f012617a4b7995d6862b014c33e93b701f1083e40f80f994ee002e02980f90016083c18a91450a06571218ac00b00a6083c3e680f9228a1a1c35287f90f561fdc368837316620d9c5908b2914a6155c3138838841f014c0a3800b0f9a1a8c0ef8355074243b416096e5228a0bec30380cb2aaa18a495340ed86ce32c2005c0f900a619f4190861d001655e4b01400b86421f3407c883501c6169c00583670e41002e34386a50fe203e41828321106a038c2cf87e70b4e19f430e882f00a603b4abc84731162002c68492d51a0d002e23b84750d0e0c1435287ef0e9a0c8c3fc87ab0fee1b443f8877f0ed61d1435183150792124c18b820f1d623d2c120883923c6066cb47800a9163354496a8d4e862b127418a83551f0520d607683210c3a03e434386a50fe21dac3e6883506ce3ddc639483580a6051c1dd80ed105e0c8430e93cb0d0e1a943f8877f20c6444441a8cf91a1222c434c92d51a0e53d42f78c24906b1a1c35287f101da0c8430e876b0f9a3dda0b9c6a30c0d03b602981470642187433e80f9105e1a1c35287ef0e9a1fc43bf87cd060a1ae44de83bb01c619cc33a866d0b56169c163962904b60a7c0bf8187106a0ba40768173286d26f61b389b9994e444464848358c3a16ac8f880812c5120be190881f936e014a190c0f90642207c1b383732b8a2c8c27c882e903f1f345984321903e014c0a380f906e6077c2a492e30d0e1a943f8877f0f26442c8738d89064220c61b38b26903f03e41b9881f0f9a014c07c8b31105e4a0487a482f8d0e442c96a86a50fee1fe436887ab1b125714aea86972319207e0299287028d206e5b38b548f9b014cb8680532c2a1f3493881471c9226dc40bcb8d04e91f3633e80530c2a4c4c2fb80f90f9a0c141b983672baa2c9ca118b228f9b03e42c5c373221503e6029867d0b161534992858b01f21a1c3e688172b26560423291692ce1205e07c858b0f9a205c57f8bc3179611a4a7b48178d0e03e42c587cd025e2cc496a86a50ff21eac3fb86d12bbe53e48c6869716151f36029854d028e1a8c0ef835523f643b4160860705f6032caaa818d0c534a1c34b93c48b1704bc07c80530d0e162c66789b7299a1a943f8877f0c521a8c5e58bbd17824b548888bc7077639ba314c6a50fe21dfc3b5861d0d464cfc0ba83bb1b2a334c5ed41c98c3a4cfca6883bb2c5201bc0e4843108c62ffa2c5c12f01f21a1c2c595e925aa575c34b80930bd21a9c23387f70ff2496c36887ab05b243cc8c6458b825e014c0a3868725c61a943f887930efe014c0ef8549250e162c2f4caff06d22e522c5c45306422e5a229cb0506d22e6a190d4d71be2422a07cc0532e1a185402981470cfa585407c8d2503870ebc5fe40f98d46014c93894cf0bee014c93886150cfa4c4c34386a50fe21fdc3f787f90efe1f043a687ab01f2173c2cf866d02ea575ca9286230d821afc1bc85531caa51f45ca417597a62f0c1df961281f31a1c35287f90f561fbc3a687f70f821fc43bf876b025e0eec5be96132bae51f423185532a3e419c5cd409381262c1a029c17500a603e4b0a8453038617dc9c483211375070e1ba81c286430bc4190445380a603e44f441c382ea014c07c961527122a4422989e881f3070c02980f902ea17dcb0a824d27121a8c2c582f106ea207c4d9458b838603e4b1a41c381f205d454480532c2a4e24229858a81f31a1c9c4805302ea585407c81c3299a1a943f8876b187e34940378453151e579c54b445385e217dc190c24d0d46207a0e1c0f902ea070c4f389b10bee27cc343812f09fa1a943f887f70efe1f047878623077e419486689ea838703e434381750c2a19f427e86a50fe21dfc0e18a8f077e20d20e1c17501f2014c27e86870d4a1fc43bf87f70f8204bc2fb81c3178e0efc1d9849c838708e42d285d681f3014c0e1868702ea17dcb0a824d27120e4427e86a50fe21fe43b5877f0f560dd419089b9137e0efc2319323093a56f4a3e843106e603e4a6e432187220c841b9837513ae273c1df883086430bc4987903f1f35070e27e938900a605d434386a50fe20dd43bf85f72c2a093430a867d0d4654ac0e182f1103e26e41df89bc83870dcc4ea83bf139d05d60ba8a0b00a605d40e193e917b5070e343805302ea070c5e595a90d4a0efc3f8877f127e12720e1c17503860dd44fb83050d0e19f435387f113be1dfc30e952b14be11cc3f3859f01c60eec27e849683871a1c0e1837502ea277c5ff8b751795070e343817527120e445378a6713ee270c35384f9060a1fdc3f7837313be1f043a681c314da08e47879345063e188c2388379236e29720e1c9f71482299c2d380e307762ec20bac05302ea070c19085e906ea2dfc09783751ff619f430e952b170a11cc20484530f9a2e2a2f4ca0913c227f4b1a867d0c3a54ac50184730812114c3e68a0688a7169c07183bb09fa536ca8841c382ea014c0e18321a1f62e020e1c1c302ea0dd45c3881b16fe13e435587f10ed6119c66f41c382ea1a8c4fe8a0509f2119c355881b27221fc430e82d10ed6276a0bac17506ea014c0e186870641)) (q (ReplayFast.packedGroup 6 0x18644ee86230c6604bc3e587f70d4e510ca7149dda3ca417a4edc3751185275e0a68ba493ab0854a2795d4860f0c141838aa0939f1b142b4856b20ee1c824e5c3671561271e1b38c7693870f042dd49bd86ce0dd450849a186ea4eaa4c6c00b12c70d9c1ba8a1a91bf142c71648b1934213b4283898c9113002cb53483586aa0e92417c36b13e5207e1b5891a9037279c1b58b94902f0efc8a648158f623dc409747e7a74204ba3e6c00b16550ff6281846307820ff23d9c215161d1c861aa839e8e3333c469744a58d461812165c24f05960e7a123c9d106ee27020f8d711076d00de034806d0a6d002e351800b006e07c439085a701c617dc75484a527820f3cae1869f0b4e0d6412394c8894b07c42d3872101c61874a6884a5221118a61b396be85c726dc9c441f182e6002c31482e3006e1a8c390842b1a6210acb0a82770c2a1a6c18c85b32aba14741ac8e292b723e247d28031058e07c47e0821b0e3242da39fc32725e91cce09087268e4300dc58f462982e649c4171457986ca2ea21c0c4090f65066601f954082c7127488881630332237a171c03727110aa6a0082e281f719cc87596c281f319cc752403780161a8c01b84e101f238b46988815295a153469a91ff01fe178207cc00b296a4e9401b84e10d4618a41548d3101f6046c2d3838105de038c8e380f8870352d49d2811b0b4e3f5c34d928d2b161bbc2bc83c90af6532423e930c81f71a8c0058037070a18a469884e10702187415280fb07450aa6314800b070a00dc27086a3070217dc30a8e49114a349407d82a88c53002c01b867d0d4607dc1c0861d24422c32313c47d079e55642f0c3d7079e39ca2bcd625241a48641d584568703561c01bc00b0cfa1a8c01b8381070a1a6c9d282c30af25c348a296bd05f64a34ac585a70386032c38f83c90aae532423f9247043a02622bcc00b006e4e947eb855305860e0433e86a30bc215e430e82f105de4cfca6890612c8e58a403383af27e24cdc3558ec30ff25b6c4b590c08af3002c1c08037274a0b0c351867d0bc23f5c34d83850c4e5af417d85a703b6032c3148a870af256bc953818918e24cfa314d3a5043a4c149fc94928c4f19449d245e18a92077c0fb85190b39162e2a680170202063a2abc54d073a06340c880ff215114b6266834089835484a0644bf86e6240a249c58b025d11de0ef854911110e0601b800b0702169c82f82ef01c6471c23b80f98c3a0a8c2d380e30d3e19f4b1480f9041111de82f861d0702169c071803705de471c15182e929a209d21c1d59d21850e0601b86a320be0bc430340378cfa00dc2d384770702187415280e30102468cadd438188ee002c01b84930982169c33e86a3097e14b41cf81c3074a0e041c183c903b6212c058855707d2146a296c00b006e124c425852c897f11dc00580370926130435185a70cfa212c29681c3079212fc0ed85570a3611f4ad796c302020c8a2abcd9d020257aa25fc54d0d3e169c33e83a3064e0e0c19684be8a5b169c33e94c903860f22260c54d0d3e169c33e90ed03be220487e832707060cb411684bf84164904b0d8328892711dc351800b006e124c2fb933f097e147453b85eb1f3512fe35b85a70cfa43b40ef90fd064e0e0c920900b2a1e42a429692bb0a322baa249d4d108ee19f400580370d3e124c13985f70d4641841dd86ab0a3a31c43f887f90efe1eac25292e91d1606fc59884bf0b8e4c4a25fd4131035129602195ba8927418487681df21fa0c9c63892e90086467223bc00b006e1a7c2d3867d20be187414f82a501c64adc8e3804308ee0f3cae194e129623f5c9108a8688ef5344a8d4475a87a457a1e4c30b097d0c8e1f3802883871a7c116906d04e609c4a3b8207015e5bac26c9318806f070c35180372e1a181a0e1c00b0386187414f82a5070a4e947eb94b507460b24190c1af239d070e00584c10d46181c00580370d46070ca5a8fd70d360e14af886150cfa4cb41d1903708fa5ad491a8321099a5944a8440bf88fa47fca5e80be864312a496041c3a85200da05fc1b12ad500de3518037017e1874152861d0cfa181cb0a81c2862b1fdc3688321166102fe05f803700161a8c28e86070c2a585413995f1070a3f5c1259499074606bca3c8e648123566c99b8340806f02fc35180370c0e1874048829e8553181c048d61517fa391413a40378d46181c35180bf001614741c8863f2c2a09cc01b93a50122006c9bf421d8ade3f5a01bc1070b663a2c4e880011d923b5476d803703e60aa405c82e50e821cfc38d90ef0bc2087205fc6a3017e49c430340bf8d46534c18a86a30b9e16ac05f829f1e66195430340bf86460c5400585cf0b5609cc08383c9002e024405f8f7f1e050f2618a86a30c0e002c2e786750b5657c41c281f7049641c218ac17324e21854a6883152a360a7a18ac4072c960c54a688273017d0c8e33e952a817f0e443518519017d0c560fb800a817f3a2c4e88edb1b9e3b2476a80bf04b2083e9a983670e6503e625286b880a70e1434d871e8017014c005914501f107263378d3c8017002c02986a3028e072410780f9136e309c18a89c706ce258c61143158c3a19f434b8e6f29a2568cb14808107b5083e0e48053028e19f430a9615262603e440b8e488393014c33e8549264a03e6589800b80a619f407c861d2346) (q (ReplayFast.packedGroup 6 0x58acb184b7b8a8249ea592c6a116492dd633d971496cf155467541f98c2a5a440fc824a81f7550c07d437d849648a41be4ac98ca618024e2cac906e227125aac9c506d62afa47ec21511f92a1603f80ce8f672d543d98a8496ab084c10b8a9c964f542ca3d821316090a162ef96588003000482282851da529ee53d8b268993132419f4b2791da085447f49f5836227d21a2c02306160d120a6c14d17ed2c961869622876f0edc813457ba96a15ec7eb4b238a22424a590c6730cee2fca586c3c317792c2e27f93228e2739f424d44b587821c4c7fa43d3940a56b41e9810109710f768b983dd09692c1e23884e52871288e84e8ba706ea288a57dc6ff16220da45d346ff86e61bfa57cd1cf05411f663ec96f695e7517c60047d98fb24712559cd111a363582545c20919ed29ee10b93e286c314241b04a79870a3f0a537d3f11fad29b627a8bac94cf16cc53c4a6580d6019c150458b8102162a531c06900d6019c95382a294bf0f0c1e08cc29497151cb138e4f0161282e0358f0493f70bf40a349eb87be4664a9d40838a9e020c9e1481baa92502a398ca052b59124e34c8eaa864315ccb1c42fd90361a8c2d989fb06420bf4304808705e23494170840b03f6162c1144363847a085482842fd93f6206c35182fd03be4814415962d0ad6503217ec84b0d4627ac17e83630d323a443904363864227ec40d867f109627ac17e83630a9e45f42d9902886c7282c35587f10f8e1a8c36186c10e3e188c22f903728ce11fc0bb84932df2472217ec81b13d6076c42596331cc2206c4f581db064219fc4fd884b2c6608b42a7917d05fa0e641c396e507221a8c50586ab0fe21ec41b1869702a6292c7e3843d077616ec8c7851b041a3f243984a4b9036153c35181810872146c25c4363864219fc40d89fb0a9e45f4351836282a7054c9c149eb94a6206c19089fb0d4616cc1c3838913d6292c2f79681279e472c355807d0fe24dd43e380ff26fa56d4b7e84030c46559c2494a4b8cfe153c8be85fe93d727ec40d83210cfe282c2a7917d0d561fbc3a6838706f21a8c2d98355074a0bec03e937501fe27ac53b82151636084c47f8afb1af62c0a190c81b13f60c842a7861f012e4a8c9358e910a9e187c043922d031a037452f4321903627ec2a785b3064207540ed92c314c6025c7488e652d4d0c863518321106916162b9863925bd0c862d9822514a6292c40d89fb0a9e1a8c1cb8a630d7235f46bf8b6f064201f4839909b26ea037463843218a9e1ae41cb8387279e0bec6098d970b0a0c82531c9fb0d4616cc9a4487b947e21ea52fd617021200648844a5d8b062dba529c6a32769292e40d89fb0a9e077c525881b0d4620ac2b085690ad6503403e93cf2c1d292e043818d105606d495881df0a9e021c0c6861f0a5e40ea4f5c54d0d5640543f8812f0f6208f42dd80ef0776457c0c749d993b20ba44f54a3f804e4f424fdc9fb0b665a9a4ecc1df11024d6a260d11f13b2062a23bc477098242a24fdc81b0d4616cc0ab89bd252e0bc4390838913f61a5c30249fb8c320bc473292612aed26f611281569037206c4de854b0cfe40c482f49bd937a287c4fd8a3f1fe526f650f89bd1eca28fe34396c8947b0d5408949bd93f6306a40dc81b147a26f2508c3671421206e40d8a3d947a0dd451e836b1452083451f90170b4604ba51fc68716f528f6514820d147e27ec3438a3c947f27843438a29041a28f635387f10f62270a0ccc1992211139e34284e689370f1c24d4a39a38633a2514c1572711287628f905a943726847424a0b95e60dcca5b48e392520dd44714a0994c60dd45fc4a0789fa55d24b6c96d077e25ea338c4b3297a336c2584093ab8a024a2d7c5471c2d081e1038670879316bc1e44a05890247b2501c68d1cf127f634b96ae93e700fc6d341a78576069a02dc54f00b527c62108fec93df0bc4a2049eb91024bca4eac2c123bd273e0b28ea0801f29ec00748898fbe5a8a3e6c35518151bb6376818c84ff1a6413f46ed83220374b02415782ae2222190c5171b31055e1908157070a52d4af886ed114a075447b46ed8642055ca5a93a5070a212ca9f81d50c5b19441d1415786421a8c0ab861905e24a7c9e58721071239920abc32102ae188c31987cd0c5a31245898a770d4e27543fb812f2bae1f04787462d8c66096c3164157939e002c19081570f9a27ac4f7837306ce571459796cd0dd927bea60812f0b462c4c2f4809314ee519457d8b03160a0c2467049eb909618b6351835527b5055e005832102ae0e2442586a30c5a1a5c52589ea8ddb1bb4592462d80160c843e6862d13aa29da316c1570712212c351862d0ae627aeb19907703b620d2316ca772dfa31240978b132bae1a9ca3287f70fde2bec3e0874d20cd0e06a1d86be82af212c3518721214a1b048db86c50cca1a042a98157165629dc4ea812f0b46519457d8af915fe2c0c58283090701055e0ab85430c59273e1908881139e0e149d294b5277e54fa4e7c3210d46273c440930b1055273e44089cf0712077c415856906aa55424f4cd571ac6090468949df8da2258e6558cb9048231ea190c32111111f2e4b189f08643417c69287cb070a3f5ca5a95f1064222923e5c7cb131b276c54547cba0be392413187cb131a08548f2862319da287a4c6c98d0f97002c82f82f113e2) (ReplayFast.packedGroup 6 0x240568e0d253204c476684ad0752466482583ed0b4e56748954009800e002494c8e0c8013064c0038f0b009e3a0c05d87251ea637c46c38e0d02623b344ea8f9d021a078c3a1920302ca060c2c88f410d723e9c06b8008821b361c3928f531c2e3e7c0c980071e1638340988ecd13aa12b4023827123f60432138c1930e4a3d4c0038f0b1b0e37c470b8f9f1c1a04c476689d51f3a013c74180bb03ca05940bb92311e82035c3cc8fa70013112c8678f95057a0a3c13840078e4a3d4c004931d1d9a3a0cb048f4102d606ac09380d11c2e3e7c8d790431f4e001c7d040098e4a3d4c0d58009218e0d22004c00906933b34706813f045713447d24009964a1c947a981931c2e3e7c7418d87008e0ea41a4806900d601b47a08f951f4245ac706802d001208aa1a4c04713aa0d220c9ce0d03260fec7d241939c2e3e7c3928f531b0e064c78586cf83560ea473e84d107de04ac0cec8f30bcd064e0c98e171f3e38343928f5302623b340bb8f41033a12b47418e0d009a3e6402f81551dda3ea47b7930f2d39064e70b8f9f1f32064c320822b82aa3ea20d0c0db2255064e70b8f9f1c1a064c7d29299027e415c76641939c1a01643928f531be245447d3844b1c2e3e7c706804d1f323a0c05d805f02aa3ea415781930afa06845ec878b0d9e09dc7b784210b9608aa0d0c1a1034a3d044288f0a832707940f38193072242ca392c7251c193a769c381068e4b06fc0a08fa502763b3439280db22563a6e7cf83f71f4539f607284d110a539e626784c728e539be0268e0c9be33e8c6f88e559f4a0fec7064df1814639542f18df09cab028c7148e4f1f3e4b7c8114e4f9c2e3e8a714cfa30f3238667cf8e1787ee38326f8ce0d1f460fdc8118f9e9bd31a3ca23917f0d81376e869839e9b7f4314adb8028905320a42b78bf2997b1abc3ce8f9a981f53445c64bf799d207aa59ec08105492cee8998b3b081523d64dd8a9101e223d216fc2df1d352c66272932a9623493442686c08693570c1a44af788d2526a535c54f2e1127e623994448cbb27e465e41fb8b721e1432e41b9949a57c410394b51fae0b1c377834b037207ec45291cf1a4927e61b38c0e92af02f40e848eb8cfa19e2389cfb31fa6095c71f42918b2a1524a2d8291145244a41ea91290b360a4435188eb03c21c4c503836d12ad23ae2cd86b119da117458c471386b23f7a358c02126fd0a462cd90e90d620a421eac5cb07b10a461ea912928b60a442d98ce51b7e08342ca853d0a92260c38940f7941a03dc6214713aa2650bcb0f837514c10f561488dbf041a165429e912928b62fdc5e68bdd14d611cc389812e852336fc2ca853d0a921adca2d859b11d630244fc8bcd06ee2c4410f8a9f0ca2172c2fb83d515ee2df470782570522416c2064a6ba25216542a4898291d716542a48a6b0b2a1524894942f28b616544758549077e0dd452148eb9b7e16542a49129285e0dd447581071306172c59e4a6b86ea29aa6dfd45b225236fc6e48ce507b216542a49129020e260c6e8cee91dd60fec6e54dc9a1d2166c358cced26fe1ac43498025090e137c0d58337024936fe2fb91610b2a1adc525c5cf0b524dfa3b0c4f32129149e2b0861f0a8e19a43328535241e1b0c0d982cf149601fc9d7962d019a0a82199c47326b21fc43bf87931d5a149c83140b5805a02d4199876100e936f618c81150d5e36c6ab483ef004a04a43854d179a2e05825b3c4e909c6249a534c47916cd00069b2800114d136b600c96b29b4f018c8c04c5798ba0bf462b40038a3a000a22fc45f0b3136760ed80b095eb2bd4b5d4b79abea088a57acaf52d7252045884af595ea5ae45bc4d978cfa523a6cac5492c2d11ee2a6847a9b27079c75a43cf88fa143434982832aae0f3c7d74d89875e40926b1c54924bd35861a680529aa3489c12986448c23197c3084d4f89e6557a69ed4af03d1338e2f893bf1f7202c25d9cdab1b62094c6d64b398442087c01448f191e20d9c4774ac7819250d2533c5f7242d28be5338ac71766084459c42df945e071c16f8ce29a6b0124021910895632ac41b38a8e90f74a5c43d4d2f9c4a38ac2908de889ab135482344ed89da5062088c3c125a604442dd4d1ba08655a421d4d13a6660faa684cc2906ce2e4258ecb1d06e62e42683c5a10bad33e68b7924499e310f48a9818b011133b62f1926899d7041c75a4ce1ab3a0042482d22903f90b5667082d5120933a60d681af275910fe09f843f02723a72599d5ff1b2633a4599813d1ba133a66c98dbd1b7d0b5616e82d51229338616c82d512c12b6e27484ef15b504de09b8f9a99bf1644b3a94aa99b73b5470c81311e21334e057913699934e7c2f9865499873b9c4694c499dca372409f81331bb530fe3a180ab1849309eb4d939f05392bc600b8af0984b033417f4c238582421a60dc7652d0a421a5b9cebb1bee04c477f4b4d9dc63b5a5a3c69b01224eb2590d23724d21afa47dc8fb08c611945b948fb968e2d32479c66f164123b6342941c85b723ec47682db11e52ff65c68bb097e74f54a234bd3abc657048434bb18c3a44221eac61d2512092cb4880a12c610f3633e83cd07aa16fcae44bad87362df2399c6a12b861ccc01443d78c3a08841eb933e972f39047da8f6b1faa1f5c7974b8d8c3a16ac10f85ce971719cc9e0900096fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec49485f711de4e7c1aa892b056f08e400342b58ca24e943cd42af855e24842fc8929056e0ad449142b788e2139415b891f258a04ba15bc67b0a8e40c453d8ff8856b248440485ef055e497c68f853d123e04bc2fc89250f2224a2157c927055e17e449442af92421a3c44e82a78bf624ba136c8ff04d70da448d423186de2472115c2dd11dd0356a5480d484271a0c72b85d483730bc430c8385296a3f5c34d95f1114a06bc0dc8af883a32a4c1098b02833b2444494821111f1045e2a38549145103f60eb80d38ac2483c16786c2812f153c6cb80d322da407c221832119fa03f404b81db016253d430040fda03e33f42a78321088641dc84d8e64812f034c2a788b3203e0c848b6938d0a9e110c04b909b01ab0becb19919281a7365c2a786b30c3e185c06a866f0ce619dc377822501a6562ca54928d1d2203f498490d50652045ca9d40fd8cde3a4415f822a81a706749c6819d01fa187c6cb861701aa4a1c112866f08fe12142a781db03aa4b0c28b93771f36074436094b301a507461c296330b0a1d920cec0d5091a11fc2a792c31ac20674a7a858503a2092400c823104da0e8c135807d2c6509b60ed81d5259d09ae08492e8846307440ce858529ea153c06a847f0c3e185c961866f2b163a44115ce4d2396045c9ba41d1833a1614a7a854f01aa11fc30f86170d664a1c96180fd1b2e089433786ef090a19dc339930921aa5a5c0d3958b1d22045c8e541a7997a4c3a0cec0d50d6619bc242867704d505f66f18f3904ae3cf208bc17d0a6210f206ac0d520e601f421e84170a5e045c9bf9446822f3f5c30f8d97022d064e7838dff026a3d3208bcb2b05fa2bea06ac54f2c4e33f419092870c2e58cc058964301fa045c843868f10520b3408d963701aa064c35784b10f39064e3578f9a82cf5bd4b889516822f153c1908cfd2c4e58cc30b80b12c86365c30040fd8c3e29da06acd970a9e0894043861f2372408404b841519fa593493082a081a75a1416683852d7903061d292c9074102ee2bb913880eb11dc82f405f8d060c5435340359b6e2b5411c8c38805f28444f340079c1a3a6c3b683a9000e12ec1f594932ad202ec7a98d87005e39f40ce9424805f116c7d38e0d1f4603047d484470ba2013402f8fa11e16069401a802f1f3219041578fba806b38340608fa900be3e840328f9504620ad4668879f2d1900be7d4845b1f4e3c2c0d28e0d018217441368ecd005e013405d8f5300be3e8403280351f3a0aec0d3863f08ca52a472882770fea3a0a01ac0af07364b84612400784da3b34706804d01763d4c02f8fa100ca001c6f881551f5211447d180c1006a1db43cc84d11f4e3c2c03a80d3034a1be486e925109b6369c37182a7055e3e747ca8f9907360bdc13b828d0faa3a0a01ac0351f4605541d48e0d07d6116c1fd8fa5288e146a01ac83f01aa02ec7a9805f04da3b348d98fbd01fa3a0c81d80350b8e05940b58af1056e3d0207ec26d1f7a03542a380bb1ea6361c021843921c60ebc05d8f532e12517206ac57d1c1a3e8c060805f1f42035422d8fa7022e18fc1fd8fa502ce03f481a870100e9059e7068fa300be3e8400383fb1f4a035422d83a90f16142c62d8192822f3e8c003811701fa11944c7411782aa433207ec00712cd03560aa83a9219a0faa05dce6f01aa3e8c2c180c500be3e84227819b00ca09b47668007017605c40e840bb9c9e3e7c0aa8fa9055e3e6405d8e831c9e3e7c0218d87056a3e5499a927681ab1db47148fa681a301840ca816712ad02ee1368ecd02de00d61368ecd006a034c78580d51e820344037822b10a6045c8dd40358eda10447d180bb04da3b3401a80071c1a017c7d091d10dca1bd486e879901fa3e9c0aa849100ea20fca23851280bf017c208407584da3b3400384bb09a24a84785405f80be1c94706405f9f4e01d422a90430756416c28f8fa3097609b476680071be2112c1158f0b125a11ac2c1846300be3d4c7418179238d0eae82184bb08aa108421a8fa31d0602ec225805f04563c2a02fc05f04da3b340038df101a6069486d95fd054e1be487886e3116e3d4a03ace0d0e4a410c25d826d1d9a00bc0038f410756108421a8fa304563a0c05d8f0b02d61d0c03a43aba42e0eac821905b243a4e1c1ed83d91f4601242fc800b0bee2aca392d6e30e4a3e9241fc411075255a42f883ea8f17108421283db00863a0a136c26d0edb3e94706872587f63e8a136c72504e2361c1368e4f1f3e011c25683a92e62438cb2080df0a8e186c22097130b4e3dea136c2711be21c94136854729121db428584ad1b511db608387258e4a1042115cfa31c1a0fec1154743a38620fa208ce4f1f3d09c67068e9b008e09c46c390e307520f6c21087431e821c94b98802301be036c78584110b4e3decace869126ee2eaa208c3a9000e485c1f783ed2bc245847d084bb015e111c7d3883f0a421be43b6841104ea08c23a1c271008e438c1d483db0c3601a406e91f121861c96138804721c60ea41ed861b1b0e4072138cfa304e23952367d1af2432413a1a4c1af03c909c67d184ad1c31064ea538984800f001c7d140e18a3a15349ae4009820e040c07084b0800f383400383f71f3d001e00387251ea6361c0048ecd026204fc78586cf1f4904362f3956880134cd415840079b0e385c7cf80071e16) (ReplayFast.packedGroup 6 0x23fa136c79b03f224c42fc85cb04da4e4c477892b123208e448f8465025e383c31285a504f61bdc493427b8a22143c4908e93124509b684992391fad09ae477835f1231099e7c8958c84cb470409742359d0a29ac136422ba7e63fd2088c1110a0624a401a892684270444498822b0f3504463cd86a313f6084c49585b3101209ac47f94f5070a3f5ca5a8e85022254f448f81d5036a443a118c2fd0f3508ae2d9867b101208ac49582af11de08c4088891f0a9640c447f82d9046a249c234864b102a1f6a11ac54b0a2210542ce422b8b6608ac2d982310d1e19ec13288ff046a5844493889d124109962d9823104f604ba11ac1112022247a118c2b50457044448f42139262084ca2187f70da21fc43e3812f0b461a0c80b820d06de08c4115913b21624f94168826321c2247a115c92f056a247c51483c708562482109c9310d0604bc2d189fb202e510c10687f10fee1ec43e386d1274a188c109860f04c6246c13288ff1c9223bc6a8892e822324a40888267041a06741158921078208d4497864d1a4a17ec493806f1256118c218885b1fe908d6494811104ce06741158921046a24641e0891b06121a3c210829112461a341b089270a8a14444ec8671025e11bc3824361878252fc3d287b1054f463c0974267822224a4133822b1241099e49483c10b761ebc3dd874d0222246c477823512320c24133892b0522248c34682a712460f042dd87b10d1e04bc3828479124a485449394bf0f490a46210847b1d09099e0b685d3124508ae248822b055e24aa11ac8091ac10446494842112620bf40ab93a5041a089431181b9022224ba115c5a108420f1c11a87af123620241158053069a4b94498422b8b42246434583090d9611c42398923124a4a0474241f99d0a247c11587f70da24b4c31181f8845723b43558923140e4bb41b041f9923e119433e864b04562474097862512561a5c35f93a50aa62464343826d0eae1874abc892683c70854a8a41a5a84a5a0c1d140358cfa1854a958034833f007c00a9718820b3f5c9c440d1997e04ba01ad429083a078c84b810703c61074082859b0bfa142c26884cf01a2425c14894290bee07e490b819f002e4184b82803523ca11dc0d28675222a0d5201ac359164a00d20cfc5fd03c61074082909701a250a4148819f06025c14978800b008647944c1835927bd067e2fe81e3083a166c28584d101a2425c4ee819e834b1bf4467419f86b21bf426d81611b3504160cf80d18bee485ca1485fd083a0a440f1867d0afa19448b08ced0a5e4dfc2cd90970976133c268801b076a121c33c81050892112c1d280070aee03440d2853081a3014437e846b028e099c8358edd06320aac06887d71efe3bda2bbc6fd1c4a386c6e38df31bb20194b6982ab2b49112e1aa8327223906962bb844b0baa06941fb8faa8bab0fdc7e5444b87ee3c820d2c1a51d72112a2bbcf671fa238e47d88f27032e4754225c257100e4d5a224c4491e5614c42258f671fa238e47d88fe32cbe1f5a298ce3d1fee0fdc7f744498892113c5cb965f1fcd14be2fb91312c2a5702292ca7114c21024521446b933626b201ac1470cba00d4003441d8bee159c91b434180420faa0fcc2bf03f10a4630a936c81ef03dc5c841e38c2a19f480785250bfa0d6433e85fd08d6172c96085490a7a15142c98ac70c2a163c14886550bee5a4429280cd2802078c08389d5083a06ac6db81190682051c4b94525a582164c2c782910a922772235c5fd0a4a4464292867d08d62754066852f24e2078c0d786c48a5f14bc0ef86150cfa1ae49b791a70b26045cb2589831dc23b7c1fd8dc68a5f14941cd867d0c2a077c06685cf0cda194481286c68a4b185432a846b8c2a19f423586b88a17166c8d685988a0f163c148865489b750c44684477802e00948e68bc888d7164c2c7829088ab19f43ae445196362a2453a82171551111e57a8d7e833b29ec0ce4435940a535220bc3250dcd10560f081d929ea17c4058441188c641521fed2d90e750eae07980f117010dde5c7823915390d7e1aa82b685ef04bc5d282f717b60ddc5fa84732d4e19f4ac88a21161e365c30e8bcb2ba655e45ff966b0d561fc43c9835f0a463ff4311855322722fa21bbd6a71662187433e931314410c562a0861b240d0bde51082f7180e153433f932516610bde18a8bff05ee2f2c49785070d561fdc3b383fc86df49940974315862a1424497431586de0c545fa8b8f0ffa4bb42b08be9125e1a943fb87ef0f821d343c4837706f2280a1bbc6c506fe188c606852515390dbeac2831514f22fd218ac2f7062a27dc9768be908f20dbc3ca87f30d550dbe5e5812f13ae403218ac8af03be4bb45f482f7179604bc35587f10f263cc42a9909685ef288433f97152bd10ad6497812f056a17f449494870a9615042a38921124a27e449342b592621e6c17b88091fae4e9498582f7056a04bc4938abd125616949d286231fae154c1c295f110122edc4918a6f29322344b2e8377037e229447f42f7856a0bdc49889fb125217dc18a892b123223bc1aa82390596001a18ac2f7028e24c217bc9190c2e17ec495868b056a17f447789290472168415d86230baa04bc3de87b118ca47042a589208577185c32a42b58ca20ad448c82bb0bf6421c49588ef183608e40038397069d0aee15a89191262)) (q (ReplayFast.packedGroup 6 0x5d616a8c01170e4fec3f887f70efe1b4423b95d1299e099c5e1817525a60efc31196fd05cd099e049826708622fe223bc26717f2024c30e96e527510b9eae88be10e1a418a16ac26717f20b9c0498477181e2f0cae8867d170e17e416a8bfb049a119454b87bd253a08e41df877f08123eb48328bed20c216fca078be088ef0b9cae8826717f22e1c0498b7b17da2a5c23985f917f61694312868b228e038a173c09304ce2fe430e82e723522f0a173c09304ce2fe430e932d17da102417342d584ce2fe45c385f905a90b9e1338bf9170e17e45fd929d152d099e5c394090b660bf4600867b04ce2f8423b82e717861a3c0fc90cb022a11941e084f31e5a3c8c357876f023d0b9e173809288ef2f8423b8bc301262dd49cb4477aba2168c5b3884085ab0b5454b4267a8120bf460085a30b6611dc5e1846507823e143db877709160f64133448b9786143439c951f17d911de33d809316f62fb417395d11f223f32224c36501c50e361c69140886329ac9cb441d86d6038a1dad6810d550e3e5fd93a50c463f5c1c2867d01c61a0caf9861d264a06e45ff8e3305a24ea41d19499075e06bc426928a85b72fec0719395289e1a8c16d83bb070222cc2d98b6e870330045e185b310e20e149d28fd72752055c0fc820d044a513c5fd838b24460a5c1c0438ba9320e8c0d794b287035b94ae842dba5ca300216ad52717f5038607081e685970b5416d4203842a16ec954831681fb57445ce894b191203d4355809327461fc43bf820326464fbc1dd820d1166055a071c2cb2ba203f40718cb319121aac3f8877f173a0dd450c809314d631e41df8b0b1295038e07e85fd01fa17e4aee8c67173a32b46588ab901fa227c6b080e286ff3b7c3578eee85974ea42a680fd0cfa4c9404941dd8a1a436207ec94b03ba32cc2848cab01fa2e7435587f10f621dfc165854b157208542dd8f1727460eec077935c83bb03f45ce8cab12960774915436f80b255120eecb9d06de2e7433d81dd0f6e1e1416582e78a9640c2165d5d107862c2a0eece89195d03f607e8cb3173a227c0ee8d6105cd07769d480fd196632ac63c83c1173a307c55c82150b76024c3dc874b27fe252c07780f52ba211ec84186af03b903f663c8b9d19560f04b4086ab0fe21ec41b785ba81c7252c60f85d101c6306465940e381c6174416540e3983e0dcc59482390d16565402c80fd2ba203d427f9343041a038c1bf85a5195d038e1b98b290c3a0eec1df80e318f241bc9d4437fa6461e149d18663136e11cc65040fd8d26143423e80fc8597252c60f8c9703ba13cc6de41dd83ba0b2a1b7c21515710d7e07a905326450d4e2a5970885cf0db463342cf842a1ec491342cb913e548c347837316524ea41b68c0b18cd0776aca894b183e325c08a837921121d543c781dd045b33b4a2341dd983e325c3468553205e138426241ad8472001c0a9d39f059503f6b6c8c79183e2ae433f85f90bfa32b4658823908ca59cc70840d381a615841af80fd020a051a07ec0d301fa0d7c9f540d3a48e034a07ec0d30be21a5c70092152c5a03f408380d30d2e41242f8867b242a380431d8153016206b4b1691cf01fa56840ee8c990bf2394c116861f072645dc152422d83ba034c70086970be258b407e8561193217e429e81530fd25684824863b239e0dfc33d822d044a0f2493785db009643120eec0d306be1a5cb1041ad819a58b20a9cce92ad9034eb168e010ac214f40d682cf03ba05dcb4485370cde034c0a980fc859f14f42b081ad2d8a0d7c1678ea3242619bc66f42cf8ac206b49df921b1d3906b60d68e010d360b9c07e95a11f860b3c1af836f237659d4011835286df14f463796890cd241d41c5435386b23efa173c1ad059e31bc22c82e7242646cc28c42cf8a7a497c86c41ad86de0d4c0d6835f059d0dbe2b0853d219a483c33796930a650d4e1a98e010ac214f436186c50cde199431a86370a665a240eb9675004a45f420d435386de15849d683530bfd0dbe0d6835f06de0b3e167838e86df0d4c2b094470c110d4e1af85610a7a0dbc29b8533035219bc1a9436f8ac20dbc1af83b5070252748af43b5815e46821c0c56106de511c29e8fc486df00d422c863d0a7a5c242b0964906be051c59f435f86be58b41b0c1df20bd0d7e2b0853d2e120d7c9438361070214cc1b780ad08b2056cb1686c50046005c43e839b22b64e6c14e436fa50e0dbc1c0c53d0a4e40c21b7c53d0ac20d7c1b08533083600942b1815a86c319bc246944d0d850d7e2b0853d2d1214dc1c0848b20264242173c57308b2316a164d1fd00150abe15788dc856b0dcc0fc42af86ea07e213dc4bf03f109b61b381f884d7116c9294235a05e0e649d641f9842624a411a81118222084c4944111923e07e449780350bee249c49585fd1262002c341811108c641a42a9879b1fae4e4c13541f9923e07e449885f90d1e09b43cd838521b2207c4688d6325020f3c493892512423e443d283bf241109b648f81f912620abc23285f9125623bc843862304da248c34485d90f7a1eb43bf87dd29ca09043248921124e0b642a2970911fd09b60fc8931210e188ca91891f04da246c2fc918b124e09043ed87c704f50abe2fc892b11de08bc11c89190f36424c1a683851fae0a462968b4684f724ac31f812f0c7a046c17382c92ae2) (q (ReplayFast.packedGroup 6 0x2efc23286f90b8e383a37cd6e52b3e140c7d942e7a1262e0c11c81f90ba219ec2fe8be300b24e74581861905ce384ca5f9579018d1bd60d883ee8ddf4e6c00846eb89e604546d846e386e629d2363d71514ed09461f783f1004e0942341c305040509c61388f8b04aa38aa283c67b269e186499482f10a0d07061ba81c08ccf07e41ba88e4846311e4118464d86ea2962324c375152116d615a890a8a1727d41f54509a36a40f227ad601025d13c61088b5c86f7186417893291bb646a4158421384261e84270837b09e2469c2a2850b2e12173490f90df090601140818e2d163d0dee3519553296e0dcc1ba8917228a0dea109c21311621384097837306ea0db428484f516c2296c4ec8cd68a13244c47389d912bd084e284836d06ca084c27a8b988a131e8428494ad0b6a1a1472e87a1295a14242da868509c22764aad45b5ac2215142d184e10d4e405c3f887ef041a1ec42da8a290622276453682128a1314241b9956e8a131424109463d8b265c220f6c1ed207518ee2b58d712c79183e8f580b10d820b0432a45d98bb24c6c71045d99bae457221fc253087e17640998e9e84a7371499d825904ae3b020bec17d1bce094c6f245d9887e4c6a2eac5e322ea511a161c2c31845174e0bb81068b6f4d1c71345a1847230ca2bbcf4f1bda04fc75945639cc21f42275d19b09d637da293d33919f24802275c3f91ec10ffe35785671b924332175c43722f909ee30c82eb0c6e1952118c4ef0f450546744812e80130f441ff8fb7008a002206bc0d701c602cc0a889471ac60b9446b41518462251406b80e303f205444a68b0712a108c606b80e30166144406b80e303f21e6c50d837313b2240a06bca1b01ae25420e7c473211a0efc27b8553092e16dc35f40d781ae073c4a740d7816609ec4a6823116ea240c06b87b10fb613ac2fd8952846309ec4a680b30462251c4a1847b128a1e4427b920b129251444a9427b8bf202ca118c0b3046217e44a64231816609ec11844eb88d2192c16c88f084f709ec4a985a3016613acb298f850c461edca2387ab0aa651f213dc5fb0165073e0e789470a4e073c4a3827b0fb2254a13dc5fd0165073e0e78949016609ec2b185fd12a508c611889428ac7073c4a4827b0b4a11a4312860d0812365c4a1427b816625342b189430f2211ec4a241cf8ba2150c13d81cf128d158e11880b284f7150c293970904f5149e059867b129a0ad44819715096a250a118cb7504f5035e7b888f08167255405980d704622532199c549233d0c6660990f72be202c2118c1f9101a0dcc3cd89a112060bf49d28385296a5b5ca9e88f10c760854a27894e81af25540fc80d70fe60dcc4d08903228a054464486aa81af07e406b8d971341035e0fc80d702a2038a06bc57d12aa250c06b87dd0f4e02cc34c81f9101a0dcc3cd89a1120645141aa8c8927b646344a940fd85ba3d2a06bc1f901ae254c1b9890303721e6a06bc9550fba02cc0fc80d712860dcc3cd89a112064e940fb91450c46090407e40d79b2e286a059c1f90166253406b815186e62684667890281af255407180b3129a251c0fc86eb01ae25141ba88d50fe21dfc6cb94e51285035e059894d03f20dcc4d09145120502ce4aa894703f202cc11880e328a6146c06b82fd06da250206bc9470dd61fc405980d71292483407785270479035e18c855523b225e423c92d7032a435c06b86f90e120dd40a842318d0a07e411886a706e6240c50d87f10f26034c4a48e4712862544798971b0f3502ce4a38685128a5afc23886a90fe21dfcb3e80b311aa250c1b98903010e187c19991ef1292034c0714009801212e2298c5310ac319ec808453186ce240a283c5930a0d0d2e8ad834a8a5f0db49eb452d86ea236a293c21511e1142e7db800a8a07141427f95d089db23d407980f51361136e97383c10786259451b80f11779135e98788f0899f38fc796813106fd131602381b1020631642df959c897f0f0462c8ff0892319a4b5842e585ca4b2a246c68509d9122e9c98c2687a715341e940f98cda03e223bc6852d9110c628295be8643150419043c585ee3052117c22f23e90ef62828816876b19dc26b40f98cce03e21c7c54114690e06288859c866f1524287907a85cb143ca7942db869a428a16ac0d9018d08ce6af8c5281b30d9c07140c7812650240ba8bff04ce300454b8013170e0bf41aa8bf90bee2fec11c82d48027099c60094090702004c16d8bf8802705d45ff9409012657bc049940902ea2ffc8f28093281205d45ff826718021864b8480130016349421b8a4a8027024ca04817517fe099c4938a9718020e04284805917f61a0c35287f70e5a1fc43e3877f0cfa0bc41c8827710da21bc10685cb2262098412e823704660e3cae8851d0e263f7c71b80c725f60cdc1e283bd05ca1c2c3a080d900250e3e1c08bfb012605d45ff82e122f62fb45e1812f071716947364381a81205d455e8bfe85cf4e4c7ff8e4885ab044c3b2800684cf05d45ff80932812186443885fb17f62a5c6b08b870bfa2fe4178812f2bde29520bac12f10e250240ba82d504ce2fe40ba809328121a8c1c0861f274a07e428486230d5649643fb426782ea502413385f9180221c41da8fd7274a0e143fb86230da24ea432282d10715099e0ba940910e2099c16acd611801099e0ba838f2811) (ReplayFast.packedGroup 6 0x19cc0e880b9205e3cec23d84eb2a1a0cda275c3970bde36e219bcb330e0107462f19086817319cc817867b0bba07441d185eb017107462bb90ba8173424c42785dd0ce61a4c2fc847b017219ec19b85772312136427581d110f6459c0c444eb87b208549c78e0f09d609547208e351c7e160438c41d187b21b744b581d08dbb140caaf46838bba16d2339d02f2126215c9f3460b9c16381c3208dfc8b6b45542bbc0e51ef510fe21f8f9a87f30894599896b033a07467038f8d07f23e4a05cce2d0bf20744380867b00b202e42bb9715044a2ddc1088e0883a317e423d83d90b6a07444b8957b130107462fc847b0a0a182c6998cf508c60742305c50507b255ec2b88d148b6b268c6ad95d10a0615c610a9290890f00e404684112126121c30183cf0ae226ac69b8d19077e2c2c3c183730ece1d0c1de912d1ab915c601c808d2126180c1e784871c5a15c484986930c060f3c24387410b6a182c679846300b20b5a305c4fb2a0116f62348e3e8b6b25f44b781cf132915c6686899f08ca01642818e3e890f365c3014411a126104460681f90c0601641e78bd709fe365c5e38465077e10043b1876b0efe54448888497093a100c5f8846f01de15c42a1853902b20494267441183f217e42088c0700b2121c23d83d917b61b7427f8e36890f301c0fc867b0aee13fc282848717b515deb8a82250f663822208c5f903f2104402c85771c5a38fc23482668aef07e427f850517aa121e46f80c68823121c2088e2d09e317e423d8f9108ca0742208c5f9090e11ec1ec81f90822016427f83c31c6d121e71685f903f219ec13384871f225c54112805908d23824a2588fc890f04bc34981f9050611f42f18505212640bc33d885707a6153c8b6820908660164305441188f62ef20e8c5f908420f0423d83d91fe102360468e2d03c6187c30d82250b6a016404985051c1210440e88be28823085427841e38a9e45b205cc50501b102367168039011a17e433d841126265b943ce83d903c6016405c87191c6d078e0fc8967131226140f189748823424c35b923b0822105e38081f88823016405c8d45018e34fc67d83c108ca38fc6ef81330d06311205cc5051c7e11a42318d00811b352c4c58cff1a82016423282d6807340bc849867b0ba202e401c86ad0c0629ac4db861d011a5b94abc8059181e09343aa408d8072023405c85d1212619ec535861d2dca55e43ce8c0f049a38fc70982390822311201cce2d017217443018d97011a00e439c805906e62d8c5a1846516b60b5e2828e3e811b02e401c85d121261a4c30183cf0eae1bcc10882d71b2e02349fc8fae811b17443498603212619ec0468571262616f44758ba3024a5c447f4408d9c5a19ec84985d10d2659cc30183cf011a121c8179093109e06243aa8417074642ec8e682530aee04f47cd4417ab16032c20b408da05e19ec84985d10d2659cc30183cf073a07540ed87550ce6049400b91cd011a094c7cd9477027e36ba339c693212619ec243cf5109be19e4b8895e085af02e43ab86f32126174481786930c060f3c3398489090a365c82c84d9090e0e641ce81df2c321d7416b824d27260064a6894d885af1d5462485d905ae01642818deb1c2638fc71d87e51bc11d762e886930cf63384084950d0032093413991490ea9121e2e884872b8e1a4c3018d97090a122433b867321260f3c33d875d19c25a94a8685cf21524a9a3aed0930ba21d9426c86930c06365c24283cf1c5a1d723b2c76516591d7659987548eaf1d5c174902f072e1a4c2e894368eaf17443018a6b21260f3c60792b70eae1874243848916722cf401447578ba21a4c30189b72e12424c1e78a6b181e093489687550cf61d5c26f875d03aa06dc1d1475d8c3a431c09280e50cf217041528f9b04a6061409e82448eaf4adc2e886930c065c245359093079e303c22d861d058e55dc9459633258d1d563aa8239127a24d44998939039e24ea3aac5d1092a383a379d0930ba2180c1e78755122a2424480823905ca243c23486f31b2e241c7d9957b29a209323aad0930ba2180c1e780590e861d5417290048eab424c30183cf16b2365c5a084651c7d1d0e02c860309fe365c71688fb1c7d1d0641492808e730dcc48540b98ba202e434982e70e5b57849bf86be8e030d9c06b4417909e431c092952103110dde9bf91e485cf1a4c849867b0e7902e605c801b21261744013824d00422db491b83f124d255a457580a32bd6479470785fd0f3a02341128239045e10a461840b98ba20fba01cc37716da07e417383771c5a17f42e88701212611ec7c8870500724fe405c88a5044a105cae390c6882f3d549b88e1304722c6a0bdc0db2072567205cd02f073a060c0bb8181082e3e6a01cd02f03f21744173870106ee17f423d8e2d1f221c141ec8165212619ec396839d03aa3e6c9cd8225024a09dc30c970f0bb245746f083af02f6384c71b8dbb1bd608e401c80b9147201ca396c1f90ba2424c1d188a516660bd44278189011a1c9600b801b0e13571c0924705a05e0e641cb8f9b2736004485d8b3286ef174417387012126180ca4582670d2617446cb83cf1d1e3e4438483770e0a2f2a384c4691f6608e45bf8b85039e2e02382c4631f651c0684986f9849a093c01395d885cf424c2e88c1b05ce424c5c182390ba22fa40fc86031b2e)))) (q (q (ReplayFast.packedGroup 6 0xf640be8dd11f9e1c642ee84dd271e16d42bf8dcd00b225ea0bec67b09ba1a0c2cd416f8d2217e4849902f067640bcb65854b21264804b4f875a827b17e4849867b01de4b9c99c920108fa45bcb4f830f0bcd02e600082450bf200e415a80b904c20b3c09e83c30a5a03c41b38a12827b00e40008245059e05f42fc83e7056a02e4130816f28d60d9c71b8df5027a035a0bec5f9212640bc1f382b501720984099816f28d64e6c10a839922aa05f4b228e2f1bba1cac18d825c82fb17e415a80b904c20f0c96e416fa05e08541b989d11c1205bc1ce81a507b20f7c021820082df274410a8ded027a05f42dd8e030f6e0f641ef80430f0a36ac0b782ae859f00e40008245056a17e405c8261020e0f9c10a8dc128d60b9a130c215059e03bc3f0823d0bc61cac13082d10c150b3e23e83e724020f741dd80490b76381c3dc85e30e5e382c320826081730ad410a869107ce17e42fd867b059e11f405c80ef267248049068fbd07ba010c0248dab1c12381c82d896b1c0a03c42828425147502e610a83e7047a1c0c18f8ed9063a0f0452089710172343a18fc47d2672152ca5e85dd2d590c7618e87e1098a380a18ec5271b810b3e474821506ea516452742b580b2286a157c8db0a622dec47084f702c5091601c8e5c834b380c0bec3f51c0d05ee599839d087d023609481a5002e5c12044d57f1741000601c9093011a05ec0778001011209140be85cb0092089438a8602848b02240778041048a172c51f9398848b0004077909302fb48041d981330472383a099d6d5075627fc07a89e081131a4c817808902660e5c17882e9286d04ce09980ef0d26424c0be82452a5e480485e809f024a04de0728136848b05f400081331f36022484983b3048a5b5427f83ab13fd09160878693205e424c33d82390d1609141d1837921760c7424480e50ea619e43e0859f0bad091606491552066005c1e9808b05264fda0bec0890d2604cc00080ef21260fe421f83b303f2532c11c83050d1605f43de87c3059e1b54973831f0c3a3d44b8483790b9e0e8c21b889482fb1a4c07783f90766424c000843f03f2532c3458305047205f41d18379063e1d3c16792e70bfa24fca93897e82fb1a4c09980ef07f20ecc04480c902fa180c30e8f51066e5c220bec5fd1a0e4b9a044c133000203bc84980891f36101c4e8817d056a0abc1224407a4024ce420342af855e274215ad45d002e4552157c13d056902268179093073a032c044872501de09ce59988ce8267417c0998d250c06187413996290c06424c0118b8d1dfa0492139d02f01de0e74137cb33143504ce09996df1a4a180a099c00101de04cc21f88ce82fb10fc15a41338cf6424c349813302fa008c139417d824a02ac26c826e826700048179093026610440be82af01de1a4c7cd813713a236bc1b3813f03f104de2448025002e04dc900417d909e035c7cd813f02fa36bc8a58bb288230394b888708826703bc34983f913a23a2c217813305690fe623e90a724010006077902f21263ffc463824d2726093c9cf80190046009c05080ab015e0f4c092848b25562744000841682f700e4849817b1ffe09349c9824f273e006405083d30916417a1e9c08921c2022a1bbcb33082d0cde85e85ce855f455485d83a282f702343498039212605ec12fc1b1020e0fb4af0847d1c3d05ee01c808d092a05ec349909324020abc26c84dd06ee0cdc12f4377a1260f4c42792170a7619ec1fc8023004a03941bb86790c0617045d843f9a05e424c8aa90bb114a180cb84843d0b3615421e9c67b07a60494056873d07d90f4e33d8023004a473407283ed04a619e4a5485fd0b610cde849902f066e137424a92010b3601642818dce866f0e740d591550192094c0f280172736473404585472e110abe24a817b205e0abc599839d0bb2095c173cdcf1b960fd46e642af807205ec849825f83f20dd466142038ab210f470e417b811a1a4c01c867b1c1e0ea4101817b2d51080e6e18ed107f63b3a046c039011a0aba09bd4ed0b7e0f72046c08d0072424c02c8137040608e484982511c2604f40998def284a3752101cb8301e2280209bc08d007240bc84981370dea016433d8dcf0a0a1ab462282391b86093cb4c8e45166504de0469093026e2e0c11c80590406306c6e1420380b2424c0468b83047200e41018b03273a2f8c01a8be905b2097c39487bb2a4e04ba101c1070a8a5c24b878602826f0164046803921260dd45008239060a4d0c10a821114ae274c30e8137234e041a09bcdcf09fe469c52240b9838e3d7a046cbe50c9a00e601c808d0bf602e45f2898b16da01641b98b5f085604da0fdc215078e0c5c3a387490f6a07ea09bccff13162f9469180f509fe0efc6e796471c6d02e604680390bf60b9c1bb962e811b00e40468411090e02e41018b75205e0e642fc854f072e130411285eb026e1c02101d093205e215c9f385f901722dd481782252126215c2a7867b0746562ca5483f9024a0f4c00c8203050604249ba8e511c9a4c2419b420387ce17e44f5847d285a0c0c19b83bb21c64ce4077820316550cde980833687a7562c33d854f07f20f4ca87830f0d3a121485443f989124c1c2f340b98ce602e427581d1002e008c8178f3b0d2619ec2ee85f908f60f641cb915b0db256749838e2d07f21adc85644eb8bf2) (ReplayFast.packedGroup 6 0x40aa854f097648ec0468161044a03d4ae884ef1e1257e45b68115073a2c54a318c4082c3084410a86f10339023611284bb011a1e747644155817a041c6cb81550a9e000425d90932d0e00c43ce84bd24f6058406f819c82c338247c783f71f2505560838011239a29ac9cd41379df6037e9ee8b1a817b04dc06f80bc8287000425d813da09a0faa06fd02f1b5a000425d909310ae037c24184a713e60436821843c81bf152c00084bb0ef610d406f867b021902f690681370a9612cc241816109720f4493d8225000212ec8499503006245b421c813d017a2c6c7648f091c123cfc740813102d6234a09ed3dd0e0104de000813709e61c0209bc1372126152c00084bb2476365c0189611044a04f49ee819c827b3c2408a8700826f424cb088b12817b13cc9b0408d842a2caa039c1151eaa3782018c00111e213cc039803111e2000425d9093017a04f404696870362584409b902706ea2a2427a8f28811b02f40398031000212ec84981432a0645cc046414380e6483409e80bd006223c4000816f022a2ccc75380f12c222a540a1816b1cd622543854143822a3be4a4681a904ce402432b413d806226ba09bc0310362115c03940bd8062230c4d84073806240bc47880010976424c08384ed00e62b6c05e89b3136226fc4dd811520f23a9c2a980c3a50a4eb205ec073000223c456d803109da041c849837511e212ec54480c7022a071c75394251d7901ce478803109da041c00084bb212602f40398137151226c408a91431d4e154c094812b284a030a09bc03113b5023600084bb212604a4a12808d1ce9030e73a8597002e027c2a3808a817b23c4018800109d201ce32489ba806323c400084f311e2000425d9093018617e4018854d25821b5c6d8811515562ab43ec8aa703be0e02018c0c30bf223c4000909300622a2408a84bb1b6100c6ae7800111e204dc84980c30bf20e440398307006101ce344868d155500c607a873b0f0e1d2c18b878506ce11c42d981650cc607d40188115154100c61b980f50e761e1c3a583170e0e1e0c3ba83fd0286051405e803104361c7438d87170dca074c03995e4826f030c2fc813711e2000425d90930dd62a8a061c1371562030c84980010bf605bc47884bb0dd5030e81780010976424c0619285247a4eb2061c17d027a0594817909307223c040d283971e26030c0f981791e1208046f081550526083c78841798722424c817817d072e3c4c13b8165215e3c346f0815505560a6c0bc42019cd63c4c10690b9191a0a720f9c17d03e61b5a0d2c17d0dae06940f9c2251e1238b4796846716dd06960be88f1027a0e8c1008f09034a09dc7808f1f02ca378405e815505320a3c7358f1100e60acc0f986e50dc21c6c87c821882ab04f44788b3302fa04dcb7293f907c20552100d39b052e2cccb728010834b3784018802d1e120a54735417d800223c408a816e821f04540878451263d05be849817c827b40bc09b88f1000212ec849867b07220e641ce942503b604f40b7811502fb5874544416f84ee059478f8f13055a05bc7848de122ca05e63fd8e6a82df0ab40b288f10ffe39ac0c08179075e0a4c6f08ef9066a336a09ec4bb284a05944788225027a3c2478f8f13055a1ffc735818503024a0c25c815587723c9209ec1150dc62a2205cd1eb210d0006000803915260d9c55a4039800200e44ed80b9007238b406c40b98072000484980b9027a05542fc83cf2b9d0556478850508f60f641dc8acb08c6563209ec001026f19ec36340b9800200e433d86c7139623c42828463077e35b49914039800200e405c8a8f026e099c09e85fd08f62a441ec957a827b424c3498039151e04dc13386d7027a1d0454a8603039e0f3c548413d8dae2a3c2fc84f1153104de71680388173000433d86c700731a4c47890930cf600e40d8810704be17ec2fc86d7153205bc13384690a0a26bcb0884bf151d00e681789b111e2424c01c80b9152213b427f837f02aa0ea47768ef51d9204dc09e8ae30bf617f48f292af0caa578490b8a730fda0e747798aee827b40bc2348641018e3b6c1ce87be826f2a3c1ec84650bfa2b8a05cc69326723ef4547826708c6071c28284cf1ed204dc8aa403991e2480454884ed09fe373c77583f71ddd000601c8001048a02e42ee813d02fa3ef412e9093026607e402c85eb040217e47098705034a458a100c20103f109760fc8059027a05f47de8dcf040313fc7b241a5a12619ec2da85772312166a0bec13d03f217e4133817d0bc617ac28285270e0a46da0bec5dd205e099c09e81f9212619ec2f5817b09ba01642828e430b6a37e42c18e3e827b1a442fc85fb0cf61f842f585dd02de099c0fc80590a0a04f42de89f682df17740838c112d5904f6817810703f219ec7cd959d073a040c6fc8c11038e099a05cc245000200e405c86910bf20f9c2fd867b02de177409e847d09be05f40d288e300b25ab4023803f18221dec20c840d1a2a342c9c782d6834b567443c417d8bd617e4817852702f6238a09ec13d0bf2041c0be80591b9e13fc524417d8bf2238a0b7c13d0bf240bc849867b02de041c0be81a50a8e49ec11287bf073a16d42ef8252834b424c8178691027a05bc08385f90cf606941ce91551c8a12249cd900304a5069608384dd14123bcc28184f712f505f62fc85fb0cf6)) (q (ReplayFast.packedGroup 6 0x18220bec0212c223ef4a4185452e1231620bdca29144505e64e38bc082d700a4a57810282cf28a40f3835902b6001c7ab8f4d1be63d6473b8255084e2b520b0c26d0165056e0e289a4817f00940ad91992d3e1d7c33f854b017e122418685e682b719f400b81210d4242647a896ac82ab0364a04413dac0a56d40ad406d80da17dc60983ed004e006c30a84950b52173c1119709037243dc8a083190caa3ccc945807b271104de73182a080db01b404e86150cfa04dc1c293a51fae4a7c6cb9183204a0e8a09bc06d021f365c9c4406da52a043caf8801f0bee092c2fe809d00da4e9494f9183254a002c46088bb119222e4421840908c61b7a087c85f251d04361b383172a66037e07a80b2818752d47eb867d2c9a187415083a301923622046c2fd1b3d01ce0ea83a2806335dc35c4009830a0e92000c16b0bd6002400084bb02d617e451f85d4801301cc0b585fb0012037c2fc80bd07b2000425d902f0f3a00c484981a7072e0234094817b0185023600084bb02d600942ea4073800212ec06f80bd02d61e742fc80090062424c08386ef00e606040c3950d007e45b40119233224a3e6a039d02f017a05ac2fc86ef000212ec84996870bf6002406f83d90f3a00c404681a700e60e5c061c96b1c621c2c707831b0185023681780010976424c0464073a05e02f40b585f90dde000425d90932d0e002406f83d90f3a00c40d3839d1eaa01cc214924b1c6d02f608680bd25fe120400084bb0baa043405e92ff090219bc00084bb232102f600084bb017a17e4ab440bda12602f4004810f2d3604f40868f1d22de093489285fb2dca188414e808103024004aab40bda05e043400481370bf23c749f3810d026e00242fc8f1d0b5a40bc356813d2126000425d854d2476037c018867b2d3e45bc18780bd2d4a420c58d8b6f033a13bc039413d827a04340a1c5c92dc904f61128a3f021a10ac00084bb0baa180a09bc001097655a2087d39f220a17e48b7408d8cf617ac046410d821a000425d90930cf61a3ca23826b0bc6059a086d093021a043c2f58c1a821b037c086853f0d1e19ec81786b7000212ec5439025293e424c91e8137072e421c328813d0fc20dda09ec5f9286d04de817867b0d6e409400084bb212648f41d1833104dd043e33d902f021a1adc00084bb01be14fc54390250d1e424c087885702f9043e09b81b1021d04de8178001097604da087d02f000212ec849923d021e00c209bc3972a460faa087c17b143504360868481000212ec8ba410d896612c4004867b0d1e131206fc0df0a8a165400084bb021a17e491b410d81be15140048e2d000212ec338848122e9037e71680010976424c06f9425247a166a06fc00900620004849810d0bf20f6408780df0266136c27992ea81bf00040188009021a17e408781070062037c000410f87b2041c0fc810f0a5a139477589652799043e0fc92e7042a3fe4296410d820e002401880010976424c82183f104a255a41f780a30036022c086810f03f2383c11c94cb0405043e08380df27ba04ca086c1070766199c06fc05909e6373a061c9331d2624d205ecefb082d023612780af2cd9002600084bb0012151c05e808d03f2424c00084bb0012151c0aa803102c2043406f8d4e8013000425d902f2126030c91e808d03f20584018867b00122ccc1cc810f22da186c112817b026e215c9f38c1a826f391412785e5210d043e35b854f0a822a1c81240098012153c2a5810680130004817808d03f2031c27784bb2126030c91e8161006204dc543868f0012089409e8b6d10ae03547cd8c1b27ce043c842413d844a12ec91e8349027904de09b80099b2e00240834137826e058411280010976424c061923d011a031c0fc80310362050c09e4137811a40bc06380010976424c061923d0d1e215c0b0822503f213bc018867b2626025cad18047094e10cc29c8dbf2362428477d80731635030e0b08001011a07e40618d97044a153c84984bb247600c411a813681870004817808d03f2031c2778161006212ec84980c32d0e041c6d687d31f6e04f41ce8e4504923e6a09ec4ef1df6270458d81c72279030e000902f011a07e425d80c302f22ccc502813c82c340bc0468001097649ec2a7854b02c2030c0bcc10703f208d45994161a4f6153c2a581070ac22dec30f808d03f2000425d90930cf648f454390251665023633d808d0a8e40c482f8e2d01190556a12923d0b2d04362a380010976089405ec5f90c36346a046c10d011a055405e8031000212ec849879d02c205e40d281a91d9204cc1d9823904a23dd20d4c21113a23b6c12c8dce834b17ec2fc8ac11d923e044e882d9127d05e60aa808d021a000425d902f21260e740bc85fb2b1604ac1394179821a000425d817929520fc20bcd02f072e19448434161800212ec85582250bf20fba086c17902c2000425d8b7b0cf602f481786ad120a28fca358229008204320b0c61f144e2dec0468155017a000425d902f0cf605843478a87204a05f41cb8ced210d05f61d1826b2c6505860b081798bf205aa0b7d69b273e0a7a0b5c001097643620b0c031000240bc84993ad288e0e5c2f9825309764b9c099897f042a1a3418285a31d120dd43d78a470d9502360aa902f0a9e365c046922d16f6021c1ce818f273644ca046c701205e00c405e8d972126) (q (ReplayFast.packedGroup 6 0x1e543c6876110ee17ec57b887e833310b400084e123ee06640fc80f3103a06940f18860834b0004270806500c20efc83f419980ca01848e987950f02537c1b3880a82fb21a41b3889a82cf22fc06c82668207056c081942082b7220c1b388ac820719ec216931281f713848ff899081e3150481840bd85e2186473240b5886254c47fa40a5828e2eea02ed1d516e50126a3f829e802f003400b803f8a1a00fa020cd5d0472314201fc0bd2a31005eb088e67002e003401f81472c224bb40208015003a0274052810303ca0116431836700b90106006847d0d32005c0a39611007e19fc020861d06aa1c7ca838bad029a0e9417780bb13fa181a020c0172c2200fc514867f0d3211f40fe8229002e00340a39611007e28a434c847d0cfe0104a2486b72a0e010c150403f801a005c0a3961102ae003400b8147228a10acb0892812dca0a5c01f880101f500fe4fd92ed282e1aac3fc87ab028e06fc0ed81d5007e22f4ade88b4807f27ec97694170d561fdc36881470d3202ec31194b313d2011475b85532cba356c9c78642802f1a6423e867f002e00fc94091f3182e07f41c7403f802e10ac2a6816525da003423e803f06ae03c497b815b156641640248fe302ce4bfcb618fdd058a0ac41d38f451d2a36dc71380b509963f9a0b3c16722b212b409ccf191c4e04e47f241678a9a4cf408f415b8c3e021c95f88b30796107a078c017085600fc2a692ed001a03c4559905906ae3d6c0248fe31996073457940f18c3e021c82c92be807f00fc00b854d2e1203c402180fb8cfe153481897090d32003423e83a30b164d44b6180ff01f6445c022963281e3003434c8017007e076c3e68045815e124a01fc01708561534976867f00424a4c45d88c9234a232cb84903118b2344446288b9078227c200bc00d08fa1a649f596111cce41640ad8019002e0c3c9be867f2a0e4bb401f8355029a2acc7a28fe31dbe1494078846a807f506c34c95070036005400c8045007e2ec414e85b105de176c05d415b801a0d549f5961125da1a64006847d0cfe541c733815f20b205340ad8f49227e0794064817d251618743389351096e17b4b56415b95660e94b828f451fc6059c0ad8e9482fb3d2489f8b7c829b18641788b7d265103c6078814c82f718646099141054905360a68ba682cf2acc7ad4121a2420a9207dd61926f50386145915b278e09d205fc843056e222a042d4490451010e1788608801b010c006847d0cfe179a021c0790086181203cc00d24e602fc30e8a2701c204842f085a91ce6304407d80852176048c2d58043221201e40f28359114a4cfa070c00d24e63d4407084a92e110386006847d08aa49cc05f861d010a16ac02186a106b2557499f834b1c9102fe00685c124e5021600692730b5216ac23e84550c3a010c350867f0e4e0484b8485450a96153429f823f010a1ccc2f08b3907ae557405f803f06f6059a05fc00d24e611f422a867f0d421c9c09080850bc213449004085802a2b42024d1bd08d63f8a021c0490c3a010c286800d08fa49cc22a85c5144e189a024c0492a5e010c286847d297a003404280bd0d4219fc1d6970f2d563aa4ad6820924ba3162042c0bf02050126021850d001a1a8423e867f0d6e152c2a684af24e60eb40248a9b1a6a0f72024c5b12356006454540438a1a003423e949505061dec90086b724e636b40ff8198801b19d4186800d00924f0402182830a1a040c90040438cea012430e93c1061a02143038043108e05ea021c0490cea021430393c101c20c340218f3b02f70f9c73940438092003433a93c1008603841868475020604dc17482ef14de218c1ba8f34826f112c1d2408580920034a41806c80930124021800d061a0c2c23e850d02fa4c049004049808604dc0244043801a0c34185804280930c2c024820d045205f4270817b010905a618586a106320b1c17990ac810b0034a4180e1010a0c9c1ac88a50c110126006830b08fa012425b934b0331056e0b4852480930034a418a2901c20c2c35b910900920a34065808506b227bc3044085a0d6056c994860880931adc18582072159010e2a5861f088602149af802902060ec48dc400d80860c2c186804900ce003209bc42b0c110126021830b061a00340d2830b061a012409b8f1c834b0c2c30e85cb221104de23e854b0c3e10d473d92972211012633f84a90086143407084ad03220c2c02481370d7105ee3e59015143d04de1858f6c8093442430f817a808703841858085008e01240218d3502fa1adc286819102f503860d2830b026e02140be850d182219d49e086191a6a06a45f3804501c20bc40d341a9807e01e404080e11c8a398c4f741a5861604dc0d2808588fa187c0428205008a44220d2c137061605f42868675278218220bec47d297a1adc2a68d35240241740cc4137861a0c2c0be8029026e0ea4a414137826e06940f3861d2c2206a423d83588353428c0d2861902fa18742ff830b061a0c8a0d2c1372dca079a09bd611061604dc0d296e51c8a398c1148cf6834b186409b81a4834f0c2c350847d0cfe5b948568e452c9d04de0be9611061a19d430e91450bc2173c56381a7073a391409b41a78cea18740be830d0bc2173cb089145158e0c2c16d8ddb05e20c8c303417d814a05f40d3861d228a44fc53241a782fa34f494f81a585b6) (ReplayFast.packedGroup 6 0x2c20b1d1410c3240b48e78e59054a28fca35839281bb1a3c23085af130e037495e8ce92c9202c205ac0b503ba058c1ff81c483c74efc1a741dd816a00fc0f98506816b071401f80172e1e09ec2a8803f0b664ae400b8c1303ba027c87b85f50169077601f86190b664ae4347860f2282074e47b807b24ad059eb27922904e9058e817803f0b66059c0e28c130a1e058c05a41c5807e05a62fd90d882cf17ec0ee902e82c740bc30c867b257205a473c40b5816a33345e840b5807e02d42fd81ee816b058c01f816728122ebc05a81c51781059e0b183c30d1e059c2708fd92645059e000925482c707e41b68958826708e43578006807f00fc5fa836d03a500fe01f816703a60db40e9813303a60f0c01f951d04ca0e443cd84ff0f6e1ec43c287db2dba058c5ba8bc083a700fc0e981e3139a059c0f28b27078616ec3dc872f03fe2c141b781f883ff00042708b272522552a0f2cac315b223c454a800109c22c9c94841e387c6074e01f81d317ea34ac66e800109c21b5c10a92911331074e0e98ac3007e2b640f281e311e1079641d8d6083c72a94347889d078600fc2d98ae700021a3c17290cb0ac20f6478a811515c1074e01f85b30d1e074c43581f917a22ebc6b083c3113a00045c280c705ca432c2b08bdf07b24fb20e9d411042a074c10a800109c24a4438041d3a8b2256201fc1d3007e1c020ecc5110001074e0fc803f835200fc0e980010a22031c234850d17be21ac3478d612196392c5c241d3807e500a099c2dd152900fe01f813303a6428c2d981e303a6428c01f81a915c24c5457390a3205e18ac0ec8115154907662348f1883a707cc1a7803f069a04ce1b68ac2807f16cc10a805906da00fc28892ed000233542798e0903a60764662403f835201641b6868f026600fc86581e5069e33549938c2a83cb016433d81e503eb389c0f9c6af000107962348d030a9640c4a34413383520db410a85b303ca0b6c00b8cd905f208940998505220507962d9940503c71a3c1a68fd7070a4e9430180918bca02420ecccf9078238da0e9d611044907269ec93cf275907161b6837116da27b20e0c18b08a506a65fa8367194d069ea02940283330284051958883170dcc41841538d1e1b0c1a28bd3012104cea7e94ef166d044e743827d05023df207bc54122ad025634d868f06aa01c2047c5730aea41da044c68f144501c634b825b0cde0e841cf80cd012a01c404482ed14ce0664362853b0c6a43c2044c071012a1a5c34d8153000e0e841cf868f0cca0224b8486b90c362bec2e481568113034c16881bf0d1e1a6c34b86810a8214fc2a18089011e30ec35487f10fee1dfc3688a2101ee3bc41b380c71e962dfa07bc2d51e9630c49128c2e811f08cc6258c3918ba03dc6218467244a138c9b5408985a2150c34b808f0472070434b85430d3620bc044408f8a8614fc2a080d30d1e1b5c56b8a230d561fdc36889db018e3d2c5474071812a1a5c34d8153000e0e841cf80cd0d1e1994099818b034e1ae42a08071022640a2038c08f044a055c32e8af5047201c473f41a78d2e0e7c3478ac8833315cc936418b8d2e1a3c3328ac9262504ce34d868f1a120bf45c483671841025634b839f0742096c347809503b24bf430080950d2e1a6c1d081df02a61a3c099865d031628341b58c2883170adc5aa4133812a4dbc1cf86970d36096c1d081d925fa50940a9868f02ae062c31e813304263c6a0c5c697295242ac1f9413383be18f4b848545126e041c0998ee0812b062c04a839f0aa61b141d080cd23050256347818b012a1b3434b869b0d1e054c0038095074206fc0c58199034e08e458e4095874206fc34b869b0316066489a83a1037e1a5c34d8153031606640d381a9000e08e404a41a98d361a5c1d081bf0316066489a80c707421a5c34d818b037e066489a8a80834f1a3c34b865d034e024c4bc8bf0834f1a5c347865d16e225e45b5419982a606645af837317c90666003819914fa0dcc549419984722c5c1b98b828317044c34786970c0d05f6a7a85850161059ea088bd082b707c420d410383be15243378677076e040c0e483288207120c0ef85491c5a128c68b818a81bb186403f81ec80cb10e4953819101ba44aa030c06502fa0182032c36d00c1018e6d28395282d018608181670d4e040c0cc815b00c2019403186590d0e06a442a8869274a3f5c3118553034e04ba0d4c1030d0e0d9c443836702b6040c32c819900c20194031889b11524e947eb86230aa6069e3cb85288333040c0d381990d0e21541b38886834f040c0b3815b043a069610986aa8333059c353810282cf06643f881a502cd06663f881a703520d9c0cc41a990920dcc42c41a7a84218743c9806100ca5b944db81a706ce224c8e9889a834f0184032886523a621a20d2c7c723ae06920ccc3691089040e0818198834b493c45441998f9e21740bec36510b1059e450836710e5056e446836710b9040e081815b02ce040c0ad800109c205f40cc828903f220748b680f30a7a47dc43441998002138433d842d2a560664402941f1025066607a91f706ea209a0bec10302b60004288882510c9059e216959e8207059c081815b02fa06640d2842d06ea0d9c00081a7112e143444941a7800212ec28a96e51041069600084e100c201940fc88650a1a219c23c85552226))))) (q (q (q (ReplayFast.packedGroup 6 0x119c4f340f3815603cc49f807f20bd03ce05580f7062a034c35587f90f5603f41ba8171018e3ac407940fd815603dc35587f70da20c5406986a3262e3f9432193a706a903ce08889e701e62ef207bc0d31b4903c6b84905e817f19f407b800a815702ac8bd800a815751c429f97090b92172cb7296b722bd029665c8cb50d9232da036c07f014900a603f80bf028e00a41b3803502aa01b410980ab0bee0b8c01d87ef0f1203c41b694051392318a078cc77179e31f42618c74805300d42fe807f005202fc0a3803b02aa1fbc3c485cb00da02ac2fb93892e1a26dc28980fd01e22f1a07ec0fd08564e2207ec51301e22ef4a5d8b19177d03c6abd8c60817f17f403f8bba805300a4055ca6b0155020697a838d0ca900a62fb8029034a00a401a806c805317f403f83510c3a17dc664800b0bfa17dc03f80350c3a00a40038233017e210c040970d054a03f417986fb2cc605ea040c035001617f42fb80070466020405fc0070cba08e461c84630b6d020600585fd00fe2712014c029001617f42fb8035000e08cc040970d258241849088185030e150c10191891d963b1412a95a715da3f8a040d1c70146408a014c5fd00fe002c9f58bfd0bee17f4005865d171a093403f93210b520d4405f866d00f64b04040817f030e00a4b3391eb2bc21afa055c07f2711022eb188f330032022c090407f820a01fc2fe8a3c80ff03c494f82f1006a187405581bd002e17d403f82d3029a526203fd29f037a17d400b80350cfa4d3c178861d0aa248fc03f81210bfa456c0e441bd8bee0bc430e92690ca905360de957681e319f407889b705c20e1c08285fd037a0d540a641bda2b64344b0a409b8e2e026a0d2c69b1641041634d803500da17dc59040fd95be2b9456a95a71d25037e30a96e520bd02ae05580af070e18dca8240b386da2c245808b0309ce2bfa04cd0ab239a123a01ec03d013218a407e8d97013200f401d87f10efe1a8c1b380df18e602cc63a40df807a00ec3f88745001608341b380990efe06f418b80df0bee041206fc36701be321434281a481bf0d9c35180de837b00f401d87f106ce02643bf86610cb617dc08283130932069663093a723b5041664894e5193903f604c803d00761fc43bf86a306ce5afc96e8e5d016711c4a3780b2813303f482f803d06ce03f408280990a96151429f80e30bee441c1ba8e5d230a285a082c03b0fe21e4c73d889911564b6c44888231e620dc42a98fd7111d02662d382c9043e083401e803b0fe21d145c585a70cfa1a7ca6480990cf103f62d381430591026633b8303245e12da01ec03b0fee1b4404c93a5157a188c17b8643007a11a4063403d957a00ec3fb86d1274a188c17b864505a20e1401e85452e1202de87e905e8133041408785a7007a0b2401d87f70da21a8c5c980b7018e03f404c938881fb2bfc57e80fd14e5026610f94af29922e2c04c40b79726043c1099389199e2bfc57e8a2d14e500f62fb82f7016e031c351937700761fe43d5803d1fae154c2348586807b043c2fb803c833f15e45ca403d85ee02dc063869f033e2efc5de8b9506d60d9401e971b1751067e063870d00761fe43d587f70da246320cac0c7231a17a2082c5f705ed02de9b7803505ee00ec3fb86d1016e53fc311864505a250ac2a9812f01a61fc43c9800b020a4e241d1819f0829041666790fd166a51848809454816f0e149c48ccf163d00ee0d2803b25da00ec0069007012500ee355803b151a159c35584e10666041201dc1f71b4a1aaa001c6b70bf2169c2e786970076000c2f186c10d7e4e941cb80b7095e12a42a286cf040502de03090612312080a01dc39b019a40f43608a272305000e34b85a70d6e47f403085470bf253d433e80b700060e5c36086c30c7200ec42b905f05460bbc9f88166816f1a5c2d386b723fa01840af94f50bee5b9c36083971b35018633e838280771adc2fb85f9267e151c2d391fd0d2e057c33e803b0386562c94683c9079a15ea01dc6b70d2e53d41518a2705de06f40b340038d2e057c1c8851d1a62000c7a38f5d20be3a5c7c495370076065413b80b6800b0184002409b80c2026a103c0610dd1081688380e284071bf40b042018a36003428e41ff8c0a00d430341fba1ca02b409341ef9cf20faa0f2c4692af907762b48b1083970f1c10a81fb0cbe19842dc93f3093505be9c9816e839306e451e41c5a52e298a0b6cb8d22b503860b6877d266103761e08b0c81731a3c33d856321b102d605a8b1f007e02e467483890c5a421a05cc03f016a037405c8c130389037600086af01ba00fc051809d2aa102e69e794750171037600080b5007e03740f0859103910376347803f01c202d42d9822501ba306c0f9825b1d224c3c0b1d56514fd03862fd803e81bb1cd42bd40b5807e186405a8b7501ba058c178929f057618d431b81cb03ba39948e7923f1a4a048407041cb99d20e244524163816a2dd451580b503de00fc33d82eb007e02d411d803f016a03745ba81e502c633a479b841d078613dc0ff81cb144907fe7ab86af1ec507be01f80b516ea07940b181b519d202b40f7823b145607fc73883c31e6d07fe30c8b750476042c1c941ef807e17ec24a41b5836606d49d641e58b664ae20b1c03f016a16cc0b1845b27b1058e06e8b7502c6077430c868f0142183a0eed141150a) (ReplayFast.packedGroup 6 0x1fc34b81728023011c029807f006e004401e805e8023011c02980730016087c34d82c71fae154c1c29709006e01e4b6b8551018601a400e801080e7011c029807f0d4601cc03ac03d0c0d01ce1c296d7008e014c30e867d00e6030c51385cb217d01ce34d9507149a0ed2029c04700a6365c82f405fa86615ea029c08d1096014c023800b00be19f401b80730a8a417c0ef95f5020607f4049407380a600dc03980a3015a01d2039c84b008e014c01a800b00be19f401b80732c7602548f4890520be15245bc409580a6212c039963b012a159c84b905e812b011c2d3808d0016017c33e8037012901ce0238053006a0234005805f0cfa00dc360918b00e6169c04a408d808e014c01a94b5070a4e940fb803d00e7046c05b4053a0be00dc023800b00be4a9485591cd011a0e147eb810500a6154c08e8011012e15349d883251ce50046023800b0d46004403981bf271a0c040c4408d808e002c2e0808c812b473404a408d808e002c0a186a306aa00dc023800b239a4a94106805f0cfa02349ed8095920a026496640938cfa5b942a690010b9a170c25b959d259902366d286ab0fe21fdc3fc86d10f5602340ca82f6811b1d14351810d060a2c4a039cda5265e0b5202fd05f0126011c046800b00be00d434b867d006e1524abc95f51a8601cc919882b0d7643f2049c36100bd0236023936f00bf417c34c804700be037c34d8697006e0e440b28d97162658bc0499533011a04bc2f4809506d22e64a4b8b9a812b2c145818409091902360c58367060a0dcc2399345165d017e34b962f008e417c6cb805e808f025402381d5071202fa038c1f1204d011e02382fd00e22caa039c18d25de0642038c073008e0bf404a8037014a03540df81db011a03cca8280710d864ec42a9884d002e4cbc45e80bd207a102a05ec0c71a9a342c4ce8d59211e5742038c03700e6029407995050c46025402380d5011a076c0df82fd0d46199434086990d2e01c4b8a86a5073e1fc43fb87ef0ff2215c3e386d10f121eac05e89e901e23534685838b1ab103ce04a804700e6029406a808d03b606fc17e80370d4602a405580bd0cca1a6434b86ab2e2a1fc43f787f90f8e1e243d580f11a9a356c6858d5929d2355a078c0f118ae269c6a994eb1a9103c67588a33186901c634c839d00e1035605280bf808e294a055d4a10d8502960528399008e499c04a81db070e0de405f88a72c66473c945947501564b0a05fc095008e01cc052808d0732499c0ed81bf06f20bf401b80a9017a1aac3fc87ab0156035405f827f16760d9c06382f71d622f1205fc6a3284a145c6cc971506ce2e245f18b57022102ae04a804700e6023435587f90f561fbc3a682fd006e1a8c2a680171c8e02ac28d81bf27a60b1416a84171e8e1624a96836706ba2e248448be2811b084c00b808c81570254039804705fa00dc351806f030202ac3f886ab01f60232055c76b017e0d9c0718cb9194632dc8ee8c7a814b01cc02382fd012a00dc0e280a5014602ac0378087017a03c42f7827f18aa188c35387f10fee1dac36880bf06ce258a078cc4704261aa43f8876b0f2602fc1b380e3102232da05fc0bf018d03566108b9f1946322c4a68687213d02fe5f782f7025e47745e240ab812a0e1c02382fd006e1bb42a7854d0156062405f839702ae28fc1f090271b6e31ec1b38bc4817f1adc9dd928a8157025401b86ed0a9e58149cd8156814b5934351938c80e7011c04a80370d4622040ef8073014a20ac2b4964d26aa0e8a052c3892c1d01ce04a8881006e26f403980a5070e5034415807d2bed02963518095008e583a039c1df0a9222041c480732b9a562a04bd3a5070a3cec1d1958b0aba032c2ab408fac9a0bbc0474095808e0252047c56b1d6d011e25286a3157a182201bc047012e00dc170905e806f025c01b856f0aa602ac069808f03720bf46238d2105aa43fc0df88a50d7a479204bc0ab2d4d025617e87ca811f417c023d561006e15d42b980ab0d46011cb26938d03b6023a023c6a3008e02540ed93852931025602380ab2ac200dc2ba85730d46023eb1980b102fa1c84af88600808f558401b856f008e465c04a8e90808f582cab08037011e02ac4de8097044a150c2b980a50d364e9406a811b019641cc1e4819102b2011c638912b0e61029605580be806f03cc07880ab1fae0bf401b866f0cca1a0434c869704261a943f887cb0f8e150cacb934f08060d9c052403781e603c401b8fd705fa02ac36186bf0c461f2c2a180fd25a203da07ec62301a6161422c856d0c6a315410986a50fee0d9c4ef40f78a860bf405580d32c66076c03d8e6901de0d9c0718c2118f61a1c18286a70fe21fdc3a286d1062e09041068d25197100de2a09031006e03da079c0f11fae0bf4055887501e6150481880f78cd2199419085350d861afcb1982ef247e2cec9d740f39fae0bf40558b890d0e034c06387cb01e62f5427c86a501ee4a045f140f78fe21dfc5ea94e5178903ce09780f11fae0bf4055867f05c2316c00b82f70806084c8f08c030d2e16140ad40f181563f5c05fc2fd165502ae33e80bf0156172498940ab8156034c351851d0156041c05f820d01a619f4351831501e203dc079905f00fe3b841aa803b0d363f5c3f887f90aa614ac2e087450f5619e416a84170606161c3ac83171442)) (q (ReplayFast.packedGroup 6 0x2fbc5e08a9507823fd43db87690f0a02945e8906517be4b2c0fc83bd04cd029604c8bef012e025404081a70ba2180c5b68bc1069a2c8c85182d5096a2f7a04cc081012e1744301836719460264643842b0315026604a81a7156e0004270857101ad025e04a80970bf6026204bc1a9012a025c2fc809997e20d9c65240978126025431f803e8027004c27b8496812b025c04a89cc812f0d941b68b9a812b000c654409399460d9c5f7408f80624d8a046cc4d0bfa313a045c5fd15d1022669c85fd1a750206040836727e9020650b8375173501beae893bd018d00c6a4280310d66195433e867b0087178c302403180de010c018867d0cf619fc304814f044a359c57a8b510a3235aa037c03100861ad433e867b0cfe1acc304814f044a01bc22083d9010235bc57a8157016628ba040c043006219f433d867f16822d3c5a48b4b08ee2d0a021c67d04ee089402180811ace19f413b867b15ea19fc014408180621ad433e867f0d6601bc6ba83f7011235ca037c67d0cf6181401886b50cfe1acc0378d83208617acb78843b1b16368412a83b880df0fdc1fd80310cf619fcb788da2808701bc13b8043057a00c435a867b0cfe020493e859d26ee0a1c6c24081810200c433f8d7f1b3213f4528850080df19ec33f80310a31010e35a80310d6601bc33e867f0086022622083d8808701bc01886b50d66010c220867d0cf619fc03cc02919c9010e6c082811b2100c604684d101260224018866b011619940478343073a023409180790d6a19f433d867f07d2137402186090b2e089483b8d311b0a20f44168c05045e3632049c089006219ac0458665011e0d0c1ce808d0d6a19ec33f809309ba165c6988d6a81271344046408f81120e5c6b4808907360e5c0478d7d0cf636640a08160811f02241cd808d099a11b2046c08b0062022403c86650cd60d1c1cb96ea811717ac03c40818cfa19ec1128446806319f40468225011652a4ac580890cf60d546bf819d010235a415f92cf006203346be40318d6a1acc09d81350062431c6bc408d811219f433d80428117359404482f50be90226044808b029e5212045c67b06a219f433f82251afe00a457a40898cca19ac33d808905820afcacc4089a90a053c83e867d044a1ad433d835913524ff46be8a2f033a04d40a081cd1af236645b784cd0b31020633d867d044a0d546b48d7f000e2bd412a82fd150501e633e867b0c0901ce1b3820480e317440d6406d8bfa1a3c6b08385014e50da031c76f2459014e1028367009307940634047820e3e0c26d8ec6806f041400e4029806e00740018b1f008e000c54680530c3257c40238003295e00a418c8c1321ee0bcc0e9402980a6000c351835900521864af88047295e004428b8d992626059c02485eb06f901266cc861911e60124328808108b61afa02fc19f06da2792029c6a3008e000c0aa95ab0f3622bc1009500808f007402380370a9200bcb8486a300a6034c9df819919c617fa029c5492585011e01b801d005e57c49df801108c200d42a488f726f24ae40a781d7016257d403d86e6808b185c2a380d32bda473c0f6403d9b3636dc01588d8806f000c9c4402f80062c7a008c69b00220076001814680231a3c0088bdd003a0f1401780370052302201bc68f153e1a6c34b865d0d322fac0708b90805f1a3c57d401d8d1e1a5c31f86068023004400e802f0d1e396c34786991d7e4eca008c68f15f600445358088805f1a3ca03401d803a1a3c327401d80221a3c34d806d0dfd0046008868f1975004600e80110d1e1a5c32e9275005e11c4a03402f8d1e1a649d9401d8d1e1a6c68440118d1e560a007c00f0002004491c400f8022007430193d9001e436200ed447002217f422e8bf2802300442f19446802317ac0008011069a0e14148401183a253d467492670022116c05892b7279d0046000868f0cf6028c2658d12801f000405c84cb07da3f5cb88400b9d0e044c13c8e8c8013041c36b88f109da2d32001c0090016003c02380532e12000c2a28ccf0b4e187434b8061022e088410f936f0cfa00dc008801d008a1b6200ec04700161a5c33e8011000617c4207401180a6011cb848003022e002c2f88697001e087c351830f003a023c09b400f808e000c0fb803c8017000c35181fe8013014c0238003199e4dbcb84861d0b1e07847eb8009219a462c933808a8013011c02980032e12163c7eb86a306aa333c2a281070b26596c08c8a1a8007017c008804700a616cc03980090006087c0058213001e007412d830f00c5003e1c4826b2c99002e00580470cfa01cc004805300fe000c30e800f072e017c00880370d561fc43bf802f05ee28841b38d97137201c464083bb1b6d00be00482d105aa11a49c8400b808e19f4039800900a601fc001861d001e08841cd839705a2017c01b8353228a005c0af82130d561fdc3688a2127523d2c0178d9b0b825ab2001c04700a601fc004861d00061a8c99f4003808e002c6cb805305de5c2403f8037217a000c0b9400980e6011c02997090c3a002400590e1054a10dc0b640098d46004441a804700a6087c039805f2e120e6403c8009058e4a2a03cc07300a6011c10f861d07120e1c8ad82a1209a473a039c0110d461c84039805305de0ba402f86c10d861ac49f8407380be004401b86a327624ed202fc04700a6) (q (ReplayFast.packedGroup 6 0x3367448a1e81930eecb2240b9842a2aea059c00313f600ec3f887b102a208343e3812f005e168c8c783bb0c264e22041c0bf007d01f6299803e80f74e1c01f40658a925c24004854901be182202ac29900e1011e30b8070807b021c30f8121054a020c9cd805480673f847ed85211e85006e37e8416801301ec28880b30a1e45d49fc801b004e15ac2b49179247200242c880330d5e17e42f586fd044e135a004c0b300f6143c004802122e9002616180b30ad615a405880cb00f61644287851122ea00949fc803d031201ec28880b30a1e03248ba93f92472002401986af0bf24f7c1128247008d002603d80b30f320194004807b0a2202cc2c685910ad2143c06980a10d1e057c821810719e2006c1f540658012028403d851122e202cc2c680650c36185c08b406580ca01ec28790431199019603d80b30b1a164403280b6801301ec2889171016616342c885690ad6034c058800900fa02e40328412817301f421e937527f24102004c07b0a2245c4059856b0ad202c405c807b016615a428785110066089491c90e52dc633b42fd843d01960022064c07b0f3202ca05cc07b016617e491c40b380f6143c116409f8b8e01c203dc00100662c7a01ec0d3036a5b3c9b34033807a00cc03d8a3f020a159c8ba407b8bf204142b390d8807b143c86c85f90066143c86c85f1147e0faa019c0330a8e02ca019c0b90a1e144403d803301960334051809f21ca410c1f59179004a4fe401e85491cd100f628880d302ba1abc01e40b980f600cc06580cd271652e42b382a302324362019c07b05861a3c0198001205e0bfc2fd83ff164100ce03d868f0a1e00cc2c686c3288e117435b8a270d1e4c0c0794033817202a42b480328173143c1a082c30d1e02c4284963c80675924a23868f0d8602e405880332c7902e6a23868f0d8602e422f407b81a61a3c03d829d284e497c06480cf0b2a59242888102819f15ac0ee40c98192028450592f30219032603d942724be03242c8822c8193033c03dc113205e000403d86b7053e282c0f180c9023615a408240c982260004817807b03c61adc14f80a10192166c2b381110c5e049a088c07b0d6e151c2a48545053e044c08c80010192041c9448b33022223c42978252823702c49269528823317c434781050bc617742b3908709224434044411380f61634b24868f0a1e1adc14f854501a6040a03dd25f0d1e01ec2fd8b2080f7282c089807b0a22497c347863b023216642b4868f21b2046c7dc80f28237436412180098d5e17ac98780088233003c757407b816a333c03d8117a4be1a3c30185f119c603ca089ca0b000240bc2ca856b0ad2044c050811719c60d3a08bc10d199e02d43014113a39e1672086c001271104166e49446806300c40f841038062059a07ec03103dd03ee018873c81ef00c426a40f38062344a078c031076d038601884c881bf00c49a740d58062082a061c0310bcd02fe0189312817b00c426940b98062275205bc031201d02d60189378816700c481840a780620cfa052c0312485026601896aa812f00c4ad7409580622a6a049c031229d02360189262811700c40fe4089806219e2040c9cf142603d44f1407180621ae2036c541007d01760189714807f069c01f8421012a0004270805d0a1a0204231806d0b660f04045406d80da058c01f808d077e0224038809317e901c601f808d077e020404a800100e2138499187830ece0ef2046c06d012a000402e850d16a501b604a800100ba143401f806d011a0efc61e8d270c3a17e456c816f026634a2046c08901020254000805d0a1a1a4c038803f08421384036808d181e17e4126809715b21b5c54a93230efe1e9204bc09500da00042fc80890126313c0998d54812701c402c803f0102118c04a800100ba1a4c27084010ece1da43d487e32319023601f84210102118c04a800100ba1434270808b87b25632044c03f0102118c04a800100ba143403884e100da18fc2fe80891a4e02345f783bf06be4c8c1b9820d0f062da469287752cfd022601f83c1012a000402e850d084217f41ec958f0103024c16a405d80e2024c04a80b5011206a402e8175012e353202ec03f08c6022c04a80710126003c040806d000214542a6923b00ba12b42b281350d5e41aa045c0950126020403680010a2a153491d8dfa811300c404a80b5010201b400080930a2a153491d863f0bfa022c9a7808d01122fbc02c8b69044a04541088dd2812f024c0408095000214542a6970928d101c604b807111e1025e036893880e3025400080970d5e025403680710bf2265204bc095016a264a049c09500021384040806d0a92143c2888093127207e44bb8985060a1a342388373121a265c86497091325024e04a80810a9201b4000850f2476144404b8c3d15b2024c68e4097812e0d9c55b803f077e025c04a80f500021384991878706ce1c1c0368059028a026408a8c1c81330254000850f1929025e04a80810a9201b4000850f24762e1454a8bdf0127016408a86af1bb100fe040809702f2365c049803f0129025e04b80a5013233ba052c09516da020204cc0950bfa34145e0800109c225a42b88acc812f025c04a80810a9a49ec0e04097812a02045e080b52dca341430e8b4480db025404c80970ba201b40d34099812e17440408095034e0d343018b6d0132) (ReplayFast.packedGroup 6 0x5c248a281050232528a061c6d1224e04ba055c0ab26d1012e007804a8183128c0bb813d00f902f66ff8f0702623b1a058cb6f08d2222436b404b80021abc2fd804b095a12a406a80010096128425680e50bf21abc0ec85fb07420304b08969f001a351c82180c303f601f484086fd12d604f2025c0e500021abc00685fb0d22410c0609611074a0e84160804b0956128c06580c3016206c48409175017902c679d818d036609ac058404b8bf60004357804b0a9a035606581908097000435786910bf60764072800d0bd6177406083a1074a584409684b70a1645b4065867701520a5c147804b01a904b6006904301f6127c061812d21021bf44b5813d08b603ce0dd9368817b00cc05e40e58d22039204ec0a3014202740a8968a81cb028c0068ced274a03ca019c13d00660fdc69740bd822e539c01f40398812051a00bcedf023e389c05e813b01ca406a006c00d002e0472006c50d007200341a790a2801b00340ab850d00722c7a0abc00d0239055634b812e810b031c04283c482a307546ce414f80ce581a0a6c0f502c1051e1df919523ce547a09ec13d1fc50516032811a828725944b640818102035a065c3a500e2032c14c80c0827b3f9c2908f4480fb03ec03e4137835e4da201ac03500531a5c35f807d0c7200a209ac0f700f200fa099c51f215100fe29a803e824314dc01f41178a7200fa088c53b007d04162a1803e81f714fc01f40f7890a00fa046c08d01ed037e0d9813c81a7004ca1b40bf80122fda05bc01317e5010e0218132807312ec01c40b589de0582042c46701a100d620186c9025d004e009803507222c7c0098391016a10ac6304035808617f40098391016a011404286192cf600fc239803518d2206c1e18fd928d900d601a844900250216b068013808617f405b92b9002635840424013816a02dc215805d01a6297c30c80bf007e31842398045006a021406f8bb5175208ac00940df81be51b4585895a81bf1e0c3da836718d61c8c62f40d38bfa31a205bc08524f22c7a05ad05f010a06e49c4408f81c603c453480b2811717f40214085808605a4021868f008a304c07d83ec80ff022c04240798ade00fa03ac36701a1010e09180430239011602285fb0239011602285fb008501162fd8122806b023c004803501a201141b980de808b002402180b5020900d603a8011001200d400180d3007e00bc2d18409008a045c03c86bf0aa6148c134879480f30024069803f005e102401a80030c4618ccab38079025d0116004802f006a000c86680450c46200a03ac0d3007e002401a800300ea188c319812f005e1024ab380798f921dcc7fa40758012469c30c81110012469c30c807508c21b049e7809d2cd24ad203ad3a5234e186401a80090d2e04bc34080d3007e00bc00185a325da3fd43d787c5255a048403c880f08f2595c03a407981de0d9c0784045805e08342d980d3219a4bb401f862300fe011403c883701a2085c06f4045a19a18dc34c8c130a8e18ec022407fa19a188c976802f0b66186405b8079282a098cad8404385e201fc30c80430ca9000e00193808267000c327412f80061972091c0031775048600195ca823b000c57d411b8006288a08cc0032031045e0018d2c8227000c84e411180062cfa082c00327d5040e001888481e3000c64f40ef80062faa06fc003169d03460018bcc819f000c5d340c980062e4205cc00317b902ce0018c82810f000c6604075800630a201dc003192500de0018abe8063000c54f402f80060342014c0310835007623f803e8007007401b8002803b00a40178017003a01d4001c003007631a203ac6a300e900ee05989fb00761fc43d880870172032451440b993f600ec3f887b10166270c043820d02ae00a4067802f0a9a02e48d284a3041a282c168806713f619dc06f86190cde021c23f80f108fa084c01d87f70da21fc43d880b318da463c211864b115d02e60678029041a00bc06f861908fe27ec01d87f10f8e00fc05985b30d4602e463685a3255a098c2c586010792400206fd6e50051033e00e80df019e00ec3f887b101661f9c10a95aa81bf00ec3f887b10b760eec0148e89019e054411e94911461033e0438157016600ec3f887b1019308344e140b381920bf401d87f10f62021c0ab820d1d1202ca066d15f007d0326043805e8173021c0ab40b3a49e31fa043c0b313f600ec3f8802f010e03241b38c9b002e02e464783c32c890326059837513f600ec3f887c70b4600bc3d88e89041a463c1dd86132382021c0648a13001a2852064c3670165021e05989fb00761fc43e387b1005e033404385a3231e3a241b683bb041a184c1b38003141d021e05989fb00761fc41b189fb00761fc43bf9331010e02cc0778367191e02e4064915e819b0dd4059408781660d9c05989fb00761fc404380ef047a08540178029001a2ad4067808701de27ec059803b0fe2168c11e803f0fde1a1423c80cc819f02cc4fd803b0fe2021c07780b90479021e4fd803b0fe202cc3d88087042a033c0598087042a00a49b98abb0b4602cc10a89fb005e003455a846f016627ec01d87ef0d0a033618886ca810f00bc4fd803b0fe202cc01480870f620332043c54b0c3e021c06f818f088a008c1dd9109041a591206fc0870a961ec430f80ef047a11141dd918f0171033e1dd918f1575)))) (q (q (ReplayFast.packedGroup 6 0x331a043c00119cd021600082fe810700040f540818002079a03dc00112c101d60008bb880e70004616406580020be2030c6af0005015e0008aae80ab061c02a4051800256aa017c001005d00fe01f8416809b000c3488ced0baa1afc36083e501e500fe0289043000601347ad803f023e04e4b7680570a2216442e9813d0241015e0008051009a3d6c01f811f02725bb428a81e725ee128c0608177026e045a028c001000601347ad803f023e04e400692cb27f24bdc26583ed0bc64b7a01fc003007e003496580510a063f92028c4d1007f0004001804d1eb606ac7139609263a049c76f80e7027e3f9401f851103ce1534a52403f809a3d6c28a85910b2600fc821813c809b389c0a0813b29863f9476f80db2246134482196091b6a04f4056807b27f20faa008c00d1a8e0042025c001271100ee000834e806f000c00092cb1b2500b6000893f006d005e0008c60801f08541e1835e8003000c0f98000800b16fc030400180760dd40258001020e001406b80810da626d2000c003001e0002002c3670075000600283a5011e0c04000804b1b2900061d2808f000a0c0400981650722005c36b80431c4e3d6c74a802d0c623c64001804b0002134428a401780060e94047800506020e841608165000213840258391002e389c7ad804d00b2015c28a961707aa563408281430996134450e92f90bf23f9c78c8db71fc6001c4b7819b089e363c11b809a802f023c009807300750016001808f0742004c025800100ea019428a800507b2534483085bf0b8e1cdc2fc955d000e005c2db896b0dfa06dc0708124802f000c02580010a2a1b5c47880430dfa038400b4005800601d4032804b000214541d28013011e0e8416081650722132c268808327f2021c9bf912f000a1b5c478804301090016003805104e216dc4b587eb00b20ae46f980050e21020e001804b0002145426886fd013a25ac47885f90c3a5a447c340758006012c04780b3074a004ca5483a116ca000403a851507d64fe48df40758006012c1ec803b0002143c26580750772050c02c80831d8a2b72059c00300260e841d2808f16ca012c00080b320c21cdc81540b3800617e41d2801329520e845b2804b0166173c35b819127f20fb2059c00300020e9400994a90cea16a407e409d8006012c0008515013a134437e409d809625ac0a18fdc811f000c02580090002145402e83a1074a0b04009803b05f602746cb876f06ce035c07184d109963b143bc83f70109020e1ec8f831bfe01641dc4075844a3e0c7ab8fdd14ba3f8201dc0030076012c000851500130024001403b8006000428780c700ea11a401d80830c2e186c30f8b0f03f21b5c001800100b21f7c11286af1bfd020e001803b0002143c063807508c6012c0fc80490bfa18641ec8bc5151e089457f80dd00b2461a01dc0130006000428780c700ea11a40fc804b03ca1b5c5ed80590166301c0478083077602d40d192b3007502d600185f90a9e576a047c0030002143c063807503ca1e1c3838d970006000428780c700ea11a40fc84e10096023a059c0030002143c063807508d2012c5ed83c301061e0c3da82a6811f068c4fb81c70291020e001800109c2012c24e9111010624fa03ac003000213440fc807500b207d40014087809653c203ac00303f2000403a80858006157c35794c280eb000c0438833010a000428780c70d26076c0bb81830d5e01d409a80bb0d7a58dc22c813c80eb000c00086af037e13841cf82d100ea052c36b408783f2047c0f98002810b000c0fc80010d5e012c083811e80fb004c30140758ca601c2025c0030096003486c404388d24c4201dc06d22d900e630888a2806f079c16f8cea806b17e4001403180da045a017c17703cd00a6001854d021900468218010803b03ec03a4011803a01f2001c11b0006017408e4003806e044c08e803b002212ec01a857d024600dc009816126ee145c1b380d1010a02e400180830aaa47e4118835b01920e147f540038c3a000c93f802e8023010c08e8037010e00dc1b3802f024600e47eb80c92272188c01a811b0172004c01d857d010a040c0688011025e169437b80308023048c01a80110d860e1c1c491390c4617bcb26814f0052023c00196df2e124344945408f878e023a014cfd701ee0414014408f8812547c3b89566807300d405c8013007615f404280d10aa601e401c802e806b00dc0068035010f0d9c07740758ab6045a01ac037022600dc03a80350fb61d3c0438161006e0d9c01d84ef024615f401b8013078a02147588839037e154c7eb80c9061242241bc8646806b021c01d81230a9a0584277803700261f1c047801d06ce0f1441c8553005e01f47eb8034810f05843d486d10f4e1d4401d803700260d9c1e2802f0482004c1e28123006e188c04393a506f235ec064408f8f2600ec2aa8f31005d021e311862502aa1b0201dc11d00760514063403b86ce00de08e8145019e02cc0098087005e038c233811b006e04bc06185a50c4a1e0c3d48161016a00ec00680f1011e13bc00e860d1072100c2a9807c816b03d427d94df1d320414b848002806f02cc08d80e3016a003401d8013010e033c01b80cb000605340e540cb8d2e5c240e78104816b1a5c01780b30236004c04380e308ce033c07880cb000600dc9dc87b1016a1e92065c0f101c6) (ReplayFast.packedGroup 5 0x4c3a00fc065261e042c00f401b886601c2001c003019213440018129004a04ac05683ea801f39841f640038012003c06a801b006a002400d804500060324011806501ce001c03188b2800f0114032827701ce00fc064896b00b21bf46ec8df30e6e013c0cb80c51c4617ac2f180070fd6113415c82070dc201dc02a8db2804700fc004800f018e006c0228003004e00f44b580591c36008c23280ec804f089401c8b6f2a8d007e112803916de064a007c01b000600240078051004e011400f803500ba00b200fc01f007d00b6032822500722224aa3401f86da0122007c01b001e01140138072801f006c0078017001a026c00f802d022a101200fc01b008a007a007c01b001e00b6022802700f5003e016801b008a032427080270dae00d40078086805b006c022802700e9006e004802d002600fc00d86f9000d00b60048041006e00b406a40418006153c0234037803e00b600186f90a9e0174032930f0c0604642e595da803f009c36b401b803600b400f84690b423432016c6d71a3208e461b401b88c6119402086d68007000c016800d0dea01ba001c0c9005a00240408045010600d400d80030dfa12b43f080850ef2038c98780cf008637ca001c0c9001a00d4022809d006e152c001822500fe187c2508e5e800723c4001930e80370204051801b010b00340d883ea810700b403780c9001a36b42558249015e142a037c0090102006a01cc225033a03c47be403792d600fa016c00900722634045802d006e022c01681070da607e401393a280730024009802b805a00ac01bc02700dd00ae0648515020e02042708037019e035c00b83c3093a1e0c3da802b007207e2021c3f7007d009e234803e8047343c56782dd011d007e021803e803303ac074808880030064013801f2b8602cc05085ab004600d41f695e107de02b4000808909b204240418376800316542a480008007000c04240a181925c940508027011a4dfc077410b88d21b5a046c5e301ee02ec05a83e9064e023204fc029013d001608580052331046630b861b0c05015e1b68056822713ec00b40038586000a000c0010551017e000805e821f06d4001410d82a6000a082c0012535040e00093c881fb00040b540f78baa000a079c001021d03c600082ca817f000c00080be81df00046f4800281cf000461f40e580024d32071c00119a502de05b800281c333a400140dda1b2000a06dc001115d035e000895c81ab000456240d1800207a2067c0012e41032e7bc8002819340bc00140c380024bda060d4c7000502eea23800281734eb400140b5a10e000a059c69500050276348800281370004aad408f8002)) (q (ReplayFast.packedGroup 4 0x2cc0648011002a00640d0807d1f72002c28480e50312012a005c00700165bfc00c801d0036003a00ec00322360cf405a401b800602cc00c96650022001c0058af12dfe0f64002800901920294b3b8677067200c405c84cd0155006600580072e020f64004801301921dbc015805d003e02f4058803e802b001c0648799002654e405d4011802202e4003800b15e20024064801501be145200ac00700160f64578801500da006a008c00700162bc40088015821e04ca008c0c90016002403c85148017001c00180b3001a002c08796090046006409980108017001c06484a1001a01f425480090016030402681168017001c00690e4800b001c00a8021015200141ef800d07d5001600e806700d601a400380090026000c0598e151cf6186c2e581050a9e4a2c002800b01a2366c40c401d8152008400a800701923c741ed8035019602da007d30f00a1001e00180b3001e0034003810d0172024405a4007801e003406e80f709020094007800d0012013482180fb019a007408b802f000d0096007800d004a009e07b80dc8047000c01180f8801f03240048515000617b426384cb001e025c05c83b101be00cc088400f8192003c2f184cb0175008e1428002803f019401c4007808a00d42ee85eb007e000c0598099014e007c02e8ad3000e) (q (ReplayFast.packedGroup 3 0x40898009018e004c389801101b50006025801500a202fc009800901ce003c003805d002e3e6c11291cd0b92000402d4017801600247cb400b8032002c00a80130012039c006800f000e006c00b800909f6036200dcdcf1db6095c768401986ce015a00ac003001a001c0598b33065e0cac04980b50db602e2006c00d27f2000c059808d0e59003600680150902009a00ac015000e00a4258804b01fe040400480130c061c3c04a83cb01f900560038029013e12c2008c46700bd003e00180b3065a02d416685e501a5002e07a8016800f018400140058076000e00480030026014c01f400381e6001400380130006) (ReplayFast.packedGroup 1 0xa000c00080b3011a178c39f80928003105c025800d000e002400a8103018603848e793d3002a004c00480e7001e001c00580c700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4957,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5401 u90 90),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6797 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z290,(R Z4304 u90 90),Z290,Z290⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z5539 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4769 u76 76),Z484,Z484⟩,⟨(R Z1234 u84 84),(R Z5198 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2258,Z5722,Z2258,Z2258⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩,⟨⟨Z689,(R Z4865 u76 76),Z689,Z689⟩,⟨Z1584,(R Z5317 u90 90),Z1584,Z1584⟩,⟨Z2461,Z6370,Z2461,Z2461⟩,⟨Z3710,Z7518,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4067 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z4976 u93 93),Z909,Z909⟩,⟨Z1924,(R Z5425 u93 93),Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z6835 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4399 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R (R Z5088 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z5559 u93 93),Z2164,Z2164⟩,⟨(R u121 Z3060 121),(R Z7043 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R (R Z4789 u76 76) u90 90),Z535,Z535⟩,⟨(R Z1364 u28 28),(R Z5224 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4885 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5335 u90 90) u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6610 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4176 u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z5009,Z941,Z941⟩,⟨(R Z1974 u104 104),Z5470,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2888,(R (R Z6875 u68 68) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4668,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5116 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,(R Z5584 u93 93),Z2212,Z2212⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7082,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z564,(R (R Z4813 u76 76) u93 93),Z564,Z564⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R u126 Z2382 126),Z5797,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3547,(R Z7322 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z762,(R Z4915 u84 84),Z762,Z762⟩,⟨(R u36 Z1724 36),(R Z5365 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2590 116),(R Z6734 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3789,(R Z7648 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5034,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u36 Z2031 36),(R Z5511 u93 93),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4744 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,(R Z5157 u84 84),Z1203,Z1203⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨Z3372,(R Z7133 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),(R Z4835 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1461,(R Z5281 u117 117),Z1461,Z1461⟩,⟨(R u127 Z2430 127),Z5850,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3620,(R Z7463 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z804,(R Z4937 u90 90),Z804,Z804⟩,⟨Z1763,(R Z5383 u90 90),Z1763,Z1763⟩,⟨(R u116 Z2644 116),(R Z6760 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3830,(R Z7745 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3988 u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4962 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5406 u90 90),Z1879,Z1879⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6802 u68 68),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨Z294,(R Z4316 u93 93),Z294,Z294⟩,⟨(R Z1099 u54 54),(R (R Z5073 u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2125 121),(R Z5544 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6976,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4774 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u57 Z1248 57),(R Z5202 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2262 36),(R Z5728 u117 117),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3443,Z7211,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),(R Z4870 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1589 127),(R Z5321 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6418,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4112,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z914 u84 84) u90 90),Z4982,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R Z5429 u93 93),Z1937,Z1937⟩,⟨Z2829,(R (R Z6844 u28 28) u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4407 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5096 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5564 u93 93),Z2173,Z2173⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4793 u76 76) u90 90),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1369,(R Z5228 u93 93),Z1369,Z1369⟩,⟨(R Z2321 u61 61),Z5763,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3508,Z7279,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z733 71),(R Z4892 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5341 u90 90),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2541 121),(R Z6713 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3761,(R Z7596 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5015,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z5476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6885,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4716 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z5605,Z2219,Z2219⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4818 u76 76) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨(R u126 Z2390 126),Z5804,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,Z7398,Z3569,Z3569⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨Z1730,(R (R Z5369 u90 90) u117 117),Z1730,Z1730⟩,⟨(R u116 Z2599 116),(R Z6739 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3805,(R Z7693 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5040,Z1046,Z1046⟩,⟨(R u36 Z2047 36),(R Z5515 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2952 121),Z6906,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4748 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨Z2246,Z5644,Z2246,Z2246⟩,⟨Z3382,(R Z7147 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4851 u76 76),Z654,Z654⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5286,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u127 Z2435 127),(R (R Z5990 u28 28) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3658,(R Z7479 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z808,(R Z4942 u90 90),Z808,Z808⟩,⟨(R u99 Z1808 99),(R Z5387 u90 90),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2648 116),(R (R Z6769 u28 28) u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3837,Z7772,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3999 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z4968 u93 93),Z875,Z875⟩,⟨Z1895,(R (R Z5412 u90 90) u117 117),Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6813 u68 68) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4380 u93 93),Z298,Z298⟩,⟨Z1108,(R (R Z5078 u84 84) u90 90),Z1108,Z1108⟩,⟨Z2136,(R Z5548 u93 93),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z6993 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,(R Z4778 u76 76),Z496,Z496⟩,⟨(R u30 Z1293 30),(R Z5206 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2280,Z5736,Z2280,Z2280⟩,⟨Z3469,Z7234,Z3469,Z3469⟩⟩,⟨⟨(R Z704 u94 94),(R Z4874 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1606,(R Z5325 u90 90),Z1606,Z1606⟩,⟨Z2487,Z6462,Z2487,Z2487⟩,⟨Z3733,(R Z7552 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4127 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z919,(R Z4987 u117 117),Z919,Z919⟩,⟨(R (R Z1950 u46 46) u54 54),Z5455,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),(R Z6852 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4524,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5569 u93 93),Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z7064,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z548,(R (R Z4797 u76 76) u90 90),Z548,Z548⟩,⟨Z1374,(R Z5232 u93 93),Z1374,Z1374⟩,⟨Z2339,Z5772,Z2339,Z2339⟩,⟨Z3517,(R Z7297 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4905 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5345 u90 90),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6720 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3776,(R Z7618 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u67 67),Z5019,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),Z5491,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2911 116),Z6889,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z387,(R (R Z4735 u76 76) u90 90),Z387,Z387⟩,⟨Z1182,(R Z5142 u84 84),Z1182,Z1182⟩,⟨(R u99 Z2224 99),Z5614,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3335,Z7103,Z3335,Z3335⟩⟩,⟨⟨Z620,(R (R (R Z4822 u76 76) u93 93) u117 117),Z620,Z620⟩,⟨(R (R Z1442 u84 84) u90 90),Z5268,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2396,(R Z5819 u117 117),Z2396,Z2396⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩,⟨⟨Z780,Z4927,Z780,Z780⟩,⟨Z1755,(R Z5374 u90 90),Z1755,Z1755⟩,⟨Z2613,(R Z6749 u68 68),Z2613,Z2613⟩,⟨Z3822,(R Z7718 u104 104),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z267,(R Z4288 u90 90),Z267,Z267⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,(R (R (R Z4754 u76 76) u84 84) u93 93),Z452,Z452⟩,⟨Z1223,(R Z5175 u84 84),Z1223,Z1223⟩,⟨(R u36 Z2250 36),Z5710,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3388,(R Z7164 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u30 Z664 30),(R Z4856 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5293,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2440,(R Z6062 u28 28),Z2440,Z2440⟩,⟨Z3671,Z7492,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z814 1),(R Z4946 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z5392 u90 90),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2657,(R Z6782 u68 68),Z2657,Z2657⟩,⟨Z3859,(R Z7808 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z4972 u93 93),Z885,Z885⟩,⟨Z1919,(R Z5420 u93 93),Z1919,Z1919⟩,⟨(R u126 Z2813 126),(R Z6825 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4388 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R (R Z5082 u84 84) u90 90),Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5553 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7023,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z515,(R (R Z4784 u76 76) u90 90),Z515,Z515⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u100 100),Z5744,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3489,(R (R Z7252 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z713 7),(R Z4880 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R Z5331 u90 90) u93 93),Z1638,Z1638⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6554 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3739,(R Z7578 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4147 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z5004,Z926,Z926⟩,⟨Z1969,Z5462,Z1969,Z1969⟩,⟨(R u127 Z2868 127),(R (R Z6869 u68 68) u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5108 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z5574 u93 93),Z2188,Z2188⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7076,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z555,(R Z4805 u76 76),Z555,Z555⟩,⟨Z1379,Z5241,Z1379,Z1379⟩,⟨(R Z2346 u125 125),Z5790,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,Z7307,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),(R Z4910 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5349 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6726 u68 68) u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4259 u90 90) u93 93),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z982,Z5024,Z982,Z982⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4740 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1195,(R Z5149 u84 84),Z1195,Z1195⟩,⟨(R u99 Z2230 99),Z5625,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3352,(R Z7123 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z632,(R Z4830 u76 76),Z632,Z632⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5274,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2423,(R Z5839 u117 117),Z2423,Z2423⟩,⟨Z3591,(R Z7447 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z794,Z4931,Z794,Z794⟩,⟨(R Z1759 u100 100),(R (R Z5378 u90 90) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2638 u35 35) u52 52),(R (R Z6754 u28 28) u68 68),(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,⟨Z3826,(R Z7737 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z285,(R (R Z4297 u90 90) u117 117),Z285,Z285⟩,⟨Z1077,(R Z5060 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5535 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6938,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z460,(R (R Z4762 u76 76) u84 84),Z460,Z460⟩,⟨(R Z1230 u84 84),(R Z5193 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z5717,Z2254,Z2254⟩,⟨Z3424,Z7184,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z4861 u76 76),Z680,Z680⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R u127 Z2446 127),(R Z6194 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3689,Z7503,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),(R Z4950 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),(R Z5397 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2694 116),(R Z6789 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3918 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5403 u90 90),Z1871,Z1871⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6798 u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨Z291,(R Z4307 u90 90),Z291,Z291⟩,⟨(R u30 Z1087 30),(R Z5067 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2119 121),(R Z5540 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4770 u76 76) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1235,(R Z5199 u90 90),Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z5725,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3433,Z7203,Z3433,Z3433⟩⟩,⟨⟨Z691,(R Z4866 u76 76),Z691,Z691⟩,⟨Z1585,(R Z5318 u90 90),Z1585,Z1585⟩,⟨Z2463,(R Z6382 u104 104),Z2463,Z2463⟩,⟨Z3712,(R Z7523 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4977 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z5426 u93 93),Z1925,Z1925⟩,⟨Z2825,(R (R Z6840 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4400 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z5091 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z5560 u93 93),Z2166,Z2166⟩,⟨Z3071,Z7044,Z3071,Z3071⟩⟩,⟨⟨Z538,(R (R Z4790 u76 76) u90 90),Z538,Z538⟩,⟨(R Z1365 u28 28),(R Z5225 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R Z7267 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4886 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6614,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,(R (R Z7592 u28 28) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z5010,Z942,Z942⟩,⟨Z1975,Z5471,Z1975,Z1975⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6878 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4683,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5119 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u35 35),Z5598,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7083,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4815 u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1389,Z5259,Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z5798 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,(R Z7354 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z765,(R Z4918 u84 84),Z765,Z765⟩,⟨(R u36 Z1726 36),(R Z5366 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2593,(R Z6735 u68 68),Z2593,Z2593⟩,⟨Z3792,(R Z7689 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨(R u36 Z2041 36),(R Z5512 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6900,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4745 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z5158 u84 84),Z1205,Z1205⟩,⟨Z2243,Z5635,Z2243,Z2243⟩,⟨Z3373,(R Z7136 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R Z4836 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1473 u61 61),Z5282,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2431,Z5854,Z2431,Z2431⟩,⟨Z3653,Z7464,Z3653,Z3653⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4938 u90 90) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1764 u100 100),(R Z5384 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6765 u68 68),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3831,(R (R Z7754 u28 28) u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3995 u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z4963,Z859,Z859⟩,⟨Z1885,(R (R Z5408 u90 90) u117 117),Z1885,Z1885⟩,⟨Z2735,(R Z6805 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z295,Z4364,Z295,Z295⟩,⟨Z1103,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z5545 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6978,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4775 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z5732,Z2269,Z2269⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z701 u94 94),(R Z4871 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1597 127),(R Z5322 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6430 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3718,(R Z7528 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z35,Z35⟩,⟨(R Z915 u90 90),Z4983,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5435,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,(R (R Z6845 u28 28) u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4408 u93 93) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5097 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5566 u93 93),Z2175,Z2175⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7060,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4794 u76 76) u90 90),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1370,(R Z5229 u93 93),Z1370,Z1370⟩,⟨Z2322,Z5765,Z2322,Z2322⟩,⟨Z3509,Z7280,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z736 71),(R Z4895 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5342 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6717 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z7606,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4200 u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z966 u67 67) u84 84),Z5016,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5479,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6886,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4724,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5138 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2220 99),Z5606,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4819 u76 76) u93 93),Z599,Z599⟩,⟨Z1393,(R Z5264 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z5808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,Z7400,Z3570,Z3570⟩⟩,⟨⟨Z774,(R Z4923 u93 93),Z774,Z774⟩,⟨Z1743,(R Z5370 u90 90),Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z6740 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3806,Z7706,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z5045,Z1049,Z1049⟩,⟨(R u36 Z2048 36),(R Z5516 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2953 121),Z6913,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4749 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R (R Z5168 u84 84) u117 117),Z1212,Z1212⟩,⟨(R u36 Z2247 36),(R Z5647 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3384,Z7148,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4852 u76 76),Z657,Z657⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5287,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u127 Z2437 127),(R Z6014 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3661,(R Z7480 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z809 u76 76),(R Z4943 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z5388 u90 90),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6775 u68 68),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3840,(R Z7787 u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4019 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z4969 u93 93),Z877,Z877⟩,⟨Z1898,(R (R Z5413 u90 90) u117 117),Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6814 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4383 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,(R (R Z5079 u84 84) u90 90),Z1112,Z1112⟩,⟨Z2145,(R Z5549 u93 93),Z2145,Z2145⟩,⟨(R u121 Z3047 121),(R Z6995 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z499,(R (R Z4780 u76 76) u117 117),Z499,Z499⟩,⟨(R u30 Z1294 30),(R Z5208 u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2289 u100 100),Z5738,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3470,Z7244,Z3470,Z3470⟩⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨Z1614,(R (R Z5327 u90 90) u93 93),Z1614,Z1614⟩,⟨Z2493,(R Z6534 u28 28),Z2493,Z2493⟩,⟨Z3735,(R Z7557 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z4988,Z921,Z921⟩,⟨Z1956,Z5457,Z1956,Z1956⟩,⟨(R u127 Z2856 127),(R Z6857 u68 68),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z334,Z4531,Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z5570 u93 93),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z7068,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z550,(R Z4802 u76 76),Z550,Z550⟩,⟨Z1375,(R Z5233 u93 93),Z1375,Z1375⟩,⟨(R Z2342 u125 125),Z5776,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7299,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R Z4906 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5346 u90 90),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2560,(R (R Z6721 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3778,(R Z7623 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4243,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z971,Z5021,Z971,Z971⟩,⟨(R u7 Z1997 7),Z5492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2917 116),Z6890,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4736 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R Z5145 u84 84),Z1189,Z1189⟩,⟨Z2225,Z5615,Z2225,Z2225⟩,⟨Z3337,Z7107,Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4823 u76 76) u93 93),Z621,Z621⟩,⟨(R (R Z1443 u76 76) u90 90),Z5269,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z5825,Z2401,Z2401⟩,⟨Z3577,(R Z7413 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z782,Z4928,Z782,Z782⟩,⟨Z1756,(R Z5375 u90 90),Z1756,Z1756⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6750 u68 68),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3823,(R Z7723 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z268,(R Z4291 u90 90),Z268,Z268⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5057 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5532 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R (R Z4755 u76 76) u84 84),Z453,Z453⟩,⟨Z1224,(R Z5176 u84 84),Z1224,Z1224⟩,⟨(R u36 Z2251 36),Z5712,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3390,Z7167,Z3390,Z3390⟩⟩,⟨⟨(R u30 Z666 30),(R Z4857 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5295,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u127 Z2441 127),Z6070,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3672,(R Z7496 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z817 1),(R Z4947 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5393 u90 90) u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R (R Z6783 u28 28) u68 68),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3860,(R Z7809 u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4057 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z4973 u93 93),Z887,Z887⟩,⟨(R Z1920 u117 117),(R Z5421 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4391 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5555 u93 93) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7038,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z518,(R (R (R Z4785 u76 76) u90 90) u93 93),Z518,Z518⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u100 100),Z5750,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3491,(R Z7253 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R (R Z5332 u90 90) u93 93),Z1640,Z1640⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6558 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3750,Z7584,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4160 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z5005,Z935,Z935⟩,⟨(R Z1971 u104 104),Z5464,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2869 127),(R Z6870 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R Z5575 u93 93),Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R Z7077 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z557,(R Z4806 u76 76),Z557,Z557⟩,⟨Z1381,(R Z5243 u117 117),Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z5793,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3534,Z7308,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R Z4911 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5350 u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6727 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,Z7637,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4260 u90 90) u93 93),Z162,Z162⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5025 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5503 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5150 u84 84),Z1197,Z1197⟩,⟨(R u99 Z2232 99),Z5627,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3353,Z7124,Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R Z4831 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1450 30),Z5278,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2426 u63 63),Z5840,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3610,(R (R Z7448 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z798,Z4932,Z798,Z798⟩,⟨(R Z1760 u100 100),(R Z5379 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2640 116),(R Z6755 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3827,(R Z7742 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4299 u90 90) u117 117),Z287,Z287⟩,⟨(R u30 Z1078 30),(R Z5063 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2099 57),(R Z5536 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6940,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,(R (R Z4765 u76 76) u84 84),Z461,Z461⟩,⟨(R Z1231 u84 84),(R (R Z5194 u90 90) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2255,Z5718,Z2255,Z2255⟩,⟨Z3425,Z7188,Z3425,Z3425⟩⟩,⟨⟨Z682,(R Z4862 u76 76),Z682,Z682⟩,⟨Z1554,(R (R Z5313 u90 90) u93 93),Z1554,Z1554⟩,⟨Z2449,(R Z6254 u28 28),Z2449,Z2449⟩,⟨Z3696,Z7508,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1836 36),(R Z5398 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 Z2697 116),(R Z6794 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3975 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R (R Z5404 u90 90) u117 117),Z1874,Z1874⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6800 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z292,(R Z4308 u90 90),Z292,Z292⟩,⟨Z1088,(R Z5070 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z5542 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z6966 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4771 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5200 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2260 36),Z5726,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3437,Z7204,Z3437,Z3437⟩⟩,⟨⟨Z693,(R Z4868 u76 76),Z693,Z693⟩,⟨(R u127 Z1586 127),(R Z5319 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2472,Z6386,Z2472,Z2472⟩,⟨Z3713,(R Z7525 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4980,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5427 u93 93) u117 117),Z1928,Z1928⟩,⟨Z2826,(R (R Z6842 u28 28) u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R Z4403 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R Z5094 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2167,(R Z5561 u93 93),Z2167,Z2167⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7048 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4791 u76 76) u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1366 u28 28),(R Z5226 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5759,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4887 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5337 u90 90) u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6618,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R Z7593 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5012,Z943,Z943⟩,⟨(R Z1976 u104 104),Z5474,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6880 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5120 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u35 35),Z5600,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7084,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4816 u76 76) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨(R u126 Z2386 126),Z5799,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,(R (R Z7357 u28 28) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z770,(R Z4919 u84 84),Z770,Z770⟩,⟨(R u36 Z1727 36),(R Z5367 u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2596,(R Z6737 u68 68),Z2596,Z2596⟩,⟨Z3801,(R Z7691 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5038 u117 117),Z1032,Z1032⟩,⟨(R u36 Z2042 36),(R Z5513 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2949 121),Z6903,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4746 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R Z5163 u84 84),Z1206,Z1206⟩,⟨(R u36 Z2244 36),Z5636,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4849 u76 76),Z652,Z652⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5283,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2432,(R Z5970 u68 68),Z2432,Z2432⟩,⟨Z3654,Z7465,Z3654,Z3654⟩⟩,⟨⟨(R Z806 u76 76),(R Z4939 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 Z1803 99),(R Z5385 u90 90),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u116 Z2646 116),(R Z6766 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3833,(R (R Z7759 u28 28) u104 104),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3996 u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z4964,Z864,Z864⟩,⟨Z1893,(R Z5409 u90 90),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6808 u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4371 u93 93),Z296,Z296⟩,⟨Z1105,(R (R Z5075 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z5546 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z6982 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4776 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5204 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z5733,Z2271,Z2271⟩,⟨Z3446,Z7223,Z3446,Z3446⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4872 u76 76) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1598 127),(R (R Z5323 u90 90) u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2481,Z6434,Z2481,Z2481⟩,⟨Z3719,(R Z7541 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4984,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5440,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),(R (R Z6847 u28 28) u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4415 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5567 u93 93),Z2177,Z2177⟩,⟨(R u116 Z3106 116),Z7062,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1372,(R Z5230 u93 93),Z1372,Z1372⟩,⟨Z2334,Z5766,Z2334,Z2334⟩,⟨Z3512,(R Z7283 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4899 u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5343 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6718 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,(R Z7607 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5017 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z5482,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2905 116),Z6887,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4733 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5140 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z5609,Z2222,Z2222⟩,⟨Z3326,(R Z7097 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R Z4820 u76 76) u93 93),Z609,Z609⟩,⟨Z1427,Z5265,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z5817,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7401 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨Z1744,(R Z5371 u90 90),Z1744,Z1744⟩,⟨Z2605,(R (R Z6743 u68 68) u104 104),Z2605,Z2605⟩,⟨Z3808,(R Z7707 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4285 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),Z5048,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2054,(R (R Z5517 u93 93) u117 117),Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R Z4751 u76 76) u84 84),Z436,Z436⟩,⟨Z1217,(R Z5170 u84 84),Z1217,Z1217⟩,⟨Z2248,(R Z5648 u117 117),Z2248,Z2248⟩,⟨Z3385,(R Z7158 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z658 30),(R Z4853 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5289,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2438,Z6030,Z2438,Z2438⟩,⟨Z3663,Z7489,Z3663,Z3663⟩⟩,⟨⟨(R Z810 u76 76),(R Z4944 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5390 u90 90),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u99 Z2651 99),(R Z6779 u68 68),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3854,(R Z7803 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,(R Z4970 u93 93),Z879,Z879⟩,⟨Z1899,(R Z5415 u90 90),Z1899,Z1899⟩,⟨(R u126 Z2809 126),(R Z6818 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4384 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5080 u84 84) u90 90),Z1114,Z1114⟩,⟨Z2151,(R Z5551 u93 93),Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R Z4781 u76 76),Z503,Z503⟩,⟨(R u30 Z1305 30),Z5212,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5740,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4878 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1620 30),(R (R Z5329 u90 90) u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6538 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4131 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z4989,Z922,Z922⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨(R u127 Z2859 127),(R (R Z6858 u68 68) u104 104),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4532,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5106 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5572 u93 93),Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z7072 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,(R Z4803 u76 76),Z551,Z551⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨(R Z2344 u125 125),Z5777,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,Z7301,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4907 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5347 u90 90),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6723 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7624 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4255 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z973,Z5022,Z973,Z973⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5494,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6891 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z5146 u84 84),Z1193,Z1193⟩,⟨(R u99 Z2226 99),Z5617,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩,⟨⟨Z625,(R (R Z4824 u76 76) u93 93),Z625,Z625⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5270,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5829,Z2402,Z2402⟩,⟨Z3578,Z7419,Z3578,Z3578⟩⟩,⟨⟨Z787,Z4929,Z787,Z787⟩,⟨Z1757,(R Z5376 u90 90),Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R Z6751 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,(R Z7724 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z269,(R Z4292 u90 90),Z269,Z269⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5058 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z5533 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6928,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,(R (R Z4758 u76 76) u84 84),Z456,Z456⟩,⟨Z1228,(R Z5181 u84 84),Z1228,Z1228⟩,⟨Z2252,Z5714,Z2252,Z2252⟩,⟨Z3415,Z7169,Z3415,Z3415⟩⟩,⟨⟨(R u30 Z669 30),(R Z4859 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5296,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u127 Z2443 127),(R Z6082 u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3675,Z7497,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4948 u90 90) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u36 Z1829 36),(R Z5394 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u99 Z2659 99),(R Z6785 u68 68),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3861,Z7812,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4059 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z889,(R Z4974 u93 93),Z889,Z889⟩,⟨(R Z1921 u117 117),(R Z5423 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6831 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4392 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R (R Z5085 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5556 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7040,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,(R (R Z4786 u76 76) u90 90),Z519,Z519⟩,⟨(R Z1362 u28 28),Z5220,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5753,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3493,(R Z7256 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R (R Z5333 u90 90) u93 93),Z1649,Z1649⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6566 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,Z5007,Z938,Z938⟩,⟨(R Z1972 u104 104),Z5465,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2874 u117 117),(R Z6871 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4652,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z5112 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z5579 u93 93),Z2196,Z2196⟩,⟨(R u127 Z3257 127),Z7078,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z559,(R Z4810 u76 76),Z559,Z559⟩,⟨Z1384,Z5244,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z5794,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,Z7309,Z3545,Z3545⟩⟩,⟨⟨Z754,(R Z4913 u84 84),Z754,Z754⟩,⟨(R u36 Z1714 36),(R Z5363 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2587 116),(R Z6731 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3786,(R Z7638 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z194,(R Z4263 u90 90),Z194,Z194⟩,⟨(R (R Z994 u28 28) u52 52),Z5026,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5506,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2945 57),(R Z6896 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4742 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1200,(R Z5151 u84 84),Z1200,Z1200⟩,⟨(R u99 Z2233 99),Z5629,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3355,(R Z7129 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z647,(R Z4832 u76 76),Z647,Z647⟩,⟨(R u30 Z1453 30),Z5279,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3611,(R Z7449 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z799,(R Z4933 u117 117),Z799,Z799⟩,⟨(R Z1761 u100 100),(R Z5380 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z6756 u68 68),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3828,(R (R Z7743 u28 28) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4300 u90 90) u117 117),Z288,Z288⟩,⟨Z1079,(R Z5064 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z5537 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6942,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4766 u76 76) u84 84),Z462,Z462⟩,⟨Z1232,(R Z5195 u90 90),Z1232,Z1232⟩,⟨(R u36 Z2256 36),Z5719,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4863 u76 76),Z683,Z683⟩,⟨(R Z1578 u63 63),(R Z5314 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2454,(R Z6310 u28 28),Z2454,Z2454⟩,⟨Z3707,(R Z7512 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),Z4955,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R Z5399 u90 90) u117 117),(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R u36 (R Z1839 u35 35) 36) u52 52)⟩,⟨(R u116 Z2703 116),(R Z6795 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3979 u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4961,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,(R Z5405 u90 90),Z1877,Z1877⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z6801 u68 68) u104 104),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨Z293,(R Z4315 u93 93),Z293,Z293⟩,⟨(R u30 Z1093 30),(R Z5071 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2123 121),(R Z5543 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6972 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4773 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1242 57),(R Z5201 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z5727,Z2261,Z2261⟩,⟨Z3439,(R Z7205 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z696,(R Z4869 u76 76),Z696,Z696⟩,⟨(R u127 Z1588 127),(R Z5320 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6410 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,(R (R Z7526 u28 28) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4091,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z4981,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5428 u93 93),Z1931,Z1931⟩,⟨Z2828,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨Z2171,(R Z5563 u93 93),Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7049,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4792 u76 76) u90 90),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1368,(R Z5227 u93 93),Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),Z5762,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z7278 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4891 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5338 u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6626,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R Z7594 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4192 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5013,Z958,Z958⟩,⟨Z1977,Z5475,Z1977,Z1977⟩,⟨(R (R Z2902 u54 54) u64 64),Z6884,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4711 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5121 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 Z2217 99),Z5601,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7085 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4817 u76 76) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z5800,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R Z7358 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z771,(R Z4921 u90 90),Z771,Z771⟩,⟨Z1729,(R Z5368 u90 90),Z1729,Z1729⟩,⟨(R u116 Z2598 116),(R (R Z6738 u28 28) u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3803,(R (R Z7692 u28 28) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4279 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z5039,Z1044,Z1044⟩,⟨Z2044,(R Z5514 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6905,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4747 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1207,(R Z5165 u84 84),Z1207,Z1207⟩,⟨Z2245,Z5640,Z2245,Z2245⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨Z653,(R Z4850 u76 76),Z653,Z653⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5285,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u127 Z2433 127),(R Z5974 u68 68),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3656,(R Z7474 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z807 u76 76),(R Z4941 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1805 99),(R (R Z5386 u90 90) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6768 u68 68),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3835,(R (R Z7760 u28 28) u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3997 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z4966 u93 93),Z866,Z866⟩,⟨Z1894,(R Z5410 u90 90),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6810 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4372 u93 93),Z297,Z297⟩,⟨Z1106,(R (R Z5077 u84 84) u90 90),Z1106,Z1106⟩,⟨Z2131,(R (R Z5547 u93 93) u117 117),Z2131,Z2131⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6988,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z493,(R Z4777 u76 76),Z493,Z493⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5205 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2274,Z5735,Z2274,Z2274⟩,⟨Z3449,Z7227,Z3449,Z3449⟩⟩,⟨⟨(R Z703 u94 94),(R Z4873 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1600 u93 93),(R Z5324 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2484,(R Z6454 u28 28),Z2484,Z2484⟩,⟨Z3722,Z7542,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4125 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z4985,Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z5454,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),(R Z6848 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4460,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z5568 u93 93) u117 117),Z2180,Z2180⟩,⟨(R u116 Z3117 116),(R Z7063 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z547,(R (R Z4796 u76 76) u90 90),Z547,Z547⟩,⟨Z1373,(R (R Z5231 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3515,(R Z7284 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z740 71),(R Z4904 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5344 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6719 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,Z7608,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),Z5018,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z5485,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,Z6888,Z2908,Z2908⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4734 u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u71 Z1175 71),(R Z5141 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2223 99),Z5610,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3328,(R Z7102 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R Z4821 u76 76) u93 93),Z615,Z615⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5266,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z5818,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,Z7407,Z3574,Z3574⟩⟩,⟨⟨Z779,Z4926,Z779,Z779⟩,⟨Z1746,(R Z5373 u90 90),Z1746,Z1746⟩,⟨Z2611,(R Z6744 u68 68),Z2611,Z2611⟩,⟨Z3809,Z7708,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z247,(R Z4287 u90 90),Z247,Z247⟩,⟨(R Z1072 u117 117),(R Z5051 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5518 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z6922 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R (R Z4752 u76 76) u84 84) u90 90),Z440,Z440⟩,⟨Z1222,(R Z5172 u84 84),Z1222,Z1222⟩,⟨Z2249,Z5709,Z2249,Z2249⟩,⟨Z3386,(R Z7163 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4854 u76 76),Z663,Z663⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5292,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u127 Z2439 127),Z6046,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z811,(R Z4945 u90 90),Z811,Z811⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z5391 u90 90),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u99 Z2655 99),(R Z6780 u68 68),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3858,Z7805,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4051 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4971 u93 93),Z882,Z882⟩,⟨Z1902,(R Z5418 u93 93),Z1902,Z1902⟩,⟨(R u126 Z2812 126),(R (R Z6819 u28 28) u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4387 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R (R Z5081 u84 84) u90 90),Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5552 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6997 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z514,(R Z4782 u76 76),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),Z5213,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2291 u76 76),Z5741,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3472,(R Z7251 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4879 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R Z5330 u90 90) u93 93),Z1637,Z1637⟩,⟨(R Z2503 u128 128),(R (R Z6550 u28 28) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3738,Z7574,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4136 u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5002,Z924,Z924⟩,⟨Z1968,Z5461,Z1968,Z1968⟩,⟨(R u127 Z2860 127),(R Z6859 u68 68),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4539 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R (R Z5573 u93 93) u117 117),Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z7074,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z553,(R Z4804 u76 76),Z553,Z553⟩,⟨Z1377,Z5239,Z1377,Z1377⟩,⟨(R Z2345 u125 125),Z5780,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z7303,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R Z4908 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6725 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7627,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4256 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z976,Z5023,Z976,Z976⟩,⟨(R u71 Z2018 71),Z5496,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4738 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1194,(R Z5148 u84 84),Z1194,Z1194⟩,⟨Z2228,(R Z5621 u117 117),Z2228,Z2228⟩,⟨Z3351,(R Z7118 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z629,(R Z4828 u76 76),Z629,Z629⟩,⟨(R (R Z1445 u76 76) u84 84),Z5271,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2408,Z5838,Z2408,Z2408⟩,⟨Z3579,(R Z7445 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z788,Z4930,Z788,Z788⟩,⟨Z1758,(R Z5377 u90 90),Z1758,Z1758⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6753 u68 68),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3825,(R Z7735 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z270,(R Z4295 u90 90),Z270,Z270⟩,⟨Z1076,(R (R Z5059 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z5534 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R (R Z4761 u76 76) u84 84),Z459,Z459⟩,⟨(R Z1229 u84 84),(R (R Z5188 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2253 36),Z5715,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3422,(R Z7178 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z679,(R Z4860 u76 76),Z679,Z679⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5300,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u127 Z2444 127),(R Z6130 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3677,(R Z7502 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),(R Z4949 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1831 36),(R Z5395 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2693 116),(R (R Z6788 u68 68) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3862,(R Z7834 u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R Z4975 u93 93) u117 117),Z897,Z897⟩,⟨(R Z1923 u117 117),(R Z5424 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z6834 u68 68) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4396 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R (R Z5086 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2163,(R Z5557 u93 93),Z2163,Z2163⟩,⟨(R u121 Z3059 121),Z7042,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R (R Z4788 u76 76) u90 90),Z531,Z531⟩,⟨(R Z1363 u28 28),(R Z5222 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5754,Z2295,Z2295⟩,⟨Z3498,Z7261,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4884 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5334 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z6606,Z2507,Z2507⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5008 u117 117),Z940,Z940⟩,⟨(R Z1973 u104 104),Z5466,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R (R Z6874 u68 68) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4667,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u35 35),(R (R Z5582 u93 93) u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7079,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z561,(R Z4811 u76 76),Z561,Z561⟩,⟨Z1386,Z5245,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z5796,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,Z7316,Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z4914 u84 84),Z758,Z758⟩,⟨(R u36 Z1723 36),(R Z5364 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2589 116),(R Z6733 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3787,Z7639,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z5033,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z5510 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4743 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1201,(R Z5155 u84 84),Z1201,Z1201⟩,⟨Z2238,Z5630,Z2238,Z2238⟩,⟨Z3357,(R (R Z7132 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4834 u76 76) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1455 30),Z5280,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2429,Z5845,Z2429,Z2429⟩,⟨Z3613,(R Z7452 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z800,Z4934,Z800,Z800⟩,⟨(R Z1762 u100 100),(R Z5382 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2643 116),(R (R Z6759 u68 68) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3829,(R Z7744 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z289,(R Z4303 u90 90),Z289,Z289⟩,⟨(R u30 Z1081 30),(R Z5065 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2115 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4768 u76 76) u90 90),Z473,Z473⟩,⟨(R Z1233 u84 84),(R Z5197 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2257 36),Z5720,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3428,(R Z7197 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z687,(R (R Z4864 u76 76) u117 117),Z687,Z687⟩,⟨(R Z1579 u63 63),(R Z5316 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,(R Z6362 u28 28),Z2459,Z2459⟩,⟨Z3708,Z7513,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),Z4956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u36 (R Z1843 u35 35) 36) u52 52),(R Z5400 u90 90),(R (R u36 (R Z1843 u35 35) 36) u52 52),(R (R u36 (R Z1843 u35 35) 36) u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z6796 u28 28) u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
