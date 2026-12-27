import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870489734168604) (lf 7305793463174249873470) (lf 90117)) (node (lf 55528894308389) (lf 954857684640038952) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1008922871206674490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666798638) (lf 7453223270889304653832) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 79791760605864921497911300) (lf 7113965575) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 1008900880973856812) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1008922871206674504) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 882782497342226444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570224147) (lf 123154362794056) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 117653516009524) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 1103472077786349576) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 891795194289324054) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 1035913683047710748) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 125351439925300) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 134703463465030) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 9328721960) (lf 8781623065464292442182) (lf 1597573)) (node (lf 56628540203047) (lf 7113965608) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480331) (lf 1080987063388209210) (lf 15906480331) (lf 15906480331)) (node (lf 1974509) (lf 7231916385199915925512) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 1080963975456096310) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1035922479140782124) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1117015860944044104) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 891813890684928012) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 1008923973604081750) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 105560230330420) (lf 135802505322647) (lf 135802505322647)) (node (lf 990912328639266970) (lf 1103478675124649996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473717) (lf 8191246163922941165590) (lf 3473717) (lf 3473717))) (node (node (lf 120956816408716) (lf 918820090991296540) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734143692867) (lf 1035927976698921014) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 6124949611188743929864) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391851) (lf 891813892429758502) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 864785690750451719) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 981890277923356712) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 105560230395968) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 119852807700491) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 1116987273641525292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068487) (lf 9150611993433217990732) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 882786895388737556) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 774704900767809564) (lf 14429905047) (lf 14429905047)) (node (lf 483381) (lf 1008918473160097844) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 1103500666028621846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 855774093314916384) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 8486367050803601473564) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 8412697182392592056374) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 7453151213295266594824) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 8781623047872106397734) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 112159514787892) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1117010363385823272) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8043744292016778559552) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 7231790286609372577804) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 918839882200645639) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 864791188308672564) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882121) (lf 9150593984532266614870) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 118759605059732) (lf 7822194192156302082076) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575599) (lf 1035945568885194804) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 1103500666968145956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 972885277557686304) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 116553870278714) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 738665108095631368) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235328007) (lf 7453376415266868084784) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 155655) (lf 1116978478555529244) (lf 8191246185913173721150) (lf 155655)) (node (lf 125905692565637) (lf 1035922479140667432) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1008923970718318650) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194287) (lf 6494001586253917896712) (lf 16175194287) (lf 16175194287))) (node (node (lf 221195) (lf 131948911951883) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1080958476085526572) (lf 1433647) (lf 1433647)) (node (lf 1531272257522401300) (lf 981902372551442504) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16376496348) (lf 6493992581253686394892) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161191059) (lf 954875280248963148) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 126450682773556) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 1103489669972656136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 8191102048734865047574) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 819740897981153308) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1117019159478976564) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 1103500669115629636) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490145) (lf 7453376408669798318116) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 4832313384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1080989262411497530) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 855785093397463048) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 105557411708939) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 864785691287486508) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 126450951569480) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 1026943869403299936) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 116553870278708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1103500665357533196) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 891797393312579610) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 1008892084880883740) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 954863182198407222) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 7305541231908302716936) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539307) (lf 1071957877524906022) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 117653516124200) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 7896125303430559924288) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 123154631229498) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8412670155297269645356) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 8412679184486756958292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 8191093040436098662420) (lf 3326221) (lf 3326221))) (node (node (lf 10134659209) (lf 85766739132444) (lf 10134659209) (lf 10134659209)) (node (lf 532525) (lf 1080976068271767604) (lf 532525) (lf 532525)) (node (lf 12913148743045081579550) (lf 134701180551200) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457353) (lf 882796790993436704) (lf 3457353) (lf 3457353))) (node (node (lf 53328528793629) (lf 918820090991411228) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 105557948629050) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712081639) (lf 5682272789415183171592) (lf 16712081639) (lf 16712081639)) (node (lf 3252619) (lf 7969876238833885413418) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 117656804573236) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1026943867054456872) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 9150548936441364922432) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 8191020978444014092300) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 963875882433953856) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 963870381587218484) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1117010363385987158) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7969876226739257507860) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1008926169741606964) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 1103490771497566246) (lf 15101321433) (lf 15101321433)) (node (lf 3424599) (lf 972886377069330464) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 8412679153700431380508) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 125351037042746) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 855758700152094728) (lf 16175177901) (lf 16175177901)) (node (lf 116557292929035) (lf 7969903263730184568880) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 286739) (lf 9060122664) (lf 8781541999571487998020) (lf 286739)) (node (lf 125355399856260) (lf 3892740136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1117010363385823290) (lf 1679437) (lf 1679437)) (node (lf 24696987758) (lf 7453232278088559411208) (lf 24696987758) (lf 24696987758))) (node (node (lf 1269899) (lf 136348770959412) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 864785690750566444) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 1117010363385823304) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510730462) (lf 7305658327697637818380) (lf 16510730462) (lf 16510730462))) (node (node (lf 12013756563) (lf 112157300195339) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 105557948629044) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 1103503963624030216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 882806692101259286) (lf 3260715) (lf 3260715))) (node (node (lf 2214830093) (lf 7896026204447548293148) (lf 2214830093) (lf 2214830093)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 1103500669249847366) (lf 15369789637) (lf 15369789637)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 131950724382760) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 123151745237032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480325) (lf 1117024657037197370) (lf 15906480325) (lf 15906480325)) (node (lf 811059) (lf 999900281473581064) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 4832313355) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 9150539935839179931724) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 1035953267681312868) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 125351037042740) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 134702523645972) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 891813891624452122) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 1116978477548388380) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 100062672257078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 8781280757807751200776) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 8191237165519779430438) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 100064886702132) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 954875276826345512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16175079569) (lf 8855355995265201438784) (lf 16175079569) (lf 16175079569)) (node (lf 2007253) (lf 5682263784414951669772) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 7114014731) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 8265123224305089069100) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 8412724220483030745172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 7969741118750436147220) (lf 3260687) (lf 3260687))) (node (node (lf 14563860617) (lf 1026906483658653724) (lf 14563860617) (lf 14563860617)) (node (lf 368669) (lf 1008922871206674484) (lf 368669) (lf 368669)) (node (lf 15101321431) (lf 134703328296992) (lf 15101321431) (lf 15101321431)) (node (lf 3293515) (lf 101166881308704) (lf 3293515) (lf 3293515))) (node (node (lf 10625612834976808796176) (lf 1008892084880998428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47834058006599) (lf 981890277923356730) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108011748) (lf 7231799291609604079624) (lf 16108011748) (lf 16108011748)) (node (lf 3449251) (lf 882806693846089776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 123154362794036) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 8412724209487914467392) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 1035933476472012864) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1035927976698888244) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1117012562409242714) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 7969885233938512265236) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 864776894657495068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 1080983764853276724) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1103489672254357546) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 7231871364596804927524) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 136347495497786) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994217999302828) (lf 972852292208558088) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 85765396856839) (lf 891820490707484740) (lf 85765396856839) (lf 85765396856839))))) (node (node (node (node (lf 1106053) (lf 100059182333963) (lf 7969903275824812474438) (lf 1106053)) (node (lf 30239321546787) (lf 117653515960360) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495237412451287052) (lf 1080983764853276730) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696987696) (lf 6494019600652427411464) (lf 24696987696) (lf 24696987696))) (node (node (lf 80999653353768227677749252) (lf 100064618414134) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 963864884029112364) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 119853881704520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135255903944894) (lf 828759097855049740) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 46732801187861) (lf 1026937272333533268) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 981890277923356724) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1103466580496564236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 819740901202378780) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 963870381587251254) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 5534653800828964536328) (lf 15906676933) (lf 15906676933)) (node (lf 3408231) (lf 7305703377987562766374) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 94561490010123) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 105557948629032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 981890277923422272) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7453367386077380771848) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 116557561364538) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 954857684640268332) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 981896876067078220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 7231817312605183361044) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 131950724382826) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 136347495497780) (lf 3959775259) (lf 3959775259)) (node (lf 8265136760400524181660) (lf 1103472078725873686) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195205) (lf 7969885237237047148570) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 7896071240443822080028) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 8043744286519220420662) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 6493920521460625080328) (lf 16577781959) (lf 16577781959)) (node (lf 3441009) (lf 8191246172719034187814) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074117765) (lf 9060286516) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 1008922871206674472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131956429389968) (lf 8265096213702441074752) (lf 131956429389968) (lf 131956429389968)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 136348770959418) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 9150611975841031946284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106603593) (lf 8265123247394833252438) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 7231916391796985692180) (lf 3195157) (lf 3195157))) (node (node (lf 14564139157) (lf 774704901707366428) (lf 14564139157) (lf 14564139157)) (node (lf 96111964126363120197550110) (lf 1117009263874179124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 1103478676735262756) (lf 14967070879) (lf 14967070879)) (node (lf 3457357) (lf 108863999754272) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 8043699236229295472668) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 105560230330426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 8191029983444245594120) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 7305793455477668479024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134925950981) (lf 125353654517812) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304007577765) (lf 918828887084269612) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 981896874993221704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 738667307118886924) (lf 25233924214) (lf 25233924214))) (node (node (lf 1543675923) (lf 116557292929096) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 105557411708980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885015) (lf 1103463281693196296) (lf 16711885015) (lf 16711885015)) (node (lf 3244321) (lf 8191327227616722354196) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 963856087936040988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567408) (lf 123152416636980) (lf 12953567408) (lf 12953567408)) (node (lf 15504023779) (lf 1103500667773452336) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 828759099465662500) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061188648968) (lf 112157300195386) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 62129856929839) (lf 6272631650169745866760) (lf 62129856929839) (lf 62129856929839)) (node (lf 85771235573788) (lf 972886383511928902) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 155653) (lf 1008892087498440732) (lf 8191237178713918963774) (lf 155653)) (node (lf 55528894341157) (lf 963864884028997672) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 116555346772026) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143398363182) (lf 7969732104954111623176) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9740205152083120300038) (lf 9060565044) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907596) (lf 1026915279751774252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522516036) (lf 1026937269984591944) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 891789696731185164) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 125353386082376) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 119852807700532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 1103473177297993736) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 85769020932124) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1080989262411497524) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 134704671424600) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 891813892295540772) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138823) (lf 112155286634507) (lf 8781650087062056714310) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 131948911951912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 1117015860944044090) (lf 13758980237) (lf 13758980237)) (node (lf 16175177905) (lf 7305703361494888349704) (lf 16175177905) (lf 16175177905))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 94565114003500) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1035953265466703944) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 8191210129628363997196) (lf 3260675) (lf 3260675))) (node (node (lf 14295408787) (lf 1035945571099918422) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1080969471201902644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 134702523580428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 738675003700281370) (lf 3506485) (lf 3506485))) (node (node (lf 120956816359564) (lf 954848888547131420) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042021443) (lf 100062672142390) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 909828290939273254) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1026926274868150312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 1080969471201968192) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7969885227341442498568) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 119856096297018) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 9150621000632472748108) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 891794094777696276) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 85765396955164) (lf 100615985488019) (lf 100615985488019)) (node (lf 483373) (lf 1026932871938015284) (lf 483373) (lf 483373)) (node (lf 105784551419033653416149022) (lf 134700509429786) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 891802890870751264) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 864776897476165660) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 8855419040162426601526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 7305703380186586021930) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 116557292929076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 8265105220901695832128) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 100060390408244) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 8855464093750886432854) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 7305766418486741418004) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 7895981168451274506268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575583) (lf 117654858416180) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818520) (lf 1103478676869480486) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473749) (lf 999906875724562464) (lf 3473749) (lf 3473749))) (node (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 117661100425350) (lf 117653516124218) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630361895557480490) (lf 747672307484590088) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85770966892555) (lf 7969885249331675054128) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 155659) (lf 94567060045864) (lf 8781541996272953114686) (lf 155659)) (node (lf 94569074278532) (lf 94565113888808) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 1035945568885194810) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 131950724382772) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1008923970718318664) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577847487) (lf 6272640659568023879692) (lf 16577847487) (lf 16577847487))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 7114014772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 1103490769484300296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 828759098526138390) (lf 3457321) (lf 3457321))) (node (node (lf 1946378261) (lf 819740898920677404) (lf 1946378261) (lf 1946378261)) (node (lf 13624713411) (lf 131948912394292) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1103503967650562116) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 125353386082344) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 116553870164008) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 1117018059967332410) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 882806691161735176) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 105562444922938) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 131948912394312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7969885229540465754124) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 117653516124212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1103472078591655956) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 909811792090497050) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 1026906483658801180) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692805) (lf 981884780365283382) (lf 46734143692805) (lf 46734143692805)) (node (lf 13208400242012120989734) (lf 7453115184498247565320) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162479) (lf 7305793449980110340134) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 119852807815208) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079629) (lf 8265060184905422045248) (lf 16175079629) (lf 16175079629)) (node (lf 1108019663920054450) (lf 8191327221019652587528) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 125351036928011) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 8486457131592242069548) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 9150548947436481200212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 12416376981) (lf 918820090991149084) (lf 12416376981) (lf 12416376981)) (node (lf 532509) (lf 1117004865827602484) (lf 532509) (lf 532509)) (node (lf 123710025195735) (lf 134701314785312) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 891803990382395424) (lf 3162443) (lf 3162443))) (node (node (lf 53328528777233) (lf 954848888547246108) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 918839882200645690) (lf 1630279) (lf 1630279)) (node (lf 16712081637) (lf 675614713043927048) (lf 16712081637) (lf 16712081637)) (node (lf 3375481) (lf 7453376411968333201450) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 117653515960331) (lf 319495) (lf 319495)) (node (lf 3288702989) (lf 1117018059967332392) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 8412697187890150195264) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 8781316788803793485836) (lf 2023639) (lf 2023639))) (node (node (lf 9731940489) (lf 963875879145439243) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 981884780365135924) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438565960) (lf 8486529214475047567450) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162395) (lf 8191237155624174780436) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 8855211860285916020764) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1026940568519524404) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 1103500667102363686) (lf 15101305049) (lf 15101305049)) (node (lf 3178841) (lf 999907975236206624) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 126450682888250) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 882780298318970888) (lf 15906676941) (lf 15906676941)) (node (lf 117656804573195) (lf 8191327243009885143088) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 548883) (lf 3489988619) (lf 7969903274725300846660) (lf 548883)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1008926169741606970) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 7969741112153366380552) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 100059450884107) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 94562832302124) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1008926169741606984) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510730430) (lf 7453232280287582666764) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161240211) (lf 963886877550231636) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 918839882200645684) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350227) (lf 1103512759717183496) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309867) (lf 891813891356016662) (lf 3309867) (lf 3309867))) (node (node (lf 1946329101) (lf 8043600157037493141532) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 100060390441014) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 1103503967784779846) (lf 15369789605) (lf 15369789605)) (node (lf 3457381) (lf 7231889380094826070054) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 7114014760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 918839882200711232) (lf 13758931085) (lf 13758931085)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 9328721978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8043744298613848326220) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 1080990363735162982) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 126450682888244) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1103489670777962516) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 972878684917268506) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 864776895194464284) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1116992771199664182) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527)) (node (lf 3309935) (lf 8781532975879558823974) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 3892740107) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1117004865827602472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107962572) (lf 9150503900445091135552) (lf 16107962572) (lf 16107962572)) (node (lf 2023543) (lf 666609712812425228) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 9329000506) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 8855419034664868462636) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 9150593983432754987092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 8191102047635353419796) (lf 3293455) (lf 3293455))) (node (node (lf 14564139159) (lf 1116978477548240924) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 1026937269984591924) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 134703462531104) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342667) (lf 882802288551657504) (lf 3342667) (lf 3342667))) (node (node (lf 10625756950164884652048) (lf 1035913683047874588) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151028807) (lf 1008911876090232890) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644882660) (lf 7305586267904576503816) (lf 16644882660) (lf 16644882660)) (node (lf 3473785) (lf 891813893100847152) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 123154631229492) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 94561892728876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7231817308207136849932) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 1116998269764829248) (lf 1187977) (lf 1187977)) (node (lf 100067571941522) (lf 100062672109620) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564384981) (lf 9150612004428334268512) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 8191246162823429537812) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 85766739230748) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 1117012562409111604) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 134702523875376) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 7305658340891777351716) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665412) (lf 954875276826345530) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1957999) (lf 999873890375434248) (lf 1957999) (lf 1957999)) (node (lf 85765396856843) (lf 999906881764573252) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1138821) (lf 9328607272) (lf 8191264204709729747014) (lf 1138821)) (node (lf 30239724216359) (lf 119852807651368) (lf 30239724216359) (lf 30239724216359)) (node (lf 182524098150412) (lf 1117012562409111610) (lf 182524098150412) (lf 182524098150412)) (node (lf 1974511) (lf 7305676339897124077576) (lf 1974511) (lf 1974511))) (node (node (lf 81000833945388945089052676) (lf 954863185621057590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 981879282807029804) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 1117012562409111624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 7231916387398939181068) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 1035944471588290644) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841239) (lf 1008911876090232884) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 134699569905676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244337) (lf 7969876227838769135638) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 9150404801462079504412) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 981884780365168694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 5682227753418909384712) (lf 15906676901) (lf 15906676901)) (node (lf 3424615) (lf 7969786164642314584102) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 94567328546860) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 918839882200645672) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 1008911876090298432) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 7969876220142187741192) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 117653516009479) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 963864884029227052) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 8412724216084984234060) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 7453178241490100633620) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 136347495776263) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 954875276826345524) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 7969903251635556663322) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 8043645193033766928412) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 828743704423596040) (lf 16577781927) (lf 16577781927)) (node (lf 3457393) (lf 8781541983078813581350) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 4832264203) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 1026937269984591912) (lf 95669055742090) (lf 95669055742090)) (node (lf 16107962512) (lf 8412670166292385923136) (lf 16107962512) (lf 16107962512)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206245867654) (lf 105557948628999) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1080961229026328720) (lf 1116987273641803820) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 8855419057754612645974) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 7305703368091958116372) (lf 3227925) (lf 3227925))) (node (node (lf 14564139145) (lf 7084324429206577840156) (lf 14564139145) (lf 14564139145)) (node (lf 11732417495893935505438) (lf 981902372551442484) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967038111) (lf 134702523777060) (lf 14967038111) (lf 14967038111)) (node (lf 3490125) (lf 882809985133166624) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 8486421093999130017820) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1080969471201902650) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 693629111553441800) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 7453367408067613327408) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 126452897726516) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 954857684640104492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1117004865827602504) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 747674506507845644) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 116557561364552) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 4832313396) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1103464381204840456) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 7231817313704694988822) (lf 3277089) (lf 3277089))) (node (node (lf 981871590655615114) (lf 981870486713958428) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953518256) (lf 1080987063388209204) (lf 12953518256) (lf 12953518256)) (node (lf 15369789635) (lf 1103512762401538096) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 7231916400593078714404) (lf 3162463) (lf 3162463))) (node (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1117004865827602490) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 828752500516749320) (lf 62129856897071) (lf 62129856897071)) (node (lf 85771235688476) (lf 999907981276201030) (lf 85771235688476) (lf 85771235688476)))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 7453376422963449479230) (lf 286725)) (node (lf 88253503491431971867082756) (lf 981879282806915112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 1080980466318344250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 8781388844198808289288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79174032212100) (lf 7113965579) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1035922479140732972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522515988) (lf 116555346772040) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 909804095509102604) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 126452897726536) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 123151745237044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1103478674856214536) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 7231871356900223533078) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1080949679992504348) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 1117018059967332404) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 909828290805055524) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 136347495333928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 1035953265466703930) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177905) (lf 7453277314084833198088) (lf 16175177905) (lf 16175177905))) (node (node (lf 112711552868493) (lf 1116992772475125814) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 1080958476085575724) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 125351439925320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 7305793435686459179020) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 1080981567373705302) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 1116998268757737524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1103489670241091596) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 101165404782618) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 963856087936090140) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1080963973643714614) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 828739306377019400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 972878685722574886) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 94567328710700) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 1116998268757737512) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989319) (lf 1116998268757803072) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 123151745236999) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 7896161321232462676012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653068439) (lf 1117004865827848268) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 909808493555613716) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 85765799608348) (lf 118209782145171) (lf 118209782145171)) (node (lf 483357) (lf 1035940071326974004) (lf 483357) (lf 483357)) (node (lf 12913153249393756520478) (lf 1103472078994309146) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3342663) (lf 792724797103849504) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 8855301932278463594524) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128805) (lf 8191020976244990836744) (lf 16175128805) (lf 16175128805)) (node (lf 3424627) (lf 891813892698193962) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 116553870114827) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1026940568519524392) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8412679173491640680512) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 954868679756480519) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 918834384642424884) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 9150611998930776129622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 118759605059720) (lf 8264916049926136627228) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819292335) (lf 1080981565829988404) (lf 12819292335) (lf 12819292335)) (node (lf 193520556769312) (lf 134702523793446) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490133) (lf 1071964470836232224) (lf 3490133) (lf 3490133))) (node (node (lf 6644097059) (lf 8855392004271011168284) (lf 6644097059) (lf 6644097059)) (node (lf 126457193447558) (lf 119852807815226) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 792708304429383688) (lf 16175177957) (lf 16175177957)) (node (lf 9060024331) (lf 8191246178216592326704) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 7453376426261984362564) (lf 286731)) (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 119860459298954) (lf 117654858416186) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957436235950) (lf 7231871349203642138632) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 614411) (lf 136348502523956) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 819749694074175532) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1026938369496236104) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577716415) (lf 828753600296828940) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013723795) (lf 1026932874287022156) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 131948912001076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 1103492968507588616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 7231916392896497319958) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 136347495776308) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103512763743715396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 8191246171619522560036) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 117653516009512) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 1117019159478976570) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 891813890416492552) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 4832313351) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 7896071249239915102252) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 136347495776328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 7231799298206673846292) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 119852807815220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1103473178103300116) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 828753601236353050) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 85769020981276) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1008906378532159542) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 7969624018563054534664) (lf 16040911075) (lf 16040911075)) (node (lf 3211631) (lf 7453367402570055188518) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630814725) (lf 100064618266676) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7114129448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101173905) (lf 8412634137495366893632) (lf 15101173905) (lf 15101173905)) (node (lf 2040053) (lf 8781623031379431981064) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 125353654517818) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 9150539918246993887276) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 8855419056655101018196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 7231871355800711905300) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 963856087935942684) (lf 14563860629) (lf 14563860629)) (node (lf 434221) (lf 963886874261880884) (lf 434221) (lf 434221)) (node (lf 15101321435) (lf 134701985955872) (lf 15101321435) (lf 15101321435)) (node (lf 3195211) (lf 972868784883023904) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 963856087936204828) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 954868679756480570) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355549855972) (lf 6124994647185017716744) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408249) (lf 8781541985277836836906) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 119852807651339) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 136347495776296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 8855419045659984740416) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 7231799293808627335180) (lf 2023607) (lf 2023607))) (node (node (lf 11879456909) (lf 981890281211904064) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1008906378532012084) (lf 3691405331) (lf 3691405331)) (node (lf 12691900407449987498056) (lf 8855464095949909688410) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195163) (lf 8781532965983954173972) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 819740897712701468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1035947767908483124) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095064) (lf 1103503965637296166) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227993) (lf 1071965570347876384) (lf 3227993) (lf 3227993))) (node (node (lf 15235063971) (lf 8486484144393913319452) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 7114129466) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 891787497707929608) (lf 15906676909) (lf 15906676909)) (node (lf 123154362793995) (lf 882809992917844030) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548899) (lf 9328558120) (lf 8191327254005001420868) (lf 548899)) (node (lf 125355869642884) (lf 4832264232) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098199620) (lf 1026940568519524410) (lf 182524098199620) (lf 182524098199620)) (node (lf 202317723713584) (lf 8191102041038283653128) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1663115) (lf 100064886734902) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 918828887084318764) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1026940568519524424) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510599358) (lf 7969741114352389636108) (lf 16510599358) (lf 16510599358))) (node (node (lf 7748434236364146507923) (lf 963886874261880843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 954868679756480564) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 972878684648833046) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 8264961085922410414108) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 918834384642457654) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681061) (lf 1103512763877933126) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 136347495235595) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 131948912001064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738445) (lf 954868679756546112) (lf 14832738445) (lf 14832738445)) (node (lf 1666396739890462770) (lf 7305766411889671651336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139275) (lf 112159514787898) (lf 139275) (lf 139275)) (node (lf 26941189365801) (lf 8855301941074556616748) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881943) (lf 9150548943038434689100) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 6493947549655459119124) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 1117019160485757030) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 7114129460) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1103490770289606676) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7305793443383040573466) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 7527136358968959959068) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8265096208204882935862) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 666607513789169672) (lf 16040911047) (lf 16040911047)) (node (lf 3342703) (lf 7453376409769309945894) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 9328607284) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 963886874261880872) (lf 96218878664867) (lf 96218878664867)) (node (lf 15034056848) (lf 7896161332227578953792) (lf 15034056848) (lf 15034056848)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 131950724382778) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 8412724198492798189612) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 9150611997831264501844) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 8781397857995132813332) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 774704901304713244) (lf 12416360585) (lf 12416360585)) (node (lf 35738356244535) (lf 116555346772020) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 134704670638112) (lf 15101321375) (lf 15101321375)) (node (lf 3375437) (lf 891809487940616224) (lf 3375437) (lf 3375437))) (node (node (lf 10625756967207516225552) (lf 1116978477548503068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1026926274868150330) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644964582) (lf 7453160220494521352200) (lf 16644964582) (lf 16644964582)) (node (lf 3506553) (lf 972878686393663536) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 125353386082356) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 864785690750517292) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 1116998268758081600) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 1450129) (lf 112159246352456) (lf 1450129) (lf 1450129)) (node (lf 3557187621) (lf 1080963973643681844) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930391) (lf 1080989262411546724) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178785) (lf 8781541973183208931348) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 918820090991247388) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 1026943867054456884) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 1103489672657010736) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 9150666010240467468316) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 981896874993221690) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856929895) (lf 1071931485487104008) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235524636) (lf 1071964475802632260) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204357) (lf 105562176487464) (lf 8781560015069509140550) (lf 1204357)) (node (lf 56628540153895) (lf 123151745187880) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980293) (lf 1026943867054456890) (lf 13758980293) (lf 13758980293)) (node (lf 16175194289) (lf 7453250292487068925960) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1008900880973905964) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 1026943867054456904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 1117009264881107028) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 1026926274868150324) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 1103472078054785036) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309873) (lf 8191237156723686408214) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 864776894657544220) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1008906378532044854) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 630578716770140168) (lf 15369543845) (lf 15369543845)) (node (lf 3457383) (lf 855785095410728998) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 94561892663307) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 954868679756480552) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1026926274868215872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 8191237149027105013768) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 117653516009483) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 1008900880974020652) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 9150593979034708475980) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 8191048004439824875540) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 136348770959466) (lf 12282224791) (lf 12282224791)) (node (lf 11584834533905444192282) (lf 963882476215304244) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 1103489670912180246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 747687700647411744) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 8486466144289054965814) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 7969903258232626429990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 9328721972) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 1117009263874179112) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 105562176553024) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 9150666019036560490540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 9150566962934502342742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 7969786154746709934100) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 774704902646890524) (lf 101165137297544) (lf 101165137297544)) (node (lf 11732417495893667069982) (lf 1008923970718318644) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926708973726) (lf 1103489671851704356) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375445) (lf 891817184522125344) (lf 3375445) (lf 3375445))) (node (node (lf 3422855203) (lf 918820093004709916) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 1116998268757737530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 828747002958528520) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 7969876242132420296752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061023700435124228) (lf 126450682724363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 963864884029063212) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 963886874261880904) (lf 48933972369477) (lf 48933972369477)) (node (lf 25233924184) (lf 792710503452639244) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 117656804573256) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 112155286782004) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 1103466580228128776) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 7305604289999667413014) (lf 3195173) (lf 3195173))) (node (node (lf 981870491076804746) (lf 1008892084880834588) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 134702926594110) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 7305703376888051138596) (lf 3211615) (lf 3211615))) (node (node (lf 29140078370853) (lf 864785690750451752) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 963886874261880890) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 7231862342004387381256) (lf 61030076833839) (lf 61030076833839)) (node (lf 954848891969896476) (lf 1071965575314260038) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 548869) (lf 1035913685262712860) (lf 7969885257028256448574) (lf 548869)) (node (lf 125905692565667) (lf 1008900880973791272) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1117009263874179130) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194343) (lf 6272640657369000624136) (lf 16175194343) (lf 16175194343))) (node (node (lf 106507) (lf 9329000500) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 94565113954348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531270608053633044) (lf 1117009263874179144) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 6125057699778824273932) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 9329000520) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 125351036928052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 134702523547656) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 1116978477548339228) (lf 2214830107) (lf 2214830107)) (node (lf 6644359235) (lf 126450951569460) (lf 6644359235) (lf 6644359235)) (node (lf 195719848542276) (lf 1103492972534120516) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440993) (lf 1071957877390688292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 105557411708968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871749) (lf 125351439925306) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974449) (lf 7969786148149640167432) (lf 1974449) (lf 1974449))) (node (node (lf 95118293049477) (lf 105557411708935) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1116987273641410604) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1117018059967332424) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7969876222341210996748) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 1117010364392734806) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 112155286896692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1103490769752735756) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 882790193923620890) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 981870486714007580) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1116992771199549494) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506539) (lf 999900283486847014) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 918828887084204043) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 116553870278696) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7822338327135587500096) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 123151745237003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 8265096202707324796972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804116066455) (lf 8265105231896812109908) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 999880487445200916) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 864776894657396764) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532533) (lf 112157300195380) (lf 532533) (lf 532533)) (node (lf 12913153249393488019486) (lf 1103490770692259866) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408201) (lf 101166210138144) (lf 3408201) (lf 3408201))) (node (node (lf 35736342749213) (lf 9150449837458353291292) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 9150620988537844842550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 8781316786604770230280) (lf 16711999717) (lf 16711999717)) (node (lf 3539315) (lf 7305793452179133595690) (lf 3539315) (lf 3539315)))) (node (node (node (lf 73735) (lf 116557561364532) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1117012562409111592) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8855401031261475225664) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 954868679756480523) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 954863182198259764) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 9150621006130030886998) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463))) (node (node (lf 118759605043336) (lf 8412490002516081475612) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819292319) (lf 1117010363385823284) (lf 12819292319) (lf 12819292319)) (node (lf 15101321437) (lf 1103489671985922086) (lf 15101321437) (lf 15101321437)) (node (lf 3359063) (lf 909835981346619424) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121478) (lf 123151745351738) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177933) (lf 101164196823048) (lf 16175177933) (lf 16175177933)) (node (lf 112159246352395) (lf 8781541988576371720240) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548875) (lf 3489988615) (lf 8191246189211708604484) (lf 548875)) (node (lf 1026915284114751620) (lf 100059182432296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 1080981565829988410) (lf 119860392116362) (lf 119860392116362)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 136347495333899) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1080981565829988424) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040845503) (lf 7231871351402665394188) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 136347495383092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1103500665089097736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179))) (node (node (lf 2214830101) (lf 7822239228152575868956) (lf 2214830101) (lf 2214830101)) (node (lf 15235326147) (lf 1117024657037197364) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 1103492972668338246) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 8781541981979301953572) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 9329000488) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 119852807700520) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738501) (lf 136347495776314) (lf 14832738501) (lf 14832738501)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 9060286522) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 8265096220299510841420) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 1117015860944044043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 123151745351732) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1103478675661520916) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 7305703371390492999706) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 1080949679992553500) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 1026920777310076982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 8190984947447971807240) (lf 15504007367) (lf 15504007367)) (node (lf 3244399) (lf 7969876236634862157862) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 100059182432267) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 136347495497768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174915729) (lf 8486421113790339317824) (lf 16174915729) (lf 16174915729)) (node (lf 2007269) (lf 5534689831825006821388) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 126450682773515) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 8265105209906579554348) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 9150566961834990714964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 7305658332095684329492) (lf 3244303) (lf 3244303))) (node (node (lf 12416376969) (lf 1008892084880736284) (lf 12416376969) (lf 12416376969)) (node (lf 434205) (lf 981901273039798324) (lf 434205) (lf 434205)) (node (lf 123710025195679) (lf 16443179040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244363) (lf 891806189405683744) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293649) (lf 981870486714122268) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 963875879145439290) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355549855972) (lf 828744803935240200) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424633) (lf 7969903260431649685546) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 119856096297012) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1117024657037197352) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 9150566950839874437184) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 1008911878707740736) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 1026920777309929524) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 8855473103149164445786) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 7453376399873705295892) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 85765799706652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477601) (lf 119853881704500) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 134702523826218) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 828753601907441700) (lf 3277145) (lf 3277145))) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 131948912115770) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 909801896485847048) (lf 15906480301) (lf 15906480301)) (node (lf 85770966990876) (lf 891817192172601406) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266664) (lf 8781623064364780814404) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 112155286732840) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 1035947767908483130) (lf 182524098199564) (lf 182524098199564)) (node (lf 202317723713584) (lf 8781397851398063046664) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1155085) (lf 864791193073483830) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 954857684640153644) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1035947767908483144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15973728446) (lf 8191102043237306908684) (lf 15973728446) (lf 15973728446))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 963875879145439284) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1103464381473275916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522861) (lf 7305793441184017317910) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230805) (lf 8486322014807327686684) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 954863182198292534) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359079) (lf 7231916401692590342182) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 136347495383080) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906480269) (lf 963875879145504832) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 7305793433487435923464) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 116553870163979) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 9150449846254446313516) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 8486484170782192386124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 828747003763834900) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 1117019160754192486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 131948912115764) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 1103500665894404116) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 7822284264148849655836) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 6124985639985762959368) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 7969885243834116915238) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 105557411659787) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 981901273039798312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16107798672) (lf 8043735284817523802176) (lf 16107798672) (lf 16107798672)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 136347495383051) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 1117009263874359380) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 7231889370199221420052) (lf 3178773) (lf 3178773))) (node (node (lf 14563844233) (lf 6715389547731715719196) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211759) (lf 1080980466318344244) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 1103473179177041956) (lf 14967070935) (lf 14967070935)) (node (lf 3391821) (lf 107764488110112) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 7822338307344378200092) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1035933474257109050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644964580) (lf 7969669054559328321544) (lf 16644964580) (lf 16644964580)) (node (lf 3539321) (lf 999900284157935664) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 125351036878859) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 94562832252972) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 9150666030031676768320) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 116553870278663) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 1116992771199516724) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 1103458883646619656) (lf 15101272279) (lf 15101272279)) (node (lf 3211553) (lf 8191264177221939052564) (lf 3211553) (lf 3211553))) (node (node (lf 711654513434574986) (lf 954848888547082268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567416) (lf 1035951066443415604) (lf 12953567416) (lf 12953567416)) (node (lf 6913024035) (lf 1103490772168654896) (lf 6913024035) (lf 6913024035)) (node (lf 3473755) (lf 828755800930730020) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188665352) (lf 1008918473160097850) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 62129856929871) (lf 6125057697579801018376) (lf 62129856929871) (lf 62129856929871)) (node (lf 85765799510027) (lf 909835988728627270) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1335429) (lf 9060286504) (lf 8191327255104513048646) (lf 1335429)) (node (lf 30239724199971) (lf 125351036878888) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738507) (lf 1035951066443415610) (lf 14832738507) (lf 14832738507)) (node (lf 16175194289) (lf 828759097586614280) (lf 16175194289) (lf 16175194289))) (node (node (lf 95117487743109) (lf 1035927979182309430) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1026915279751823404) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834291348) (lf 123152416637000) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 8191147079233580695564) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1008923973335646294) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 1035933474257109044) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 1103473177566429196) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391797) (lf 7969885235038023893014) (lf 3391797) (lf 3391797))) (node (node (lf 120956816408724) (lf 85766739279900) (lf 120956816408724) (lf 120956816408724)) (node (lf 42336097181763) (lf 1026920777309962294) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307497435301) (lf 6051162634893771505672) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359083) (lf 882806693175001126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 94567328596012) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 963875879145439272) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1035933474257174592) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 8781532959386884407304) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 117657073008698) (lf 385031) (lf 385031)) (node (lf 62126769446953) (lf 94565114118188) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 8855464088253328293964) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 101165002129428) (lf 3178765) (lf 3178765))) (node (node (lf 14429708439) (lf 1117024658043895920) (lf 14429708439) (lf 14429708439)) (node (lf 532539) (lf 981896874993221684) (lf 532539) (lf 532539)) (node (lf 53332690001999) (lf 1103490770423824406) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227975) (lf 792723697592205344) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 8412580074508629049372) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 9150548930943806783542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526599) (lf 7305577260705321746440) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506545) (lf 8191327237512327004198) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 112155286732811) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 1008923970718318632) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839167571) (lf 9150539929242110165056) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7010429357724455305228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 105557948629003) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 100059450884148) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769431) (lf 8412724221582542372950) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391))) (node (node (lf 118757323341960) (lf 7527046286976412385308) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575607) (lf 1026938369496236084) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 891820483057057824) (lf 3391829) (lf 3391829))) (node (node (lf 6644080675) (lf 7896161312436369653788) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 112155286896698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 7305604282303086018568) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 8191237171017337569328) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 126453166161972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 981879282806980652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 981901273039798344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16711884985) (lf 101164465258508) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422740499) (lf 119856096297032) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 116553870164020) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 134699301470216) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 882787994900365334) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 1026906483658752028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1035953265466703924) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 134703329247300) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151))) (node (node (lf 55528357437477) (lf 94562832187432) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 981901273039798330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7305649318299359805448) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 963856091224653852) (lf 972888582535184458) (lf 963856091224653852) (lf 963856091224653852)))))))
set_option maxRecDepth 524288 in
private def p34663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3c074836d058144e60d8806b05fe44e21f4c07507d11cce3c087328e071c0c3e4872e8ea71cd43a946eb8fb21baa8c7c9bb067e269a8c6c08701c609a40228098a31703e40975189812206fc8b151878c3a0b6a8c2c2012081460e157917d80e645f209cc1390229411604990448da3157c0ea40c78da2031a042c027003e021237fc6ff0139460615291468dbb1ec436e517f86da07428bec5b7046545ee0459106a2f3036c07681a2a2ef1cec359512180e644828bac41108ad45ce3e18798a2ab0e0c8aa50efa1de031a860c293218145c607a916ca2df1cf43a6c7db0e9945b6049829f01b5103604a840ca2d70b4c06d50f1818e43c4098516981ea459e03982a101b5459610283470581458e07a80daa2c30bfc383515f85fe441a8aec0dd01b5456e01d809ca2b3157c22a46d58daa031a8abc067026145562ed840486ab0d540e846cb8d96031a8a9c62708b5096e12d82248f871f743e18634a2a3019c11e803f00f9453e35b871aa1f3039411f828d0e0d433e1b682c68e0f019c87c87810e0e088c0088005219d43e603386bb0dce43e2877d0ef044d1cc63d88730a29b189c16d514b8dc61bba86cc017018e436434f47138f021c4a86fc09321bd45060f49140a29307a414147458e6a1d128a3c61d05bd45161a0899e8dff1bfc063514380b209cc0f4820a8d9b1b3406350db8676031c86d816ca237024c88d5141812609bc12e513fa2160742873c1e721cd44f603380df013201fc89dc6b70d8544e607e812e849b0cec126513788ca14f4286513588c2120a899c08b049944c61a38afaa25f0cfc620506d97b20d1c19f8b0a97b341b45ec5127a24e2c2a896c343161544ae1a08aa2a2530a7c12f5127867e2c82892c341068e2f62395c7dd0e55448e03380e50352074409786e30df11b1e38987810d8d44862de83e6a23f189c16f511d8b7a41424d6c3411359446e0f782a704bd446615082308e171ef43855117866a0dda357c6af0ec941b61a08b208ee71f743b947cf8fa21f3a369c6d3018d1d7e3ee875e8e1b1c3483682c08db31b643ed86b48d4f03ac353511586822562889c7d90e1944460e280daa21f07842d28228a21b1f24381510b8df21ade3e486b6a213060c0e8510580d608fc882510780d2031c8788136a20b00f403e46c18fb61b0285ed0bd0585431631a90c50f191c3e3ed870ea1df43bc38150fd80d643f2881c1a7030a4406063809b0dff1b2c3ec86be8d53038c13482c28d4f023c02780ae8d3b1d1406386a90da9001e37f87070d3a1a9c3598743000d1b3e36780c6800f001c040473f8f921cfa87fc7070f021d0a87ec1e1044943ee1c184ab07bd43e603e8003025d43de0299054a1db43b406350f5812a036a879d0f1018d1a9635280c68dc71f2437150f18dc643be3e486ce8d4b1a9436850ed8da60b1438ec6a70e39001e00383d88dbf1f6436f50eb80d200fc07290e980fa42ee06390bb0d65439e1568073061e08c2378c7b10de11b96027904e8d4b1a94372812ea197432c37f50e5835e04ba871c7d90dfd4386197837a8ddb1f6c37650df83d2097a39dc7d90e75437606390db8dda43663ed86cca1af1bd40e950d581d2434e0e880c721761bd20bdc09102f5434637287b10e09433e097807d219b1b7c865c7d90d65432637b90c78fb61b62862c7df0f8108560498214a1871a9c38347a18fba1e8212dc707018e1a9c36942158552096a106c20d003e08520bfc09102fd43060f0822282ff042c0bf50bf858242f6063871921771f6436550b980e60ab40f382308f7701cc15681e704651ab635687baa16f03d416d50b589aa42ce33b86ab8f9e1aac3dc8610a163008401a820aa15f015482750ad812205fa855c6070d2542a6339832f02820bbc193472989d241fa358c6b10e51429e32884f10d0142960f881f30c95420629b9080a1471214850c7650cf61abe35787d4a13f0504194509d8caa19da84dc11702bd42663e6871f8fba1c7a256c65b07aa12b284bc6670c9a0cc43405095953e0d045415093a0c600da393c7df0e4d4246093819ea11f194423384f30a6a049c24c508d88c21212845c5290d114226172821d06051f163e286348ec31f443b050878cc21a4a842c75d0ee31f7c3b850838ee21f7c3e547678fbe1d9a16ac379059b0b5416680daa103028c0d042578552095a83fc67720fb158c83dc7cf0fa21e1a83cc4d920ef117c2415075803a00cc1e05073898612ec08a507187221022207c0950722103a837c2c30dfe41b63ec87188e5b1f6439643e380ea0f9433783e2a0d71d04834c7b10dc9419e03a83e520cb16bc2dc864aa0c707ac0f6864aa0c301d41f1505f812a103a82ec10908f11dee3ec877aa0b717bc34450598c9a1984340505780de03c4042505580de0212268c6690b99102604a84088997134432084caa0a7159c344504b812a0e2c825505180ea0e241f2504f80de03cc042504d80de0f92825c41d0811412631d90478a6e1a22822c2ab04b5410e1fe85e0a08319e42c4903f8f9a1e3e3ee878ea07b18ec81dc5ef207314bc34450378c9219040dd81bd064d40d61fe850ea067044c0bc503189d219f2817c6590cf527164e2834517b540b6235846d006d40ae0f782a7047140a629e84650a15409e81384df09c230ea813cc3709d2318a812c21d0485) (ReplayFast.packedGroup 6 0x15b294fc52d092d4a76237851ca53704140bb529988d2125a94bc4fb25114a5619a8680a5270e441f2529186f6478c1bb43c98b0e1e2c3d143bf877e00841e4528f8d5a1862946c0ef01654a2e02d842907160f02944c52708d21262943c75f0f1e161c3178482a50b117c3af8482a507193c344528188d2127293fc67309a549f6233849aa4f7119c24c5279876e168293bc7850ac549d63e6867aa32b193c8ca52738f0a1e1c3af87cf090a18ac33d52718afa15ec01b526f89ca121408b81a2a4db11a428d516b859645aa935c60924b949a630480daa4cf049c24c48cf85a20de243ec87d0682233a932c7590eed498e0f48258a4b70234045925aa4c31f3c3d1525f8eea1f3c33d525d88a2036a92dc5730bc54966230850ea4af01ac3a1873f218649563679253801a0892928c08d08861b2a927c01d0415420629b908101b6493604781a0a4970e248305173a2e6169a8e9c1d123a60262924c05b0161491e02e8210a48b0f648bb8080a487063404c52418c9e084291fc0e30826011c04e523d81c6104c02386fea47714c40d1523980820fb41ec917700fd48de7ee8fe307e23f627eec3ed07de3f7291ac04f016148ce15292318c3e1832917c0910a9a036c0128178a45b06ec0858176a45717bc21e52298a2e40ca913c66b0d25489604c91d303a5488e078922180aa415290fc1b505fe04ba90ec59d0785486e23785250a96146a90cc389242f130c830521582ee05ec089851aa42715ac34452118a66483e3288688a41b14d4344520b8cda1a42904c3950726192a86dc08b052a436a903c77f0a8d48161518371223d480e1c683c0a35f09ec8d752018f361dd428551ff88c2142a8fec1d922a2432c111511f81ea447a8fdc0710382036a8fcc66b0aa21a528fbc07f23eb44ec04d51f386e20da286bc6df21ad47c60e082a306e20c441b45187854a461a8f7c62708ad47b63128688a3d707141b451e98bce1a228f3c33b036205b28f2c5e90509478e15181c522c5478616d80b323bf179c82351dd838a466a8edc37f07ad47660818146a3af0704038919aa3ab074c04d91d38d821bda8e8c3210636192a8e7c11d239b1b6c361438f8d6e1b6c371838f00fd1b1e074818d00861b1a8e5c53309311b1e13286c6a39300ec03e51c78262434411451c58c421a228e1c0ef033610d405851c1806a0f0a8dfc64d0d1146f62558136a3771b2c86b51b98902047a8a5c131229605ba8d8d1b106d11b7636e8016a36f009c10551b584fa1a228d9c5330d1146c61588690a35f10dc05951ad8cd61a428d5c59d078946a63b8850aa34f0dac19b518b886a1a228adc0fd034e1b0c36286e30df604bc0e882fb22af0dac1b450ffa1fe1b0a31ac3030d6218d28aac0ef086602ca89ec38907891b1e04c86c7049d1c36045826303b61c321c7c11f09b204c21c6c38f071a192a887c07d219a4392881c66b0aa21a4287fc6b700f943ee29a81a0a1f31184877c3a5090543ae1a0811c86470c8c321832aa19f43fc1ec470d85161c3237fc0870dfd096e035825a8fbf01ac87747dd81c2440a003c06d000d1f6e0d490ea849b022c12647d9851e433a3e8c08d22a91f26036910e8f8f110487d47c5810e44f23e0c1a923151ef603a91628f6b06a48ab47b3835243e23d8c08722b51eae02e820a8103019c040407d80ce01f203fc06700fd020e033808282db02240b6422380d6088a04ec0870139093e045824e82df02240b74171811205c21edc06d07b50f6603683d88133021c04c4401811a10021ebc06d07ad0f7e03683de87bb01b41ee422980d608a2112c06b0449089e0358226826f01a409b413180d204c2099c069026504d60348134825f01a409743ff811a0ffa201c08d0805026e043809a84a7022c1294405811a1012128c08b04a11e6e3e887c48f231f443cd47698fa21da23c5c7d10f211d5e3ee87568d431f24350476d8f921db236dc7c90db51b2e3ec86ca8d371f6434d474b8fb21eaa39bc7d90e951c9639b87248e2f1cdc38b47898f161e223bcc78b0ef11d963c587648eb71e2c3ad47a58f7a1e923cec7bd0f391d663de87588e931ef43a447938f7a1e4a351c7df0d451e7e3ef879e8f2f1f7c3cb47358e6a1ed23c1c7350f051e063c087b28eff1ec43bf476f8f621dba37dc7b10df51a7e3ed869e8e731f6c39c46fd8fb61bf231ac7c70c691a8e3e08634802f1a8c00b46a18d42005a34fc69f002d1a6e34d8016a27f0394033913e86b30cec0d8829506b14696154825ea18301ac86050e581fa01a487250918a6a42428cbc1a7232d44660399118a14f199485342578126095a8d1c06120a94686079845a8167023c059423180e608c2205c095081508e60398238846b01cc11a423380e608ca11bc073046d097e049825e84b3024c12c425d8126097224cc65109310f9603a83e4828f01c40a340b1811e02c2057c08f015d168632785a0893f194424f449b8ca2126a24bc651092d1276328849c8d0319343405033812240ca0bcc09102f105de048817682fb02440be43e780ea0f9a894c0932251467e1c89060a0af014c82b519d81e643da815c0732055466e15880da8e1b1c34127513fa27e01f28ccc2610415465e04480fb030605b2882c0e7220946562f58688a32717bc1404ec59d8a06140c18e649d8b3a140c48ec4a323)) (q (ReplayFast.packedGroup 6 0x2272415c02900320f1403a8827103e2094416882b07aa0ea47f8490180ea01bc716823f1fa523f6039807111fa23e448089051206196c22f821d0ae2226419482e30f8649da9b3c0cb00ea01cc037802900323e84705845b0c4e172c7ca83c51f3e4d941f68f6f0482207a9b2c019004e08429b1c8d924ed4d86348932581964c928d9c5e723651456014841f0a2a10229afc67324114d761469256a6b70a3412d4007800e08920fcc6450c9207e29acc52b03454d5e1bf83eb07ad4d560ec9353853608929a8c021005200bc01a902d09354d3e2de92e2a69b19b4349534b8522038c36753498a2e42b29a3d0a504614d1620085ff0f021d429a1c50902e14d060d780fd026d0e661cc864aa67f032c064838b00be00da99ec51920e14cee1498228a67306d409b514b835e03f40c1914aa66f0d1c5865335834248ec999c10521594cc61cc840aa65f13bc851532d8f4a177298dc7a50eed21d698d882b03fa21d298dc20303fe2042016c073046600b406d52f18c0e42663348690a04b119c339864a9feb11ac1e14f858c620be27bbc3a91e7715cc2c3493d828219cc49b49398cda0d7c34a493788de146c94984d292670e9c2c3462d8c5a1e4c2c486290c6219e484c82f88c5b1c843e982f90c5a19e246cc4e311ab0ea494348cd8342067c02b80b2914b1d6c3ca43c98ae60f242ee48a18ae61e343cf85dc912b17d42ba85dc90ff17bc056828290ab13f49444815902a215430a4815902a21fa445c2b30c2521fe79d861490633fd471983ed1ff9205630a8815068221fa40ac61505d21c9441d881511161934069802d04620324047802f0056024c32e821d106217b444a828505e6167487b859307ca192c22e88a10bea15d48b948a1920e227e7058f9f07da3e82418c83110752256330881490631f5c2e8481581a600b4118861510761f5c3928095011e024c2e785ed0c1a0a0c14282b303f620544508831126624e410e88519f223e8c2ed8fa8902b034c0168231102a24dc4528837127a08742fa8fa8902b227c33c87d30e160d04428887f204a205242ac3411029185641d87d711aa1c9404a808f0126215444a827f050a0acc2f6881b11a623342b982010b123e147bb878f0bb61edc30a4895912a215417281fb2636236432c8679069e1f343fc871f25e24cae08b82f8a63720ec3eb80c92656116a41fc4ff0d0120ee41d931b107d230e98488c2a65714043929058a15719a48555329843a45ca993c095012214ac28f53258c36116a991c2f30c954c8627a92ee90770d0c41d531d8be61a5a988c76509054bce2f286889d7f0ff48144eb79d7e3adc0c28e5c9d6b14949884725866a4bcc98e93210e493ac675a823b1d614c86990883b868220ea990cf3b25d2222c1598659251f19e494787d2a5fb023c00d8093005a0844142488b8fae0d0444552e9811e024c141827f0bda4be23ebc08f01260b4497e4725866a4bcc44a931d107e1c9497487f88e4b4c1c0fd92f1022e215417282f90e4a1f5c98c531f8d0e0a0a98ec343263543ee047809121f54c6e1a68854a633196433c53178a5a13bc93d53158886180c3c086d2913f196432a889ea62715cc2c45311812a02442a6851ea61f17b4108530d87fa142a984c0950122149c98452f3a5e62362985c3fd0bc54c262348520a60f023c0498091050a4c1634381a0a607006c016820aa60304b418245ad8b5a192a97fc6ad0c214bf62f48282a5f71e4c2c352f9803600b410846b18d6219e297ac09501224bb623785570a451ac635887d6a14715442b640238046428c1a283410fe93f3e04a809108de1482439c03b00fe44ec3d84023a5ea00ac06892ed028e423c85180d30046023c048908125ee068429588729e770d0442848738682219c430887310de13944438095012602441fe8fcf06723cea97bc08f012214c40d052f5a14600ac06892ed028e023c048819d02964bbc979c3411121428e01580d1028e4ba43fc92ed25e6052c85192ef11b1428e97487f9005603449798117028e423c45c8895011e024432c81a10a5614c446188c908c2139485152f3a5d21fe4978c08f01220672977c6650d014bb60478091029a0672975c66509f21a02974c34f10a94b9e15381ef04654336866812e94b70a849714a5180b602ca523ca5b14a20e9c52341f783ea07dc32552e581160a2c36952e383ce08ca202c43f07060f7c8b784048d3701ac0ec869aa5c3110c1c185a507bd4b7e07e90f0a5bb102c82f852925394b6e04684410d954b6607180e91b394b5e0de817684df09bc93152d58b1e4b3e81f8678921b01c496748f5a5aa23d41d4890ca5ab0eb41d28902a5a7184c968c6ad0fa54b3e03a84ca9dab0a341488ed48b7f12cc1ca86910b7e0f92966c50907fd4b2e2ed8400a5931bc4362809aa373012c8dc46018bb61802963c0930552036a36cc3f109021b6403f52c581f203f472852c385460da236cc6d9023d4b0621b928ca57f1a7c35a50f180d243c295ec0610b3a084295dc061006d4ae62bf92b78ce2192a381c70306b94ad616785ef014a0a0a959c28b03b6098c12752b1810a08ca957c1bb0216051a956c4b307cd43ce0d490f3026949ce0de82a906d10b86939856285b30b8406782d8a55714dc05681a2a553172c22952a780a24152952c5710b114a8e28092a18a62) (q (ReplayFast.packedGroup 6 0xb84065807300de4d9c7058dfb08b64c9471985a5235617149b2536782b20b843d7806f1c06032c22d80731c260cac00c8027264a084472685c523550b863d7832b05c222340378de702b237c29aec025003214cc29b812a8fcb191431f84ce85c3032c3d7845b264a189c170815900e601c40378e0b1b9e38cc70f81d90352111c2d2823b01d21f949ad42e181961ebc22d862706564d7417084e909c62472170c07300de384c713823b05c14d7606584550a664d8490750bd8c461a2249ac5d70baa15e42d0462381ae032c31185d70bda0b6a3d7c7af217a056449a4eed81121f7249aceed07de3b9c49a50178e9a1c026b5c29922c124d6065845b1dda0fbc1f690bd065601cc0139367126a35ac80b935d26d316749235017a64a405a9b3c073004e1714923935d9066494e929823d0482189c7cd52539eea08fc3138f7e9ad70fbc1f680cb00e616946b592531f5d3bb685e832b1dda223627484e3123a049c446834f10113bb619580cb00ea01cc7db845b0c4e3bb47f15345a6c21a22929c45526c220728d5cee7126942f619580cb217a116c22a91ab09aa13a427184dd123a249c91cc53324f547362118e62a35701cc03a8ecf0c4e3b6c776c23f1dd942f61f6907d9dae2092776c8331dcf41f433e4ed780520064328864f078a34ca412c0cb08aa116c313932500e620947668eed1db2039c11f8ed71dc23b9a76bc0731d9a169414d844700e23ab406584550822116c307936101ae03540328025004e02341c193450bb63b5c12c8261217a1a2484581af0a6e05e475c4ee1883e471276fce530352393a3d7c0cb00ea1ebc7708d3108b611541f68edf104b10bc8e247af80e201bc0b288250656140c24980cb08b601cc31387af1f7e0fb48d547af80de01d499288310196116c313860f08aa01cc0388065120a3fc47cf8f111eae111c2d2829b01ca06a430187af0e6a443492986d4920b104403a807300e201941f680411f423c4c7ac8fd3053603940d4807d0d661ad435d92510d821c747fb82c70846073404d8ea0904b13542798f3107da032c039845b104a189c4828fc123573e7c7f5c23f1fa13f060148019235524164818904904b0cac170c83305c220927b9d35d001e0f7a798c4a1019601d40388f131eb2116c22a80e51ee63cc407e87b520d21ae47df807d0076010475084331fe13efe03a80731f42189c4804f73a6c2032c22a80751b0223bc03a8d8121153dc62ce93649e13021c01d809b0d861afc35b86e30d9601f410d812e9137063444d4e759cea3ca40c48e829ceb06340c18e748d5f19f435790789bb314a4477492385fe0a64879469d8d3a0f7a48dc48b0a05244e1c183fe91f3169430148f1835e4b7a477c0d5004a411c0bc477188c2120c3ae87710a1a060c875919691d319ac6ec48dd8a4e1a22457c8af1b3a06246ed48af831a060c6cd489d805200642f385990785226e04d91cd023d22662f3840a912f0a6c1468e330c3a387a43dc015000a491243ac5710b0d12b622f84ac90d30b441bd4863868222ba426c9250b922272415c5ed0d11205e1728f0890230dfc91c46359ee609047cc432b86564d9c43493690666205c408884d11d220ac43a866111321174992908706a621ec6ec889b1236218c48c865d0ae20b9431a487b81aa1574234891311f2137448b48758cc2193406a807500e2133c845855c9057204442688e90032009c108887508f601cc0148019078a20ac2718871125208041d48f7090eb23bc27188dc909b22644268875068e23c243ac21d068e225a426c84d043a21ea40bd36706660cac9b48816905b08ec11e8e26902f035c039806f0032009c491860f0b96084440b8e131eea447c30d803f10ea3e6c7e0824101ce0a449b6807c902f006401386611246172c10885c9102e20b411e8fea905b01bc701823f1f7d205e30780d700ea205c41682210c36393488f936b26de3f8a726c07500de39342d28e42a6df0064013821100ea039c9b58f8b10ea45449b6d14f05854dae40f802900320fb42d283d5202e209c6ec83c49fd701cc0378e1301ae0064013911f11d2389c108823b1c053efe06b8019004e447c47482111efd23a606588e89e1315c4952865d2189376603a807108ce133a47ec5a5047620b2474c5cb08b5226606585c908b521a69b38335065622640398fbf10d223a406b88fd065601d444c901f10d2248c2e4881f07aa20b247ec23f223e3faa44cc32b10d223a49b3807500e601c46ec8f091e420fbc1998923103e22642e488fca6d30cd49b34dd9a6ce0cd443484a7065623a46ec882909ba207a6ecc07300ea3ee406b823f223e3f92474c07500e201bc7258dd9094e3912434d367066a01c41958075099623a41a38868a6cf0cac82c49238196116a44ec923113a0874413508b8196115484593618196116c2f384548427006401385eb0bde084a8a3c75f091120762178688902320741a388109ef3035c0659146926314ac344490580e601bc7058f9504823dba481c23f047a3de247ec21d12090cae33084d509fe13e433f832b26c120ae1a388588657032c22d93670cc217242e5882b26ca00a400c83c500de240c1958905123624c41d48e2b047a3e02195c02900320f1410e832b11f9240e03a806f1c5a08f47c1432b8b4a01d4039807100de20c41ea868f0656) (ReplayFast.packedGroup 6 0x3a9c48b8fc88f570a4c87e42e18426200c03a8d930f5e07944848f6901ca36440398fb70ace0b840138df722a23e2c3d5882b248d37de03880751e3e3da40d480e500e63edc06b80d50196019401486b30d721bec0e981d503020dac88f8fe3051a0db4803868f0a9a48bc8108f3924a2061480c8eab1ba3108c204489d819610c444e84569b3f08f48fe4d9384260fc43d781e5100624242b38d9300ea367c6c291c49b3f371c8e24d9384260fc43d781e5100624242b380d7019601d422b8d931ebe36146cf92371b8b416c16d4d9f80ea01c478b81a901ca01cc7d587b305fe400403a80731f560a346c280cb08ae104406b8065004e1a3c8088689125217bc21b900d04b23a942218fc7122f00ec48b4d938196115c3d781e51006084c7268908923309a487f87b09213032c03a901f1b260fc48078dc5121123f60148019092a202e29783c08427200c038806f02ca1ebc0f2880312320b841098dfd0196115c2b3807500de374447e880b1bae36a41f58da691fb032c22b807500e601bc0148019004e371c1e18dd71b523684313861b26d217146d18db111fa367a6e8cdfd0196115c307807500e601c403780650052006401380871ba2383c6e68de307d6189c30d84a7035203847068e091c2e0f0c9b48291088e172c6fb90f304d20bec8d390ec9ba337f406584571ba2371c0658457113a414a6e8c07500de189c30d8dd11c0e38dc2d28e3e9c0f01d403783eb1c0e388a6e8c07500de189c30d8dd11c420fac7114dd1812e021c03a807100de019414692d91c0e38dc6e88deb1c7e129c0d4844721e223a400983de9c0f01bc04b92d900ea01c401383eb008e374c6f681a91c0e489413082690f5637fa703c0d500ea01bc0128019030206140958ddf24524a7a6fec0cb08ae159c0378d0f2389375e00c928d1b5b17a434442138f5e079440189191d5e084c405c07500de343c68583eb1a11084e109844b0822159c06b80cb00ea01c40378065004e202c7218dd71be2380c71d81a9009a1a2449485ef086e392416d82591b5a10fc7138e0701c238c437f480b8426112c2b38dfd20a601bc03a8dff00e6383c06b80cb004e17bc21b82db04b236a47118e310476202a6fec0d7019601cc038806f07d638346e88deb1bfa07640d48689125217ac2f784371c72174416d8da7011a10fc2d18e2101c23af611d935a8427006401382132482414a757c7af03ca200c48c8e4d8862371c8294e4b83520752703c07300de0a341458e069c6309941348df89b8f00a400c86510c9e0f1248cc07500de392c72283eb1c7a24646e2c029003210bc24a83c0923301bc03a8e451c960fac71e8d11019624268e286890862115a401c7af03ca01bc40185691211245e13286fe9213056471848f591ea24241d3891890071ebc0f28917100524ae3448929819618842108456922f0fb403a8569122d200e3d781e50ad2200a48bc1591ff5200e2b584fd100521c680192051fbd200e40181591fe520a622b85eb0bad200e0148019078a46541e047af85c20cac4968dc50f5e1354401892b07aa195448f86770f9a1d7c43883ed09aa13cc41448718f5e07940ac82e1100624ac6e2807300de382c2d293251c6520a6244891690070b840f28dc50f5e200c065807300de21c4705845b0c4e171470f882904764d946fd487183ca05643d74803819600a400c880309260f142e2845a90070fb4065845b00e620a40ac8f9f0c4e3faa3d7c80305c20cac49680cb00e601bc48b84e710e2384c3d78e3b0752371c49447af85c20cac496891709ce0e743d7867c9b8f116c99285c51c9a24aa438c2e1065624b448b84e71b8a371c0658fc108b601cc4384dc787da032c0398faf08b6189c6dc8fdc9b8b0b84195892d03ca032c03a807300de200c48b84e71b8a390c7db845b0c4e36e47f14dc5865601d403781590a063cc47164871a4a620a2401c2e103ca049c401834f10e11ebe8a387cc83cb01bc03a81e51de601c41c382e103ca01bc03a8dbf00e63b3c065845b0c4e36e476d41e583ca0fb43d7907c9b7308fc41447af83ca0fb41f787af1dae01cc03880651df23b4c7578eeb0ad63b1c0728dc5082210c420e8db91dee3af421f838311de141428d83ff09161d3c7e086b722a23b226e2c0290032370627e83c09b7303f40d480e5082210742198ef71cd210fc0c28f088f5f01bc03883878ad2057a0f2c7af03ca01c403784f702bd0796250806f123a36d20f1c1e503c61a8a180c5a505361b3c39f83df00260e1c1c2910706020bf46dbc677111b1a8c3e547af80de36d40378dc500e2057c2b4806f1b8a0b8406a832b0fda247c2ae850307aa11a4293892b093a01c40378db3035201cc6db80cb00ca116c22a860f0c0e10742198dc71b82365c14d80e126290b8606a80cb00ea01cc038806f00ca157c3d7832b111a0b846df8db31b8a370c22d8455082236d40d491ab0a061574299850508d2127420e84331b82365c046843f07060ffc0708627264a1d4c6dc8ed50da946ae2af84a1123b01c40378db30352032c22d80731b6e01d46df80650c4e4c946dc8dc71daa03a422385a511d20f7c007801321e123a63a0873f20d21b3c005813085c322342af87af00ea01bc1708e2d02b2390a446c55f0656135427484e309ba2474474892685c30cac446832b0f5e)))) (q (q (ReplayFast.packedGroup 6 0x32c0128019016214bc219883302f2245c6c28dbc922f032c00c80b1084614bc03a83f1122e18ec6c885690a35245e0658019016214bc6de483380ea351c6de421380ea01bc0f280711a16374c07c82131066390c6f681a902621b8c37c89170ad624740708dd6923b15ac2af806f00ea01c46e981a91a16074c0c68dd6922f01bc03a80711ba607941098ded035203e409886e70e3a1b8403780751bda032c22a845b0c1e245c48e8043009636a42198e36923b1044360806f00ea01c46e980f900e6383c03288971b5210cc71b8423123a390470d838111e524760658019015e0984039807500de383c48e82711bfe388c11d828d01d20b0a44bc18d112d2476065801904e602ba48bc06f00ea342c8ef48f38116078434f48a38086225e070809a865b19cc196483380de01c426a909a90631b6c377480b80520064296880a8dff14bc8f44301831a4752109c1e500de01d403882131bda045c18086ff02bd20a602187ed81c2226a37fc1e500de01d471680d709aa19fc1fb87490fa619f449f86ff065e20cc88f88f3057e388a37fc06f00ea15a4722867f0196115c29780711ba606a40398e0f1a16228c17f8e35240a388c0748dbd0d1236a402186fe8603079403780750426342c08b87af0ad64712109c4a100de01d40388dd31c5a342c06582131c86115422d867f2366140a170c6450939084e25284dd09c20cac49641e580ea01bc0f2821306021fb4170882902b236fa414c07100de05646d98db509562472170c7ed0196116c18082e103ca01d4039807100de019400c8d071b7638b47058dcf1c5611140db84ab06fe4c9431388311c3e16941ef8745105236948e191c48fdb0c0410987ed0cfe15ac48b88249053021c14680e30da91fb63f6830100de379a3f6c7ed0abe0c04170821303ca01d403781ad1052341c7168e2b088a15ac6fe88971b7a369244bc6c9019601bc0328025010e038402386d5112e0a6422b8e290822026c0c0818525ae37726fec06f00ea38b40388dcf095611143c185469baf36a46decdbd0d111bfe06b80cb00ea01bc032802708ae10442f7842104b2390470d844105261bfc13282db1c4536f606584371bae115a414c2130ad636f42808828920b0a344824df78196115c2f288f49b7b084c1808689122f01bc0ac8cf8920b0a4c70c484d80e201bc67d856b0cfe20923f6c301042601cc0378e0b0ad619fc03780731a062092180c21300ea01cc18087ed1f420564767482590521a223f6c301042601d448b87ed0ad620946c08688904b15ac03a81591a6a1a223f6c30104261fb4412807502b23b0a412c30100ea3d623f6c0cb08b6183c22a882500820c0410981e500ea019407281ad109a3efc992862700fa3ff448286b308920a6c3f686ca909b06b407280cb08b6115403a806502b2213499286271dea3b6c224823f00fa1acc96d86cb1dde021c8e64db985fe1eca48bc213122e249633f8828922f2094020830103ca035c065807500e201940138f130c4224a40db84571fee3d6420885ef086e110407282591d423f1414986ff04ca0b6c7e9482981961884414482784d20272412c30105c2084c03a8ff102b23b923f5c28d0fb90c0641283ed03ca11141708213019601d4039806f00ca245c0db84ab1b723e7c180845b264a189c4188fd10b4a039c11f8f7312110c060398f9f095606dc22284d500ca112c7ab84f70a02039449287eb104e249c18092d30cf936e60f2821305c20fb4412891700e6056476b8ecd20fa19fc29784f7217a209c76c491f8a861e0c374491780e23c440ac8eac904b079410982e107da20940ac8916904b01c475684ab1049245e48b83ed05c20794065807300e23c447cf8457104e189c7e849178426032c27b8454904b1114065807300e2019476b8ead1d9a209422b81b70ad6189c6eb8ed91cc2021c484490d83b2088a426c07300ea3b3c146829905363b6c7718ef506e23de2170c2e1113a200e6e3868885c3084c0148019092210bc1e04213842600a4012801905c214bc298852d07822134095880291fb195c33d484d804a0064095807500de21346df83f11dc921361f783eb1b790b86038806f05c2057a401c07500de370c77883ed1dd10b8610980cb26ba1152109c2e103ca084c47e884d0a762434065807508b6200c48b8d912389245e29d890d1006032c22d83ed122e4712484c0e7047e0a3436590f10d66000c03e49018d6601f2401c3ef10060fbc03a807300e2129426e8f0f1b723c1a401c07500e6247c40185611e9523f617080750426079429d890d00e601c447e8ff91e2a3e947ea8827895608fc41348fd80ea079429d890d00e601c41f78f131f422404252882685c301c4037816503ca14ec486807300de23f448482e10946247c40185611bc50b8603a807100de0b82484c06f1a1e4d1247ec1e5109b14ec2b648038196116c48f860f09d2249c199884c8f5f01c4037815e85c3374c6f684a50ac2247a109c1e50a76032c2b6915283cb07943d7880304260b841f683ef11fa24241f683ef11fa245c06b80cb0c4e371422b48fd91fa159c80a490984260b8440189089b27078412d490987da0fbc48489179b8e3622484c3ef07da035c065807300e201940138689113a3c6c7d78fdd238a24a4073828d1ec2115c80981a9082217bc21b843f04b2) (ReplayFast.packedGroup 6 0x15a410dc455123a116a10cc1dd04260fb40f2803d0f5e01cc10c8f491cf63dc428380df1e7a10446938f450482246210cc1dd04260fb43d787e30196086410d8d510cfe189c3118d3e8437371c44e881d0a0d08660ee87af0426079410c821b01be039c73e421b8a0e1074208821b079d141e0658029003224b21e7c03d01f2019473e83cf1ee23cfa10dc03d01f24414359821b1d0a3dc404683830d3639e210dc0f9220a1acc36f921f0d6a1b0401e8065004a0f3c04d818103123dc47a092d71e4508660ee821307da07943d780f901963d4c882828d0d661b7c3a58925243e3d8c7ad85690d1e116c7b2860f088e23e20eec21307da079401e87af01f2032c03280e5035207742b5845508b610442178435083e357c10d86271d363f6c0c6843f1e11077610983ed03ca1ebc3f180cb00ca077410d850708b6086431380cb03be116c6ba91c48433032c22d8065043603941f6803d01f2363c3138e9b04320f3c7bd45078352039401e80f901ae00a400c855f0ad213f4405850707821044225830110e2249490f8ea3240a3a7a438c0e501ae032c37190690df21ae40ea915106d60b7c7e08e888a0f06a407c85070dc61be40e981d5031a0dac88f8e9a9017157c0d480e501ae032c00c81df0a0e1b8c83486f90d72074c0ea915103020dac05880af08960b7c6ba91b51ef5141e492921f10e1077e6e3880a83bb06a4072821307da079401e87af01f201cc44d856909fa13dc28081dd03be24946b6880b1f61077e2af80e5019601cc00c86e30df2074c0c080b1015e112c21b84331ace46d449a41dd8f5e15a42af81a903ca03e4109807303ba3a3c7d8818d21ae24920eec7af0ad2157c0d484d503ca03e4109807300ca00a400c83c1082210746b48fc106023a4c74b8e87087e0e0c2558925124e1b84374867d0e9a1a7c3a287cd07fe077c0ee87c70a0e19543e1489b8352039401e8d531b1e357a3b8c897113610fc1c186c30d7e1b6c37186eb0e6e24943b883fe9b1f032c6e391c508b535a6043808d1d25357e06584550822116c03980651d1e4c943138087112e3ecc7cb86bf088e0a443654d538196116c22a80730866359c8e247c19abe047a10dc1a901ca03e4882823f051a1acc35b86df21c61ed41ea83d124a908660c6808701ca00f40328019004e354c03e82190dc21b048cc8098843306a4072803d01f21f043da821b04320f341e890d89abf11ec2814d53831a06a4072803d0d6a1ae436086fb01320d240e843cf810e07641e79151079a4afa1e7c1d9047a021c06f91510d661b7c871869b02620f3c06082248f5f079408b87ae8d43108c058421f8086021c07c81a9112e038436186bf0dc61a84365821f025d202e44e80cb0866115440586889a8f09e469fd21308b5349e44e8dc70196189c40e8456925b370422a4925836e12ac0984833883a412c400d28907810e7e1348098870f06dc09742138426079403a83871eb220047aa839f106609ec49280cb003202c403a8d530d1214c422a4925906609ec03a8d53231520ce03a8d5301ae032c00c91e1015d0e7e03a80711e0203e40398f4b007a019401480191d06021c06f8833125a1b0c04c809b04c210444928f4322a2076435a869f218e0e7c08f8f5f08f60f02496c07500e23c0407c80731e961b8c90f92051eb920ce03a80d5004a0604496480183ca01d41c3821301aa00944008181106624b60bb8e7490670794109838700ea20040c080731e96441435d871d051a08fc07380cb003202bc130834b0581200603a80711e0203e40398f4b220a1acc35a90c70d82039c01e8065023e11ec4008f5f074a0e8404d88f31d063d3c8a18f430d3602343f384231ecd200603a802900320f04208843301363a0a3f1c1e5022e01c4037815c870f1f8c0d4807100ea06b479081a71dfa07940378117070e01c403a8d3f019611549b0845b0fdf37648e247e384260794072803d01aa032c03a8025106611549b0845b082220044968d270d1214cc29b8529085e05e473a87e30ffa351c1d08d5f0d86225c3138e9d047e1fba6afc0e5007a01d403880650d6e01f48828d5f0c4e3c3a6afc6e301f21f0410c86a09a8f035c06a807500e23a9478b8f35112e03e48ad86c320021b8c90f4d27822e01d4038864f0d0a371c69f8d851a4e068c07c818d11360ea4402492d8196116c9b0845500ea01c40328433084610d434486510c9a34fc6c28d8f07e202346c885030c4e186c2508d771b2a110c48448018196116c22a821300ea07940398d6910023a4448ec43523892006038807500e63c1c07c8d6901961154208936101ca00f40c6889711361b0c362847b0dc60e3c37d87b51f6e074c2508503065614f4344908b0a6e200248bc23d1ef920ce10981e5123a1be448b88330d6e039401e807500e601c44968f071ad203e41c7893f1f6d24b6072806f022e01c48a8892d02be24fe2b58dbc925b01d400c80272482357a48bc21303ca00f437b86c1022e01d4039807100de019491d89170fc6057c26a84fd09ee14043fe87ff1012117c32b86770fa61f2c3a4876707e612bc1d283a101f2225c34f81e31d21249600c91b6923b157c10980e503a6245e06a8181004a01d40f28213106639d40bc8525031a3a8448b889d1d4a0fc44928eaa922f01d469386889067060c0c0807501aa)) (q (ReplayFast.packedGroup 6 0xc2c11a480b83ce08d2404c61925a219f2403c0e7000d2016324832890070dfc1ed47ffa3b2059a3fec2632321001e43d80068fdb078499d47eb8cd611bc2ab84c88fcf155c94e47e380ba04aa257c4db08be12ba3eec11326911f0603780eb23351ebe86881348f5b076414c82228ee303ac91a463583d2083a2c0c581006d141e5c28425868230aa1e7c5b507c909d62ce8061041e09d49098689085e114a1e6c635047e245a195d20b06d10b5e16b832b12aa08044b3432b83fa07fc4bf42d7928225441018942843f0b5c2f482de843714c46d642198c7e18e432290a504270a8411941e5911a19e2032c5a526a500663d7807100de0064109821f00ca372c065845507da0f3c038842f1dfd019610f80190fc6084c0f2821b007a0fb419583cd084a4d14208832b00e201cc03286870a5223bc217841f1e0a39b477d8f190432021c21f87eb1e1910961e68435079f0fb41959344879b032c22a421b843e032c22a81e5003201c4037821b1b32010c04380731b9a33ec10f87e30426035c032802708224d841e68529083e23bc6ea8dc9087e1f7410c825f12090f36037807119f61a221cfc5370345086e00c821f00de01c467d80cb04350c060c6839e843f006410981e5043e0fb4195803d0ad615a42af807101961a2449f889d1dfe3c7473680e5035a18848ba8300865701c46e38d3c843f006442687e283c714cc24e41df8bd6193c81c41dd80860c02014c1d91d7900663d781e5042607740f183cd065600a400c83c509fa13cc10f83cf0786104407c80d500de01940ef8dab1b3a023421f8383084a06a46d180e9051a11fc40e84ab0e9a36bc21383fe879f01cc03781df1b41087e00c8029078610441e2847b01f201cc0378043043e1fb46f1421f8086025c00c802907861044065806f00ca087c6f7845b087e183c1e78d271bca4b643f381b7035e06d46f98ddb1bd21ff434787ad11f237d21e7c28d0536379430f8df486571f046e3839d0a0e104421783b7079e010c26a80f900e601bc1958de31c2203843b8432b8086025c0378065043e37946f792d9051a10fc3f381b7035e06d46f98ddb1bd215a4195850309421ff439e92e1264a37d23fec0250d821fa604d818125ad1f9e032821f0086025c04380f900de0094352881d05fe1b046f4809b03024b5c457421f8086021c07c81a901c2087c44b47c181f20354039806f00ca077c2838dab1b3a3684208808d087e0e0c0d484251b4603a4146847f103a1284255874d1b5e0ffc34fc569084f14142ae44258a0e10bc6e383cfa3da0f3a1e6c0290816078c21284270d3d087e36186c10dc6207409880c5079a087a34fc80303c5145628c817883c707743d781e501f2084c065807300de0194405851503c61f9c0d487e908aa1044211869f1c1a38846d3828d01d2063445186c110391a7e0658455084610440d480f900de01941bf804b0ffa14ec195869f018a02ec223881d0d82225c9928db08d3f032c22a842300de1f0467b869e8f83032c22a8411035201cc0378065031a038410f87c11c120a449928e168ffb012c1bf807300de01943fe84ab07a236bc10f8e148ffb06a407c807300de04c437086c1112e36846d18daf051a111423f47ef89a6140a3f4c5150fce03e42af856909fa1fa41bf804b0fde23d43278df724251fbe0d4806f0822108c3f780bb088a0c046d747ef80e601bc03287ef1c12087c6d147ef835203e4039806f01d20c046d087ef1b5d1fa60d4807300de38347108e3d051a03a4255844521e11f9e0378cff0d3f24a4065921308aa3b8422d41e384261ebc0ee85151016079407c80d700e601bc032802703c637bc7088e391c4a06a41bf804b01d20a3440e86c10d3e23cc0ec8e1d1c0209641308273248636aa23fc1a901d243c20f1c213070610fc3f187af03ba145440581e5019601bc3f387e908aa4d8422d8411087a226c34285370a5214cc02588ef115e1ff423f83a9100a20940f184f9065612ac3ff41e3835207743d784d503ca03e4039806f00ca140c40484a10b8a19f409888070f961b8432a86c10d3e225c0f18da0904b01bc457807300ca378c6f28ddb25b20a3433f81af0f811fa62b584fd0a021fa4412489b80e601bc0328e0d1bd6087c6d347e980de1a0c3278d09087a23d23f3c43f01f201cc03787e70fd215a449f8d1119fe340c68287ef836e12ac074828d21e11fa6065806f08aa4d8422d8435113606a448c87e901d234143f7491980e601bc8e28d03051a341244dc06f19fe1fba3f4c0cb08aa116c9b0843f21e21284255832b0a0619443f747e78fce01cc0378569127e344467f8d031a0a33f40db84ab01d20a3496f47e7819601cc037845526c210d434486510c9a33fc6818d0519fa140c0d480e9051a128496f45158a2a023403787e7086a108c21b8d0d0d111f9e065806f08aa1f9c27e893f0fd20e94684451581120234043806f19ee366c6d5851512552076370881d0d9921c617d92728f8303e487886cb09421b5c3e0481d87a204c2405c7af04321f8a3a5c0e123a51a6e83583de879f032c22b845b079e188e2b5905a879f035c06582da8433032c33f86270c46116c2eb856b250507763d7821303ca032c00c83ed03ba08640ef8d51079e3d4c8d786271a7d0f3e03981df1e92354407c80cb220a1acc36f89251ec6) (q (ReplayFast.packedGroup 6 0x2c927bcc20304022832406c535101928161018a049ee740fc33b4f7180be0f0a7b2c66f0c9529a60fe8a689b93372412c4f638ae6461451e4f5ba59e3cea77ccef9150d3d4e1d48f771e934c443ca4ed788be33724adc95b1dad3bd6101820113f93b5e76b8ef492b70d1c1a7895a9b9315f46e44f4389c60ea42414f1d868e3c727a0c06107893ce60b686ef0db6047278ccf1916353cd61728db69e630eb49434f2383fe410278fc3ad1de73bcc3b184829e3b0d3455b4aaf868e0d345574f1b86922a2a78cc34915013c5e58c834914fd3c56225840c9e27398c2558e689e2329ec1a889769e1b007c88c4f0986a225b2783c34916253c163cb87ca9dff15c432a90409dfb0b9432e86a29df719545784ef986922c8277bc6610d21256e1a6895a9deb25541a489709de71e4c79d4ef18d2217cc2ee4eef8caa19e2775cee112ed0e661cb83989dd317246514ee589b6139466f4ee386a229e276bc34b1dad3b861a6896095570d1c1a68aaa95670d345594ed98c82147276bc35114e93b561e085a09da701640584ecf868e25f2766c34f16353b2607780b09d8f25d41a58b129d870cbc1ba4ebd8cda1a52757c3ad20ed3ab61c8840a9d57136c4f34ea788c20792751c61b0d213a863f987f7869e0d043fb47f38fe60d144294e9f8cd6192a74dc929069e4512710c34512e5271e4e38e2092573a6c4954e9d8f461e2c79d4e9b868e0d045e44bff86822ffa5edc34117b53a5e3b992769d27135494a4e8f867e2c0a744c0ad1c713a1e19f8b089d0b2c14741c33f163539f61a08c069cf70d1c1a08bd297bb0d045ee4e79868e2f461a08bd09ceb2c0c19f8b189cdb0d1c6364e4d82d2068271fc2e505f138f623880369c73139471c867c9c7718a433b4e398a6e1f343af926e9c6b0d144bd41e58aea19540f24e318eca1e52715c1bb021605e2713c39d0b413896841902e938f0d3c1a389c69c43261c1a58b2493eb0d3c4fa49f3869e27ca70ec7cd0cf936ce6d988949c331e8470bc7b70c21379e33f8de69c2b15cc19e4daf81ea0b7a4e1c9c31b5d38461a783471375382619a837a9c0f137c2748c7c9b4f369c26c8b5c9bfb11cc3254df788e6051493f4df5a50e1f324dfc34f137d37ce19b815c9bdf00841084deb89a21a626f4d0a10911377627284888c5b08043164ddb868230ba013c02701ae097a6ecc2cf050d375e02e82869ba7374c6eac341068e2f326e9caff1b9f0cfc58a4dcd8aca41ec33e4dcb8f361e8c2f14dc983d216826a9c3a920f124fe6a9893e9b8f1d943ea909c9b8326141a58b2287770eec6dec2090b4136ee1a789a89b6b01a48794859803221626d9d261213936c627184e5194d344669f8d1092ff2c741a5897e936f36c41a78347136d36c64bb834b162936be4c1834b164136ae27184d7186d369e27184d7165536961a08c109b472c341a289849b43033c066825f006205da6cec6610d29366e082812a9923138c27284d7192136666ca834f068226a26cacb05068a25f26c7cd5f1adb0d041a789a29abf25dc1a28afe9aa70d3c4d64d3f868e0d3c1a0899c93870d1c1a789c29a4f2c1c1a2897e9a2330ac4964cf789ca135c5b34c2b86960cfc4b74967866e360a4a8c4e309ca2ce249fcb0b068a260a496c971068a2be2495cb11067e2bea494c973068a2bea493c531266916fe25b85be9233018490e491781c24892488c1b121b50c06074830083bb03840ee490f810e4d2a482c0e503a51b1e14586c6895f195c25747c1811e1f02413c045104d23e60d9934291eb194481248f381ea47ba477c4f7214522be07a914c9137010c921424d852a09323ecc0e90fb11f4621f87d08f930a5c3e447c780da1f1a3e2c03b0f8920760f8881c8a2b06fc28a48978086225a444c335107d21ee07791ae8f63037c3d847dd837e1f7210cc5b10431217e19a92ea909715d42f148498b4a001a423c2ab01b5208e259924a901b049c24e47a9868e0d0445445e184da17841a088d08bc30d041a685e10bda20f23aac7a30e571f3c33c45e186821784046808701161cac2f187a70eb6105a395c57311951c5e0f382308bc317842f685eb0e2d17862f0890f0bde0d344244717869a211a2f0c34d0bc217bc488925b0ae61e8c3c5833d10451786425925b0ae61e8c3c5880d067b08042c4426d867a2224136871710be17bc2f047178e2e21dc0468087082e1d543cf925b11091c5e19e888904da17b42f0c8390576204a20cc65724be40a219ec08d010e179c2f2888510be21dc92d87a70eb61cac20c426d810e022c19e88890bd2179441c888510ee496c3d4871704da07fc409433d910a17843d4871710f60cf443e487b8bc21e843db85f50c250cf62f087a30f160cf441c85ed0bde21dc42f85730b0e1cae1d3885a867b0cf44478813010e022c13681ff10f5178619e889b111d0cf6044808d011623bc45785e10be6227442786590cf21f3439588850bea178c43e86310cd21a4c1a9833d10a51786046808b0bc22212457c7a30f9e22bc33c8659109d23be044808d10ae221447787a30f4e1e843e787790f6e19e4309862b0ca6195c2f9886b0d22155c29d851110d923be92d88770bda0d2441c48af8f421edc30988a38be622761af934c9137023444a925b111b21f443dc5c710ed21361508236904b00c400e8210903b) (ReplayFast.packedGroup 6 0x216642c801910c54ef6237855709a5222e356888a8e571cac30953bb89563e9a9dcc6470c7e0ca2173c2e70d454ede70585a51c594a1694287cca76b17b417085a0a637170498d430180860c02951c0ad2545446629a9118877717bc1dd52798bd649e23e0c1c50f8130ae1a38c2a904f038c413489b81c2226a0bac52b02e94a662939298a65f14b499753b38cce0ccc9d0492380d6248a352c0690d4923a603488e8a19f16948678064a76306a49b853af8e0a1ae403e8005044923c604488f0a75b0b3c16480daa757198434882b11b394ea63c7858ea74f19a43058692a74b14c449f5233a4661a5a9d1c5f30c214e862808680a73f017c1e0539d86ee4e6e1b1836101b54e661528378a72f0a1c14282c904bd37660508dd8a72b016c02f819ca727023c04a843c8a43024404a8520a72305149c7c3e5099d4e360a2832881d703ac059538b804605925dbc6ed0d692eb65d68bb6a71311a423690aca70f0bc4856538586822cb29c1c57d1da9407e339901ea7032d4489a8b6885970a1414382cb04bd4dfe1a09348a6fb0cfc539521fa43e136c2738c36a6f728542748a1ca6f341540af5377876a11ac24e4dfd8cde37f276ac5e51da94dd604a9374944f0d045e749fd944e0d0c4fe5261868e0cfc1a48a7282eb05d4930425d83d20972927c0cd08a9476606784549fd306f48564fbd8062493a66eccdd23b233a2724cfbd1c9208fc7f45375871600da9a4d34917ce139c600534989ca4d2299ac34d26693b5600f80351da94dce5b9834118354dc607c8130a6df0b44143536d81ca07429b5c2d1050246941bc5343a6862a2a9b4d051099d093e2ed824e872f0e5c2044bb580b24a325d6cbb509d22eb29b3c3a5083538be7178fd5047e3e929b2c64f12614d8e25588f0a6c303bc22a51ab8142115276bc52b08ee05d42058520999f46ac76b8ccea6bb05cc28e4bad97522eb42728bb2a6a719c4992864aa59f03e40d490f092074b3c6fd89031edd4d2e58a834117994d262748be0a68b2d441a08c00a6872c3c1258b8ca6772af42728ab8a64b0bbc992515580b6455256bcac115ae138c566533586822a7298ac46f24fd4b3e98a92cea64b0bc401b481f8032207a98dc2af046524260358908a62b090411d8e0aa623187414052f38ce611cc178864aa4a7494c19f83471421494e9298a12a5bf2fc496cc34116714b4e1a38950a13f19cc84f4bc582820c8a192c64906492ede5e28bb698e713945cb4c5f9942311462f84e318e5328665084e709ca30ea968c4e717c54b3e7ca89031c3d2f76179838c964b2c941a3833f161d2c965ee8b24a57f041c084864aa56f14d40d152a38a6e48aa944d0ad033949fe295851aa4ef02840d0526f81b60284493526188ee147292fc341186149561a08a36a4a70d045135243868e315291ac0a1050548be2988688a45302841678282a44b11d42054ac5958a139c26d8aba958b2b142708ab8a43f30d42708c54a43b1084344520b962247f62b98932a3df091c1fd85e2a3c315cc2ee51d987fa32d27efc6591eb52ad67ef8ab4a3670eb48d951d38aa24bc28e6c5512545385e3c78e16a3872cec1d38b28a36f140494a51b3875231ea63cc3ad075231e28d7d26b0d2146ae2308465199546a622680daa34f137c664519b812e068a8ccc2cd06f51606337864b0aff15fc2c051958cb23c8e2b98f22a323137c2728ac49d3b1cdc35f45df9d3a177a81fd03f0cf93cd632c8f34a2eb117c78f515b8cee40fe81f9312a2a746a43c64b1b818e1dfc2a14ab195622c6a054c0a9073d3c665588f18940b0804502514782d2067a8a2c4e326c544de26b8eae95a72b4c5b84fdf868e3f7a55acab51645446609384ff0931177e2b985dea20b138c1d49134956b0d3455a48d991b2385a87fc5750cba17d487ec21d0b4d43ce0a5819ea1db4c6c2ee50db806a11e2809c3fd08293be61a3901295672acc77c50c9a4120fa285ec3ad226a426e718858e8f4b17cc29d8ef68eab19543aa88948eef1dd43bb87cf0f4a19e431485dea1170aac83e5083857e202283ed2270aba1a5a835c6690d2540962388e9ea0430e7449a501f88e2192a80cc2bb10114056863873ca0270d2453b50078a7617742f98ef6a0070e9483c46dd8a76158a176c5f30d210bae17682eb0dba04727fcc46107fa138c1d287589fef010c78ec1ad0e951d6624184150eb21d8a196c14106593c6e23090349c0f007c01a83c099c3193c2bc92b6998f3c7478d4aab9556331a5e2cbc509c62eca669c2e50cb20c0a650cca118b1331e53d8349162925464a88b3916fa138c5ac4951998e25442748b28998f2cbc2738b50994313a461a4bb5976a139c5d64c918192116a640cc811922381c7fb4c81990233846504c81998e334c2708c8099c3136c2738c8a9943328426c8ce09fef332c26e8c869fe7137c5954e97a26e14f474b4f079e0e29e27f5c6590cae2ba27f1ca7d06922c5a7efca8906922c8a7eec4671d3d3f6e0d180eb02bd3f261fe8fb09f8f417c21e4fc5823e43240e94fc18c9e4bca7dfc38b08153ece1a68adc9efb14d47be4fb18a7a3a5c8144ad3869a2b4a395c72b0f713e5e23384f1092d2ac61a6834715613df627f8f7c9f1717ac82340af80ae02ba559c34715653df6093849e9ef7179c8df4a07840608045034f1b9e36))))) (q (q (q (ReplayFast.packedGroup 6 0x5144565844b0bad2b2e327864d159633942738c8c959722941a38c48914b106c452858e93cb085c08c84d5022e01240af81670d0a279495790f3132104fe326833706f204fc01180710c9e0b342eb4a47847e21224f2c6850c9a19444778bac842f135408b804902be059c10b89e5148e19441a08b96948f19440a08d1893cb19445a6814115cd085e26a81170092059c0af8071025a193432882fb066e008c10b8b4d16b204fc32c86790f961c9c4f283790c6e0c1c34949e58ca219345ac865906a60c141748afe842f085c32686511cf90c1e1529162842f0b9426a81170092057c523812d0cb219e43e987cb0d5a1c9c183830506a60bec0b3815f0d0a18dc328863b069e0d3410b84c9255e43cc4ef42178c9a059c17d833706f2085c0af802300e2070c4f28d1f0ca2233c500821d1595347e327864d0b9d279615986390c6e19442e185f3054a1874309917913c9291e5238d1b8c9e19342eb92f10ba5291e26a81170092057c0b386850c9e19440e184c3148e346c957814721e620944ef8d490306351268dc651169a346619792429a2f070c038864f0c7218dc32685d70ba64974313861b0b860c4c1568379066d0b16072807e809301242408d170902045c342864f0c9a1a0c3728ac90bae068c85786271aba0b1469242d7831a0b5a68bd0af1aa1012626a864f0c6e193431d9461148e01246a7814f099e1b942eb85d30b7a352c3138d1b03f619443418d4d050e09a411d8a00948f193c3288a55199208045a64049948e51840fd81170d0a193c32686830dca175c0d18049029e346469142c5831a0b12024c1170d0a1b940d1864f0c9a174c2eb8651190207ec26a86370d0618ec26784cd0b7a16d40248d171a33063431382c5850e0b5a024c60f0dca517c024806f0c9a194407c93b10dc21b9c863871d023e34640e581cd031a02440df8c5f1a3e0b341bc80f31af6348496382c4a8c351848ce8d5b029e34e407c93b10dc2431c3728d1d0086063408f4ac98c9e014c10881e9041a1a0c37290570505291e2af8a47159251868ce8d48959303cc87b86e520aa356c68e8039029e03840c68fc51a71291e26a8685215e03cc2b6864f0c9a2b2452391c38c4e175a523c1fb022e1a1432786510d061b9482a81a3050e007416b8d19031a14540df8d25087a05e452391c30a9608046644ac983f642bc327864d0ca21a0c6a885d70dca189c2258d1b1a9a0a1c52391c304d20804564545f8c9e19446688a5904022d42a2ec061042200d41e2545ba75a0de28bbd1772799516621180ef08ad431686285869af70a6c1468d7aa8af0a3411254558d82225aa29c433249151461a38c62a89b1934a2649e98c9e27a45af544f8d0a154c2b651c38c9e19448e18b52a89b2d9c3268651199604644f54cf38c9a19444a8864f15ae080c66a8db119e5512e02a913ca893193c328913c93d304644f451798d0a45e2a23c65118aa2c5c08c89b8a1fb197487e54458bea1842a21c1050a2951060508286a87f1944906543d8966467aa1dd28724e93bc62b983fd1e76454c3c6853b0f3e3bc28e0c01f238150e62f68286a86f14cc1db8496a86b19ac2ad8694a8670fcc9df913486070874181543180ce039c14580c6a81b5014120940ca85f119ca16c6730282133a46ec65111b950ae77b91e3210d50a632b853d20fd509e27e849e9f8b03e40d48fc481d7013c0755425953e29cc10089faa2a711842b983ad0b0e0ff48a951659eee139c7b950cf80be125a792c465261939c68678f251ce11c6e380910d0dfa1c6c8b25423820a042428e54218a6a1272a0fc685033d433e0c68e709cdf06340c18e6e9e4f0a6411343258c820c92424c44710913a06155825e9a874e6c34a4d199d02350c0c68d189d0306240c18d1a9ce739cc0c481831d0139ce739818d1e4d3b06830802120a93ae6261814700664182745ceb9030a3b0273fc44706fe0fac8674e719cfe060c73842c5858a0b1c131823b1d153c960c48f24a83b29ac51282031419506e0fe81ff1709501601f9404a83300fc03f5417847e4eba1e9c06d07a61b2aa0ac02f0785504e01d80988e4b0cbc392541181fa04c2907c52d241d503e0f7917ca81b453c160540b8cea175aa04c5b10c95501e17f8134a80b090403e540381ea115aa00c4a709d54ffe01d807ea7fb033422b53fba62e14b427e81670ada057c24c832f0386043c0a353f9803a4fe2552c34115491c3672d8e550e1a39629fcc03307852f7601a803317b927be4ca894f043a27ba9fbc1ef054e08c29fac0f105420b7a9f9c39107d14fc692b83d927df003c00a825a8433086452d85a0a7db11242b153eb80d201ac18353e98bd20a029f3c5250a9a14729f2c2af046d4f8e1598618a7c314ac8df53df8a8605bc376877ca7bb11cc2674e199c3217729edc55726294f662848f2c900f0a3440340178702013400b53d7a14a08d29eac03d01f6060c072816f176e01fa9e9c81d07d2432401a831504694f462229356a22303cc0379110a79f024c15380daa79b10fc1c183d6a79703ec0d3816ea3ef0fc420991f6a79315840d68904a78f042c28a46d9807a1b628dec1b723794f16079856908a94f0e07784230162008420453c189fe41622d5c21d0b554efe3af87468103039c0405267888e076486748638a6a499a181c2e90605) (ReplayFast.packedGroup 6 0x526e14791691cb552661c084008d370ab40798e530352520c85790552222398400f8e6906fe08cc25585a30d3604d2972c5a3054e39641508e5b055e39ac0348289019e4b9486587810e7e180c302860f0bb639942de8e6307be0dfca4bd44708ad52561b681d4a92706d403482ff238e1b3c883910d002208a28e3c00b001a471aa48c08b03c200a49ad8e55047e43dc6cb548f85120a841518e571cbe078417f9341845243449a0548d9cd6111c22484431cc639a47328557081d4d5613f8263048227fa8abc36d0d961bd4369873305f60c4c1ac8e4f1ca21a949b680f728fd41360d481ab1c9e0c7c72f47438516098c8ab940c8dfb47cc72e420589420a6c07987431cc608149aa85a322f24132102c06f0e021c1438786fd20d204d409882ff00064b1472f809121ee06f49638e5501b6396415182051cb54d569aa948ba1ee39523a1c4a101e60a6c2d284470e864b8489d83df1cca39841be841d00aa0f0498b84548e871d043a19069218604c4a44c0110449521e2508e4f0352501e8578e6101e6415487b80531caa398c11d913b1cba396c3a0920520d2501c72f405380a6395411d8e5b2286393c72e8e530352076401083cf1cd60a6c90283e520c2397c2d184a105fe1ebc11454858b7a0f92a41c01b01924152078c06f01e2036aa40c3ef0ad2399aa3fc18102ed51f60d5828f0d95432e04582950d9d01c603890cb28f7054c72e407182a201c28b8c28d0526396c8b88e5880e3050468a80711cbe0c6c19094791cc6111ca2682b11cd5432e0b383111cbe01c672981411cce01c407a80f31cb6365c0b3836d06260cbc1998e57047e291451f84e1147101c60a0813d00e20bec7338d152286365c0b38313062e0c3472b90cb1cc651e69049060a19702ec06283ef087e111c7328e6b012a036c15582a51cb2396c0f0823f0446432c0415477847a51d672e83131cad4aee1c692baa8e701cc68a940500fa395401c81e7008200dc1c68e60a81f0a24145828d0522396472b940f1cd551c61318e58a89b1114a268e68a6af4d5c8578e60a8df0aac205803504bd51b61898e5c9e1b3c3482a546b8e2e3952a34d0c91cc5519e9fb9243861e39726c9c08b1b251f7e0308d15034a06b40d581a9034e39a472f8e4f1ca215a425a80710122042c2ae92af0d1a145c18d90632485089e11387df21c600044805465847608fc72a919d1b2d518e2d284470e7e44341ec801500c95186733945f82b63972a28c41d1f7d513621f8e65012a4442a23c41d1cc145868b08e4ea83f1464856535d9a2a1a2297ec2411ca94b5672e9283829e054c6cb83ef1ccd490e1c68036a3cb039472951798042413a8a1c14f1cb944ee2d2837f088e0f7a102c1db04c608122d9c27722a916b62d985aca26717b449a4eb78142068a1a4ca9106860d2457c4e719ce23ada879c4bb09824292876c34115293b56295935c95230d1c1a6834115210f1e01a81f31daa0f1a7b9c5c30ba53cae0d484a702693b1601083e49d7703e43524205a2660d041024d218116348275cc1a9026939de22486ca90e7037c4394dbd80ae04aa6c5c05f0255259e32689669af7016ca244601852e18026bbd0f111d235c600983d6948704440bb435594263bd4521416d81fa1b0c35f86c50dc61bac37d90e506aa05b26a6c5e925f9352e06980c9011e024c16f828290df117c26d848490c317ac6a547f590de1fd4430888707fa025404780911d8a3534795818d1ced353604a808f01223b1475d4d4b8a660edc9c94d45811e024c8f24d2587fa43b42854d21852a1a9268fc08f0056006c04881a102553466923819c9a2f06140e94ce589260f12291c46f0a4531a601a803305e52eb62f491be85c314cc1db82e124f12e5e1428287004f009c8b64ad59ee63cea565c5ef208d29a609392aa948f17b49414a078bda0ef46de49f1850a03b405849e98afa081c93c49e58aae46b23d8c64f0ca235d489e8d768d630eb479d46a784e21a9a264d13b0f61085e327864d0bad04fe3eb883a809303e40db8130804704fc10b811709aa01240af80230c9a05045b3830589ce2caa011c4d5022e01240af81670d0a008c182856d03863ae43428d170ad90c16326813f0ca2254209fc2170902135408b804902be059c342864f0c9a194408c811b15960cdc011836b060a068ca0f92af027e1ac44f292ab0142029c26484c313d20e241e349e98c9e35746c58d511a1209dc10881ad1aea079c89f823f1acd132603884d50c9e18dc31d84c913d235746a88d091b0a450c13b821101ca35c41bc8d7503ce0fbc14591dd1ace291c6c649e98c9e19441df49e58c9e08348aa8d5c8d6313540af941f0376008c3268167066e01c44f28379275a1ac24f2c1fb0376193419b807106e22794358c64f0d62139467949e58d06376496382808d63281c5348ad4827f4abc08586850ada04fc2a58fe8860b2b2c4f28049042e27a43268119060a13941a089b0860b046426a83050c9a1a1485189f0860b135408b815f05ca059c09686590d620c141a9813e93d32b2c4f28217023212044a6944d13d2196410092d49597045c26a804902ce057c0a0832f15960d1ca234acb822e13540248167065e057c0a082170c9a2b2c272834718d12b2e08b84d50092059c197815f0282085c24082f70d0a068c04b864f0c9a)) (q (ReplayFast.packedGroup 6 0x499c8a18e4f094e501a34dd0af233a03cc1378e6300de0214730837f07d61c64732809501b63974a078e5301d20acc72a814f1c9e06a4253877f088e39ac15782ab1cae396413f823b0d351dfe47483d68e3309bc7318e6107d6503c72980e9011a10fc72e814f1c9e06a42538d768d37098c4ff426fa2f20f9413782938b7a395a137d061098608141e78e6a8453430c3f642059ca6393c0d494870409050e8a18d96810b394c0428e571a2a069472d828d01d2050a0d2c0cd01b2189c16d845b20764ff20a1c0851cae08a473481f1034a02240058e51037606f47278e5f04de0bfc0a142298452070c7274229837e39440e28e5f010a395c17f9139028743440a141f1888a0a4c73141439cbe021472b81431b2e467472a81d901b21eb4114823b0b46396c313911f222e17520d2c1431b2e021472b806b034a031c83491431c9e07c473481c5037e397c89c8e5083e3050c6cb8e53010a395c13792c5037a397c0f8892284df050c6cb81a5026207c625294608287021472b806b034a050c72f81c1037a07147298e4f1ca24b1473480e5011209bc731829303e241a43da8e5d094248149258e5b1cc20a3411f831d808243a20f8c1431cbe071473481bd1ca603941378e630526394404480851cae01ac0d286b922a239540f880c6852711242208e6b0e3239920f8c0851cae0364149828d03e109be0a18e5f037a39440448e5301ca071473481c11c9e4b140428e57034a036422284ab124a24249b190691cb60a4c35c8e5922a209bc72a4143810a395c0d280cd01b20a6418e8e4f0376070c7288e691ca6022407281431cb6189c34d877f0dea07542af845a8eff021472b806b034a4b6c3658e65089211147358e630e330e441e7469b86d6447a0a1c31d1c9e394c07281bb1ca202240e18e69010a395c0d280cd047e0db40a181d50abe116c0428e57053201ac0d2860f0c361f647358e770e31050e18e8e4f1ca603940dd8e510112070c73480851cae0a6403581a50dea1bec36593af088a168c0a18e62863b021472b82ff0532069406680d91a2a0c7489c81351ca2394c0df80e51b7239a46cf8e5b094a395445786271a8e399a18ec0851cae0bfc14c81a501b21b9c39990c3063a08fc72d911f06d60d7218ec0851cae0bfc0d280d91ad61eb486080e71caa07c672c826f1cb507be30f845a83af07dc12f4143817603140428e57034a14ec2208e6507224fcc8b081bb25b903560748e5281a3039ca02408583de03446cb946d0109034606881ef1ca6039403381c31cd206ec72881c11cbe07c40d280cd01b201f435986bb0d6e444c38e80d504624fdc0eb81e71cb239543fe90cb049a396c224826105b6187c73540d5a8da07ba068c1ef01b203540688d15007e010472a8e6103ce08cc1188671063a050c95d41f3a486397a0f7c1ef28be1a6a0f7ce531c9e057c6cb81f101ca07cc73593d303ce07bc72a8e59007e01f435986bb0dbe1c748798e5f0ffa1dfa879c1a5037a5294962813083e7365c87981f3007e52cc72a41f383e207cc07281a5221e01f400590cca21f019c0f881a501ca07cc88790e91ca20a740de8e5e8d37021468a816106160c5434d920929091a6e0b08e671c9e021417d8e531cc6129c79586e10dce1ba437687330e8a1a6c734844526ad1a6e7318085061e0bec72981f1037e4b148f381ef27a61a6c73551e7837e394472f8e5906760d648f38a2d039a154c518408581b208c4066808483e34ac4727914303e14ac6a3392b103e1519e06c8231003e033482a81f0a5634ac42db85bd1cd6398c34dc44705f6394c06c869b1cbe52e40748e5d1cb60cbc88f52b1819a036495847db888e39aa0f8c0d91b2e07c497182371caa0904a3b8e5b1c9e519c88f41f19b2e019c0d280cd01b2168c2db85bd0b7639ac731844703e2393c0e081bb1cbe3944729829d0112039440886cd0da6398438787810c06183c3ed823127ee075c72c824d04c20aec16d8e5a8fb703540688d15045a51dc18e8143257639520f8c5b71cd616f473184471b2e52a43ed8e69038a07c2a54cd97019a036411881e71caa090472d8e5d28ce0b7c2e48336a8cf365c72e82411cb60dc40f8c1f11ca51f6e73184ab1cd6168c0d282fb026a1ba43a287db07be01ec00780130d4a0a7414b94671cbd4f4e06c917c8eff52ec72d454789464f442a3877f0e8143ce22384490886398c734943d1cc91f6e25583dc83e70bec9fb8e59052e022c06c823103ce395400f8237019a41546cb87db088e52a20f8cd9701ca397c0d280cd01b2019c68a90f305f61c5c11893f7046e395400f803503e607c472c85a30b7a16ec2db82410c96398c7358e5b088e432c40886b71cc250641f78e670916189c1e082db207a116a879cd9701ca397c06c8d15296639541208e5b1cba52ec735829d2972398c2de823325ce4f4c72c84a121e6022c73484491b6952ee06c861d0b6e1832a5cc1a5053a111ca5b84ab1cd206fc72892c501121a92a5bc8e91b6a022ca5ac00f1cb20f7c2d192e6a967365c07280d903ce4d3c9718e630b4616dc735844710224af473054b1a80a3952a57d3f701163962a56c2fb046152ae12d89018d96001448054a98b7a398aa53d45f1b2d52962db84a1006a0fa473194a3895652863478e68a93f03d472d549d8382051aa33d4671cb1) (q (ReplayFast.packedGroup 6 0x4cc72b82391cba0bfc72f8213010a47ca11cc1110b76398a109c1111cc6111c0878e4f035e02240f980f705f639fc3524133806204cc11c80d50426396a11cc133047200c412682928b8315a42ae42398222398c0878e4f004a00ac0188085088e39ac15791630472036c079872f1b2d04ce0188133055a490c11841338266035472d8053207504ce2d18e5f0b6e04cc0888e631cd616ee2238293821e393c04481af04df03dc0f986a4826704447318e6b088e043c72781af011201a40f980f700660bec1ad8e5b01aa4fdc36686d31cb21bb43c0833b02e2141482f8e650bb61812088c10f1c9e00cc68a8133035e0442099c10f1c9e04cc2e08e571cba0bfc72f826f1b2e0a4c2dd85a305f607cc04287130de61cce8f98e5a8de7043c727826f1b2e16ec2d181f301ee00cc06a823f275e41a4379471385460aa472d8e5901aa08fc6c945c18b7a16ea137c10f006609bc83083e308e6517c26642938b820a4c72f45c18b7604cc0878e4f00660bfc72b85c10e250a4e1498d9700660094015808501e6036c1588713a91a4182149c2930b7604cc0878e4f0b7a395c17f823f21e6397a149c0bb018616ec2d1810f1c9e07cc07b803320c212840989069275e0a4a379c131094241822c1c10f1c9e009401580850b0516ee01983e48b07478c07a8e5f22ce0bfc72b4133803a04cc8278d968267160c72d80d500660f942d1906103e604cc83494170525160e0199061004a00ac042858301ea1eb4a464133821e393c07b84a10265160e0878e4f01ee00cc2c182a105460a7c72b8e5f1cb241841f284a10b464ce42d6d0d10fd9160e0878e4f03e603dc01980250056021468a80db01ba394c0d486a50112044672881110226419a1adc2a1006252b2126c2fb0469050e37987330e261bbc88681e105fe093411182b906b1043e0f980f70066042c72880890b0616b42dd8e6b054a0ac415582af1cb6397c72c8e5701aa0cec035810f0286398c7868e6920e6399447c844121b9050e2c185bb1cd60a9472d82af1cae050c0858e510562397c1558e59067603542d681f31cba053c6cb92830106394c359836d0e5a0d6a0a1c23f0285043e2dd8e6b021e04346a345bb8b5a160c0858e510112043c08681f31a2a16ec72d82a113fe35dc8a18d972182419473150c19cae01ac22391e50d9935de4ff85830b76396c1508e5700d6042c72885ad011207cc6bb86cd228640ee8f28d9693ff042c72885830b76396c1518e5f053e396419d82a11cae07842d681f301ee00cc38786ed04a605c42ed87118a0a1a2e82f8e648b771a2c72b8031021a043c68a8e5d062608d42dd94088d17519406a85ad0b06042c728808900661a2c73484490e22365c3bf8e6320760354067802929151dfe06a85a500521dfa388c5ad00d6042c728808903e61b4c86187111cc624040324711806604ec830468b80661a2c22392171cc51a2e06a85ad00d6042c728808903e61b3c01992171cc64b54a3145ad82161c4472845839ca61a2c73185831cd600cc2d68449242e39a22d6c10b1ca2069c86085ad0056009404280db01ba27fc72b81f30062364c73b50c18d16398c019903b8b460f92345c5831cd616b40158025010a036c06e89ff1cae042c72881f30b4a111c3458711834e394a345d2d527e116b63888e5f13fe445c72b45838056009404280db0e22397c68a903b1cb2043408785ad006600c4345864b04b218342c182d30bd2164c143503b8066042c086810f0056009404280db1a2a27fc72b85ad207603743888e5f00d6394404481f301ee1a3c73481b3018e1bc488790c11cc9445ea328e5d23e2396a887c33911f143ce72d8911a40a3972388c711021e043468a85ad00661c4473f810b1ca202240f981b113fe395c035802b004a021406d903b0da61c4c07b803104be39640f0891106a20932860d05f081614a428e503ba07639a422284411cc63994839d2dd07d140ee7868e63207610fc732503b8c1a113c2054f0d89860fa273fc025005602148ae4711804a00ac042915d0e2139de12f8e589aef04340858449088e110c7348e631cca41cc9f947119cd6042c72881b113fe395c035808903e603dc019803104be39640f0833b0e22094c2ed8e651aee031c37881710a0a417a6bbc10d021600cc22484471cd2398c83990608e2302240f980f70e221c3c37886cd02e2111c22185051cc6103c73249ffa8da00c411841f393fe0a24018823113fe35dc735829d03e535de4ff8289006245f26a3cd150b5927fe0128e57010a45c2491c29b095616949a047d9888e110c7318e65012a1ef2397ce5303520bec06e80c91cb60abc0428e5d061e397ca4d836d06ba1cbc2db86b725c652c2382c1a901ee000c962947f227d020611f808080a7394c07a869b1cd206b4042806f29061eb4735844920aa00849118e61233a395431385a30fb2395c0ec829b1246398c8d0906100a6157c2508225240e1c12491ce530d3639a40d689232286393c2559406924739fc0328e670e1205443a28e4f095644ea3ecc0f50c4e4fd4786832f1cb91eb615280da8eff467472a46bd86fe111c1f585a307b21d1435e8041058a394a38cd4511cc9093e14b824e8d375184079826f1cc6394c0378085233a395434d8e5b2446520c73080db22ce478c1bf83eb054a395c72f8e6b0356) (ReplayFast.packedGroup 6 0xa3406a81430b4616d473180b51cce19fc2eb8137000e0fb4730859d1caa076411290e30d66501209bc1f11cd201940f940b58b6a398c2d1802d01e6365c0888e5b1cba04cc72b823f051a394c06a813701064ebc40386bb0df6030c0f8871d045239a41b680b4828700b40798d970222396c30d8e5d0266395c11f8e530286175419a836f1471050e09b85d50cfe399a099c0cf0b6e08dc189872f1c9d00b604281430222396c146802d1cba394c06a861b02e2399c33f845b0baa15a42d185b51cd2398c0f881ad026612ac0f9c1531c9d05c672e81111cb600b40b88d971ca6035430d813701061ae437d81f284530b041a881d083e70354042845b1042207c2af80db0562397c0d5949482e3413c0ad92210042399c0a78e61079e393c34d8e6309960fac2538a48805b021401694651cad050e72b802d855e16dc016413787e20fbc7308e6302270e241e741118c36345407a82a508ae035c087c0f51b89035e22b852f08b503168568e50816f06b496d40659ca6365c03280b71cb6187c34f80751cc610fc73280bb018a01cc72b80d70196345417f8d9f1caa0b6c13c868920a6107c22c4065812a02141838064812b00bc04a8e65087e0f3c73140b780e602dc72b40659ca6365c72d8065010a036c05b8e570d1e1cbc72f836d1b2e019405d80c50e2e39542db940d205651c205bcdb9016b1a3c72f4065855e0ac472b8db91cbd009601981111cc601947288025088a10fc1378e68804b0194728810f1c9e07cc07b8025016a39a40a180b70b764624729847f1cb502de0a181131cae0444731810f1c9e07cc0b880b704ae39ac2d294931cbe0a8c1548e5b1cb251943d587090e8a4b8489d8e652096398205bc1430226395c05a8e690222398c0878e4f01ee02dc06a8e5b0b060a9414f81371cd6396437385a50451095e0a181131cae043c72781f301ee0ac41558e5f1cb206d417f917a82e3050c0898e57016a39a40328e51021e393c0f980f70a323994046817104ae39ac1588e5f036a457a12bc17100ca394405a8e690a32399428281430226395c0888e63021e393c0f985a52926101472f85db055239620b8c143016a39a40878e4f01ee02dc06a8e5b0b060a9414f81371cd63964370874d02e1050e0898e57016a39a40888e63021e393c04284a1094e399c0a180d51cfe396c2b48583054a0a7c2ae8e6b1cb216943f6901702e1050e0878e4f028608e60d48e528287044c72b81111cc616b472f814305460aa41588e5b1cb239ac04581e10b4a51949ad414386b6043c72781131cae08e472e82fb0b5a397c0888e63094e399c03481f3010a1b3c35b868b04ae1ccc11f814284af044c72b80651ca2043c727806903e600c46c9825b1cb2076412b92731caa4504130836b217e396a345c21d07aa020ca5345ad821e393c0898e5705fe08e21adc0b51cd20194728803306b508e605a8e6900ca3944019823906b70234137ce650a32417a11cc10f04de393a089ce53022602d473482a71cb20abc735808b03e60a8472d80d5021e393c03482ad1cbe06d436a875302e21b2c37a80f7010a0db487881b509421b442ae417180ca39440888e630a0a14643e88e6482270194728811300660074012802b0062345411882330b624d4a05ac031016a395c0b882ad295a02d472b8171055a043c72781b70222398c25581f301ee39fc88382138116446c72c41719cbe044473180f7021e393c0b891bd0dd21d1437180b51cae06dc255806903e6084c88390cb2969084e06a8e5b054239fa0b8c0b51cae0d6c72d80d505f6043c72781b70222398c2558031046a4b9411840b58472396c0888e630d1639ac2d285ad021e393c0db84ab03e602140b880b5238e524c17d821282e308e472d81111cc61a2c73585a502e216b60888e63021e393c07b829f0546396472f82ff0b5a46f20b8ce7f02e11a7e4888e5e8d1708e472d810f1c9e06dc0888e63095607cc07b82a51cfe43c42ddc031011639da11cc10f1c9e06dc0888e63095607cc07b80d50b7639ac8788031047116ee06a810f1c9e06dc0888e63095607cc149c5a528ca04ca11cc08b1d0239620b8c10f1c9e07cc0db81111cc612ac07b90f08267495c9f783de80cb0194099414382b6365a032c0651cd600940158085060d04ce72d80d5021e393c0d781f3011201a40b886d50f0604cc72b814305fe397c0328e6b0d1e39a40888e63021e393c25581af0066152428285090d1505c60878e4f0266395c0a182ff1cbe019473581111cc61114a5041439cb6050c0998e570222398c0878e4f02e2397c11c944d1b2e1ecc72942399cb605c472f80d500ca39ac0878e4f035e02240888e6303e603dca51910682e3050c0998e57021e393c012802b010a036c0798d971b72394a0a1c0d500ca39ac0998e57021e393c0d781111cc607cc07b803305620aac72f8e5905fe0cec0a1829302e210fc38840658266395c0878e4f035e02240888e6303e6169422380650b76396c06a877f0472365c17f87131cbd16ee03281111cc604cc72b85a5021e393c0d780f7010a0a7c1518e591cbe0784a47833b05fe248c25084a70f9239a473387010dda1a7c0b840659cfe0192109c6fd1cbd01960888e63088e04cc72b810f1c9e06bc044806903e61b4c86182131cb651943bf80651202365a109c10f1c9e)))) (q (q (ReplayFast.packedGroup 6 0x16dc735400f888a1cec00c80dd00a6365c03383df001e07cc3654007804a02140a3947500e6398c08780751cb60a340298d97047e01cc7318025010a051c038801901ba4b54003407581ea0062039d47b004a02140a3807105f6006406e80531b2e345407a8e5302ce396c1898311062e0c3472b8e5f219208fc14681ab0b46089a016c4df09ca315200cc02d0032398c03985a307ce035413784c31dbd01ce0408e651cd60064731808500ea035409992c71cb2176c0398e5703c2025406b828d00a6365c11f80250f561c04384870f0e9a1cd412985ff0c1e115c20884030a0a05ac06240d581023994046814301ae01cc72b828d01aa0204732808d00a6365c03380950032398c11f85a320a20c747304143812a035c0398e57051a014c6cb823f01aa019ca5541339cbe06ac72940818032398c94985a300e6006473180d70102397c1c880951cae0a3406a919f07c61284a498e4f09861a62040c0191cc60e4404a807500a6365c06b80731cae08fc06a8085258e396483092930b4651443d594911cc2438c02086b301020fc473384b9287a393c0db8e68812b006473180951cd6110c732948d233d02560f88e6901ae01cc72b828d01aa014c6cb823f028604cc72f80191cc601d404a91dc83e3035c0398e57051a03540298d97047e050c0998e5f0032398c03a8085089211047358e65056243d20a1c0191cc600940428071028e130c0f88e68803300940428229018600640a184a100e2051a114c0731cae043c06b828d00a6365c11f80d5004a021400383ef1cce08a411582fb04b6393c0a384b504df07cc734425b847208a2115c0731cae043c0298d9701ae08fc146822901aa001c1f68e6107de399c6cf8e550fbe394a114c0731cae043c06b828d00a6365c11f80d5004a021400c81430942051c17d8226821f16940874143845210fc2228e65028639a2114c0d700e6395c14680d50526043a0a1c0531b2e050c1f69481288e11520a1c0d700e6395c14680531b2e08fc06a8849021d006600c810f805a39aa00cc10f0b46014c6cb80d700e6395c727828d047e03540428849088e0a4c1f780191b2612ac7338e591cd215a422d92c72155043e06b80731cae0a340298d97047e0354033802d1cd61694223887d295501ce03982a71cb20abc73580d71a2a043c73185bd22420f9494983951cca176c0a1880b203e207472e41439cb20acc0298d971caa09fc1208228821f043c38c8073054e39641578e6b0bb6043c1568e5f01ae0354159822b02861c341b68e528457014c6cb82411caa050e0f392bc821f014c6cb8e6107da043c03982a71cb2035c159814310164d5472a414380a6365c03982a71cb20ab472f81431ca5043e03982af1cd6111c1538e5901160ab472f828901ae03540298d970b4608ac12d8e6528a23984020837f07da043c922425b9cd6396404582b300a6365c2ed8383021e29341f68e61257a395413f822984c6282a087c5a3088e03540298d9700ce090472a8e5d257a39841f686bd07b2399c39f81530d9e06d4727407380e6035c06a80531b2e019c0428d1521ea399404682291cc6043c21f8383048200b472a8e5d1cd64b8c873871706260c2c18a82910b4616c472f8e4f0c9606d4367873f07b20f7c3e383ef07da12847348e671cc2520433f891a845301cc04280db005e5212087c073010a4f3c06d8e59005a39ac2ed882e81af396c313810f005a39ac042807522da396414b80d711e61044114935d084210c47328e610886176c1c084010ea21e04302410f84523454731802d0c4e39ac22b80d704b6043c208844700a6365c14f8e5926ba10842188e651cc2176c1f6840122de0f6212dc38306fe525c732425788ae035c82d424d883a115a114c2291cae168c12691811cd6169473192930c4e23cc82882d901ae48aa126c6270452395c2d1824d230e39ac2d28e6320a2174494988f301ae17ac21e424d8452395c16485a3010a00b473585a51cc61ef401783e48453168c1508a5b25ce189c16d82850bda1742102d0a5046502d6762905480df0a44367405380de00b405a8e5b00a6189ca41942b0ba902d6102802d1cd6450c079905500424184a4280b4840b503c06a802d1cd6450c7278e530d3639a422481a91cc6413c255801f00aa23a4730913b06fe395c1ef85a3049a52da0f9c1ad1ca5050e72e81431cb60a8414a808b209a039417d8073010a0c4c72781f31b6a3484962809123121ef478941f381ea0a8404287d922ce02547354143852a091c045904d01ca0bec0398067004a021415981430482397472a915703ce07cc12b807f040a3984030822884af01cc012803900823984114d375223a399421f8e6283e70db40f9420587da0fc40f88e631cce39a42de92ac83e7009404286b30d721cb437d835902e34db4a3f8e508287413417d8e5b01aa009404292431cbe0db40a18e5d06260c541858e4f28e61c1486641439cbe39640488e510676206a09bc0cf25c6395435d871d026e397c0b88e4f0626050a0b8c6b3026e397c06792e31caa1aec38e86df1a2a06d40a182fb062a0c2c09a84a1094e51a20a1d02b1cb21ff47294137819e4b8c72a80dd010a0c3c81587431cb104ce72781b522c104461f783f11cc6414473040b5840a395a016c02d01e6365c0888e5b0c3639740998e57047e) (ReplayFast.packedGroup 6 0x42642ea4583a74a15b22a1c5430b062e34302c61b1ded160e2c184d50a864bc45c3844b168e2cd428084f709fa2e345b18b551b8e400a2c1c5830a8615b22ffc62706f516ee33f88688b5b13dc2654583966a150c296852f0a4a2d545a38b6f09ce0e9489a87650faa42749788b868a9f38c42c3454589aa15b22a1c5430a9a2dba2a1c54516aa112c5a38b35074a160c89a87650faa153c2a18b8c8a8b19442a290528b07160c59a458996aa423c49f45838a9e2e34270855116c5153e2a88b350a9e172c5c0454f96c6153c2258b468a9f17245c383d50ae2196c499878d0f2e16a4510821d27662bca2a2c5e9098d150e2a888fd16c5131e8968a868443037c01d807d0d661b7c39d808700ce06dc2228925095643a4009813504420f7a022c23b03b209a407180450e3512fe08682f28833385c79d44058a66125a201c05f19c90f762bc8f6487b731a4904432786620f6a102c32706520ab4102433b9f220cec7ce43db86be0dda1ecc57101950f3e3308888872b119c93d849700be0f0c1c4814b099d0d6e1a08aa686b30ba43e1431d8f721e4487e431786822a5a18ac33325d50c4e26f915a861f137c47e430d841a08442f4914886170d0451a42afa4be2e3a153cbef06822cda150c1a903a50a4e0d4913e84f34e6ca1a926884df05dc0be81bf0a35000e221800284b72cc459383ad1651094e1978376817713ac3b5876d0e761be41eb80c30176074a11cc6690d2908c68d88694845711042b0854284530fc49e4910b0589089e07d86d8844b110496642238342015c0cf421380ce08fc14690e883e7042471e41f18bd223720f0c10502f105c602b8ec882d7015c05841438a9e3b5209bc4df083104ce09981371bca08f47a24137848208ec6f141339e7e378411f8f3c8223011c0708185259205ba087c1c52155035e3c7871f1f0a162206ac5331ef5032e1d68586818b0ee40f140bd8bde0a1a04ac35f23f102160df855c81071904324832681030b441ba40758bd217bc22b407181ea116a037c467286d0196279927a80a717b42d0402589b63aba00cc6370d1100561a18b04801f03a4037400d837a0672005c2a50c3e0b72001c3812595000600080750005001e9ac90ac800b0cdc33f815e8007503c72d4001800201d472d80531b2e08fc0028e5680030004029800b1cca394c0068e63000e393c6cb800f1cae000c35986df21c6467c94984a10b4652243da400b800e393c02984430882002a001ce53001e395c0038e4f00a6365c03a80191cb600040068e6301ba01f400a80031cc2414492585a30942505c83487b4801f003c00c80cf28d6014c6cb80751cb6003c00c80dd019e0214a0286bb0e3a009472c87fd0e86397a012c00f0002003473185bd2055001603a8e5b0002014c6cb800525f9003e00082fb001e395c0038e4f0032014c6cb80f51ca61ecc72d400f85f6003473180c3000e393c00c80dd00a6365c0028e5501ea396ca0286b30dbe04d42509120801b001c7278053088e1114005ce6b00ca39a2002c1e70032033c119934f0b6e1f6c73140018016000472b8005248600640298d9721723954120949e800b01c40008e570426001c727801901ba014c6cb806721d2000c01f86a51caa0bec0124001801a001c727801901ba014c6cb80751cb6003c1b580010d721aec37d871d1ca60b040d4835126d90006006801901ba014c6cb807d00e20004002400f801a002c0038e4f001e08e40024071800e3b7a002c0751cb600340038e4f003203740298d9700ce1b2c36790e912121acc88680050942020c11283d50b460f9c731400f800e393c00c80dd00a6365c0458089017a396472888710e0d003600c8053001e365a005c019293e002c0298d97001a090411f80711caa079c72b400d803203740298d97000e393c72f81b5001a35ac72b400d8016014c6cb800d007e3954012c1e70032033c118400d800e393c72f81b500a6365c033801901ba0034874401580a6365c0208024801b002c72f80071c9e0064067808b0002003472c80151caa07a403880250d66438c03987171cad01ce17f822280e3006406780531b2e08fc1188e56804b006406e805300fa365a00ac00b000e393c72f80531b2e090400a8e5705fe206200ad4af0017397c00c949f002a0224728800b05f6001c72780531b2e00940428e5306da51fc891401585f6001c72781b5003203740298d9700ce1b2c36786f50dc6001c72781b50032014c6cb8025010a03d47298e5b21ca0db40b8400f847e527a003c01901ea001c0298d971cb601c472b823f001e398c25c84bf098e399c00a86b30032037406580c900a6365c0128d150106501403e81111caa00e41f09092802b1dec003800f1cc6130c73484b91cce396c0388e57051a014c6cb84a1003203740338e53035a158405b8e650a8a1414207400f9cb601c472b828d00a6365c11f8007094201cc359873b21c6003c0878225002a0f6a007c0730d66396c0388e57051a001c25080531b2e0fbc733810f096a003c734407380a6365c72d80711cae08fc00c80dd25aa020a038c0070032033c68a814100e2398c25f84c7268d01c600381411cb6006406e80cf00a6365c03886b3280a51aa038c0070282396c250801901ba033c0298d970e76397494181530e2e399c72a8241280a04dc2d183dd088e)) (q (ReplayFast.packedGroup 6 0xd041d686691de2062a729d15305da0f22728c53b2131393e5f68be917ca2fc41fe83ad08c20f2478f85f31c2d38f62f991029c7700c486d4e1d9e62387270bcbe12692136c8818be29beb2fa45f88b9317ce196437e4de597c2378e1a08b2895530d0c19f8aa89b8f371c5ef4c39867e30e26f0cdc517c137366dc8be89b8f0cfc6194dc5867e30d26dcc33f187936de5ef8da386822c9a598c3411661367e64391b3194d365e2a686909b2715342b645458a4a15342a24d778aae13326b5c3b308090a4e01f82929a8f0dfc1d74d218faa1e243e986ad1a2f158c30882ed8a760bb22d5c53d0b55345626f94289a0708ec6814cf585764a3a676c2b3251d339629c868899c7149c9404cbf8a0a05ba5dbc5ed287d02f605680bc971b1d8c2b892fa8b4b3e0c2d28f869717117c6db4b878482384a5c0c469206525ae4b5834f15111f4615487d096f317dc3084b6f8a6a127a5b1c651257e123c38b4b55843a334a5a3c367286909e613c939b244d2cd68c88acf09b62b1a590c4e514f52c2e5858fe7052e3f0a585c28b05223f32579ccf519c633b47928cbe95bb0ae415f8adc957b40b424e449b8f72126a189c65706252ace3258aa788ee11d401b4a5f89b6139452f4a6f80d201b478742bd94de283415e8a448b171f8c6c585a087eb15c43b187930e921e742c583f5047a16a241fc3330cce20fa543c4392491261e02c82108fdb3b1c1a387ec8f5f0d141a0898685ff0334067854d06561a5a0dac76d176e26ba05ad4850b7a00d405a80cf046501ce0da82ff0f5e01ca423c093108d296e06784569493033422d4a358caa2b52510c4e709ca2af24ffc34f069a44524e1c54d2131260e4c1819c936b06740d1852b1fd126be01e80e500f9260e9ac817e9247022c14586ce923f1eac8b793cc923702b42f78fc69227136483c93bf07e524462b8893292030d949d348f9a86e191493c48d589e201ba443c1bf02f5221614893ed217d220e233806509e61dfc3dc8389092d220600d941490e315d487e484983f6014a417c08f04fd208601980210255207e0a281148fcb0f943f2481b90361be21cbd071072e133a40ec0610b3a44f240dc6e3035d206683a8d8a900f037c8e4480588ce4a7a3fec0e101391fb61a789b48fcf11bc2ab87e70cd648b4266429585320a547c847df88de155c3f3866b0d2a3a7c3edc1bd14851f6649b84b5245a4a723e8c6430c7a19240eb47cf9b460d041a789ae821b0434a4e47c98f922c041a289788f930d3c1a089a48f8f0d045fd47b9824604a401b4713834e1c4a3d9c1a727a908a6020822880e70a640394601888618023d6c08b28611cb606c872c8f5710fc48944fb8a5a13ea0f7c0f503dd0d261308348801703d4005479181be4ffa3c3c2d127d11dfe279942e8ef7128c9e8476d83064f2a3a2c5e926dd1d0e293926c82ff06ec0bf473581de514a13ac1e904e91cce2f4936a871f03e41c742cb8bd20b2a397c127256d1cb61b0908a8e370e241c9849c8e33247c9b840858a32021238bc05d21251c4e0708d16835f06bca08471184ca504a387c05b071610a41e1470d837a4b1a155c2ab24c51c2632088048e0f0ab411b454f8ae2136c2a7470587120f0a37ec3ad09ca50ea374c4e90ac61e143c3878f0f9e38ec499469f861a0a1a1b7c36f1b991a666fa867c8317062c893439589e20e5485345898bd250fa263c65f07aa15c410e85a88317062c26384530b122e34326869f130614dc374458983162de42638b8b0b122d8c26f86570cee1f543c485630a7e15042b287d30d5a0dac44088850c22186414880e90d961bd4585834503a116262c4869903162de427286fc8e034e6430643038cba0c0a34cc6fd03162de433e87d30faa1ab43c485630a76131c5c5866b27461a422a1c6071139131e26388cf127e131c2f48883110e150c5b7852b0d1218dc34c853b1a861a446ec92290de707a474046998316131c2f493e1171a07c45aa869916c616ac5bc45438d322d8c2a1818b16f214f42b1869916c6150c26387870f9e0d7c5798869205e1bca34ccb350b121bf438086991702235470e46998e021a643e6909d0b8a2e1a34cc7010e0a1a645a347058ebe1d5c1d284150836122489a83fb03262dbc9ed89828d33131c2f487010d322d5446a8b810c9e411c49f4699898e19442998acb0d311c060c58b7909d21bf642f8b8c8de70cd45c646e9a0b6131a2a7c54f20ed16ae32b84e520fd150e0c58b7909ba2cd2286c5291ef5062e2a1850d03162e348db89c28b07197c1ea85aa8a87062c3308b8c8a1b1ba4559818b171a193429886891442150c5c586e916420afc2c1855116c615345b784650a7617b42f78b81168e2cd41d386190f6e1d5c3b9841b0a1a025c72646e983162e34373c661236d13ee27d84988db34ecc0a346d189fa218a0c5c93f0b0614ec2a68b6f0aa22d8c2328657098e19e43e687730a1a05a40c58b550a5a15544418887224e4eb41bc81a101424e6a0c5c5830a9a2dbc2a88b6308ca195c29d84db0cf61f343af8773211a14340c589830a621184846850d0d7b045c8a3431d863a1842352d3e306f51a7e1a28b0a8d37198c94a469993060d4434485ef150d1a2e2b890fc8b07160c345850117191a2e3458af31272449a345c5830d1617cc32c8543216a2e2a345c5430cea) (q (ReplayFast.packedGroup 6 0x323e06d80ef2475322e29a86d1024e13f42b687dd033d32262aa82d4990b0d3c4c549d1869e274263fc61f0d2d31f685585d2939b275426d89cc96c72d8c1a7835114ed2d8e4b9834d12b9222e95085551115216642c8b62957b216455e484790b2211a63cc85927392ace42c8ab2954f2164553449b90b2126a441c85911051c5e42c87168f7321643dc470d90b21c32622c859252107ce42c81f28aff21642bf458190b2160213cc85904f1310642c90f49873216495d430790b20c1a619c85928b52fc642c935297df21649384bed90b2350a5f4c85928552f7e42c93ac979321649cd4bb190b249a25d7c85923512eae42c93249753216493742d590b20b52598c85923312afe42c92c6955321648b54a9390b2420249bc85924d5241e42c91dc916721648f1488b90b2458a166c8590599036e42c80da806f216401b484590b240b23ecc9d5069e2ce2312c7a10f31153e15f861889eb10644d9834f162110661a3834b12e5075e0eb854e867b2ccc1a789d284b715349f392250a3d075e20c825b03ae14ac5d6833d09ea0d0c4228859066a0ddc1b1919889eb075c19e841904b614ac5d68aa884b70cf443a825b0832292c27a425b84b6153e43a833c84b72164495841903ae14ac12d846f0cd6155c97a93db25e23b5475689370fd6054c8cc425b867a21740eb841912560cf42a78c810a0614ac1df85e90d1236241a0825a8a9f21642958eb50a9e1a24312845127360de2286c50d18651bf633587d90fcd153e42c8eb50a9a18ec31b8143235d14360128c36883310642eb81d70a5218a427ac85d0679106619e8de30bae106442f84f50832175c37e8661067a4a5426a8da30a1a323c2a78c8a8a1b117c78f850d0a9e327a37ec4190dce175a20cc33d08321bf2286cf1f1955106628685d7067a075c20c854d0aae0cfc61a8c33187636ac2a744198a1a175c19e8ef70be60cfc61a8c33075a106462047a58a4a364a37ec33f1885161e42c86691a8514366dc833c89eb2cc419ec1d7067a161c2868587067a24ac51481d717c22fa45ef8afb040213d45f383ad1452163c3c687950f2e1d9489b8be30aae24e45c98ef725e217cc3458bea8b0f0cf45f08be903ae2fbc495858717be14a457d8629069a2a4a314c5ef237d161e33084f517ce3a4c2a7c3ad250e1e143db85630f4a184227ac52509ea364c5f184d508be3c7c5f6433d867a153c57d834d1526292c1a7899e8a9f075c5f4833d17e22f845ef858717c20eb45f8854d0a4a4bc45f5854f11de2f8a2c3cbe7269215161d686fd0c5218ac7a48586867b2fc45f481d717de241c2a2833d17260d7c49c889d0a9a155c2f9934917c6195c33b87d311160de219ec52917c222cc32c8afb0cf20d343e68a930f1e17bc1a78689133e02b455f8be71c7218bc19e8a28957f216431b854d089a350a2a2c90717c2075c5ef854512721534229454597e22fa46fa8b930cb21514526cf3124e9205e100881694972b2c31b8627017a21fc51ac1e9142b097c74082a90d25241e8988bc883af075c47fc85d0b9923ee1a08a1489eb13d4851485d86860d0453b45cd95260d3457d41d78b9a19340eb8acb10ba21d61a08e2090bb193456585dd933e0d3c57d45cd9bca24ac0eb85dd25b2075c49585dd06822cb41a283410686075c230885d14ee25cc0568acb0c6e173471c8b2e8b9b21642e645dd97e221645f2846111662bec1a6834f1526267c0568acb1c7218dc5f385cd924e03342aa8d42866317bc056828483af36dc6f285dd0b9a241c20683bf146a0c9c42c88fb066232642b98661149623fc1d6864d1756172464b8c45043a21d422e845f0f1a4f5c64487971f5a09e487e80cf0bb6075c7c94331875a394c5268ba917620cc484b835f09aa020485e81ff157d2ea62308c450b9232a251acc9517d2329423083fd175214ec7748575146a34944518bae97534bc449c8ca3175e28d62ba8a34920f241c6e34ab990b24972483c9071bc128d6174865d0f3648043d19006920f17746e688fb1872394c89748fb97ca394c5f645dd9b6e173470b8a350bba174c303889d11f6326463f8c9b18f22eac2b982e90cb21bf48628c9308be474c64448fb90b242ac1b0836325e214ec303889d120e321447d8c8717520ff42b982e90cb248042328c7d04f20b341a18ab90bd203bc3a28bb3a1be0a0a483cbb310b242ac1b083630c0e22743348e4f120e2ec432c86fd24ba327a5d9ccad0ae611841d68f3b1c9e1e34329866d0d460ba45d94c458ae20ba432e90c48bbb32546418ca708c232941fe85dd1946181c978889d193a14ec5d78e250a1517762308ca70aea19542ee85f3113a32745d7835924e917761fe8d250bba14ec3d189390f360ba45d74a359c2e30e470b85cd1b62371451a92f10a760cfc8a98c40946b0eb419f8c45188230fc51a8c5f243e38f41e4c3fd079136c66dc8e16993b329c6d884db193a440c6464e178b9a2fa45f08be517e20eb42308bed07fa395c5f5860725e2385c29d9135210a142a72bc3ad0a9e2f8c3358e4e8b9b17346db4e5590b20ddc1b193ad06f517362e68e55270a173472b8e5b1ca6378c72a4e5b8b9a395472cc3410315395e2e68b311cab2fb45f48be117ca394e1d683fd22a61e941e445cd9b6e17346f24e4f87fa0eb472945cd9c9e4e142e68e4f1662) (ReplayFast.packedGroup 6 0x14321accc4723fa30d217bc659005a19dc3e68c5918c631c422f857306b22f4a012c659082e00940168a910cee1f343d08ff3015a316c632845f1c71009620b802d17aa196433b87cd0ebe1e3c989802505ee0d045e686770f9a1d7c526886f1891105e8138127082e1764394853526ee0edc671891b1e311ca629a870f9f82114a2eccc3b210231c220bc535024e1c3c9bb8fc1082e0edc671891b1521105e32c86770faa1e243e986ad0f9a1d5c0c088db082e238c62488e118a22de439486110c3215942a09084882f14d409386590346025c20d8417073a0ff44068ce3163211746368f350bb242ca46dc8db11be310c2b286110ac618640d693ed210b17e486a470f8cb214d409381d7210231943948d150a7631ac0d18ce30e1e1d0a840c6590cee1f343c78535024e15cc7ad91fd073a2034671845d08d62a4479a891b162541ce58b834d15593b3e277839d1e7628fa766c34b1d9d26f676689bca00f0b9480350658a6e3f0282fc56520fe06b4869504d850a44a414349b98aea087487e85a90be60f5488189b8a07715d410e83d50b5124b669f892ca05b476411b4ef5843a2c7a51fc34712fd28ee57f8a4d15f928e632c8573147246149058b12947328ec8fe8a3886ab3bd41aa81ff14e9009658b8b13004a2c5251ec20105ee28f44378a3ea03f4f8c05e5017a65a1d8a803c2e915f1156e2ad80da937f26fc58e42fd88be196417e4ff3a2b615cc56a8fcd83f60e745634f878142036a17ec57503ca0f542d482fd095d3b5e06f8f868fcb15e43f2454589ca1512388c0df0e210f1e0f383c68fb7190c3ed417b837a05ea18dc0331dad043618d810c808b0a340224f9380ce43a21cac6650729084e073821283631714899416d836205b27c3c04723ed3e160d993de871f00f41c7422b835a08aa56bc0e928f90f1e00f83c68a8f11142a34017811a005a510ca2115ad2b1e19891ef2545288699d8a2109d22b1a4f0c9e109ca137c4ef4f7ba2ca18ac7a947db8c921f6c9f34f658c960e34247939e9e930d0c1a68b0c9e7f3cfc7a2ca7b06862bfa79fc34d062d2f6e79e8bdb16453cf619f933697ab37845ea834116393cc622f83590f993c7e632886f18b5233606688cc9e27025c20d4ee9824e42bc9fd4e9b82ca3ba4a4e496f9d3625541a1896e9dc30d3c7704f0d89ca136c5ae4e7f869e39fc4ab4efba4660de2778cb7b09ca2d5a5ddc6570cb22eea774c16702060592772c55b23593a1e7438b1e9dbf0d041a38bd69d9309e40668b3094b33b9452c4ec78cb23bea762c68f19112ef632a8bbc960f0d341a18b069d5f118498649419d5e25041a689429d5f0d3c1a889f69d5711bc94e851b245a3ab42654a8d951a0d0c1a08a70951b2a341a68ade953f07140e084ca95072a7c583834315052a46548834926fa29d274dc3511d270d145394e7f869a3c22125c2e904952ef632b8659177937966f282809cef394c72b4e6b8bde48423edc54d0fb538867108e68974b2bd41a08ba48fb71f6c34a4e6995120d0c5864e5d81de3b4a4c2d13516e125ae4b58e5d06a22612664c4e109ce332254fc341069a2a7a733c1c30d293996076816a80b3016402e81a29cc703bc14145ad828216b2730c4731be9397e1b28609269936de1da8db69cbb0d344b54e5ba4fe48b272bca8506862c22729c34d06822a82712cb4903160ff45b84e21869a2a9252fc0d9019a0b6a185c30b1445295652f8a549b6f15e41de8db6827b04f41914e1797fa137c6004a27944e2c5a016c02d18c6136c62c49e19d5627826fac67327213796769828299cb17943278ce480df13cc03747e58af61f926f1c44f01b5327e3368367193d378619f8347160d37362928688841f00d4010820e919b14ac0b988cc84b300d412c4dcb82c20594028904e9b8f371c1a0834d13f5148e98a922d0a45371e508834313ed37165028a1a9b7336c401b4db78ca221145f84a59a34e334252aca5509be2962646c059033912661b280da876714cc24f8499092e0ecc3dc449f8a6611ac42287b90772127a4c3c281130e0a0a641cc8d09b6320a6d8d0cf093136ae0e280da9b470d7c1294d939756192a2c0c4710b01350e1d68f5a900b1c9c66944ef89de2012622c0ad0a6e068242ec4fd10b9273697b8c45254121d64e689ca90bb14c491d819f0dca05fc0af45dd88ca48022e6c28320c6261a13dd20920cd075e2e6885d04f617340eb858910e917362ee827b03ae16242e6424b8496372a692c66b0aae1a525c9cae306822e4a560cac1069a2ce213dc27b1d3532ae306869299531a1c1434ca78a5a364a64ec1c50ab91bf62ab86fc99271f7464e427b83ae09ec0938c92993b327434a4ca590762f22651c5550c1a1a5a64fc5550d29324e29a86510d12327c29a864108d211b4649819e993f14d4a10843b034509ee0eb827b0a6a19442f8868884f7075c093827a99273fa43ee86948d1b3fa4a1a90ac84f724ac0eb85350ca21a2464986412842067c0d180a704f61c3c1e1837900661a3464ec7431fd1324e49581d70a6a19443448c9308d250840d180a704f60f0c1bc835f17b9324e49581d70a6a1944344819f034609ec1bc83631fd24e240198c92993315541b08ba8992f2f741e14c959fe62cba649c1270a6a1274955872f00b60f0a006c231001a1a5247dc8fb1451)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d220bc4f308ce101217ec025039e196420b82fc883315cc7ad8fcd2625105e32c86790f9a1e848038bd50ae63d6c7f9847d0f850bf684782fd18b50dbe1a789ba839f073c231895a839f1ac42f6865906de19e43e687730ebe00940e784f70a1a105c90789b706960d1c19f87ed12f6150427384188d6319641b786790f9a073c01288e508c61ac2472c78f211e3b3a358c9b70fda196433c87cd0f1e1ac451f450d8c9e48ba20bc5250a963aaa1b7c46306de00940e78659136e1fb428689bf09ea139c1d286770f9a1d7c89a8417138a38f485944178cb219dc3e9879d0b8a3f0420b852511bf0d3c58c450d936e19646a14463839e009427b853121450dbe0e7802509de0e748478fdf137e17b490741cf86de073c2318ecd09d21062231c36f039e26f427484f486df073c012908f06de19d4969436f839e00948478ca085fb3d8c58a41cf9522143417e902f0faa1e243e6875f0eae009432c82610cea0d2c1a38ecd0fda14fc6e0833709ea15941b781cf11be13cc4db83a51bba106c24180430132118c8e748df8c4e3f522a0c461211a44d478d83fd0a16012c07d81b31e7114362a082fd068e14322a0c8e505fa0cfc1a38541205e1f343af88df15fa239c5b490f9165d239e5818ff91255239617e88e50049150617e802511ca0cfc1a3854115f9239619f8347211e2bfa2a0c659149a378217eca910cb219dc3ea87890f9a1d7c3ab854104c20bf401287ed09ea26f42b288e5136e0e94473848891cb13cc47287ed0cea0cdc6e5840d1c563ffc79983fd030e26ea473c5630aca106c0c78ff691cb17b446e4849a7b63ab43f545418cb219dc3e6875f05fa00942a08729108644d449583a516260d045e5484397a22c62394c5ed26c9190e6a28aa92882036a242c7cd0ebe1c7c3278117024204942448485211a0e7422e86430a563f3c5f78053040e0bcc74f4643963223b471f8bef10911506847934a85fb2f5432c86770f9a1e3c51c404d8c863a043e88692804b150417e804d004a238c42183058e52136c18248e3992a13a42708b5c87472f842708bfc85fb013417e81df0746196401286790f9a1d7c471854111ca1fb41a58979200625ca472c34b12ed238e1d18659004a19e43e6875f0a82238c7f18ef91556400c78348e3809a0bf4470c531148d21062988fc085fb009417e88e10a82196442048e191c20bf41d180250cb2150454888e3210614fc50e48e396f62d945ab845f1d11238617e84528fe3277c4f183d513950bf617e804d0cb2009433c87d30f3a15042e2834b0fe225ca17ec04d20ca0e8c02686590cf21f343af86750a82237c2e288e10cb219e43e587670fa61e7459d8b3d164e0bf45a248e18a0623841fe8337081a3ffa470cb4f16b6400c59648df8a563f0246dc6e524460a1a1d1c025009a0e8c421c2f718550e8e2a0802507461432420cdc10a7e3b32286c659067e3cf429f8b048747013428683a28fe325e44c0903b128514362998fc0874701342f28541004a0e8c1a586590cf21f343b9897d12f225d446e8ebf12f50e8e02682eb8a6a3f02065c4651df90136012850d07460d1c0268b5f09b62d4a026c6590cf21f343d0878f0ae63d6c820925b073a01340fd872909b6032c59e82eb158e3f8a394cb4d09c22ca2368cf0d169a137c5a845d99992320a1d1c50d004a0e8c2a0897f0cb219e43e687a10ae62b548ad925b009a0bae32c86790f9a1d7c3e5834b136e1fc41758978874717645ea42eb88be0e8c43782eb0d4517662868659004a19e43e6834722b607ec56a839d0f4215cc19f8a91158e28ea1acc12706b11436286940a8a830d1c012453f86de4a3a286ca91004a1624615449f90c227a424f9436882f26cc4a389b913810096012892c86b314c40d180a725561b4427e8ff516dd00b600e8146804b009429886590cf21f3401682f706b2487c7e084170a62067c0d182f7243e2a4495780970eae196433a85ed25563adc29f850d186e4d9c624450d8ebe117c83b850d1c4d14fe87b8df28a1b15bc80387c2882f196433c87d30d5a1f343af871f022e21bc6f48c37162e319c1d2834d1c7e312455681fb203d0d669a582f78a62049c27e819f16de4abc1de8fdb26f100b632c86790f9a1dcc3c78025005a0bdc20b835925562a421acd21f0ebe0d6428644178cb219e43e687a10ebe1e3c08b8f1f10de15cc79d9313075a31247e6907285ef009432c86790f9a1e3c3b9802d18b6196433c87cd0f1e4c4c3af8a3d162900b629886d1024e13f442a845d0346067c5b78169073a3cec635903508663132012c417005a196433b87cd0ebe009462c8c631876400c625886f022e4aac5584025804a196420b802d0cee1f543c487cb0e4e1f4c356818105ee14fc29b8fc10bb202b471c863308be4fac4758c6716f2150430845d98cee1f543c487d30d5a060455a8b790c2218644fe85650bf203a415d88411086417a2a0c6190bf21594074905e8a7f196420b802d0cee1f4c35687d50f12009417b8181144e196433b87cb0ece1f4c3ce87cd0ebe117c29f900305fa313c2e284528a7f196433b87d50f121f4c35688db1622171417281e5187d0bde62a88e511ce06042b285631a2a150429f8c570a563f0462e8611210a1862012c417004a0bda286cc5b18ca30f48018c4c86b31d7c3c783591ef6) (ReplayFast.packedGroup 6 0x29ca507c9910316196433c87cd0ebe1d5c1ce8a0f12ea25cc511c4e7216641e480985f312f227944bd4a0f873a19e409983510f9a1d7c3278a0f14f22c9c2f684e71b9a2502507c67906a21f341a28757131e29ca4f7c6790f9a1d5c5a2898f1509264609986590cf21f343ab8b3b1886263e2f6818693130d3c4c7496b86a229c24abc34f068226224aac96d068a2b7a1c2c4450709250659d9135167d221657a8ae515e2062c59e8aea909739fc3a5cf0914e115064aa8a1c867b0d4c9804133928234444b588850266314c2e282d10a820de41a9874b0cb219e43e5872719a608741a7833d09d227ba2a0cd111282314c3c393f70e8a1b9444282d103e204cc130896b105a13cc1bc884b0a820d3c4c88d151325212e1a9867d0f961c9c2e28cd3043a212c1a789da909719f43e5872706a6334c10e82a90b8a34441b5884b067a01e41ce89cb04bd212e1a789ee8e9715042748c848a830d3c4ca40798cfa1f543c487d30e921f343ab85410ac60fe420d81ad00f20d3c3a5418799da19d44b44133910a34444a0896b02662b945768ae3206213a43e6875702f61d143c382d103e21b949fb8aeb105a34542798ae882f717b433a8af502f62022099c96b1a22250432c86790f9a1d5c3d08133187a061c2e2878703e230ec1238c3703160ff44254187987a17b433a8c3f251e05ee159896882672214688894112ae314c3a2878705a207c437293f7105a240c27981590266233c0bd818712f634544bc4187830e063c7588eb292d30a1c04b90210835255e4b58d94928b0e740d84885910a255c1a0894492af0d3c4424955869e253a442c96b12820984688836b0c9e4dec50e880f1026250c507867d0cb21f543c485650392072c4428a230f0e07c450d8d151432119c3358b78910b19f43ea8789101222148594941928225ac56a494192d630d46298c551a2225044aa867d0f961c9c2e2834f06f2255c4b4835316a92556749895498ab0d344b74c5392d6114a628ca7709d22a02627cb7b20322a024b5c52d148e25aa626c2cd0aaa31fa4b5c96b189714b47e0496b92d6183c22b80f501de50e44ffc9ff12dd312633a85d498873b847884c3f96f613a459b4c3d968213a45934c3596c613a461a8965069a25f261ac351186930ee59984e916ed30de5b484e9165930d61a78a808993132440347ef82a61fba515c9f102d6033c12f4a29945628a45178c2b89ce44d238cc1b70e312ade2f4855b155248d215ecab70579306e29491e897c32fec1fe8c1a97a300ac017847889330d9c24c4bcd8ad22ebc1b2c3650d292f1e72e931e977f03342ae4ba389e649f256ed0331c5613324b1c3cd1c1e08ec711496192c2257c4b1900312b92ade56e8c7715ba2ada5cacc5318ea0ff46374b919846301c26b8c10962f1d7c51d4aa1962e2e4458a901915412e4680c8aa2970f156c5f643398ee61e8419c8f1a94771e143db8d168c8717a432143398672410a355c6ab2631197e5cd8b951476197c5d14b3d8aea2cf25bcc1f714292dbe1b093a6969b0ba49944b3d8bea0ff470c4b2987fa189258bcba3288a2e8255bc2bb156d189644a862521fd24b62ba892d06052c5698c8f0521fd197e1fe8db28cb7197c5df865b178d197e32e865f19cd17761fe853d0bb92b5607a8454957b0d8c0bb4ab581b20d8c6514ab188de3a7a556c147293a399a536d3ab0c19299e5008d9e949b3bdc64e9086947f39cc7458000947b411410a86928ab3156476a4a3b98e62e7251cce1709b613946044a0d995a31ec1fe8c9a9417050c06d45f1886217c2504d2130ad2108428d4a03834602cc06690ac873719241cd49f193e20a02500ca0119aa0e941d48cc094030e9c1d48cb085bb036406682dc93fb482426749fb99a20e9465d49f9874e0ea465749e9928e29b22c0cdfd0b0200da4f1c0330789277e12f8282939717942be85a0938b2f2477d49c19c1e0fac706482d938220b4701823f1efd27067cd8b871ee926fe4df8a0b0aea28224dfca0d140627ec4fc8a01177a3cc433b42679ede3a341338f9093730d8406d42c79372384a03ec0e7047e0b1c8a7807c937b3f4c7e883ed1c3d26ee91b823f13733ebc1f68fb69367380470285db1bf12286450931292ff03940ea439b8c8e0e6a4a3ca5307fa299a3aec7970eb9096e292825a925b0d4c98e90fc91b30ea484d8d5285db2364176914492370e9448948ed9bce37c2475c3a507aa244a473cbef175623d2472cf050cf11fb62368c928fcf00cc0bb46b18cda365a34ecc9f12022eba2bfd2b9095315fc5f8438580da0e14254869c8c5f09047c9454189d2159483d903085ef423c17b42e190c20b8493c812302522fba037c06f27690096012854115c20d045c84541868e0cfc56f453f8a063e9223ec15902961066237866b1aed0bf63178486804b009483641cf8c2215942b1861927da0a440d690d480df082455e402595220bf40e78025083201bc23e81df0cb20d1c19f8aff161a2c14272853e88fb073c17e847d20ca30aa286c2e51d4d13d6049808f050912163728e0a88fb2a4420cc1cf05fa30ac32c841917a9118e29487e6883319e43e687a10f1e106217eca91125a073c17e81df0cb200940e782fd08c619d433c806f18be1214955446380de4d2a17ec1cf004a0bf432c89bf1eb60e7420b89b722ca)) (q (ReplayFast.packedGroup 6 0x126a32fc1b11a2117e62ab893c8adf0f344b18dfe8a83119c1da8df509a70ef41da88e6836323cc0d8441ba57e162a19ec16702ba050428142f78ce2381c1e0838922363a042e1425f8b0200dc32483e109a508563e986ad042a388211ad0af02b907262ab89388363438403c41939f8217520c3ca3906862cd2099c9e1068a28e208ad08f11c501e603c864f022a14d4415813282f719043f64115822a01e433a802502f6061c0998729174a064c44283410cbe2e820c9c5ed0c9e19a40d88e0717ba4e5c05383c0830f05ec03c80250c9e17949c189310266097c3c3417b80f200940e481330bda064a099ca8d022b01e4327817b0bda48340c3802502f604542f686590cea04cc30789350cf21f343af87570c1e0e7433a8a290682150450b413382660c2a10ac21506820d347299445154508560c594451cad064e6ec8456830f08d40bdcdc7022b01e40bd8115030e064c5db834d266a137c274908f1575064e08a8079030e106c0bd8bb70cb219dc3ea87890fa61ab41a68e2106822a7455086ab0326158a0c3c07905ee04560bd80790c9e08542f68115245e4dfa08ac215022a17b433a841b1269045608a82150bda05ec32c86770f9a1d5c20d833d0682061c5f9433d80f200941ce81150ade08542f68dd90cb219dc3e6875f20ee44d419e8cb31972242c3358b15196e2dbc5c3433d8cb219dc3e68115042a17b43ab841b030d045603c8025042a17b4327817b0ade196433b87cb0e4e1f343af841b05ca1a2435e839d00a61914323863f0afa15e450a9397102a0a040cc819b0bf20b2408a833d19551cb6609913518011af61a08c19226a30122fcc5ed0afa2fbc05393968adf08d410a4351868228e211ac72900f108560bd8215046a0d041a69335152e13942b742358836388210ac35100f2009441d841b02f60d342988659046a1354950840d154a19e494787cb05661c9c895837906a608543478cd3047608fc4d98361222108d632c86770f9a1d7c3b9912b062e43b411a85f786822a6a1a8c17b069a0d4420d807902f638842b784d510922cd22b7c65922562c5433b87d30faa1ab43c493351ca619a468b435180f2106c1a88024883701e417580792706106c42080250f0e1ca412fc72d04bd106e32780790bca24c42e2817b08360b941a683411ca62a6c7538a96883705ec1a6912a8393210403c417b80f2193c0e48535105607240bd8659083615bc61f8cf518a115be32c817b0392106c0c58e21162a19dc3ea87890fa61ab462790191a2e19a44f7441b85ee01e20e4c18b02f601e432c841b11c21ca40e486770f9a1d7c2b7867516922cec59f8b15226a25145a2456f8cee1f343af87570bda19d449a839d030e26145ab45418bda24d4703839d1e264e5a20dc18b02f6196420d8e69162a395c33480150cf21f4c3ea928f0d5a1e2415d8b211a2d106e0bd818b00f2009432c8531083613548518304883719dc3e687730ebe01e429883510836122653c834315f9106e20d82351e89106e53f834316050d4697b88cd0f4a500c1bd837902b20d8464742359e361af4846417b80f20bac01293830e6619d403c884112a2171403c88410bca193c49886590cee1f343e987d50ebe1e743c4817b0b4215bc31f81cb1cae43f42f986dd0d21072e5a88b41165e0e949c0417b8cb219dc3ea87890f961c9c3e9879d0f9a1d7c3ab818b073a25049c08e570ac614ec809892d1605005600a8a8082674e0c399407982f604cc03c93831a221ccc6214079826605ec9c18d110e66072c03c8e7e839701e40bd813327063444399874a80f33444099817b270601e4399896e839319d44a8411b831e1a4a03cc133039219640bd8d1106d6072c33b87cd0faa1d5c3af8789069e01e44a5894f12920e9424485650ac6106c1a6811b1e3901e69c1836b0e660d341a7895d12ca257c1d280788397139c27289d0839305ec2e28133270608d468881cb0392196433b87cd069e1d7c2f2864f06a20d344b082d10e8a1b94909882c86a3252c4a690031291072e688867509ce0d3c43a81c9a20618240e4825f0f0d07268fc818f88a232920bdc7cf0266063c0bd81c906a20d3c572818b069e25ac32785ed1b9a2bac23083fd03961d5457841cb8af2014c0e58ae286a326644b6898d1cfe193c2f68dcd132611841fe83510eaa265a1a8c57900a6262c0e5c39d09ce1d620bdc18f026605ec0e4c98915cd05ee0e4818f069e2bb44258ae509ca19f43e6875702f507260c78675131a2654272867d109620243e685ed05661d5c4b4418f831e0d3c09981c90cb2072a0e4c18f0cb219e43e6834f08a61f4c3ce875f0c9e07244a589dd069a43fc4af89db0bda15e46e68053139227641ce8c2a8393063c32c8341069a0d3c0e489588397275c0e48eea80f30d3403c8b62839319e43e68757131d063e32c86790fa61ab4688836b0316264450781c9162a063c4be89810c22139483f81938be639420c7c18b1a220dac32c86791322283c0e48b150cf204cc1a8867512a227bc2bc818f073a014c53b83a51dc5063e3ea87890f9a1d7c3ab8489031e064c20d8565168107260c587d50f121f4c356880f1026250c2a0835109ca184430c85650bee17e40e581c9217d283e4c8818b0cb219e43e6875f0eae283c57a897512e60e945114af586a20d1433a89350bda) (q (ReplayFast.packedGroup 6 0x10fc367490d851a08ec486404583b2011411d94569343018402d904c93370d1c8134999869e266a4cacba706822bda4c9c127284d130626084bb20c509f65da827d20a50da606780cd06d126462da83e6931f038c4914989a11e48e4924498589864aba4c0c6df0e7612ac2228d71124925f671d9062883f107c90e496f8c3e2fa21ccc399081525ae5df845492d300744f149658546421a4b1c70727ca421a4b0c1ef17d10dd61ba8f8092bf3e842228fa680df14d4093806e92b315f44ac495d94da3bda4acc5ed209908163398bab040a00da2bec5ed0afa081c2d049578c8a281c422484ba0c6212a314c5290c51252e339894a891719b4327859109150f1e3268aca8433179410c83c70465203e178880e910714b4441422d845a2a9a170c2e100a52556030803689170ef424583b51b25254e522834b12a5253e81b9388929b080446c43f587aa0fd46a941ff9b8a28140ff8a7e8b6316c49dc494b85e24e324a4c3990811251622f84d91ea525063d78b0f069e26c21adc35b15160d0c587435b869a0d6a485c20311b121d68cf924b087921c65be8cf716b1212e0fb89f0905f32d41ea8cc2903f3cec0c54083828222741af90a9178a020c98d942c86ab16141aa480f88e6207a3acc093011e0a0a35ecc9f0cda2f32316c3671bc511f641287e288770ea41d38c46878b006c01783c5272504f61b3813c8627024c41742db81460092149cedf1d0d0486090818789ca39ec741884a824337546e7884a81471d5418980a314d21d5405186510626061c1bc853723d2297c090943e830f1d540518313287e0d8c090c537024e1cbc0cf843b2712078a051c7550626028c525887081471d54189862d06f60b6c1b183611526061c65280a3073e048423e90ac830f1d5418986bd05b60d841b18585041a18b429b880f0d122a4c0c08187255e0a4c1cf80a319490a4e1bd815906f605541b587590525203e18985850bce502a316c2db01ea329216dc6bd0eaa0c4c29b83790c5a028c43a85e705b62dbc1529227101e295448586d0901f203c1a68941207e062a407cbbd0cea26fc485880e928307fc6e348758032461c349462d8eaa0c4c33a83770b0a1af41bc82b30a6e0e7c0d081171a3e04844a085e714be42b423e862d0cfa1f4c3568e2110ea184a4a0c0190d2a1a4c0df8306927b24b438b462d94aa18b4368475986f605643ac42939a82343c6b082931aa902a609280a891cf0d4436845dd8bba364235ec87108960c4a164c8e705921af2496c0351bdd0c4e2c283132815239e97b92a106f21e9464c43138eaa19d42c282e9119a4be4168837906c20d8c18985e901b628d491448cd841a0ba2425cb0509ca2bfa3aac755109614cc328905b13fd212e425893f0b0a255c4668d6c909724fc2c2884b1abe233632c916503ad21c62c2940a9097255c4aa47558b0a21c4425875491170d044d0487190961aba402c3531009212e425834f10960d140fa81fb10e241042b9818a90e3196456f484b83ea07ec43889570cb2212a438c96d0cb207d40fd884b8cf21f343c7858f074e075a355c6ab2099121e1d6848683eb0ba46884015a66a0052026c1f5009920b60198e60902719447ee47e788d635aa374c09115711af697b888a8223069c08845f98fce102a2eec3ed1b110ba633a80530bae368c35e82e90bd20b443eb8dd917920de2189c6690ba50ba640986bd05d217cc30385f906262ef45468dc70cf2212c3e9818b1cae1e7443843138c0e205413c80cd211e0b54473868f1b8e3b1c46642e99026014c35e86e90bf220b4174834d06824cd4551942506250ba67f5818b0ae62a3424480151b8e3c8c5398a7d14fe0ba42ee482da11e20b4473c34d06824cd454a8545152d20b60c5882d151a46546e346e980a6204c4f288e725e214ec54186e91b8e242e100834d06824cd4551831386262a62473c053102617e4473884b1b8d239e473853b0dd3122400a86e903ad239e6e389e5177a23360c58a8d1cae19e479187d30f9629cc3ce87271259221676c869090271af497b881325ee181c76288849027204c1b183611571221697b8451138921d62f984d189a21a4a42ed2ff0f9d1af642e86bc8e671ccc693485d93fe19d4029885d26c21d1242ec7d708a22f2463e484b84023bfc729482d950229e42a28a7a9027322434b480f94e229cc5428a7d14f60ba42b884db1715202697b8a0a8fdb0d045fa47599a1e35e41208d608eab0d041a789a08e670d041a789aa8d7b014ca0546af92ea0d1457e465f85a243822fcc053212a014c58345c3857618621bacdfb07da3e0a17bc6750ba50b7e4fc89fa846f08dc1568374845f0ac41bc41b198d20e6209ccac5069a0c1203cc4e70d5d014e03c81390d7a15e402985c50362281c1da864f0bf2197c229812710b906c609c85790d7a014c2f685c5036201e47038671209a016c17b83c113e20a041c480a105be460411785c287470d041d184db25a117e6984846917e116b62a891030b6a16b219ec52b0bf104e662480790e66197c33a85e50d7a16245239383067a168432286470af6351416580a70332066c09c8036867b16249c18a470bca19b43278a1505960a0405386e50336480c19e861d06124d32102c14504091d2e30686908e673124420865e8d7b06c454846ab80ae28aa24dc46709e6) (ReplayFast.packedGroup 6 0x4a6423384c4876f0ebc7d283b707c6052470583ef03ad18d61f7851687c710747d1843f086635a4746806d075e3e942088f03094e3d1c781809d0246049c0b291a324463dbc7ca88270d861afc3718ad7035e0f8c7ce45af8862484228bd1770f210ebe20884931f3e055c705804108f602740a684f31e063d1c0d480e5075e227c830919f07ce264422d8fa30b8a3ea4313808d125a110c7ca890305223e4a262d0611f420fac4ec84a709463c0c7d381c30ab90ebe072804100fe1acc35a86df0e72351c1d78fa106fa004c83084a109721ed4781425d84c209941348f9104ba3dba260d2f9127912f63d98f2c896f48b478144b19aca1a22160c1850a0a0aae0f08f2c84f716744814275896e12c413d426b831a435c9d841c7835206460a88f02813b03746b280f501de03cc7ca8e8d1e8e382c043803b00ce071c7d4809d01a201fc4038f6f0582044c717861b03223e8444f88230b3a09d436085d71f22283c1458fa3087e1b320c8c1c71f5203d40798e0b01de3a3404e88070c3600ec06e807f022638bc4c885b509f2175204ec1c71f5203cc7058f4701de3a3407a8f9501ba033c35986b50d6e1b040c882c102263e941358ecb0556027430d85b50c19027670580670076021c44f895f0926017c56b898f1f3a3e4404e8f6f104e46342088181030a41d41f1d2d71e590276502859d082218d4130809c8557382c0898fa5007615a4155889f00be186c2298411104e02747b7826104ca167431a8f908557044c1f18fa482270fc41f78f9f02263e820c8c1c71f523d1c16080f51f2a03bc74680f31c16071c7d486b50d820aac35c86fb1e8e104430d84530abe064448244bb8a2a3cb2155c873104e09841328f6f05563e421f1c4b313210e3694d8f2c84d71ad4360826b11350b060d681ab1f4e1a3c7ce41ed9302053478141c781e6382c0778e8d007603740f681c7113e01fc0e38fa1088e0e347d380f51f2a0a440798e0b00ce03bc74680871e8e037435982c10d96069c79641c7838e3e941c68fa703da3e7c07a8f95052203cc705806701de3a3401d8f47019a12cc95690610b82467c2d1837d0a0a3e8c22184131dda0ffc79687510ea60b043c086c9100e180c15d923e871b03d47ca829101e6382c03380ef1d1a00ec0438f4701ba11240d686cd0d961b0437a8f93071a3b2c0c6889b057207421c6cf47035a03bc746808701e6382c22480dd01ea3e5414881c71f4a07b47cf8067121e1adc1c6889f130603246b2805d029a3c0c25d84a1096212dc23f906301ee00dc1c883e2897741848cf83e39f4648f413090b0871b1e4470541c783da3e7c07a8f95052203cc705806701de3a3401d80871e8e03741f882c50d66071c7d38449035a1b2a0e3c0dd01ea03cc0778e8d1e8e07b47cf8e0b00760fc416281c70d6a1b047ca80cf05823cb40c2871101323e44130926285831ad436086b303da3e7c07a8f95052203cc705806701de3a3401d80871e8e03741608ad70d963e740d48f0302161fa42098fa3060314640bf42c181ba03d407980ef1d1a3d1c0f68f9f038e1ad436080cd019e03246b2844708863e847d18391267a14642088baf112e2efc94983e31d9612ec2d792bf0e2d071e35d871d0d6a1b0435b8f950522382c03389031ede0c04413918d04d23b2c2098181030a0b047d18f2d038e0414487851508923e9a0f6c0f51f2a0a440798e0b00ce03bc746803b010e3d1c06e8d6509823e8422389551f4a0fbc16286b30d6a1aec39d8ad70d961b0438e8f9d035a069c0d48fa71e5a3c0c0f68f6f231a09a40e38903058107b60798167021603240f684a1098a12f41eb837d0e2d07b608580f3019a03243ff810d064230e41c681ed20c6216428b8e3a92ab13047d0844701ea3e5414880f31c16019c0778e8d010e3d1c06e89550d9a1b044c1882380c200ec2ce8823041e098404e889b08223b2c2498a049307021c705803b12063e4a4aacf4701de069c0d48f2d1e0605344c1922c90470f0c2018411112e3b2a260c0f51f2a0a440798e0b01de3a3401d80871e8e03740648d650712492c1f184a10982208c25c84b11f4e3c0c22481ad1f2611fc48180f720c62552260d24b09420e241f1905101ea3e5414880f31c1603bc746803b010e3d1c6b28a3524323c0c26084431f46107482589fb0a0a152c7968453229617147b88eca898306a4250838901ba03247c9847f120603dc2608954946b03cc7058f471f4a128407a8f950522019c0778e8d010e03740668fa70ac211240d691bb163606040c2850515ba3cb2515c6611dee47ac34946f38122493216ac55905a902f605e86f310fd12b626c84ac94532afc4238692944714dc5234a17942e30b217ec58d0eca0bf250bc3411711283e20e904b049a114c8e083bf27f24cfc94b4a0b81ca46ea0c9c1930ba528162ce83be94071534297863b0c6e14746cb8695037a0ac45d749fb8a3210224fcc6c5069a226a112c3810826089474e809a93df280c0be49e38a123e124f0d41d13c2506c7bc8a8a93c329aca0d8ad8822b19d408a49dd8c9e3e2a08ac11512a1275e34086630ba102064eb808093b32cac1a08be293af233c19b49d1952212fe1048207006d0e1e07c838683d707ac25f49c9a4aa28924dfc5e5233a42bc2d049b396660d045f549b1843a2e4a4d5c06d011a)))) (q (q (ReplayFast.packedGroup 6 0x129c070801313b2061490d84cb0aa60aaa0f6c195034b3e8407e8fa507de09f2086c1951f4203f47d290af1c160fbc07e90af1c16030c39a8e8d032a3e8402f8fa50f221acc35c86df0df61dbc086847b0256040c0828f031e5a129c0d7410d81fa3e9406181010abe50042758f030946040c7d38515021a3cb20cac0ff01fa030c080924b2642362c2478195089650dc2eb419580be02741d740ff871204240838d6520cd03f606181011aca03f407f81951f3e017c24983891b1644f49cf81070a5e17ac43a83e50af237f20cac195013a04040ab8e0b01fe3a3401d80df010e019c2af8d650ad615a47a38fa7035a07b47d184410702104c1128f2d012209944bf82b50e9e1d4c35b86c9034a1b5215ac36b1f46030c6b283ff0a0a07840de8f9d06da3e548f682dc84cb037c01d82251e5a024420981ad00ce02746b286f90dee1bd435b86c125b6069640387fd05120ad406d81a51f2908960c2822483db040407e84f7233d065604e81011aca01d490940ff813a04040618d65015e188c0b540fd9f42040406181570ad23d1c7d380fd1f3e124c0a685011e0612ac07f881881fb04047a385691f4e055c70580e51f420fb4020807f03da1aca061c2651f3e030c7468f47032a3cb40d381010a6206042af809d1aca03f4705804101ca074c37c86b700fe0fc48e28fa508ae10dc90940fd81863a340ca8f2d00ae0604080809d1aca055c7d281491e0603f4059821b08ad03f607e855f1aca108c21b8fa320a63e9c28484a508823e12132c0c31d1a3d1c0ca8f2d034e015c0c08101013a10cc1ef826504fb42bc70542659f42157c6b280e503a61be437d86b704ca3dbca0c80d107de3e547d2827390f6484a132d155086635942d9827304fa3e547c8895f0f59030e1908f2d1e8e099470580c31f3e017c0808d6506fe3e942499213086216641df437f8122037c0c0855f013a0dfc1ef8fa107de1e4435a86b90d821bec0e993c903563e9c7ce870d11663e443888f9487bf14c41d7c7051f82115a1bfc03b01be359420884310136414c3628fa70df64f22190c097020214c4726401383520a8425380130de9099606185af1f3d09767d482911f29030e06180e11e8d030e08080c31e06011c0c0855f1e8e06a415089170dee1b0404d841111e609747ca40c3875e099478180c307c608a679681010abe0fc43c886b90df604363898f46818709947818103030206ec7a380c31f420fac08684131f4605247058229283e3e9a086c04707a60f8a061cf47012209947818103008e0604080855f1aca030c208809b0d8a1bec0e981ad03563e9c7ce84c3130a04341908125219248243ee84a881873d1c0488047030204042af809d0992026c35f86c50e6e1bec0e980c3035a06ac7d38f9d267a1c344838fa310a25262132c2650942129c7d08101008e06042af83df01360dfc36243df8826467c7d14265820213544e6804703020f7c3a086c504ca026c7d084110993104c7568fa287bf0604080855f06ff1bec1508f4684cb0dfc1f580470abe0f5c9e680c3088e3e8c7d48f470542245c37b82610d82002c04d8f9508220994a378f9087a71e4406f91f487631b4443843af829a3e920cbc1031b7904c614480da80271cec36f83d7002604c20b2c07702c904d60b58e8c82033d1c0cb809d07a6055c70580e502023e7c0208135075e208427c90611f42227c1bf807f0d6a1ce413ac45508220ec42c281d68337108c746419787a6055c70580e5032e066c6b284c8832f065c0808f9f07a6055c7058041030204d404e8e8d260a09d404d86c30d6e1e4444f83df0b92115494985370879065e6b28197099347141ef4275813a1044209924f23b231047d1413587a604047cf83af1aca140c2508157029a3d1c7058f0301ca01041ef827500fe04d435986df1d7206bc17d8f2d099206040cb819523da3a347ca825d0f8913263aa87d884eb0f7c1e983af1e8e053478181a902ae140c080809d1aca227c259861b0c4e115413a8fa71f523e5408384490522477c70580e50fc636f44c18e8c826b010407284a1013a01fc35986b50dbe1ce43da8013026a0ec2200c41108a50f7e04e845a87a704047cf8fa50992382c1f881d71f4a0ebc82c8951068e0d341e98c5f10d228821e9c3af020241642648f9f1f4a382c1f88041190212846b2834d069e28843e2857d0bda3a3449a808f00ae09dc0f98f9501ce01fc359873b0baa168c337853f10061c5c1f08fa087830ffc09ac41108a9040609a83af02023e9482c8c80826b04d4218842f096104d61d781010a064aa41df4101813a198c0ab84550cc612841e08fa1075e13e40a68f031e8e03fe70584331d1a10747d18517087e0e0c06f8d6908221cf41ef85a304f6201c0d486b307a61b7c39b87b5026a100407f81010cba15d42fe917284f717542e9862704f51cf670580df0076104402f873d0d82026c0c081851b363cb2331c4a107823e847d285af1c160edc219841d1d1a18d47d145af80be027482a453f820e0ebc6b2853e8783017c1d78d65227a0f046c5810720a214fe2bc8dfd257e198c640853e87830ebc02f913d07120f042f58d65208d132604e92a687c7052470543af875e0ede04e8454875f0ebc1db8fa10b5e0f8a262c26909910f8e3f3840508ce41821dbc3af0fce3e941db8f9f080a) (ReplayFast.packedGroup 6 0x26a0f0c39120e2078422b41eda0e20e44a2c81e188aa22646e6409b81363e8a0d7c0131d9606ec25e8f468137027404d84551aca107a04dce0b013a06bc04d824c835f157c7d280131d9600f47cf83f1090201fc35986b90e761dbc3bd84eb1f4212848cf4185a2ee01fa04dce0b01363dbc04e860f0c4e112c30d8f9512063ea4073829101a21aec38e86a905863a341308a50813702746b2859d013618840d2868881371674030801301360efc44091c1108a13ec2eb409b8b3a004c765841108663a3404d818d1e8d026e06f80131d9600f404d86c50df606144eb85d6812f025c1338f6f04d23e5414f8261013a45320d2c42f08aa14b41df419787162004838416d80d2004c7658043013a026c776816d051236ac7ce410fa55a043c2ae404980263b2c25084b900923c0a0c2c1851e8d06560ca841d01663d1a0cad293233e004c04e841d049a11542e29317077d06261cf8e2a8223004c765818d0086027478180f90352043425081110db6047c0c48411112e077435f84d70e6e3a5c3d581919d823e820c4cf03021a06a40098ecb023a3e7c20981dd0abe0eda08ec4a11e06004c92581611f424f149dd411180263b2c0c680e1013a1b0c37c8897054210448ac410d80263b2c07c818d00864ec43709069218e27e408e41018822004c76583fb083a108c0b58f9f1d1a1b0c36286c1010e038437186fb021a3cb40808151233e3c0c25093b0821b004c76584d501f61c4c0888fb1035e0642080c0131d9604040df85190b82128425a8103a7623c0a080cfa100da004c765809d1f4e257c0d680af0d9a4dc41448f0303763102059cfa1013a3594080810d1c164f1422b84551f4e040c746804f0166086c3b8410d82023e840098ecb00ee039408686b30d721bec0c48181031a3a349e187350a32227c7d38981096d062604e8455030b157c2b481d3035a3e9a086c0e500263b2c01e8077013a26bc03f889f08ae0e2c48c8627120504067d080131d963cb407d8183034e0404705803d01ca061437c86f70d6e1bb403f816f021a227a0c2cfa10202382c07280131d963cb40d38183013a45640e941019e5a004c04e93c508aa3e9c2b581011d1a013c0cf80b0826b004c765818301f63e9409a91b91c1605f60b28f9e82d7004c76584110846009e44b8e8c801f027462080131d961bbc8cb800f1f2a009c151833a801f004c76580fb034e1bbc0b78505013a31040b58fa9001e103c7d0400f834e02240368447001d05ae15282b11f2a041c7ce416587160154419413580263b2c08480e52792089c7d38f9f2432412c7d0850507de1eca086c5052095042600984d502c1041e074917e8207157c7a38087088a01b40098ecb013a06b4070818d2376074c14486f918821b8c0dd8f0309564dc2080c0131d96010c043844500da157c07d81b303123d1c0708713122e46ec37b826105121bb40b791970a0a092420482591f21030e3bd9015237102be25184ab03223e92009c0af1f42004c07e81010186040c29684ef092e11ac8304103820e3c0c08180131f3e03f47d281491c160fc408640c3815e3e840838f0300263e7c07e8fa50202157c35c876f0212418425081491c160fc4276801301fa030c0838f03020202bc7d0906109de130c08187e303ea14bc2b64109815e3e8400980fd018604041c9929f1041041e0578fa11aca04d401981070212419a09ac12d015e3e8400980fd018604046b281351c160144095852d09de125c320864928f104d607e8164821b030c3c88dbd1d19041602082c4815f004c7cf80fd1f4a030c080855f07d602bc23d852d092e04240828f03094e50043b5873b0dbe26049e681af1f4e12ec7d14105820202bc00980fd253211ec7cf8fa507d6030c2af809d1c563d1c79681491c160104072807f0d6a1ae439c86fb1a8e1c4c2088134815f030c0868e8d015e065c78140af81fa3e940098f9f07d6129c4ec80fd025a041404e80c3021a3a3405785ef079604046b290530995043607e8fa500263e7c1f583cb018604042af810d1e06129c4ec84cb0a96154c0f08f47032a3cb2086c1050202004c04b852f01fa3e947cf83eb030a10f42f581d6820b03f47d280131f3e0fac061809d02d63a340868fa30826041478181491c163b5c3c886350d66128c39b8fa70f563d1c0e182c0820b04347d1843f013a030c0b58e8d00263e7c20980fd1f4a0fac25391db123e1d042829069035e3cb4082817c821b0274061816b1d1a0f2c07e8fa50202157c0c28f03094e04344af8f47032a510c796419590361c4a0c2c0fd1f4a004c7cf83eb0186052470587910d661cec3bd8fa7278e08a2086c0c301fa3e940098f9f07d604042af84a723b61d04834876f035e13b479681f501ff04143f140138202043429280ff1f420614009904b1f4506160d280ff821a125406180ff1b15004e061809d021a2a1c74681010a4a03f47d2855f087e0e0c0ca8e0b02923c0c2538f4707ae06a407080130e8223a40c290690df63cb47958e4b03c20d5c0de8f9c832b030c04e810d150e3a3407e8fa5020218d425185671f4d043607e8fa5018604042af81951f421cd4746810d1f4607b41328e0b0f2218d435c84a3094e1bec7d38f0303863d1c389838c84cb07b40ca8fa1021a3e8c21f80c30e6a3a3407e8fa50202157c0a48f031e8e)) (q (ReplayFast.packedGroup 6 0x19c0018441035a023436a87830a91041e0dd8091013a04c2082c4b92495037e70580e500263b2c0338027001e3e8c0018441035a023428481b50eda1bc437580c70dea0a240e8809b86d60adc88f8f94812f025c7d281051e5a024404d81bb01be00f60078fa30006004c765809d00ce00f4072807f0d6604c405b409b8006004c7658f03020e382c01e80e500fe1acc36f89810135041e0828f2d012e3e940078fa302223a3439a8433033204744ec84f309ee1c3c1df4105812e3e94001800f1f46004c76580fb0a121ecc3b68e0b0dde1b8c0a88f03124a026e9d88fa10942492a04bc027000606b40098ecb0ac209f401e82c522162412013c0131d9606040c687351d19000e7d38027001e3e8c001843f1f42110c7d4804309862642021c01302c100260598e8c800700247d480271f4a000c0898e0b008642bc7cf404380123ea40138fa50006044c7058fa707d63e8437289911d1a1284261810d1e05000e0048fa900063e740d580271f4a3e9c0078fa3011a004c765809d012e382c01e80e5058a041435a86b9051e0a5436086fb1f2a211c02181bf1d1a3cb41388183044e45547cf409780123ea40018f9d004e3e9c009809d020e04bc04b82950136211a097c0271f4e01b47d080691e06130c7d280131d9648648308f9f26a2120447b41079f4e009c00980e101d23a347ca808f060e026e0e18160812f00247d480031f3a06ac0078fa3011a1b3436086cb0dea043c021c1ab00263b2c0c6889b020e07441308f9506d6002a004c0031f3a06ac0078fa3011a004c765829d00123e7c04d8e8d0086038404b827d020b019c082409780263b2c04d8e8d031a03840048f9f00063e7414e81ab004e3e947d3800f1f46023404b8e0b00ce0fbc3678fa1071e4864781409781363a340098ecb01c200247cf80031f3a0a740d580271f4e003c7d1808d02c248647d0806d0d9a1b048ce80971135041685d82c4813700247cf8fa7013a35948aa843300ea414c22a400980063e7414e81ab004e3e940078fa3011a004c76584810022382c04d8009021e02ce20988288137003c7d1808d004e3e940018f9d03560a740088e0b00263b2c3728e8d01c2104c04cd4550d99004603383f101ca42ec0824003804e004c0b380131d96009c7d280111f3e12047d3800f1f4602740018fa90f82241c7468091082620a407d8f2c8007004c76580111f3e012c7d381c5013a2afc7c8800f1f460a5c00188b30122023c796819d1ce23a343f084131dd9000e0078fa31f22176c7cf80131d9602746b28f95233a3dbc0ed92b30d8e1c5474687530006104422a80bb08ad004613e8fa7038a027455f8f91004e3e940078fa3011a004c76580e500220fbc0898fa11f52492c90c829709424b3c781401181ca004c765803d1f4e071404e8abf1f220b1435a86c100223a340c680990e2209847ca82a3115d004635a90c70d66444c0098ecb007a071404e8abf1f22003c7d1808f22aa1cd44838dab04c206047d488510512093c128801121d5009e0138fa7001e3e8c04d8fa1087e01b404680131d9602742b4845508b61044059889f038e189c30d8f951f5203a414886cd0d82225c087c6e51d1902ce7d38569013a115422d842f1aca4712013cfa700263b2c04e80b3021e382c01e80e500fe1ad4360856908aa10442198026821f0594059c0b30203038407284851d1902ce0078fa301363e8421f83831f3e15a405986f70dc21ad40098ecb009601b4046809d00fe382c0e386cd0512054478180f9025e040404780db1b5606fc7ce8f2d06ae4422080c09d00263b2c7cf804b001e3e8c04d8fa1087e0e0c2b480b30d6a01fc70581511e06115422d85e708223a3421e818d022214dc3fd816c81671ce40098ecb0096027413a409b813a004c259856908aa116c83092ad021e14a438d80858b92140a007c00f010a04d4a1e8fa6810b026c7468f4700263b2c0c680851f3e012c00780b308220404705889f07a504d67a381ad01363a340098ecb01c2003c04e919f094212e40248f030dc209ac360855f02d61152084c06901d7019c78180df82a2382a04dc0df013502ee3b8821b01d5026e7a3800f013a35940f680b2810b0654007c013010a3a3404d804f0212003c7cf8429032d003e09a818102120e4405d8f2d001e3e9c0d980131d9603ec0428e8d1f4a46e436b86eb02de14146e84135810a3a3404d804f013a1a82084c0851d1a026c027809d0d42003c7d38fa51f42026c0098ecb01763cb407d8181018605f204dc00f1f4e0fec705809b01ca3d1a007c00f010a066a06fc42d085612c2007c0df1f7e3e7c0428e8d013a02c40c08f4700263b2c7d280bb1e5a03ec8dc86db001e070c08440bb810a3a3404e84230176060405880df8042102a05dc0851d1a037c7d384231f4a3d1c205856100263b2c1be838b07223e7c7d0848107d6128c05d40df884614640df89fb006642b2042cfa500263b2c0218f4701c2063406f8fa7026a3cb428c904b1f3e12041808f0301f23f14414855f082202143358396826b3d1c06f8fa700263b2c0c68fa501f6069c08481c3001e1b6c8dc81351f3e1bdc82586ed197d003e37c800e82cb027491040df87f6037c0098ecb00863e9404e8d6501c206b40c6856123aa074c20881650df23e7c39f877b03c23e8206fce0b01be) (q (ReplayFast.packedGroup 6 0x195c7ad818a80db1f3c3288acb1cd1013e72f862d2699012e8438049889e2f22021c21d000500f632a88e50b4d00be9db8e32804f14bc29881f4802f4a1418740118a6e10f400885190341004629b81a102ea14dc21e8407004e4e4c0088181082205cc06d8289002e0b64334866d07d2009419b8147057a3f4474c8f0b1ea23f5c7e98a6f010e038402381a9088a4402013c5372726288c05692a3078e31140b98519172e036c02c821103d221fc15282a31bd5005e1b28230802715346cb82b10d29004600880132092156429b939305aa113c4dc4013802214dc8df89dd0bad004600889dd0bce175a008ce09002214dc2f785e70de6297c8b440118a6e00442f786830de627741068641147a192432281f901522aca008c01101ea27741bd85e7066a175a008c5370a42004419a8c78802314dc2ac852101b62f249d385e713ba173a007c655042a19e2004c88b12e9000e7a38011002e009c7cf8003035a003c7d180131d9600240178e8d01c2104c44b80970d861afc29e86e3016e4ec4075402f8022005c0138003035a003c7d180131d96010c7d08101135600bc371803c8087004400b800f1f46000c22081ad011a02746b2804309720124781906900d20244063402f802e004c76580271f3e012c00181ad001e3e8c08089ab0e7e1adc04240098012004400b800f1f46009c7cf838100263b2c0258003088206b40278e8d00da3e8408089ab005e1cfc35b874d07fe0e94042c07f279a024c705406d801e3e8c22080131d9602746b28043094212e40248f030dc21c643a6855f0781013e1c08413112e3a741ff4043a0c20084021918b0086115491780b0808710dc03a928c805f005c0078fa3000611040d6808d00da0404366400980263b2c0138f9f0096000c0078fa300123cb407d81830a1200bc08f40098022009c7cf8003035a003c7d180131d963594004855f012e3a3402180e501d2382c7ca804f04e5010e004801100863c0c0a88084812f104c0ee4085802215ac2af801700263b2c0138f9f0096003c7d18003088206b429d808d1c16019c50586cf03021adc715807f2436146c44f847520c1010e00880090ad6157c00b80131d96009c7cf804b001e3e8c0018441035a023407c8fc521e2060425084ab1f424184019839304dd002604e800908b500f644f8151015e040a004c0271f3e003c7d180131d9600240dd8f0301f202cc746809100263b2c07c8017001e3e8c0018441035a14ec04690f1094212ac7d092f107cd0026008801700263b2c0138f9f0096003c7d18003088206b4046803d0012010c7468091012e382c03386cf0d6e1b8c03f889f009202141f340978086043a048c0e50909010e0088017004e3e7c0078fa3000611040d6808d00263b2c070841302120262004cf9f001e3e8c0098ecb013a338c5c0817903c6007407b80b1001100f604880430022005c0098ecb004e3e7c025800f1f46000c22081ad011a0274705806701ca3e4c01e86cf113e1b8c02484550c4e418495190b11205010e0b48011001e3e8c3728e8d02a20442008c017001e3e8c0138f9f000611040d6808d00263b2c04e8d651f4a004470580971e5a024404d8505008606ec06d80b923b2468448e818881733e940138f9f001e3e8c0098ecb0006025c796808d088206b400b80111c16010c04d85051c561b9491d409b9f4a004c765800f1f46000c0138f9f012e3cb40468441035a005c0088e0b070202746b28043017208ac3be874d013502e60dd853b001e359425084a3255e3e8483083e707264ae472d938681370ffc208841308aa115c05d8e8c812f03ec0c18509237200be418876c802f027400b84a1005e382c0c88093815e000a017c077002e12840138d65005e227c1f385b50b723ea4a3c829d052e3e743e88f90805f009c03b801709420a240098f9f0006027404b8fa120c200bc06d809302b9025e0098ecb009602e403f86b30512003c7d18441102226042d18f0301be3e549188fa90bf6025c1534093801e3e8c0dd93d9035d005e05c80131d96009c7cf804b001e3e8c04d8f03002e382c04980bf1f42227c0c240bf8512027425c906107ce00bc8fd8f9d0b6a0a747d440938026059a00bc09b1e06037c7ca8289004e3e7c001853b001e004c765801701f63cb404881bb0f7a05fc9168fa1262a27641f5810c802f026c78180df1f2a415c7b780bf0172009c7cf8003035a003c7d180131d9602740498f91052a0a5c0ed8f9d1f52005c8eb81ef0df60244047855f1cde074a049c09b1e06037c7ca8289004e3e7c00180131d96024c0828fa9053a3e740e087bd1f42041c061810d82a23e92083c0131d9606040c686a71d1904160078fa3000611040098ecb060e07bc0dd855f1e5a060c4f140df813a0a3c14582911f3a3e447d4809323ad026e0098ecb2762026c705810d021d026e83486b90dc61be405c828900263b2c00181ad013a26bc04b845b0abe026c0ea40978c4e186c12e4027802608d401390af1c16037c7968091037604147d280970a0a05fa082c067001e3e8c0018441035a023404e85610262282a04bc097215e382c06f8f2d01ca019c013800f1f46000c22081ad011a04147d0811307aa041c50586cd0da6157c3a687810f561044229860f0c36180c7d44113a15e037c7968107001e3e8c8578e0b01ca) (ReplayFast.packedGroup 6 0x5144205809105fe01d401d8456812319040a18eb5126e296c306407580fe153434b82ff06560a8c1568075041e024205fc0130a9a1a5405f81bd0dd21d2a05fc0130a9a1d2c225825a817314942a680858a0215b203fc0b90a9a149404280bf110a1a5c1b18ca5089a01fa05fc0850a9a149405f80cd089a01fc12d40bf817e02e46528378817f02e430f82a5216d02162a680bf06f21a5434b82a501ea021205fc7a501723ad41b18ca506c2323c07a80c2817302e475a80c1017d02e605c8eb5059205cc6198361191e2f7c061c15906f503062928a0320b502fe292854d017202fc28d840b006605dc0668587138902fe3208477157a1a5205cc54d0a4a4f9c28f8475207a102a05bd27900a502ce65392a10aaa4a3449340979aa6021e7188910808f15342b6854d25e21404023407f8bf24852023c5d30077193c2f28dcd108224fc420844b008e312c2e2803b068a0d3c03f8b090f9a3bba03fc7571b1e24a43578b03074a404a03ec9391a2100ee22580470076312c2e2884100fe021c04b84e70166276c4cb83a50cb2428403e40b38b8a011c22580531082312c01d859d00fe021c04b840d101615d4059894312f625d44b683fd074a08747d640b3808e2104225865509ce19dc1a089a70f9a1d7c3e58461226a3bf41d2898c812f273c4e989730a1a262a043c0b30cda3a8a03fc0410fe101f64e98c2b13d9019e6ed818a808f00ec2e285cb0896011c63d8041105d011e2e585c5142e00ec03e83d500ce172c2e28a17007601f41ea8047008227ac2988192808f172c2e28a170aea00ec023824700fa0f54625818100fe0d3c5b98b5916ce0ff423083a52206120c2f9901680ff172c05c80b30896179426a84510c36189c348869722063794336818f066e3a6a03ec5cb25bd011e625844b0b96171450b803b0abe011c64d8cad190e283459c857508c2178c3d187a70ec21d6c3bc850f23fe06cc8098547211a04644ea8531148e2b02023c5cb0b8a285c01d83d5008e019e0208ce8808f172c2e28a1700760f54225804700823372023c5cb0b8a285c2ba803b07aa312c2f187a70eb610541d28ccb0083186c881403b8076186c2e2910307cd00ee059844b0076103430d80408077186c2e585c50076285c62580b90166112c2af8f150c4e01f40238067010e3f847f28f551fce023450689e901be01fc9738f99079a087414d859d1fa61b3c91b81530dc6056478783871db501fe0468fe71fca019c5858fc31416176c0c08cc519e2335c28483a5122650cc03f8f2e810f011c03380b90c4e01f478a803b0b8a172c059844b0c1e021c7b38f6b1eda02344f480df052208fc3698f4b0f024b9c3008f4e810f011c78a803b0b8a172c059844b010e406c4f48241047e3e347dc8ffb0f76202c197900906da2e52043c04700ce02e4313807d1e2a312c22585cb007617142af80df010e407414880971f6a08fc52e8835149e294c1d28913240e031a04bc06725ce3f2c3d689230df61adc4bf80d106da3e243dd9004810f019c2af808d13d2090411f80871f1e3eec7fe87bb10160cbc05b8b94810f0a4492880bf1415011e05c862700fa3c5401d8c4b0b8a172c059844b0abe37b47228e471c82388c06f8291011a283404389470bb6386c973856f1c1e16740358e37237606040234087811a3914662893b19e2335c8dd8509074a244c0c08ddf286601fe66e8e2b09aa132a03ec07d1bda03a4711403b8166025c78a861b0c4e010401d807d81ce03947aa404180821104224901c8083406c22190228077193c22580531e2a021c313809700ce1714059855f0076030c7b58fb91fca1eec80481ab06da2b5c37a897e8077193c22580531e2a021c04b855f0166167430d862700760104307807f0182037c7b58fe5035606a403e8ffb20123c841b583110049021e043808d01123aa479b8e5d176a06648da407f842601fc14d8fe681bf06b40d981b9036e3ca47ae8f0102163fa203fc0670d96084c35986f51eaa01fc4bf8fd3246e0dac0ac8153004a3b6c78782fb1d75030e2af844b0166014c2ce80971e2a186c313803b0b8a030c9718e5f1015030e02080671f6a3d2c7cc8fbb011a06b4148925114163e4c37a818112fe397415c923d1d2100ee033900d201e3f647af9011011a110407481ad0522494450586f5030225fc72e836d1d4a40047f8803b21ce084c7d540bf8dea0d2c4bf40979e2a189c05c8e230896014c05c8e411bda03a404b85c50b9615ac0c94047835a39740234097817237b40598e45035a167471b8c4b0896157c2b684510a623b4c023cda9008e025c1128dbf01fe377a05cc61b016626fc31f8690816f3db41b6900a8167159c7e040af87aa26ec72140a997c230ba04eca1714c20f54527409b8c9e0f7204cc23d0b49018e0ad815900c5024e3f38db88123009419b89e112060dd452740858c822022036c18b161a01b45ab809116e21184042864f1e921f3c54489dd0bda2d24712922f16f63bc433e87cd0ee60ce428590290be614ec8d68b648123021471085ed0c9e24c43e74085970602145b2806d16ae136c47e87cd0ebe354c59b4085970602145bd8bdb012a028a042c06d16ae2e0c04283a9054d02160368b5709ca1a645c1406d8f9e01b45c18535148e3882036c06d211e2d92036c06d169202141d382a6810b))))) (q (q (q (ReplayFast.packedGroup 6 0xf9401a80210af648242d0820b0cbe013408c412f823a2d1c72f8de2823b032408e835f113a1f5c8c38ec2823b047408fc9dd1a21047606484548233447c73141159a621a22089c0cf08b504465d89086821f0cd482c410d88ce4da493e410b84020eb417c87210e461e4c17e41098682302a07dc43108a5039607d93f881830b1c4e083f107de3eaa00cc01901ca042408584e1018214b452381d6818303044ff410b81ca006408480c10f91042600c80e519163442072c0e50212136c6e940e581ca176400c810909b6135416d832f139a363a084c10b02120c12085c0190f92039426a89cd065e0b6c2ec40e581ca1f2407284db1b1d039600c8531148e04e200cc8e70032137c03f401980320b6c26a810b007a337c490834d069e2b3c4f380e510c5042e27489d881cb11b423584bf01c9006626a810b065e043c08685350032218a087c127021b366426f87c88217266c471410986820d1c5e740b3859202ca083c2a512c9041621c91e88207187484382a314550406989818a81ff16f440540fb806200ac1d9896881d72d1c72f80da81cb23e402940e1977a196a06fc06d171d0346337825e807f00fc31740c388e227f2060c5311dd2264a05fc3350a02273203fc03d00fb0d04009403d81222df4742807f16f600f406080a3017d00f601e809116fa2ddc32a80c11d0a028c5ba8d9901222df403f8b7b002a3f0429a8729022a42840e5403d80fa02445be803d1d09025e405902b0f0d0246742885f00fe2dec74285c916ee2874597832715da172c5ba865d16ba025c04880d5168101fe03f818a80fb2dd403e801480ff01fc060cda31d0901fe0618b7d15da4c643e687d30ebe1ab459780df268a254403f8b41039618441d285f313ca034203fc015018201fc5ba40df81822dd400a85ed287e3662068d34516ba1b4483b40c38176030c9a280c116ea2bb400a862916d2287423085c716ee15d42fa865d169a004a061c01501822dd42f680c324222d02061c01501822dd42f688dd16d20ff40608b7515da171c5bb86251439030674280a316fa03041e78b5d268a251459740c19d0a028c42f8b7c817f17145ba40b9867e004a04bd34507522d746d383f4812315c4499878d0f2e025c2639345107e2bb201ec03d014501fe5118d9480ef0d14009403d96ee005444e85f30ae2195432f8a1d16f61cac01e823b1dfd00664a7819e802700640098c21160a0d3c4d48015144602ea009ca3100fe308c05c934917ce02fc60f86550cee1f2c3b387d30f3a1d2438587cd0ebe004c9a288c5118e0244604850310de0f542569079095e0e841d580f9036e03041fb8b9d025a045c03b8163065e011a060c3d5043a160c12282430b520a44224807b0aee4362048c07f017e307c048807f184602e49a480bf183e195433b87cd0ebe2c141a789a9168e397c060833d0e59030605c934517ce23241d28de317ed02fe2e2801880fb288c6cc4013960a01f451881fb003207f454e8a2300a6004c61140b99b3214d400c864f10560052048c0b91609006600c807f1845004e1a3801317a5006660e8091160a368c00c40bb8c1e114a05cc019017602e461040bb98462e7410e80151dde0b443e5880506f102e661185a30c1e3122048cb050146006203fc013008d01f66dd8b0480eb14cc5234047960a00661a38bd2802728c419a885f0026006460484ff17ce4d145828047183e01d45ce8707008501d61af801990be30240098be7146213fc9a28b05008e094c00c40478b8e253460e401994622e7419a8c1f043a000c426837280270cd451890970d362e7460f8011843a000c006c84d046d002e005854d00fe003403e8024801b002c05c807f138d002e00580130cd23ad43d2807f0a9a004400c86bd0846003200cc0130016270c305854d04723ad412d81bd191d0046009854d1386182c75a82390a4a147c0de8c8f001702e400989c30c16153411c87a50cd24bc403f8eb50a4a508c023800b0e86486c28f851b037a192406d80f5002208c40ac814d024a0062008c5790c9e04ac2c58dbd0fc601440ac814d0bd617b40fa9479057a16dc7eb8f0b1c3e3f4c74c800312060882005c013008e15e432785250a9a508c3d2866909fa002c3ed858b08420e62005c54d0026514497894590a4a23bc023864f017219a400583990bd61134008400b8026270c03f87a50a4a011c523800b0a9a514475a88ef233e05640ab864f017208e4978864900ea1a7418c86890b36014c48182bd137a293a03ac0130a9a08e4334807f27ce06f411840478172004c2a692f10bad00661168708802702e4009801901b2183429280468033004c75a89370ba9004e2a6807f1b2e1904292851b22063bdc05f82ff002600ec22b9459049a108400840138a9a1a5c6cb8641002602fc0ba88552206149428d93f3136a153434b807f1b2e19049f381bd0656149428d86370d623bdc21194592516006404880bb00e902fe2a6869700fe365c32093e7037a0cac0bb8033012314942a686410a3618dc3d28a090032226452d40138f4a1494048844b0026190431b8a088027004c3068d968123024405f80c104b502fe3d2854d0a4a190428d80bf081503062a686950026365c0de86e90c1902fe27e882081231e940ab807f0a9a149405f86410c6e1984335866d0a36050c9f98a090032) (ReplayFast.packedGroup 6 0x16140a6802d805a493c2aa8604805b00b48ec8455008225ac302404181de03d406485e910be0c5402d861b02322eb4018908724e6346429c402d8cc2193428093a1236e086c22893b30082189c30d9087157e054c13f86e502e202c4016800482a720948ce87e3293a057a0a6c0b30bd2193402e861b1dee414c4b5414595d62db450d8303160502ce05983471d1e02ce0a2816102c6210c05981290cc20bb40a691b702a6242c568416395a605860a2812902c22dc46668c6d0616080442f88d919b505860b08a41028a295c330812905da46dc5314161825205140a68bff040223640a9836f18c20f1c8e6845282a7198409482ed236e217c66c414d8cc204a45a78b1905da46dc01e41458b0a19840a2814d1112054c1ac8e1082a705347358452829b05143308889155d05160a2866111122c6450d82bf069618644bd87b71efa1e3c1ce881e828b13fc5b8810f1cd9050e5b88341183104e673c8e7480872f04675804314c904d60678ba882630d342fb412f9632420c78b84e509be2d3c02e8b5a82532cb41a08be48247008c69841038cc227d2078c3411721003e334800f1ced034e330835a818b41fc03f40c38cc22502059cbff169d02460d8840a811b4ff4493408b8a6219043248949011605ec111408b88da14c4059848d13de067a044c089068e034c044c091018a19e404880f101860224046808b0c561964091884f10da227449c85f30a76040c0c54123812219641a088930682030c048862b01e20224046808b1182234444e89390be614ec081c7770a2103c6048810301e2196442783411125040e04880c50186072407ec0190cf903c606286790121031607887cd01fa0312078c7cd0206048c1a080f0824720f41a6885282073a842f6877301120234a1f872902060d0445b92591181040e044808d10ca496443640fd8f42496c07e40f1868620e2048c09101e103f672c88d081e31ea442b80d3867e214a062c8cb068221da061c8a90682215a048c0910dce0312048c0c301220314069886d06822302069c10f09fe217c069834101e1034e06987750ed21d84435885b10ca119429e8f43095a2232078c0d30eea1da43b088b7117a22c4230853d1e8612b446585c710f9034e044808d24b240a448a4091925e01f404840c381860316447834111ad030e32680c304da24c43f940c38bc2193449887f681572c4c19f8afc813f0d041a38bca81070cbc041409b8a52416a049c3891ee101861ed83e480bb4cbc335801b08ce194402e84f1021e39ac030868716f2114c08185cb0b9a0a02030ce6b148e0e5202ec0610036423c02e802480c3423c4a0405d89e619ac00d84670ca239ac5bc809f0d12024c142931f20c60184094812309820bcc02e809b1029018682b86510cd613cc5d18061192e165c40981eb02bd024e2798e6b013e024c1678e6513122e8a04fc66b0036119c32886870bda36c464b8496812739ac3b8808f09e619ac00d84670ca23794140809f20c6261c02e813b0246057a02ec651006e0bcc5f7902480b717a4554828680634524143401b8062016c00d805d0efe0f8433984670ca2418c97c88251872126a02ec77f0ca24d7c1f2403180ba00c4279908f0282006c33984670ca249f424b81290d0e13d44f880c303ee1ee202ec0310efe13cc0a0805b23824fe444083890f7200dc02a815e806313cc0a084670bde105c8e583b909ea006c33984670926133c1c483e508ce1944018857e80b7006c47a814109e61f9200dc3150c8e006c02d85ed140e13bc3bf84f3005e17541f080ab1755016e847801b05e20bbc33984670ca213cc20b8ba3092e130434386aa80370bc4177801b00b6023c02e405b85de016c44180c901a60254974821f241d016e00d82ef05e2016c02ec0fd006d016e04982ef05e2016c02e88808127024c02d82f10bda134c055cd4b0e4a020a049c02f05de0b2c00d821080bb119c29985ef0126218497c904c80b71944248801b09e2124c0d182ef00b61a24177930e80b741342f780f080370bbc02e805f00c2016c4d0801b0d0e13c40d180f080bb119c2f780ab018a0174826401b8042006c2338db10d0e268424d411d821e344207ec3890efd03c60fa894081db1fb459f40eb81ce0a34837890c806300c401580330f7203ac0ac847305e225a4670882c81d703ac0a2894b0ce644749ee40eb85e200c4015803308e60074201864f01360812026cfd31fde0db47ac402f825e19b402680631f7e00bc04cc5570a464ef2017c063025e04742e28b471cbe16740178a470c8614e42458540805f00bc8708a90805f04bc08e80630b3a014c7df804d01d617145a38e5f0cda193c07880ed0b9618742c88a170d264bcc09c84d3270608646729289272a3d940f989c9285a0c2407e8099005d018e2e28e5f00c608cc97189ca80c70474097804d026a0cb408e812f009a04c4336864f026a0e645a38e5f06be018c09c81451bee4ef44438ab7152104e67f493db02ed018e0a0811d025e0134336813506be17141948063105a05644074063823a03ac07781390b262fbc03187e48273013408e812f026a1794327902513a2168209ac0eb01e61794336864f0c92191c17885a10c361a4c4f2830923a210341cd871702b904c62f28e5f1b9219b42be8a14809b047407585c50bca397c336864f20a2)) (q (ReplayFast.packedGroup 6 0x24633a8017119a026404892f706f231342684099a5ee0d8c1bc8c4d14bd024604892f7175d0246152822e80db2f7c167806c802f018c00b406d8aaa2fb2031c2f70cea150c2eb405b889607d2024c0490d25005e05187328013005c2ab80190012368c0518bbb0a76002c062401780c6005c0048939014601b432086370ca619ac33480190cee1f3439987a10a5649fc6d683fb0682016a036c063002e24e405180090d2a1a442f98733264e14ac05180091792028475b811706822e7c32c82e50cf21f343e9871f0d5a0be430881fb0e8a30a2031c0171272028c004887900c614a482d863b0c6e147434a869117920b3c95a80bd1b41018e49c80a300122bbc32c8879001600f400b86750e66018c5a984e50cee01b45af866b08de4c544248ead0fde3952036c7cd0ebe2d4c5a1900303ad018e0c580171272028c004865103e21d0c02e806d07f600646d98b7f0cd2024200bc0091272028c541400980c6002c33a80090a06002432781c91a4a0d8c04c80170a52277437e85790fbd026633593db25da026452185bf1561005e335864f012100263278009039210642ab8523002e014c99881eb1561005e4ee84628013193c058893100c6002c32789ff013600241a2801680f301bc2ea4017869e2bfc5808afb00f22bf2004c133001203641a08013134626944cf83a5002d03664b9897712f201e61d28078816317ac057c59b00a5018e17080630a4e291c4ff406388d2193c498859f1019016e6148c25112a309a017c03b00ea00bc05780250b3a018c336805b1a221ca409040af8b9601d4592409d9cf600f2027c61b009d025e0bb8a12805f00bc02dca23012d00be01d805b005e02bc394866d024100be02d803b005d016e2e58075066e17b401d85c5205a02c446d80b100a6172c2e280750bda036413d883701c20bac143809d05a64604772805a81c3172c2e280b104f6014c2e5807512a50366058803b23561cd2058c5cb00ea014c4e38959007646aa057c1f50b9601d44e3409780ea3442040cde51d02007e00f80b1006101d60b780750b96020203ac1830fae0b4401d85ed01b201d402e8279012e41941bc81452451025e3eb807504f2017401d864f1b5a113c29c4075812e00ec3278dad0bda50fc467807501b205fc86f87450e6a01da04bc2d1015e025c0708378815f00ec06c864f1b5a0b442f68539085e10d42be89de812f0b441bc803b01b241940a285c502de025c1f382d100761e1c8ce85cb0b3a10346408503142e02747248a0d015e3372070c18306a600ec0b7807f0b8a05f4070418386c2193c6d681f10e52026c0a2817f85a22f1c3c34145a34a437c9c140e18b8a05bc33a88cf06a600ec03f80e111c619ec3e587270faa1e240a2856282fb19d407086790f961c9c1a0817d1a2a04245169089173105f65cd8a2f2112305a0a2c17d0a7a05120bec109160228641818ae8821304245b0417b8cc208c20bbcef515c105d673b821d151905ce548816f8c36227204ec8fb14ba2984529809d1235048630d896b0d2103f62f2943f13fd036606c83610c1241f205bd0b11f7a11e2037c06f016e0e8c07e89dd00de0d0409083471b462f2a090c06f01061f341a080fd016e1d7c1a3816f0b8a04820b7c0830f9a1d7c1a081730faa1e243e986ad02de0d340c0864f02ee400c47f88ad02e905de0c0864f153222ec0bac5ed02c648bc00941738c56195c5fe90ef13b105be6e988a3216504866028c0f20060a9a07ec06f1b4634fa05bc12113fe01bc1a0812101fa02dc296852700260d3c3e48d15134d03f604187cd0ee6218445f88d3118622d43fc8f25069614ec49c88aa816f15e405b820703f601bc04187cd0e3e255c2bc864f0ce236dc07e864a824315e405b859b287d03f632482e326561272037c0830fa61ab4037889d0a8617cc308806c80df04842bc80fd016e020c3e986ad069205bc0378d1082df29d42a789f680df081c87d8db700dd03f62e280fc82db28442a78af881fb01b407e867102d700f43688d21010504862e2806c81fb077c01d806d01061f4c35680fd20d617cc30982b31d7a14ec0c5800b0f9a1dcc09083791a210486470837915563c5c7578f0681fb0d7c68888e11521020e07e8083265e020c00d80150cfa13a4041801b11fd020e33e816b01060482023cdd309ca011a0b5c5ad010619e432a829282cf13a49a2416584120eec02940838cfa135404140898c9e106a01fc089007d058e04481ce82c302241c24153811246ea014c08900510536044847e824702244844111811236d2063c089018d042e0918d82820b484c8da92c081ab0eb4100810b0c6218cc2c68e31090d02ce97c930680ef15f48d2404b898e1d746a9404180960104548404b8166012c1b190870c3a0de2025c0b30082012c19a80b301922cc2025cca5027e0442020c0b3008201dc3eb804b0c12378c1b188ce80ef01041e3918f00820534059864d020a02cc02080d50166010422583c7136e01dc09483a909c6054c0e688de82a73d5c33f8f60829b02cc02083c702a605340b081290b0a058c06a918f02ca28fc1d489b682cb17a41e380d512de11f414341638166054c0a680cd0b0a06945d64161837a06fc6ce41538b0a35320a6c0b3008204666f18aa90bd219343049087055224741414061a86a018454f40418166) (q (ReplayFast.packedGroup 6 0x14ec327864d0ca2013c1df8099012228042b48ee705bd0246023864f0ca20efc04c8d1b042e017c3268d751b0a15a430d8d510a06363425084b50522111c69e814d1afe03e4048404f842e112c10b844f1a361934328864f0d061a141e2804f0a0618e431b861b244e156c1568f72809f085c30d80498c6e01240278966813317741f883ef1b0902566b0807d1a5501e62de807881230564699407d8c9a194403e408b89b2008a03fc01714cd01f601184a1190101e603c807d1a0208fc6ab407d8482340a03cc05f1a0a356411e8d6280ef052c683404580be34141f88d74800334b4022800080c7011c328806d19e5017e327864d2385014e25081490972042a025c05f2279011e0eb8047009626ca023c5c7008d00462d18010809724ac0238327008e23ec2d18963066a26c40014047a5be0024495402b8056011c1a088b8808f00ac1a68317066a3952015c33510ce395479f4017802e005400480470056374a023c04b005f00bc013402b8096009c5118053040e08242f6864f030200ac004800f1a96018c18d8bef17b6011c0b58141067a155c06840638096009c511818101060024015809d0fa61ab45ed805924a6011c097854f03163fe45884047868e020c1a087d50f121f4c356809d17b6011c45381628097009c015800900c6012a036c4e702cd012e6e98bdb030e012a031c027001200ac525807f17aa374c2a280588097020c3e986ad1ba62f5470e804b03f6407c02cc09f0155012e04187cd0f1e040498991248057005c013802b0cea14c452385d68057005c00a80271cbe327c01d85310c86353431380db00b20284186402780122a4200bc0091a21003e3368015001e19a433085d2802b0024012400f802a1984007803b01be3ecc330803b01be23840814015802a077c0074015802a003c330801703162b6c47089f2802f1984007800b002a19ac6678669142e19b4329801715ee2dcc5a58b291449005e2ba800b00c62a3c4708998802b003c00586610cd6333c3348a170cda194c1a68af716e6062c2ba81df16960ff41258b0e801f19b400780150049003e330800f16b2005c06f80d3004e00bc5c240278cc228943368669142e19ac5b38af700962ce200bc6610cd2183c2ea400f80fa19841ad80c3002e00ac013800f0e5219843e386610cd2285c3358da500da23ac094406d8cc23ec41a080a880c70b943cd87c30f461e6444a90ff128d00ae330835b002e288c06140278cc239f200bc0170cc2109200bc027002e19843348a17102e00ac22f8e7c805719843358da4804f19843368994802f198492a400f8cd61984007866b0cc20d441d8400f81e20ec2004c06300ee005c0078a47002a14b447085790bda19a404480270412081c0ef864f001200ac03685810c2a0d043fa406d802e018c2bc86690c9e00ac325800f148e00540138b6f21be077c004852d11c22f44036402b801e005c5238015004e018c5b790df03be19a403b820711c20bcc015806d80da2f1a03bc017002a02540374015802e003c03a86750baa005c00780150dca17b45b7857902ca41541678bb3050d018e00b8079001d0056031800f011600541b8807709aa4e2c1b18bde80ef005c00a800f059e01d403b87cf13ba116203bc08b002a19f43e986ad06e21a9200ac08b002e003c52385ed002a014c8c98287087201da00ac091001e005c10385ed0eb2022c1b18015148e01d400491a505062f24052853900ba00642ae867d0d221f4c2f9885c8123005c00789dd00ea114a045c379002e003c03a807080f301d46244015802e003c03a801480c7005c00780750cea01e444e835f065e42a48c18bc4801f005c00789dd13fd003e04d883b0132005c029800f0c9e0024048852d13fe0164045906300c5024604c809106c6005c004805313fe14c449380592519024600b80990076026c029800f0c9e002434991f90e0215e4048409b802e026401d835f113a02540378700813327fc6d1801700a6164c004801700a64c0c007864f013250fc048809b06ee0dec7648361216d02467de80908137005c0298fbd00121a3404d81251919026e004801700a63ef4346809b251a0672053c0f90299026e00b80532162082c0f3859d02aa056422985c507ca23fc6e38175018102660578016812325f405b932280c7193ca1f8535108a167c2ca849d257e4c8a007c9ff002e018c029800f007619a4004853100b22ad494680a680c7005c0ef800e802b19a4624400f93fe19ac00b800f01fa19b4334800913ba2a3473b80151e7e018c0c5848901220d0c58085ab1605024653f8a7d07fa04da031c13106820b941a6846103ca2a8a00bc01700c6028c04c836301222a0c6228acb037e18dc34a4091802e02641b18063014650d45dd83790566024400488cd119e026c3978a590cf61f343e987730d5a174433482390d2614ec2f9861315e5026603180a301322a0a053c1a12666068a04cc017014e02c417480b3017a1a1c04c40bd86c2437c9148bc88133005c04c8009215a02cc0d09277013626e41bc40b1802e002462293332555029e0598c32813709dc1744099904a0ba2048c0170122026416492f7001215a409a8bed002e024416480990012249c05380ad0a6218dc08282e881334bdc066836306f23134036863704ad024600b92f7119a02640488361175d) (ReplayFast.packedGroup 6 0x8040138017003628b40428035022e0b6c03680830f9a15cc06b800d0f96195c232807c810b01b416d80830f9a00d408b807301ad00d616d80830f9a01b43c780350402021403680350402005c0f18a330ae601b410082db004e006c516845d00da0b6c04187cb0cae01f617a86a2806b009c16d80830f9a01b400b80350f1e01f201ac533015a068c05685330f1e17bc08b80d703f6413401a8fc7073a3cec0394085873a3cec519407da62624fa03cc39d275101de06b834100e70804519406d80120b6c04187cd0f1e04040fd87a10316009c2b98f3b073a2b1c68840698a360032016c4f90fd601746a681190059018e1d2804680c3018405f80410bad018603a8a230e5202340508456809f179c01140298bd20122012c5c908a500162808005021e2a42002c0610a02043c82c8025011e00140144025809e3bdc84381c50a02002c0878024809f01a42b38a4700d215440308501104a24b4087800b0cc2018c027905d0e5e3442031c0610a0201a42a88555104a1b64031815e80d314042b6852f20b2043c30d93fd066605ea031d19d00c301840838501021e447a030c66100c209fc6548063010a155451440638a02043c18980cd019e002c5d48d1080c3140482c810f00c20c4c002c5310a5e1dc433080ef02e2159c34a8ef723ae126400240618a020c4c330856d0aaa01840678a29023a0cc4020845680c303bc06d4001800206c202fc0011835016e000806080af0004425405380020f6a028c001083d013e00084c0809700045bc4049800224c2021c00120710106000821a807f00045ee403980024afa014c001236900964938d108047000434440218a520032008c0011595003609c803f004a004400680390042104405d803f028601040114011807200fc024804710be0cd45dc837b20060acc3b186ad00821864014400d801a013c01f804910be0cd42e480110211003601c8047074a11ec208803f0092400c3b183350d5a0dec159804b077e013c16885c9041a003402181ff1f01013e01084010071012e01f80490b96171c0068003043a18646774021807e02fc0104039804203b44ee8039008200fa024c03f064e04e2022c03d09c6120a01fc045007e210a022c33f068e2c0a01fc00926e500e660a834116d500ce00086fe80570ea402340299782172c5e14025879e00aa011c5cb14c9008601083411c6900864d3834f1605006614c87031e4d000610b80190002055401180470042135402f904f029e1b9401c80251ab2347404a8d391a563524071855f011606347e24025803200040aa805f0d061b9434281a300460a1c010864f0c9a278402d80628033011c0108001003236041f590af1afd006600080f3008e00646bf919d004a45e4830402580be35cc6ad8001004202d4001823b03b2135432786370c7a193432886830c76128484f80531a761334039837b1afa071455f82811ade00941318ad907522b32010c001233a03cc000805f0d0a193c34186e520aa0a1c028803302b600846b08d2900523552019c68300be0a1c342864f1ab604546918d4f0053068c16b40218002056c010402395920002010c1551a6d0066000864f0ca2512a000cd1b042e183c327864d008e012401183f1000200a40e184c3243241848908045006a00cc0108d67248200640a3823f1aba289453582fb040603aa000c0010092011c01183f1042e112c048402980020124023802307e2135410b864f0ca2112c1df861b008a34f46c68d5101ce06a401f83e7233e418489085a31b0e00d40af8d67248e110c0148d5c807f0124023802307e2193c3288001042e112c1df8d3d1a3635440d480450c36363414880e709aa18dc250854b072e361c2218123022200fc6b382fb01fe3572000c0490ca21934023802300fa193c4a883f1042e00041df84551a6603bc1a68a21009e015a000c049008e008c31b84d50ca21934640863b1a360fbc02584cf00fa0fc402f80691a6634bc2199051103a44742d18001012901a602480470046346c1f7804b07e2085c30d863709aa19443268c810c76133c250895100be0d34510804f0f62512469e8d8d0522015c6a88423015a01e46c3404b80fa19443268c81098634d40a58d808047012410b802319f6012c225807d00ee33e2025c02319f601240238d1b0c9e193432883bf1a120fac5008d0b09860062011c049008e085c327864d0ca204b40258d090046320422580191401008e02f8d05042e012426a812d0c36344c14880691a3618dc25080230abe513c2a5844b19fe0e5c07481a91a1a110c0a688f102a603dc04c8cfc804701240118cf900be341410b8047025a012c684861b1a260a44327864d0ca225440368a0119fe0d34510804f00ae108c0568d0d00f304ac22180f70299015e02f864f0d061a7a027c05f0d06015c6eb404b8092135410b864f0c6e1934328863b077e112c640807d099e012c67c40498092341c0248d0f1a361944326809d1a1615a428184b519f6085c30d8d13088e017c68282910942056467f80a719f1012602f864f0ca2013c024809d1af236241df8d7b071241442088d291e8201e42628d60813b346c2b4809e8093013c04e82170c36346c225809f0ca2193c3418685078a012204fc64d0ca212cc281409d8ca2193c326807e8137005c5004099830205e2027c0471a36)))) (q (q (ReplayFast.packedGroup 6 0x2608e8000800b0014000c0a7000200440544001802602840548017009200042508059006a02140398cf71f9202042f691750011000600f80a9002601740098341002e02b4014893900f246b42f98059014e01cc04c8085000202bc2ba831d005d00060568059001e1a541b08363235a17cc5ef807f000200340049439148e437c98f400d875a0f22000c93900820034000402980b201cc042853b0052010c00b40598026006c02c805d8682024202cc059287e049c02e80770b3201ea02ec059009214d4093819f02d2020a02cc0a10025012605680a9006a018401e40358682004e05480ad00c2002c0368017002602bc2ba85f5001601b46d18067063a00d2009c01700de029c009804900360164334800b00da018c3348a47001a011458b805c80c700d403e8009075a080406a8e4f114a045c006919a809319a400b806f014e002c036801300fa02540318009006a38543c780491475018e04a8013148e2edc00680a51f91017603180452269015e1df93b3085e03ec8df404387fa01a2012cfed00b63fba00dd08f014e006c012803780161742012c4f1006e48e498b8024806f119c33284f12782052c267805d0036002c01b80930be2484201bc00b09e20014233840508a5006e2e384670cca13c400d8f9700ca0ed49c7814b25dd006e233911911aa1994278810f0d0e006c1de83b50b3a1254086813b12b613d402b8036803713c433290a708ce006c5d1814b0085006e41f801b0151020e0248e9681030034011407f811e3e1a03dc00b0bad01a603191ff24ca404a030c061014d0006334800100d1011e1f9804680eb0fe4023405f87a2011a02dc3ed008d014e03d804680931374023404589c6011a006c52b00190106237800c8077002c655402d8016257200fc01f0161002e016800b06d62a44016836b007616246e9400b803e011c2e5802d06d600ec01380410bd24f84006846100162f5414983a9171a3d0a005c00b017200b2020d261005b007c02083270059010601d80410b1200440238053087617a4024800d1ba61184013800b005a016c58f8b13010e011202dc05b20f20c54513405b8ec61e4c1a08bd707b22f2a029c5cb17a901060168327152100ee0168173005a197c68840339eb219fc7b4402d803e00b400580330c362932016c01f0cc2009c27c805b0076172c020802d1521010e267804180a60f9201dc03b1c12007a01dc01f027e25ba019c01f0066186c8434033803e00cc087805f00160da422a4033803e00cc01d861b210e20ec02082cd2585010600f867f0c36421c020837b06d10106005805f08a900ee02f800b249d00ce02f800b0bd200cc22a8ad51cc500ce00f8661009628f42f480331b3a144c8df403380be007c330804b147a285412a803314561a3c93983690bd211d4205851f0a56187404040338b76043a014c5570019007e056801f0151009e01385c90151009e01385c9003d009e2e480ac801700cc002800b010a009c1a6808a804f001400f80410139002e005800d000a005c1fe80430052028c00780750d2214ec28587750f1600ec00491532626009c0394075800a002c006801707fa00ec00485f30c0e478403a80ae804f08040134029800a005c01d8009220600a42f988a08087002c00680050076002402185f30c0e02bc00b83fd23c201d63d1878b1222011a021c005241e17a404f920f0bd2046c44e920f0bd200ec02380050cd202bc329800b001a005c0048573265e24443c6879f261602ac02180cb08ca0b9c033404381220d0404a4029802e07ec02385850016440c997800d0be600a4225809b07920214101808a8053011c88185f3265e005c2c285e90086026c2ef82472621007e014844b119e00a403082d10bd211446f2801f234900a60538011016601d403f8029001a011c00480171e761e543ad87652026023488280828167162405340098012141a058c009055d02be0048a16815b002459240ab80124d0a054c00906b5029e0048940814b00245c840a38012333a050c0090f5d027e0048cc6813b00244e340998012224204ac009182102460048b66811b0024658408b80122b0a042c0091695020e0048cbc80fb0024587407980122bda039c00916b101be0048bfa80db0024618406780122e9a02cc009180d00d60048a36805f002451240278012297200bc00900cd0006000840a802b11a40064009802a020c3e986ad0012009c00b833f068e05b45ed4027805e00d200bc017004e01740048015006a01bc5ed801501061f4c356800917b201641a09445163d0166a228bd6806b00245ea805903f601cc83682db01061f343c7803523fa011a02cc2db01061f343c780350b1e0e9c023403580b2028c04187cd0f1e00d417481fb262601b203bcce30019016601a805880e700d4174406d9cb22fe201ac04700da0b6c04187cd006a01dc03c8341181a423c0398c0307524ea203cc07d00ee26b4036407780da0d3c16d80830f9a1e842b980270f1e4c4c0fd8f3b073a2b1c0238f77006a01dc4d1801b134901de1a0806c806b01b416d80830f9a1e843c7802700fa00d42b98f3b26260d1c1ce81fb158e0d04004899c806b01b416d80830f9a01dc16d80830f9a1d7c0238d53006a01b408b8341180601cc03c8ce280fb0d3c036403580da0d0403682db01061f3401a811701ae) (ReplayFast.packedGroup 5 0xf404b804508a6004421a807b19523a547a68593233a06340448018800f287c15f80728007001c00280010006127c0064007803a0204004803f001e01541e180072441003e00e80810012006c02480e5155a0092004c01d00160014040801b0092002424b80151492003a012c06102bd0086586833f00ed00060348000803b017400040199b863b7411f8ed0802f002c053808e8007000c4ff40078092032401883b280074244000801b0092049c046805d255e42bc0af4001800a013c05180030156002c000801c800700140058c91003a000c1b38067008200140038017084e00b200bc01701de001c002800b08a6008402880290879005e00e84990005001e002800b08a6004c003820d002200d2003c01d0006001c002801700320c7c48180588033001400584530032024c04f80050016114c0338049003a020c008808502ba00e413f4019802608342f78023010a10d498f400380060014005801d0106044c01d400380ce0104043899100920014005801d01060bec2d18013120216dc0018325027a0c8c025806b01b6054406e8033004a005c14a81ab009a01fc00c835d00e21cc4716805f018d01360338041010e26440128033009a0db4054805b1c3d027e2d8801c80e3000c11f8071120624b4a2e9061013d021600e808322360ca43e88322803b007401a8085004e114c0088092803b021400e804f8016114a00ec01d006a14dc027409f9fa6016c7e8401d8102021422d80cf013e00ea003c067010a00d40ab800b01e6292482a801d0dca001c0ce40ab8092019a042c08500cd00960128e2880cf020403340a99fda3f441b68f56806300c405280050146114a018c037006202a42f780928153009c02bc00508a500c607a80ef0062024a014c5e70bd61742007c029001d000602b8000814f041c00040978052025a052c5cb0001028e014811e814300a4149409f80520da2016c02d000102764b18000813700a41aa409980522f5204ac02917b5024e0148a90812300a4118408f805236ba046cf7d0001022e77b8000810f421c00040858a020002041c66700010206330800080ff00a4513407d80522c4a03dc02912e101e60148b1e80ef00a459140758052284a039c029163901be0148ae080db00a416c40698cfe0002033c681000101960148a7480c700a44ce4061824e00d202ec333000101660149252809313fc0004043808a00ba01cc0391b79010627c80008067000426a867f006623b402d8f56806b00a4688402f9ba600a6000833500020dec2ff86e700e1007e0158075250e1d1a00bc9610001004e2e38000801f109c11840098a6a0022006d2a90001)) (q (ReplayFast.packedGroup 3 0x60018075000e0194017800d00e60294009807700da000415d8005003a027401e8097008a3e6a006c003001a01d4017802b000e019404d858f0f1e1edc01385c300ed00362c28036800f000c03a800700e6002c03b802f0013002c002803d0056174402292870b46007c3a387850f6e062c02980470ac6159430886191de606b41488160800f000c005800100ee001401e801d00ea00bc2f68013008a01e404e8097002e3e6c0018023003a00240378005007a00bc00382b3001a4a941ec81fb00fa10d4143400d8f1a1e543cb87890d1617cc36e808a8013000c307808100020acc2d1802f0bda001400e809d148e) (q (ReplayFast.packedGroup 2 0xe005805680030164000800700260282000c001000a00f2000c001000617d40c540038012029401040018012029404a8009014a0074040855f0006000415f86170f7e1e242b1853b14920242004c5a3006d000e0018005008600f2003c0990126002c00280070022114a003c0030016161401780090f9d) (ReplayFast.packedGroup 0 0x20d1c0018093002200041a7834100c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34663 : (runProg 6 (evenMask 217) (s34663,get4 s34663 0) p34663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4090,Z7769,(R u1 Z4 1)⟩,⟨Z879,(R Z5063 u84 84),Z879,Z879⟩,⟨Z1894,(R Z5544 u93 93),Z1894,Z1894⟩,⟨(R Z2849 u63 63),Z6800,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z164,(R (R Z4297 u90 90) u117 117),Z164,Z164⟩,⟨(R Z1124 u94 94),(R Z5201 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z5665 u100 100),Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z6938 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4486 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R (R Z5331 u90 90) u93 93),Z1361,Z1361⟩,⟨(R u76 Z2287 76),Z5974,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,(R Z7195 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z4947 u90 90),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6542 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7523 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4144 u84 84) u100 100),Z7829,(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z5084 u84 84) u90 90) u117 117),Z935,Z935⟩,⟨(R u104 Z1953 104),(R Z5569 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6831,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z287,Z4360,Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5230 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z5691 u100 100),Z2189,Z2189⟩,⟨Z3321,(R Z6994 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),Z4596,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1386,(R (R Z5348 u90 90) u117 117),Z1386,Z1386⟩,⟨(R Z2346 u125 125),Z6058,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3568,Z7275,Z3568,Z3568⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4968 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1714,(R Z5426 u93 93),Z1714,Z1714⟩,⟨Z2611,Z6718,Z2611,Z2611⟩,⟨Z3803,(R Z7590 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4201,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5119 u84 84),Z982,Z982⟩,⟨(R u7 Z1992 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4391 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R Z5256 u100 100),Z1203,Z1203⟩,⟨Z2232,Z5741,Z2232,Z2232⟩,⟨Z3373,(R Z7074 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z529 76),(R Z4904 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5366 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,Z6218,Z2408,Z2408⟩,⟨Z3647,(R Z7402 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),Z4986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),Z5482,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2658,Z6742,Z2658,Z2658⟩,⟨Z3833,Z7629,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4272 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5163 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5617,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6893,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4425,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5314 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2250,Z5800,Z2250,Z2250⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4927,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u127 Z1588 127),(R Z5385 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2461,Z6386,Z2461,Z2461⟩,⟨Z3710,(R Z7464 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R (R Z5522 u93 93) u100 100),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6779 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3898,Z7712,Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4114,Z7779,(R u1 Z9 1)⟩,⟨Z909,(R Z5068 u84 84),Z909,Z909⟩,⟨(R Z1919 u103 103),(R Z5552 u93 93),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u127 Z2860 127),Z6807,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4303 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5205 u90 90),Z1129,Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5672 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6948,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4514,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R (R Z5335 u90 90) u93 93),Z1368,Z1368⟩,⟨Z2310,Z5998,Z2310,Z2310⟩,⟨Z3506,Z7224,Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z4952 u93 93),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5410 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6614,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3762,Z7546,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5103 u84 84) u93 93) u100 100),Z943,Z943⟩,⟨Z1957,(R Z5574 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6839 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,(R Z4371 u93 93),Z291,Z291⟩,⟨(R u71 Z1169 71),(R Z5235 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R (R Z5698 u100 100) u117 117),Z2200,Z2200⟩,⟨Z3328,Z7016,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z481 76),Z4650,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1391,(R (R Z5353 u90 90) u100 100),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6086,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,(R Z7300 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R Z4972 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5444 u100 100),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6724,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3809,(R Z7596 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R (R Z5129 u84 84) u100 100),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z5599,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4909 u84 84) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2427 u63 63),(R Z6294 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3656,(R Z7415 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z762,(R Z4991 u100 100),Z762,Z762⟩,⟨(R Z1764 u100 100),(R (R Z5509 u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2697 116),Z6748,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3854,Z7663,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5172 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5623,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6898,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4434,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5318 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z5812 u117 117),Z2259,Z2259⟩,⟨Z3430,Z7148,Z3430,Z3430⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R Z1600 u93 93),(R Z5390 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2485 104),Z6422,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3719,(R Z7470 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),Z5023,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),(R (R Z5526 u93 93) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2813 126),(R Z6784 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3935,Z7719,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4126 u84 84) u90 90),Z7802,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5557 u93 93),Z1924,Z1924⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6812,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5222 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R Z5678 u100 100),Z2173,Z2173⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6964,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R Z5340 u90 90) u100 100),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6018,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,(R Z7249 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u30 Z666 30),Z4957,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z6638,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4180 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5108 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1962 104),(R Z5584 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2946 57),(R Z6845 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,(R (R Z4375 u93 93) u100 100),Z295,Z295⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,Z5715,Z2217,Z2217⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),Z4674,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,(R (R Z5357 u90 90) u100 100),Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z6130 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,(R Z7355 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z4977 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5450 u100 100) u117 117),Z1735,Z1735⟩,⟨(R u116 Z2643 116),Z6730,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,Z7609,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4256 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5138 u84 84),Z1047,Z1047⟩,⟨(R u104 Z2076 104),Z5605,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6885,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4407 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,Z5285,Z1223,Z1223⟩,⟨Z2240,Z5768,Z2240,Z2240⟩,⟨Z3386,Z7103,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z581 76),(R Z4915 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5375 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u127 Z2433 127),(R Z6318 u80 80),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3668,(R (R Z7434 u28 28) u80 80),Z3668,Z3668⟩⟩,⟨⟨(R Z779 u12 12),(R Z4995 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1770,(R Z5513 u93 93),Z1770,Z1770⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6756,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3861,(R Z7689 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5632,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4450,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5322 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,(R Z5833 u117 117),Z2271,Z2271⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z4939 u90 90),Z625,Z625⟩,⟨Z1637,(R Z5394 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6462,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7493,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R (R Z5530 u93 93) u100 100),Z1833,Z1833⟩,⟨(R Z2821 u117 117),(R Z6789 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4057 u90 90),(R Z7741 u28 28),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4131 u84 84),Z7819,(R u65 Z19 65)⟩,⟨Z919,(R (R Z5079 u84 84) u90 90),Z919,Z919⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5563 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6818,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z268,(R Z4322 u100 100),Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5226 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R (R Z5683 u100 100) u117 117),Z2185,Z2185⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6982 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨Z1378,(R Z5344 u90 90),Z1378,Z1378⟩,⟨Z2336,Z6038,Z2336,Z2336⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨Z687,(R Z4962 u117 117),Z687,Z687⟩,⟨(R u65 Z1704 65),(R Z5422 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),Z6714,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3786,Z7581,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R Z4191 u90 90),Z35,Z35⟩,⟨Z969,(R (R Z5115 u84 84) u100 100),Z969,Z969⟩,⟨Z1968,(R Z5590 u100 100),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6857,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4384 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5248 u100 100),Z1193,Z1193⟩,⟨Z2224,(R Z5728 u117 117),Z2224,Z2224⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),(R Z4712 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 Z1455 30),(R (R Z5361 u90 90) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2396,Z6178,Z2396,Z2396⟩,⟨Z3633,Z7379,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),Z4982,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5473,Z1756,Z1756⟩,⟨(R u116 Z2647 116),Z6737,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3828,Z7615,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4266 u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R Z5150 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5610,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),Z5301,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2244,Z5789,Z2244,Z2244⟩,⟨Z3413,Z7120,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z588 76),(R Z4923 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1574,(R Z5380 u90 90),Z1574,Z1574⟩,⟨(R u127 Z2443 127),Z6358,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3675,(R (R Z7446 u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),Z5004,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5517 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2731,Z6761,Z2731,Z2731⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z157,(R Z4292 u90 90),Z157,Z157⟩,⟨Z1115,(R Z5197 u90 90),Z1115,Z1115⟩,⟨Z2131,(R Z5655 u100 100),Z2131,Z2131⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6932 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5327 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2278 76),Z5958,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3471,Z7167,Z3471,Z3471⟩⟩,⟨⟨Z647,(R Z4943 u90 90),Z647,Z647⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5399 u90 90) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6518,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,(R Z7512 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5538 u93 93) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2829,Z6794,Z2829,Z2829⟩,⟨(R Z4068 u93 93),(R Z7750 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,Z7773,(R u1 Z5 1)⟩,⟨Z882,(R Z5064 u84 84),Z882,Z882⟩,⟨Z1895,(R (R Z5547 u93 93) u117 117),Z1895,Z1895⟩,⟨(R Z2850 u63 63),Z6802,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4298 u90 90) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5202 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5666 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z6939 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2289 u100 100),Z5978,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z653,(R (R Z4948 u90 90) u117 117),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5405 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),(R Z6554 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,(R Z7524 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4147 u84 84),Z7831,(R u65 Z24 65)⟩,⟨Z938,(R (R Z5085 u84 84) u90 90),Z938,Z938⟩,⟨(R u104 Z1954 104),(R Z5570 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u116 Z2917 116),Z6832,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨(R u71 Z1163 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z5693 u100 100),Z2194,Z2194⟩,⟨Z3323,Z7006,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z470 76),Z4602,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R Z5349 u90 90),Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R Z6062 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,(R Z7293 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4969 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1720,(R (R Z5427 u93 93) u117 117),Z1720,Z1720⟩,⟨Z2613,Z6720,Z2613,Z2613⟩,⟨Z3805,(R Z7591 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5121 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5595 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6865,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4392 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨Z2233,Z5745,Z2233,Z2233⟩,⟨Z3375,(R Z7075 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z531,(R (R Z4905 u84 84) u90 90),Z531,Z531⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5367 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2423,(R Z6234 u80 80),Z2423,Z2423⟩,⟨Z3649,(R Z7404 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R Z4987 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),Z5485,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3835,Z7636,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,(R Z4274 u90 90),Z87,Z87⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z5618,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5315 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2253,Z5804,Z2253,Z2253⟩,⟨Z3425,Z7138,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),Z4928,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 Z1589 127),(R (R Z5386 u90 90) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6406,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3712,(R Z7465 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5523 u93 93) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6780 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3899,Z7714,Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4122 u84 84),Z7781,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5554 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u127 Z2869 127),(R Z6808 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4304 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z5673 u100 100),Z2164,Z2164⟩,⟨(R u127 Z3255 127),Z6959,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z6002,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,(R Z7238 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u30 Z658 30),(R Z4954 u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1692 65),(R (R Z5412 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6618,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3763,Z7548,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4166 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z5105 u84 84) u93 93),Z956,Z956⟩,⟨Z1959,(R Z5575 u93 93),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6840 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,(R Z4372 u93 93),Z292,Z292⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R (R Z5702 u100 100) u117 117),Z2207,Z2207⟩,⟨Z3333,Z7018,Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),Z4654,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R (R Z5354 u90 90) u100 100),Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6114,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,(R Z7301 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R Z4973 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1727,(R Z5446 u100 100),Z1727,Z1727⟩,⟨(R Z2638 u52 52),Z6725,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3818,Z7605,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5130 u84 84) u100 100),Z1032,Z1032⟩,⟨(R u104 Z2070 104),Z5601,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6878,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4399 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5272,Z1212,Z1212⟩,⟨Z2237,Z5759,Z2237,Z2237⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z575 76),(R Z4910 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5371 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2428,(R Z6298 u80 80),Z2428,Z2428⟩,⟨Z3661,(R Z7416 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z773,(R Z4992 u100 100),Z773,Z773⟩,⟨Z1765,(R Z5510 u93 93),Z1765,Z1765⟩,⟨(R u116 Z2703 116),(R Z6749 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3858,Z7667,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4279 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5181 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2117 121),Z5626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6900,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4435,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),(R Z5319 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u12 12),Z5823,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3441,Z7149,Z3441,Z3441⟩⟩,⟨⟨Z615,Z4934,Z615,Z615⟩,⟨Z1606,(R Z5391 u90 90),Z1606,Z1606⟩,⟨(R u104 Z2491 104),Z6434,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3725,(R Z7471 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R (R Z5527 u93 93) u100 100),Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z6785 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3939,Z7727,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4127 u84 84) u90 90),Z7804,(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5075 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5559 u93 93),Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6814,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5223 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z5680 u100 100),Z2177,Z2177⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6965,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4554,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5341 u90 90),Z1375,Z1375⟩,⟨Z2322,Z6026,Z2322,Z2322⟩,⟨Z3524,(R Z7250 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u30 Z669 30),Z4958,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1700 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),Z6642,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3780,Z7570,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5587 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,(R (R Z4376 u93 93) u100 100),Z296,Z296⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨Z2220,Z5717,Z2220,Z2220⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),Z4700,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5358 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2391 126),Z6138,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,(R Z7358 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z4979 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5452 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2644 116),Z6731,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3824,Z7611,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4259 u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5146 u84 84),Z1049,Z1049⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5606,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3018,(R Z6886 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4408 u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,Z5289,Z1224,Z1224⟩,⟨Z2241,Z5772,Z2241,Z2241⟩,⟨Z3388,Z7104,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z582 76),(R Z4919 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1553,(R Z5376 u90 90),Z1553,Z1553⟩,⟨Z2434,(R Z6322 u80 80),Z2434,Z2434⟩,⟨Z3670,(R Z7436 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R Z780 u12 12),(R Z4997 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1771,(R Z5514 u93 93),Z1771,Z1771⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6757,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3862,(R Z7690 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5194 u90 90) u93 93),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z5636,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6924,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4462,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5323 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2272 76),Z5841,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3447,Z7155,Z3447,Z3447⟩⟩,⟨⟨Z629,(R (R Z4940 u90 90) u100 100),Z629,Z629⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5395 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6494 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,Z7494,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5532 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2825,(R Z6790 u80 80),Z2825,Z2825⟩,⟨(R Z4059 u90 90),(R Z7745 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u84 84) u93 93),Z7820,(R u65 Z20 65)⟩,⟨Z922,(R (R Z5080 u84 84) u90 90),Z922,Z922⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5564 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6822,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z269,Z4330,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5227 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z5685 u100 100),Z2186,Z2186⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩,⟨⟨Z460,Z4570,Z460,Z460⟩,⟨Z1379,(R Z5345 u90 90),Z1379,Z1379⟩,⟨(R Z2342 u125 125),(R Z6042 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3547,Z7268,Z3547,Z3547⟩⟩,⟨⟨Z696,Z4964,Z696,Z696⟩,⟨Z1706,(R Z5423 u93 93),Z1706,Z1706⟩,⟨(R u116 Z2599 116),Z6715,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3787,Z7584,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4192 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5116 u84 84),Z971,Z971⟩,⟨Z1969,(R Z5591 u100 100),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z6859,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4385 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R Z5249 u100 100),Z1195,Z1195⟩,⟨Z2226,Z5732,Z2226,Z2226⟩,⟨Z3357,Z7062,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z523 76),(R Z4713 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,(R Z5363 u90 90),Z1461,Z1461⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3642,Z7384,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),Z4983,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨(R u116 Z2648 116),(R Z6738 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3829,Z7617,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4267 u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5151 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5611,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4421 u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1231 u84 84),(R Z5308 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2245,Z5793,Z2245,Z2245⟩,⟨Z3415,Z7121,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z592 76),Z4924,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1577 u63 63),(R Z5382 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2446 127),(R Z6362 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3677,(R Z7453 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),Z5007,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5518 u93 93),Z1789,Z1789⟩,⟨Z2735,(R Z6764 u80 80),Z2735,Z2735⟩,⟨Z3868,Z7706,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,(R Z4294 u90 90),Z160,Z160⟩,⟨Z1118,(R Z5198 u90 90),Z1118,Z1118⟩,⟨Z2136,(R Z5661 u100 100),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6933 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4476 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1341,Z1341⟩,⟨Z2280,Z5962,Z2280,Z2280⟩,⟨Z3472,Z7180,Z3472,Z3472⟩⟩,⟨⟨(R Z649 u93 93),(R Z4944 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5400 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6530,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,Z7514,Z3750,Z3750⟩⟩,⟨⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1871,(R Z5540 u93 93),Z1871,Z1871⟩,⟨Z2832,(R Z6796 u28 28),Z2832,Z2832⟩,⟨(R Z4076 u100 100),(R Z7751 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,Z7776,(R u1 Z6 1)⟩,⟨Z885,(R Z5065 u84 84),Z885,Z885⟩,⟨Z1897,(R Z5548 u93 93),Z1897,Z1897⟩,⟨(R Z2851 u63 63),Z6805,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4299 u90 90) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5203 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5668 u100 100) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6940 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4494 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5333 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z5986,Z2295,Z2295⟩,⟨Z3503,Z7219,Z3503,Z3503⟩⟩,⟨⟨Z654,(R Z4949 u90 90),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5406 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3759,(R Z7525 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5086 u84 84) u90 90),Z940,Z940⟩,⟨Z1955,(R Z5572 u93 93),Z1955,Z1955⟩,⟨(R u104 Z2920 104),Z6833,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z289,Z4364,Z289,Z289⟩,⟨(R u71 Z1165 71),(R Z5232 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R Z5694 u100 100) u117 117),Z2196,Z2196⟩,⟨Z3324,Z7009,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),Z4610,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1389,(R Z5350 u90 90),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6070,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,(R (R Z7297 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z705,(R Z4970 u93 93),Z705,Z705⟩,⟨Z1723,(R Z5428 u93 93),Z1723,Z1723⟩,⟨Z2632,(R Z6721 u28 28),Z2632,Z2632⟩,⟨Z3806,(R Z7593 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4208 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5125 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5596 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4393 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,Z5268,Z1206,Z1206⟩,⟨Z2234,(R Z5748 u117 117),Z2234,Z2234⟩,⟨Z3376,(R Z7076 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z535,(R (R Z4907 u84 84) u93 93),Z535,Z535⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2424 u63 63),Z6238,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3651,(R Z7412 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),Z4988,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),Z5492,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2693 116),Z6745,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3837,(R Z7645 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R Z4275 u90 90),Z88,Z88⟩,⟨Z1079,(R Z5166 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5619,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4429,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5316 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z5805,Z2254,Z2254⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4930,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u127 Z1597 127),(R Z5387 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6410 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3713,(R Z7467 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z827 1),Z5018,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5524 u93 93) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2809 126),(R Z6782 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3903 u84 84),Z7715,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),Z7797,(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5555 u93 93) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6810,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5208 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z5674 u100 100),Z2166,Z2166⟩,⟨(R u127 Z3256 127),(R Z6961 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5337 u90 90) u93 93),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z6006,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z7240,Z3517,Z3517⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6626,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z7549,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5106 u84 84) u93 93),Z958,Z958⟩,⟨Z1960,(R Z5579 u93 93),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z6841 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R (R Z4373 u93 93) u100 100),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5238,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R (R Z5703 u100 100) u117 117),Z2210,Z2210⟩,⟨Z3335,Z7045,Z3335,Z3335⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨Z1393,(R (R Z5355 u90 90) u100 100),Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6118,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,(R Z7322 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4975 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5447 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z6727,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3820,Z7606,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4254 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1044,Z1044⟩,⟨(R u104 Z2071 104),Z5602,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6880,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4400 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,Z5275,Z1217,Z1217⟩,⟨Z2238,Z5765,Z2238,Z2238⟩,⟨Z3384,Z7099,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),(R Z4912 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u127 Z2430 127),(R Z6306 u80 80),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3663,(R Z7419 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z774,(R Z4993 u100 100),Z774,Z774⟩,⟨Z1767,(R Z5511 u93 93),Z1767,Z1767⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6751,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3859,Z7672,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5188 u84 84) u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),Z5629,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6909,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4440,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R Z5320 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2267 u12 12),Z5825,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3443,Z7151,Z3443,Z3443⟩⟩,⟨⟨Z620,(R Z4937 u90 90),Z620,Z620⟩,⟨Z1614,(R Z5392 u90 90),Z1614,Z1614⟩,⟨(R (R Z2503 u80 80) u128 128),Z6438,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3727,(R Z7473 u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z847 65),Z5031,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z6786 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3947,(R Z7733 u28 28),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4128 u84 84) u90 90),Z7812,(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5560 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z6815,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5224 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R Z5681 u100 100),Z2180,Z2180⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6967,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,Z4555,Z436,Z436⟩,⟨Z1376,(R Z5342 u90 90),Z1376,Z1376⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3525,(R Z7253 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z683,Z4959,Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5420 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2593,Z6650,Z2593,Z2593⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4183 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z5112 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1965 104),(R Z5588 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4380 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1183,Z5244,Z1183,Z1183⟩,⟨Z2222,Z5723,Z2222,Z2222⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),Z4702,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),Z6142,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,Z7370,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),Z4980,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5466,Z1746,Z1746⟩,⟨(R u116 Z2645 116),(R Z6733 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3825,Z7612,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4260 u90 90) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,(R Z5148 u84 84),Z1050,Z1050⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5608,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4412 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,Z5292,Z1228,Z1228⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3390,Z7106,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),(R Z4921 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1554,(R (R Z5378 u90 90) u117 117),Z1554,Z1554⟩,⟨(R u127 Z2437 127),(R Z6334 u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3671,(R Z7437 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R Z783 u12 12),(R Z5000 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,(R Z5515 u93 93),Z1773,Z1773⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6758,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3863,(R Z7693 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4290 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5195 u90 90),Z1109,Z1109⟩,⟨(R u121 Z2126 121),(R Z5648 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4470 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u30 Z1293 30),(R Z5324 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2274,(R Z5857 u117 117),Z2274,Z2274⟩,⟨Z3469,Z7157,Z3469,Z3469⟩⟩,⟨⟨Z632,(R Z4941 u90 90),Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5397 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),Z5054,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),(R Z5534 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2826,(R Z6792 u80 80),Z2826,Z2826⟩,⟨(R Z4060 u90 90),(R Z7747 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u84 84),Z7822,(R u65 Z21 65)⟩,⟨Z926,(R (R Z5081 u84 84) u90 90),Z926,Z926⟩,⟨(R u104 Z1951 104),(R Z5566 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u116 Z2911 116),Z6823,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5228 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R Z5687 u100 100),Z2187,Z2187⟩,⟨Z3318,Z6985,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),Z4582,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,(R Z5346 u90 90),Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z6046,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3550,Z7269,Z3550,Z3550⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4966 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R Z5424 u93 93),Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z6716 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3789,(R Z7588 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4199 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5117 u84 84),Z973,Z973⟩,⟨Z1975,(R Z5592 u100 100),Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6860,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4387 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R Z5251 u100 100),Z1197,Z1197⟩,⟨Z2228,Z5736,Z2228,Z2228⟩,⟨Z3359,Z7065,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z525 76),(R Z4716 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1473 u61 61),(R Z5364 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z6202,Z2402,Z2402⟩,⟨Z3644,(R Z7398 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5476,Z1758,Z1758⟩,⟨(R u116 Z2649 116),Z6740,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3830,Z7619,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4268 u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5155 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,Z5614,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4422 u100 100),Z334,Z334⟩,⟨Z1232,Z5310,Z1232,Z1232⟩,⟨Z2247,Z5794,Z2247,Z2247⟩,⟨Z3417,Z7124,Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4925 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1578 u63 63),(R Z5383 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2449 u103 103),Z6370,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3707,(R Z7454 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z819 1),(R Z5008 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,(R Z5519 u93 93),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z7708,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4295 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,(R Z5199 u90 90),Z1121,Z1121⟩,⟨Z2138,(R Z5663 u100 100),Z2138,Z2138⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6935 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4478 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R (R Z5329 u90 90) u93 93),Z1355,Z1355⟩,⟨(R u76 Z2281 76),Z5966,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3489,Z7181,Z3489,Z3489⟩⟩,⟨⟨(R Z650 u93 93),(R Z4945 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6534 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,Z7515,Z3752,Z3752⟩⟩,⟨⟨Z875,(R Z5060 u84 84),Z875,Z875⟩,⟨Z1879,(R Z5542 u93 93),Z1879,Z1879⟩,⟨Z2838,Z6798,Z2838,Z2838⟩,⟨Z4082,(R Z7753 u28 28),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4102,Z7778,(R u1 Z7 1)⟩,⟨Z897,(R Z5066 u84 84),Z897,Z897⟩,⟨Z1902,(R Z5549 u93 93),Z1902,Z1902⟩,⟨(R u127 Z2856 127),Z6806,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5670 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6946,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4500 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z5334 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R Z5990 u28 28),Z2306,Z2306⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩,⟨⟨(R u30 Z655 30),(R Z4950 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1675 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6606,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3760,(R Z7530 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R (R Z5102 u84 84) u93 93),Z942,Z942⟩,⟨Z1956,(R (R Z5573 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6835,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z290,(R Z4369 u93 93),Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5233 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z5696 u100 100),Z2198,Z2198⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),Z4614,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1390,(R (R Z5352 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,(R Z7299 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z4971 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5429 u93 93),Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z6723,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3808,(R Z7594 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5128 u84 84) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5598,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4395 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,Z5270,Z1207,Z1207⟩,⟨Z2235,Z5754,Z2235,Z2235⟩,⟨Z3378,(R Z7079 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z545,(R Z4908 u84 84),Z545,Z545⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5369 u90 90) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2426 u63 63),Z6266,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3653,(R (R Z7413 u28 28) u80 80),Z3653,Z3653⟩⟩,⟨⟨Z761,Z4989,Z761,Z761⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨(R u116 Z2694 116),Z6747,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3841,Z7660,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5170 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5622,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4431,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5317 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z5809,Z2256,Z2256⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4931,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u127 Z1598 127),(R Z5388 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u104 Z2482 104),Z6418,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3716,(R Z7468 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5525 u93 93) u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2812 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3931,Z7717,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4125 u84 84) u90 90),Z7800,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5073 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5556 u93 93),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2878,Z6811,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z5677 u100 100),Z2171,Z2171⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5338 u90 90) u93 93),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6014,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩,⟨⟨(R u30 Z664 30),Z4956,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1695 65),(R Z5415 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6630,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z7551,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4176 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5107 u84 84) u93 93),Z961,Z961⟩,⟨(R u104 Z1961 104),(R (R Z5582 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R (R Z4374 u93 93) u100 100),Z294,Z294⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,Z5710,Z2213,Z2213⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),Z4667,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5356 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2388 126),Z6126,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z7346,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R Z4976 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z5448 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z6728,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3821,Z7608,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4255 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5136 u84 84) u100 100),Z1046,Z1046⟩,⟨(R u104 Z2072 104),Z5603,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6884,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4403 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5278,Z1222,Z1222⟩,⟨Z2239,Z5766,Z2239,Z2239⟩,⟨Z3385,Z7100,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z580 76),(R Z4914 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5374 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2431,(R (R Z6310 u28 28) u80 80),Z2431,Z2431⟩,⟨Z3665,(R Z7427 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z778,(R Z4994 u100 100),Z778,Z778⟩,⟨Z1768,(R Z5512 u93 93),Z1768,Z1768⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6754 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3860,Z7674,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5190 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5630,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4442,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),(R Z5321 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z5829,Z2269,Z2269⟩,⟨Z3445,Z7152,Z3445,Z3445⟩⟩,⟨⟨Z621,(R (R Z4938 u90 90) u93 93),Z621,Z621⟩,⟨(R u30 Z1620 30),(R (R Z5393 u90 90) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,(R Z6454 u28 28),Z2507,Z2507⟩,⟨Z3729,(R Z7491 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R Z5529 u93 93) u100 100),Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R Z6787 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4050 u84 84),(R Z7734 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4130 u84 84),Z7814,(R u1 Z18 1)⟩,⟨Z917,(R (R Z5077 u84 84) u90 90),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5561 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6817,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5225 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z5682 u100 100),Z2183,Z2183⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6968,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨Z1377,(R Z5343 u90 90),Z1377,Z1377⟩,⟨Z2334,Z6034,Z2334,Z2334⟩,⟨Z3534,Z7265,Z3534,Z3534⟩⟩,⟨⟨Z685,Z4961,Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5421 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,⟨Z3784,Z7580,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5113 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1966 104),(R Z5589 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2949 121),Z6856,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4383 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨Z2223,Z5727,Z2223,Z2223⟩,⟨Z3353,(R Z7058 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5360 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6154,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,Z7377,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),Z4981,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z6735,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3827,Z7614,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4263 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),(R Z5149 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5609,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4415 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5296,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,(R Z5784 u117 117),Z2243,Z2243⟩,⟨Z3412,Z7110,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z587 76),Z4922,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1558,(R Z5379 u90 90),Z1558,Z1558⟩,⟨(R u127 Z2439 127),Z6350,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3672,(R (R Z7445 u28 28) u80 80),Z3672,Z3672⟩⟩,⟨⟨Z811,Z5002,Z811,Z811⟩,⟨Z1787,(R Z5516 u93 93),Z1787,Z1787⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6760,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3864,(R Z7694 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R Z4291 u90 90),Z141,Z141⟩,⟨Z1114,(R (R Z5196 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5650,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6926,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4473 u100 100),Z387,Z387⟩,⟨(R u30 Z1305 30),(R Z5325 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2275 76),Z5954,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3470,Z7160,Z3470,Z3470⟩⟩,⟨⟨(R Z646 u93 93),(R Z4942 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5398 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2522 57),Z6506,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3738,(R Z7502 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5535 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2828,Z6793,Z2828,Z2828⟩,⟨(R Z4067 u93 93),(R Z7748 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4142 u84 84) u100 100),Z7827,(R u65 Z22 65)⟩,⟨Z928,(R (R Z5082 u84 84) u90 90),Z928,Z928⟩,⟨(R u104 Z1952 104),(R Z5567 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2914 104),(R Z6829 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z285,Z4352,Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5229 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2188,(R (R Z5689 u100 100) u117 117),Z2188,Z2188⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z4594,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,(R Z5347 u90 90),Z1384,Z1384⟩,⟨(R Z2345 u125 125),Z6050,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3564,Z7274,Z3564,Z3564⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4967 u93 93) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1713,(R Z5425 u93 93),Z1713,Z1713⟩,⟨Z2605,Z6717,Z2605,Z2605⟩,⟨Z3801,(R Z7589 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5118 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5593 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6862,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4388 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1200,(R (R Z5254 u100 100) u117 117),Z1200,Z1200⟩,⟨Z2230,Z5740,Z2230,Z2230⟩,⟨Z3372,(R (R Z7072 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z526 76),Z4722,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5365 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2406,Z6206,Z2406,Z2406⟩,⟨Z3645,(R Z7400 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),Z4985,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),Z5479,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2651,Z6741,Z2651,Z2651⟩,⟨Z3831,Z7627,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5158 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),Z5615,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6892,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4423 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R (R Z5313 u90 90) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4926,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u127 Z1586 127),(R Z5384 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3708,(R Z7461 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z821 1),Z5012,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R (R Z5521 u93 93) u100 100),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7709,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4296 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5200 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R Z5664 u100 100),Z2145,Z2145⟩,⟨(R u116 Z3117 116),(R (R Z6936 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4484 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R (R Z5330 u90 90) u93 93),Z1358,Z1358⟩,⟨(R u76 Z2284 76),(R Z5970 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,(R Z7194 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u93 93),(R Z4946 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5403 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z6538 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩,⟨⟨Z877,(R (R Z5061 u84 84) u100 100),Z877,Z877⟩,⟨Z1893,(R Z5543 u93 93),Z1893,Z1893⟩,⟨Z2848,Z6799,Z2848,Z2848⟩,⟨Z4086,(R Z7755 u28 28),Z4086,Z4086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34663 ok34663)
