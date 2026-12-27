import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 8191327237512327004198) (lf 57349)) (node (lf 11208532131) (lf 1035953265466703896) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1117002666804314170) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280644) (lf 7969759128750899150860) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 109960357789828) (lf 3539327) (lf 111063023288394) (lf 109960357789828)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 117661435084876) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819056) (lf 101165136936982) (lf 17181819056) (lf 17181819056))) (node (node (lf 10805715085) (lf 112159514787898) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 14227767336) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 7231799291609604079624) (lf 14430134467) (lf 14430134467)) (node (lf 2105593) (lf 7453223284083444187168) (lf 2105593) (lf 2105593))) (node (node (lf 981870491076804746) (lf 94560953106456) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 8412697176895033917484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354006221000) (lf 101164197134344) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326247) (lf 7969786163542802956324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 3277151) (lf 7969903260431649685546) (lf 1597573)) (node (lf 125905692565667) (lf 7084324429206577840156) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 15435874362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 7969876222341210996748) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 819740903416971292) (lf 7969903271426765963326) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 900814488306286632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 8486484175180238897236) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 909809595080851478) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832836821) (lf 6051252706886319079432) (lf 14832836821) (lf 14832836821)) (node (lf 3211529) (lf 882806692772347936) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 11543085080) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 7379562420672666271798) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309873) (lf 999889283538534436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 8781505959779352690736) (lf 4630618117)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 119859653066816) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273269289) (lf 7453178242589612261398) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647185) (lf 327687) (lf 972888576092618822) (lf 647185)) (node (lf 11879702699) (lf 1035927976698888232) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 136354072559706) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 738675008263716890) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 981902375839809622) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 11543199788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 738665110377365512) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326223) (lf 882793494874718240) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 136347495383064) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3506553) (lf 104465953521726) (lf 581639)) (node (lf 10920940892388331929636) (lf 8486367050803601473564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 118760746287240) (lf 9150539933640156676168) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315497005) (lf 7010510428015306260502) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1116998268757737512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448521) (lf 5682227753418909384712) (lf 14027448521) (lf 14027448521)) (node (lf 140754200477912) (lf 101165405372442) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945346057) (lf 16644104312) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 9150485875051465343020) (lf 4094124077) (lf 4094124077)) (node (lf 48934106505241) (lf 8781397851398063046664) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 6494001601647080685604) (lf 3391773) (lf 3391773))) (node (node (lf 10625612834976808796176) (lf 981901273039798296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926090784102505085681668) (lf 8486529194683838267446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806307) (lf 7453178237092054122508) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 7969849215037097885734) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 7010555475006696325162) (lf 548869)) (node (lf 11476983971) (lf 85765799608348) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1035940071326974010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7969786150348663422988) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 100064618266648) (lf 114361558171728) (lf 106507)) (node (lf 24741897609229) (lf 9150548916650155622428) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 8486484170782192386124) (lf 51132727140365) (lf 51132727140365)) (node (lf 974965) (lf 8191210135125922136086) (lf 974965) (lf 974965))) (node (node (lf 11879456905) (lf 475147) (lf 11879456905) (lf 11879456905)) (node (lf 1515699) (lf 981902372551442472) (lf 1515699) (lf 1515699)) (node (lf 8043744303020015894674) (lf 8191029983444245594120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 6494001599448057430048) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477275) (lf 112155286634520) (lf 33537319477275) (lf 33537319477275)) (node (lf 105565935550638) (lf 136350985551916) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909840411) (lf 999900281473581064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 101166076461092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3375461) (lf 855785096081817648) (lf 1204363)) (node (lf 125905692565637) (lf 8043555121041219354652) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 76972793839628) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 10470121500) (lf 936853183077679166) (lf 112711552868493)) (node (lf 96768634421388) (lf 981879282806915112) (lf 96768634421388) (lf 96768634421388)) (node (lf 990904631520952460) (lf 8486529211176512684116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 135255098540210) (lf 8191327228716233981974) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 828750301493461000) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 972878685319921696) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 900819985864507416) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 8043645207327418089526) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869901) (lf 8781532959386884407304) (lf 6241869901) (lf 6241869901)) (node (lf 3473719) (lf 7969930278730879074340) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 936845484885590064) (lf 11074084997)) (node (lf 1035927981531652230) (lf 954848888547131420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 126456722931776) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 828750302432985110) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723245044590002182) (lf 125351036780555) (lf 114356189265990) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 117653516009512) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 747682205236772890) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 7379562415175108132908) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068439) (lf 738665112659066888) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 999887084515278880) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 12885426200) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 9150539923744552026166) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 972852293282758664) (lf 6376087583) (lf 6376087583)) (node (lf 3506497) (lf 882806693175001126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3375485) (lf 972885284000301124) (lf 1122313)) (node (lf 1400875) (lf 8043681221830785957916) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 8191102048734865047574) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 918834384642424843) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 13422362664) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 6493884492663606050824) (lf 14027399313) (lf 14027399313)) (node (lf 140754200232120) (lf 882790196339834906) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 32437539397651) (lf 1117018061242564708) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865689) (lf 765686708141637640) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785))) (node (node (lf 864779649745649808) (lf 1117009263874179096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853827) (lf 954868679756480570) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 720652913172807692) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7969876236634862157862) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 855785095679164458) (lf 286739)) (node (lf 15235113123) (lf 954848888546983964) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1117009263874179130) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909249589412) (lf 101164465569804) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155211) (lf 117656804573208) (lf 130854232637544) (lf 1155211)) (node (lf 33538393350157) (lf 9150566931048665137180) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 136353133035596) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 8781532967083465801750) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 126453166161978) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1026940568519524392) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623812) (lf 6272586614173472079880) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293443) (lf 7674593220167616217120) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521677) (lf 125351036780568) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015575691422) (lf 900819985864540214) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610379350219) (lf 7453340364479616499720) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 7674701308757696561188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3506533) (lf 972878686393663536) (lf 1597587)) (node (lf 30239321546787) (lf 9150359765465805717532) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852103) (lf 112163071557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 135255434215590) (lf 909804097522712588) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 112711552966797) (lf 100064886702120) (lf 972885277557702724) (lf 112711552966797)) (node (lf 4228259887) (lf 1116987273641295912) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 9150566962934502342742) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7010483408616565243930) (lf 2023543) (lf 2023543))) (node (node (lf 1286277) (lf 13691314252) (lf 1286277) (lf 1286277)) (node (lf 100617327796375) (lf 8412535047308448284716) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 7453205256490795139080) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 855771894828744736) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1026920777309929496) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 9150449851752004452406) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 999873890375745544) (lf 6241755165) (lf 6241755165)) (node (lf 3440955) (lf 1071946878650482724) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 8191264192615101841456) (lf 13221601413)) (node (lf 57727112241189) (lf 1035913683047759900) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 8043699260418551283784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040681643) (lf 720658410730946582) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433745) (lf 136348770959400) (lf 7969930299621600002122) (lf 1433745)) (node (lf 16040452263) (lf 126450682773544) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 101165808132128) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117028512710705334) (lf 7453250302382673575962) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 1026940571136852058) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 105564659515436) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004270019068054) (lf 828753600028393480) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490073) (lf 909815092638990368) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 963880277192015896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1017928978064244931) (lf 9150548930943806783542) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 122610177982670) (lf 5903633720499123699724) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195205) (lf 972878685722574886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 114361557975110) (lf 79790579942186610048679940)) (node (lf 10994520702001000833034) (lf 8043699236229295472668) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 9150620998433449492552) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7010555464011580047382) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 12214255627) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 954875276826345512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 7969624018563054534664) (lf 6107603027) (lf 6107603027)) (node (lf 761917) (lf 7969903251635556663322) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897477251082) (lf 85765799510040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 116559775957036) (lf 4362592315) (lf 4362592315)) (node (lf 119311441764553) (lf 828759097586614280) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326241) (lf 6494019616045590200356) (lf 3326241) (lf 3326241))) (node (node (lf 105563922088080) (lf 1117010363385823256) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377182403) (lf 1026926274868150330) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 7969732107153134878732) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 999890383050162214) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7453340383171314171946) (lf 1106053)) (node (lf 10773096719422698307588) (lf 1035913683047612444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151012419) (lf 1026940568519524410) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 101164465848332) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 126452897726488) (lf 8781532989073698357310) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 8486529180390187106332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 8486466160781729382484) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 999881586957139990) (lf 679987) (lf 679987))) (node (node (lf 1237139) (lf 1026926277485690944) (lf 1237139) (lf 1237139)) (node (lf 11437260579116744491030) (lf 15435874344) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564368595) (lf 693629114103578632) (lf 14564368595) (lf 14564368595)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795))) (node (node (lf 10805813403) (lf 864785690750451736) (lf 10805813403) (lf 10805813403)) (node (lf 1441187619047702576) (lf 12214288438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245001371) (lf 855758702970912776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7969876235535350530084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3424615) (lf 7453340386469849055280) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 7822239228152575868956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 8043735284817523802176) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 6051225692985136201750) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980976582794) (lf 109955994943499) (lf 936856481612562500) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 963870381587218472) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 9150611998930776129622) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 6125057707475405668378) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1026932874555457612) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 918828887084318764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 6272631650169745866760) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 882793492593016864) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 109955995090968) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 7822338321638029361206) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832804045) (lf 7969903241739952013320) (lf 14832804045) (lf 14832804045)) (node (lf 3211583) (lf 8191120071929467584550) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1105927) (lf 3408249) (lf 909831590682116158) (lf 1105927)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 9150503904843137646664) (lf 119311039013001) (lf 119311039013001)) (node (lf 15973564586) (lf 7453223278585886048278) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695883) (lf 981879282806915079) (lf 8781650089261079969866) (lf 1695883)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010252492816) (lf 909820591069544490) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1693419988264583256) (lf 882806692369694746) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 963870385950048390) (lf 15301959780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455803985946) (lf 7527172396562072010796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 48934106603593) (lf 7453232278088559411208) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 972865487422292000) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732817) (lf 954875276826345496) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505183301) (lf 9150566945342316298294) (lf 55530505183301) (lf 55530505183301)) (node (lf 122609909481630) (lf 6125012663782550487052) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 7231979452087373643814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 130854232637510) (lf 79791760605869320014209030)) (node (lf 11611234467) (lf 9150503880653881835548) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 8412670172889455689804) (lf 14698537163) (lf 14698537163)) (node (lf 17248936113) (lf 909828289865531414) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 1026932871938015272) (lf 3959840803) (lf 3959840803)) (node (lf 14698586323) (lf 6124994647185017716744) (lf 14698586323) (lf 14698586323)) (node (lf 7449862207) (lf 936833391868379162) (lf 7449862207) (lf 7449862207))) (node (node (lf 120407194820755) (lf 963856087935844376) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148511) (lf 8043744281021662281772) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117012018962530504) (lf 7969786148149640167432) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211559) (lf 765702103586127908) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 1117012562409111576) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 954873077803057210) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 747674510937079820) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244369) (lf 8191264187117543702566) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 972868785957175334) (lf 90117)) (node (lf 11476967587) (lf 1117019159478976536) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 981896874993221690) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 765688909446594572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 109960827576454) (lf 1105931) (lf 1071967774337515594) (lf 109960827576454)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 8412679180088710447180) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973613744) (lf 855766397270605846) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879456909) (lf 119856096297018) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 675614715594063880) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 7969732118148251156512) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 3892641816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 8486484153190006341676) (lf 106115691372719) (lf 106115691372719)) (node (lf 136354006204616) (lf 909828288926007304) (lf 136354006204616) (lf 136354006204616)) (node (lf 3408169) (lf 792723701350400036) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138823) (lf 3318163) (lf 8191264189316566958122) (lf 1138823)) (node (lf 15369281699) (lf 7379472334386467536924) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 16643981370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 882782499758440460) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 8191264200311683235902) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 918828887084204072) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989769924) (lf 125358553464916) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859795) (lf 8781559988681230073878) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 981894678989979720) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 819749694074175532) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368581) (lf 6125039683181291503624) (lf 14564368581) (lf 14564368581)) (node (lf 3227913) (lf 101165807747104) (lf 3227913) (lf 3227913))) (node (node (lf 14832345229) (lf 1116987273641295896) (lf 14832345229) (lf 14832345229)) (node (lf 106115691389089) (lf 7527136373262611120182) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 7969876220142187741192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359031) (lf 7674755351953225105444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 7453367408067613327408) (lf 4630814725)) (node (lf 819750800901554310) (lf 864776894657544220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 8412697187890150195264) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 8191048005539336503318) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385035) (lf 1105960) (lf 999910174259494982) (lf 385035)) (node (lf 11879702695) (lf 1116992771199516712) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 8486529214475047567450) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 6272640667264605274138) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 14362402902) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 1026915279751823404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 7453223270889304653832) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 909815090625691680) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 900825483422728216) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 8191291192222633558024) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375425) (lf 7969786164642314584102) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122439) (lf 3539321) (lf 107764488126532) (lf 1122439)) (node (lf 10920940888539839889416) (lf 9150449837458353291292) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 118761216090248) (lf 117661166649416) (lf 118761216090248) (lf 118761216090248)) (node (lf 1957999) (lf 747680006213517334) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 918844280247222312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027432137) (lf 5903588682303826657288) (lf 14027432137) (lf 14027432137)) (node (lf 140754200477880) (lf 7453340374375221149722) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48930482233353) (lf 16643981323) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 7822338316140471222316) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882073) (lf 6494019600652427411464) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440925) (lf 828753601907441700) (lf 3440925) (lf 3440925))) (node (node (lf 10625612834976808763408) (lf 14227767320) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681079912863791333380) (lf 9150611981338590085174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 8191210143922015158310) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 7453277332776530870314) (lf 155659)) (node (lf 12013854883) (lf 864776894657396764) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1117004865827602490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781444) (lf 792710507210866700) (lf 15369781444) (lf 15369781444))) (node (node (lf 221195) (lf 9328607256) (lf 999917876880851032) (lf 221195)) (node (lf 33538124898317) (lf 119857237147676) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 9150566957436944203852) (lf 59928820162573) (lf 59928820162573)) (node (lf 958547) (lf 855766399552307222) (lf 958547) (lf 958547))) (node (node (lf 14026940553) (lf 1138746) (lf 14026940553) (lf 14026940553)) (node (lf 1466533) (lf 14362001448) (lf 1466533) (lf 1466533)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 828753601639006240) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521691) (lf 116553870016536) (lf 51129505521691) (lf 51129505521691)) (node (lf 105565935550622) (lf 8486529189186280128556) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287955625001034) (lf 101164197412872) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195179) (lf 7231979450987862016036) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3391845) (lf 882806693846089776) (lf 1335435)) (node (lf 15369281669) (lf 94568469331996) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 9150485886046581620800) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018658) (lf 7674755338759085572108) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 95118293049477) (lf 1116978477548142599) (lf 972881980096708670) (lf 95118293049477)) (node (lf 1433647) (lf 11543085096) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 9150611997831264501844) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 991349) (lf 972859989864153110) (lf 991349) (lf 991349))) (node (node (lf 1286291) (lf 1035937874518523976) (lf 1286291) (lf 1286291)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 7010483398720960593928) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 999900283084193824) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 918834384642424856) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 105565330604086) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241869853) (lf 909801896486158344) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 8191327236412815376420) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 972874282441424944) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 981870486714007580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 136352327729216) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757233557544) (lf 7010483406417541988374) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1187979) (lf 125353654517800) (lf 999917870841004102) (lf 1187979)) (node (lf 12819226795) (lf 119852807700520) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 136354877866086) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7453232287984164061210) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279848181766) (lf 14630469643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711688377) (lf 7527136367765052981292) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568621101266) (lf 8781388844198808289288) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293463) (lf 87967910117408) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1026926274868150296) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8043744286519220420662) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 999873891047030792) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522881) (lf 101166210400294) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 999906881764573252) (lf 22541666230281)) (node (lf 32438613270563) (lf 109961632350236) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175202411205714526218) (lf 136352864600136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958119) (lf 747680008495218710) (lf 1958119) (lf 1958119))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1026930672914726952) (lf 12953460909) (lf 12953460909)) (node (lf 941365585509941392) (lf 828739306377019400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958573) (lf 909811792090808346) (lf 958573) (lf 958573))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8486421102795223040044) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 7453250292487068925960) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211553) (lf 8191102056431446442020) (lf 3211553) (lf 3211553))) (node (node (lf 88521290514576) (lf 14362001432) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907571876035) (lf 963875879145439290) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 6272631652368769122316) (lf 1892579) (lf 1892579)) (node (lf 3260747) (lf 909818389160575014) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 909828291207708714) (lf 548883)) (node (lf 8338730055520019054755) (lf 981870486713860124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 14362001466) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369535652) (lf 909828289194442764) (lf 15369535652) (lf 15369535652))) (node (node (lf 1269899) (lf 1105944) (lf 7453367415764194721854) (lf 1269899)) (node (lf 59926672416781) (lf 125354795368476) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301387) (lf 8486529206778466173004) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 909809593067552790) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 981890281211904064) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 1035947767908483112) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308438262509879364) (lf 6493947543058389352456) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020239958042) (lf 136347495235608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581121) (lf 918834384642457654) (lf 1581121) (lf 1581121)) (node (lf 121510733439179) (lf 7674701293364533772296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326251) (lf 7969849213937586257956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597603) (lf 3539301) (lf 101166881767472) (lf 1597603)) (node (lf 56628540153895) (lf 819740897981153308) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874311) (lf 8412634137495366893632) (lf 57729796874311) (lf 57729796874311)) (node (lf 135255904018598) (lf 936825695286984716) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 6346382602072256233604) (lf 9328607272) (lf 107759119417412) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 100059450884136) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 125358687682646) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 7453205266386399789082) (lf 991351) (lf 991351))) (node (node (lf 1745053) (lf 13690830859) (lf 1745053) (lf 1745053)) (node (lf 105015642742935) (lf 9150404810258172526636) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 8191075019440519381000) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 7453340377673756033056) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 1035927976698888216) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 7527172402059630149686) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 74773770584072) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 828755801064947750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3539315) (lf 972874283515314224) (lf 1351813)) (node (lf 26940786663433) (lf 1116978477548388380) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 112163608428616) (lf 119311039013061) (lf 119311039013061)) (node (lf 15235375275) (lf 6125057705276382412822) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695889) (lf 819749693805658123) (lf 8191291228506517274698) (lf 1695889)) (node (lf 16040583343) (lf 136347495383080) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 101166210785318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 765696606027989018) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 15301640199) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 8412580083304722071596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568621101206) (lf 7010510420318724866056) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3522841) (lf 8781559994178788212768) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 13422362648) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 6493929530858903093260) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227973) (lf 999900283486847014) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 118759604551750) (lf 79791760533807327459983364)) (node (lf 10994520700901422022666) (lf 112160655638556) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410282221763) (lf 7896161338824648720460) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 7453277321781414592534) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 12214951990) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 963882476215304232) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 8190984947447971807240) (lf 5704933395) (lf 5704933395)) (node (lf 1711431637323710524) (lf 8191264180520473935898) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897410068490) (lf 864776894657298456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 8412670155297269645356) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043093) (lf 7010555456314998652936) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195173) (lf 7010528450110397169700) (lf 3195173) (lf 3195173))) (node (node (lf 105563922071696) (lf 14630469656) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111747322053) (lf 1035933474257109050) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 738667311682322444) (lf 1859747) (lf 1859747)) (node (lf 3490125) (lf 91266445000742) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 7453367404769078444074) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1116978477548240924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 1035947767908483130) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 7453340366678639755276) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 24740957921293) (lf 136348770959384) (lf 909831583300108350) (lf 24740957921293)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9150548947436481200212) (lf 121510062301381) (lf 121510062301381)) (node (lf 13651122103079349665842) (lf 82470351978518) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269907) (lf 1035933476740448320) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578662) (lf 16643981352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804051) (lf 7453178234893030866952) (lf 14832804051) (lf 14832804051)) (node (lf 3547567) (lf 7453277327278972731424) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 900814488306286616) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047702560) (lf 1026920777309962294) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999920078253867210) (lf 8781505937789120135176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211569) (lf 909817289648947236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 7674701315354766327856) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8043600157037493141532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 6125012669280108625942) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980775231620) (lf 112159514787880) (lf 8191327254005001420868) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 981884780365135912) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 6272631660065350516762) (lf 974951) (lf 974951))) (node (node (lf 30238247673875) (lf 963886877550231636) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 954857684640153644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 6493992579054663139336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 7674728328156437577760) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 112155286781976) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 8043699250522946633782) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832803997) (lf 8191264170624869285896) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 765703203097755686) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 3424633) (lf 936853188446388286) (lf 73735)) (node (lf 57727649128485) (lf 8043645193033766928412) (lf 57727649128485) (lf 57727649128485)) (node (lf 118761216090308) (lf 8043735289215570313288) (lf 118761216090308) (lf 118761216090308)) (node (lf 15168258218) (lf 7969732112650693017622) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302663) (lf 11543085063) (lf 972891875701358672) (lf 1302663)) (node (lf 35737416572945) (lf 12885426216) (lf 35737416572945) (lf 35737416572945)) (node (lf 1513254010118275088) (lf 909823889604427824) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1693419988130267224) (lf 909828290133966874) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 963870386419851398) (lf 15436144742) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11584825526706189451290) (lf 7822320301741961707564) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 999887085186564128) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 963882476215304216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 125356540198966) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 6272586616372495335436) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227975) (lf 855775193363628070) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3408255) (lf 936859785516154954) (lf 79174032212100)) (node (lf 11745452195) (lf 8043735265026314502172) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 8486457149184428113996) (lf 14698504387) (lf 14698504387)) (node (lf 16040730801) (lf 936849887629803542) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436088337) (lf 1035927979182309430) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 1035940071326973992) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652382) (lf 972862188887408666) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 711654513434574986) (lf 981870486713761816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341815) (lf 117659287601196) (lf 4228341815) (lf 4228341815)) (node (lf 119311374647496) (lf 792708308187611144) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227943) (lf 828759099465662500) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 15301640216) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 981894675969933370) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971973) (lf 828755799320117260) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260753) (lf 909818391173873702) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 999890383721447462) (lf 155653)) (node (lf 12013838499) (lf 774704900767809564) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 13690830906) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678058756990325784612) (lf 7010555458514021908492) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 109960827576452) (lf 9060024344) (lf 972891881070067792) (lf 109960827576452)) (node (lf 59926672416811) (lf 8043744272225569259548) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 119860458373196) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753461969072) (lf 7453340372176197894166) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14026940557) (lf 475143) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7453160220494521352200) (lf 14698569923) (lf 14698569923)) (node (lf 2105537) (lf 8191093047033168429088) (lf 2105537) (lf 2105537))) (node (node (lf 1286173) (lf 105557411561496) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 125355869110316) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 936849886690279432) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 855785095276511268) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3342687) (lf 909820590197129258) (lf 1204359)) (node (lf 11611185285) (lf 7527046286976412385308) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 1035953265466703930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 909804095509413900) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136398098442) (lf 10470088732) (lf 909831585313407038) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 954857684640038952) (lf 96768634470540) (lf 96768634470540)) (node (lf 936861435992506508) (lf 126458065109076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 981894679258415176) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804037) (lf 6272613635771236352008) (lf 14832804037) (lf 14832804037)) (node (lf 3260681) (lf 909828290536620064) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 100059450884120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744825) (lf 7822284278442500816950) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810525) (lf 8191237149027105013768) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 909817291662245924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 7969876242132420296752) (lf 9463472261)) (node (lf 1035923583015338118) (lf 900805692213379100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 8486484164185122619456) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 6125039690877872898070) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647179) (lf 327691) (lf 1071967769371164742) (lf 647179)) (node (lf 12819243183) (lf 105557411708968) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 9150612001129799385178) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 828753601236353050) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 14362435670) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 1035922479140782124) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 936836688792567840) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 963875879145439256) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 116560447045686) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 936823496263729160) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 792724800862027814) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3187075) (lf 909834889216999492) (lf 1237127)) (node (lf 10920940892388331929608) (lf 7527172387765978988572) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 972891882211803272) (lf 119860189937736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449927759) (lf 7453232285785140805654) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695919) (lf 100064886734902) (lf 1695919) (lf 1695919)) (node (lf 11215908654132547092496) (lf 954873077803057192) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724066449) (lf 6051162634893771505672) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315055288) (lf 8191210137324945391642) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261056276323049480) (lf 16644137080) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4362575917) (lf 7896125292435443646508) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865737) (lf 828755799051681800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 7010510435711887654948) (lf 3490077) (lf 3490077))) (node (node (lf 106113677910173) (lf 1026937269984591896) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 900825483422728250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 7010483400919983849484) (lf 1876195) (lf 1876195)) (node (lf 3162443) (lf 855775195645329446) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 7969786166841337839658) (lf 286731)) (node (lf 15235080355) (lf 900805692213231644) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 14227767354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781412) (lf 855785093665898508) (lf 15369781412) (lf 15369781412))) (node (node (lf 352267) (lf 105557411430407) (lf 118759604682840) (lf 352267)) (node (lf 59926403964941) (lf 8412697168098940895260) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 125358016593996) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 8781505945485701529622) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 125351036928011) (lf 11879587985) (lf 11879587985)) (node (lf 1515685) (lf 1117010363385823272) (lf 1515685) (lf 1515685)) (node (lf 102762974726248130400632900) (lf 5903651732698609958920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227907) (lf 7010510433512864399392) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 119852807553048) (lf 33537051025421) (lf 33537051025421)) (node (lf 105565935485086) (lf 9150611975841031946284) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765570287955625000986) (lf 7231979435594699227144) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244331) (lf 855774093852000292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3424613) (lf 101166881488944) (lf 1597579)) (node (lf 1026915284114751620) (lf 8412490002516081475612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 7822338327135587500096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 7969903243938975268876) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479093893) (lf 94567328481320) (lf 8781623061066245931070) (lf 112710479093893)) (node (lf 3288719403) (lf 1026915279751708712) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 999881587628425238) (lf 958565) (lf 958565))) (node (node (lf 14295474323) (lf 1117002667811340360) (lf 14295474323) (lf 14295474323)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 7231844327605877866504) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 101165808025632) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 981884780365135896) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 8412580088802280210486) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 936823494653034504) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 972867686445547556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3391859) (lf 96764003139632) (lf 1155205)) (node (lf 26940786663461) (lf 10469457948) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 8486529200181396406336) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040878283) (lf 7453205264187376533526) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187975) (lf 126452897726504) (lf 118754235842630) (lf 1187975)) (node (lf 16040452267) (lf 475176) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 8191102050933888303130) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 14630871130) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 7822284272944942678060) (lf 136352328261814) (lf 136352328261814)) (node (lf 999917878962176150) (lf 6272640657369000624136) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326231) (lf 7674755349754201849888) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1035933474257109016) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 117659958689846) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 1071931485487693832) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 107764488405060) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 8412616103305648078876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 8486529204579442917448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958095) (lf 7453250300183650320406) (lf 1958095) (lf 1958095))) (node (node (lf 2214731789) (lf 981884783653765174) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1035937872303685672) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 7010393326728413020168) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 84669375234074) (lf 893021) (lf 893021))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9150503889449974857772) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691760790363645214744) (lf 7674611221371986198536) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244321) (lf 747687705076613156) (lf 3244321) (lf 3244321))) (node (node (lf 105563922088092) (lf 1026938369496236056) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111747289283) (lf 981890277923356730) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7010501415318493364236) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 936839987327451174) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 972878685991010346) (lf 548899)) (node (lf 1351717) (lf 10469310492) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1117010363385823290) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 1138712) (lf 7969876249829001691198) (lf 1400971)) (node (lf 90671650296583557193433100) (lf 126454307012636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 936831191234428950) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1117012562409111592) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230532) (lf 828747002958528520) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3350935) (lf 747685506053357600) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606860) (lf 819749693805658136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356260897) (lf 963870381587251254) (lf 35738356260897) (lf 35738356260897)) (node (lf 121510733373595) (lf 7969849198544423469064) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391789) (lf 855774096133701668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7231979457584931782704) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 7084369465202851627036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 8486421113790339317824) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 972854492306014220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7526974222789667537028) (lf 105562444922920) (lf 909834883848290372) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 864791188308672552) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 126458199326806) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 8191075029336124031002) (lf 8121147495) (lf 8121147495))) (node (node (lf 1745029) (lf 13691347020) (lf 1745029) (lf 1745029)) (node (lf 135802505322647) (lf 864785690750566444) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 720650714149552136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1116992771199516696) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 109963377180726) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853197) (lf 1071931485487415304) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 7010528451209908797478) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3252619) (lf 882809992917844030) (lf 1613957)) (node (lf 57727649128487) (lf 7379562406379015110684) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 8412634141893413404744) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973761226) (lf 6272631657866327261206) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302667) (lf 94567328596012) (lf 972888577166475338) (lf 1302667)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 909818392046288934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164312) (lf 7453277323980437848090) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 15301927012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834534455804051498) (lf 8486367059599694495788) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1108007568553951382) (lf 7231871349203642138632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 936836690403262496) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749213) (lf 1035937872303685656) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021443) (lf 8412697182392592056374) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610177982622) (lf 828744804203675660) (lf 122610177982622) (lf 122610177982622)) (node (lf 3342661) (lf 101166210678822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 122058139484230) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 8412634117704157593628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 8043735291414593568844) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 855785094336987158) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1026920777309929483) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 981896874993221672) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 5682272789415183171592) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 909811794104107034) (lf 2105565) (lf 2105565))) (node (node (lf 120407194837147) (lf 900805692213133336) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592311) (lf 8486457131592242069548) (lf 4362592311) (lf 4362592311)) (node (lf 136903762043081) (lf 7231916385199915925512) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227941) (lf 7453250307880231714852) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 1026940568519524376) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1116998268757737530) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7674755353052736733222) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 909820588183830570) (lf 1204357)) (node (lf 10773348921001831055364) (lf 6715389547731715719196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687948871) (lf 1117012562409111610) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 855760901994168332) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42334217805837) (lf 85771235426332) (lf 104460584534078) (lf 42334217805837)) (node (lf 95119232770189) (lf 94561892663336) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 119860995244116) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 1466515) (lf 918844284206678088) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578646) (lf 1035953265466703912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916741) (lf 7674539163777948139528) (lf 14295916741) (lf 14295916741)) (node (lf 3383707) (lf 792721502327144480) (lf 3383707) (lf 3383707))) (node (node (lf 10805813389) (lf 954857684640038936) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047604256) (lf 1035927976698921014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253867162) (lf 882780298453483528) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244337) (lf 936838887815823396) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 7969849220534656024624) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8412670166292385923136) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 828747003898052630) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 117656804573224) (lf 972885278631592004) (lf 253969)) (node (lf 7449468967) (lf 12214255656) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 125358956118106) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 7010501423015074758682) (lf 974935) (lf 974935))) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 963864884029112364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 828752500516749320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 117653516009496) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 112162400469046) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832738461) (lf 909801898499457032) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 828759099599880230) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3449251) (lf 972881985465417790) (lf 188423)) (node (lf 57727112224777) (lf 105563585773596) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211803272) (lf 116561655005256) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315693645) (lf 738672809240461334) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 11543830572) (lf 999917871512141912) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 909831586185822270) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775325369) (lf 972878684917268506) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619768329) (lf 15435874315) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834533905444192282) (lf 109962706092076) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48934106603545) (lf 8191102041038283653128) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 1071944679627227168) (lf 3293467) (lf 3293467))) (node (node (lf 10625473221738958618640) (lf 13690830872) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 126456051843126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7453340380972290916390) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 3441023) (lf 972888582535184458) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 116558702215196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248690353) (lf 972878684648833046) (lf 17248690353) (lf 17248690353))) (node (node (lf 5436219409) (lf 105562444922938) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 963886874261880872) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652350) (lf 6125057710773940551712) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8043492070650799079562) (lf 10469212184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 8412679162496524402732) (lf 4228341791) (lf 4228341791)) (node (lf 136354006221012) (lf 855785093397463048) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260711) (lf 7010555471708161441828) (lf 3260711) (lf 3260711))) (node (node (lf 3422904355) (lf 15435874328) (lf 3422904355) (lf 3422904355)) (node (lf 125907571875973) (lf 13422362682) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 7010528436916257636364) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 8781559997477323096102) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 1071947978162110502) (lf 286725)) (node (lf 15235063971) (lf 819740897712603164) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1026932871938015290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304034852) (lf 7453277316283856453644) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1138699) (lf 94567328481304) (lf 999913478834339920) (lf 1138699)) (node (lf 33538124898341) (lf 117658213859356) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 8412697194487219961932) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181573296) (lf 7969849206241004863510) (lf 17181573296) (lf 17181573296))) (node (node (lf 10805715081) (lf 1105978) (lf 10805715081) (lf 10805715081)) (node (lf 12416606373) (lf 1117009263874179112) (lf 12416606373) (lf 12416606373)) (node (lf 14698569875) (lf 7969669054559328321544) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 738678306798600224) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 109955994943512) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 126455380754476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909905947) (lf 972878683709308936) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522857) (lf 909828290805055524) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8781559999676346351658) (lf 1597575)) (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1117018059967332410) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 972854491232124940) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479126669) (lf 10469212171) (lf 8781560010671462629438) (lf 112710479126669)) (node (lf 95119165653132) (lf 963864884028997672) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989769868) (lf 136353669906516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1728691) (lf 936831192845123606) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 13422878792) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 7379517379178834346028) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679573217476) (lf 6493974564656153624584) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293449) (lf 936849888300892192) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 864791188308672536) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 7896071254737473241142) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869909) (lf 882780300735184904) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 8781559996377811468324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 3342703) (lf 909823886718713904) (lf 1122437)) (node (lf 1035927981061849222) (lf 918820090991296540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 125357211287616) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 6493974572352735019030) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647199) (lf 1138728) (lf 972891874627551302) (lf 647199)) (node (lf 16040468655) (lf 112155286781992) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 126459138850916) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 7010510430214329516058) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 1116987273641410604) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 8191093033839028895752) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 972865486348402720) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 981890277923356696) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 8191327221019652587528) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 855785095410728998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3219847) (lf 936856486981271620) (lf 1368199)) (node (lf 10920940892388331913224) (lf 7822320292945868685340) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1663051) (lf 125357748158536) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7969741119849947774998) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581133446) (lf 900819990360948790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 963880277192015912) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 6272523563778688778248) (lf 14027432081) (lf 14027432081)) (node (lf 136905708208312) (lf 7453367395972985421850) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269787) (lf 1035953267949748324) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 8043699245025388494892) (lf 4362575901) (lf 4362575901)) (node (lf 48933972287513) (lf 7010528434717234380808) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 7453232293481722200100) (lf 3522845) (lf 3522845))) (node (node (lf 106113677893777) (lf 1035944469373550616) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 918839882200645690) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 7453205258689818394636) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7453367402570055188518) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3539287) (lf 792726999885283370) (lf 548875)) (node (lf 12013887651) (lf 918820090991149084) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1035944469373550650) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 882806691430170636) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 614411) (lf 109960223064088) (lf 122058139566174) (lf 614411)) (node (lf 26941055082509) (lf 8486484144393913319452) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 126457528238156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 125353654517818) (lf 14027071633) (lf 14027071633)) (node (lf 12349489316) (lf 14630469672) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262711230546) (lf 6125012661583527231496) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3260675) (lf 7453232291282698944544) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477261) (lf 327704) (lf 33537319477261) (lf 33537319477261)) (node (lf 864796144030826654) (lf 864791188308705334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765561280206010400794) (lf 855758700689211400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260715) (lf 7453340379872779288612) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3457381) (lf 909828291610361904) (lf 1335443)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8043699256020504772672) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704486) (lf 8191264172823892541452) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552835717) (lf 100064618266664) (lf 936856480001867844) (lf 112711552835717)) (node (lf 3288719399) (lf 1035922479140667432) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 119861129461846) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 6125039693076896153626) (lf 958549) (lf 958549))) (node (node (lf 1745043) (lf 13690830855) (lf 1745043) (lf 1745043)) (node (lf 105015642841239) (lf 100067101294636) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 720650711867850760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7231979448788838760480) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 12214255640) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 972852292208869384) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 999889284209819684) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 7674755358550294872112) (lf 11074117765)) (node (lf 22542605918217) (lf 1026906483658801180) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 7896125307828606435400) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040878251) (lf 8191075027137100775446) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302673) (lf 126453166161960) (lf 122052770775110) (lf 1302673)) (node (lf 12819226791) (lf 125351036928040) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 999883787524096026) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 828755800259641370) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 1026940568519524363) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115739) (lf 8043645201829859950636) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571222) (lf 6494001586253917896712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424537) (lf 8191264183819008819232) (lf 3424537) (lf 3424537))) (node (node (lf 14966841503) (lf 1116998268757737496) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 5682272791614206427148) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178821) (lf 936849888703545382) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 111063023042630) (lf 40134926082057)) (node (lf 10994466657705893576714) (lf 9150485866255372320796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958063) (lf 828759098526138390) (lf 1958063) (lf 1958063))) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1117002666804314152) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 7453115184498247565320) (lf 5839167571) (lf 5839167571)) (node (lf 892989) (lf 7674755346455666966554) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 8043735273822407524396) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900403601495359512) (lf 8191120055436793167880) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277089) (lf 8781397866791225835556) (lf 3277089) (lf 3277089))) (node (node (lf 864779649745649808) (lf 1035945568885194776) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 12885426234) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7453223273088327909388) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 972868784883286054) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 101166479114282) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1026906483658653724) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834057990211) (lf 14630469690) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 972878683977744396) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 125353654517784) (lf 882809987549134910) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 136349911810076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849541) (lf 117661971955796) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 972859988790263830) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 12885426187) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161687) (lf 15301640232) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311307530437) (lf 7010456377123196321800) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 7453250305681208459296) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 94561892663320) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 35738356162593) (lf 981884780365168694) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066955) (lf 8191210127429340741640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 7453367401470543560740) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3408231) (lf 855780690921766960) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 7527091322972686172188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 9150503900445091135552) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 5903651740395191353366) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 109960223064104) (lf 7969930296323065118788) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 900819985864507432) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 136353804124246) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 720660609754202138) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702723204) (lf 1026932874287022156) (lf 116558702723204) (lf 116558702723204)) (node (lf 135801968320663) (lf 900814488306401324) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 6125057697579801018376) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 8781505950983259668512) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 105557411708952) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 9150485880549023481910) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853149) (lf 7674755336560062316552) (lf 14832853149) (lf 14832853149)) (node (lf 3162431) (lf 7453250308979743342630) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 104465953243198) (lf 13221798021)) (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8486421118188385828936) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973761194) (lf 7010501420816051503126) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433739) (lf 900814492534374444) (lf 999910174930747466) (lf 1433739)) (node (lf 35737416622125) (lf 954868679756480552) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252525584) (lf 91267317694502) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1693419988264583272) (lf 855785094605422618) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963857191810515078) (lf 15301640203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455804051482) (lf 9150449846254446313516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 747672309632122888) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8191327234213792120864) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 1117002666804314136) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 8486484158687564480566) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177917086) (lf 7453160222693544607756) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162439) (lf 1071957877524906022) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 12348883014) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 8486421093999130017820) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 116561923440716) (lf 14698520779) (lf 14698520779)) (node (lf 17248936145) (lf 101165136658454) (lf 17248936145) (lf 17248936145))) (node (node (lf 5435957257) (lf 1026920779927552054) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 13690830888) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 6051207670890045292552) (lf 14430150867) (lf 14430150867)) (node (lf 2097372) (lf 8781559990880253329434) (lf 2097372) (lf 2097372))) (node (node (lf 120407060603027) (lf 954848888546885656) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 9150539918246993887276) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 7453277314084833198088) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 7969759141945038684196) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1035947767908483096) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 918844280247222330) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430972003) (lf 7453232280287582666764) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211601) (lf 7969903258232626429990) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 7674755355251759988778) (lf 1335429)) (node (lf 11611185315) (lf 774704901707366428) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 15301640250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 7453367388276404027404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 774704907143184412) (lf 7674755366246876266558) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 8412697198885266473044) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 8191264178321450680342) (lf 2023635) (lf 2023635))) (node (node (lf 1728659) (lf 918844284475113544) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503480342) (lf 1117018059967332392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510599237829) (lf 8191047997842755108872) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 855785095008075808) (lf 3178761) (lf 3178761))) (node (node (lf 14832378013) (lf 981879282806915096) (lf 14832378013) (lf 14832378013)) (node (lf 1441187618913386528) (lf 1116992771199549494) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999920078253801626) (lf 7453367386077380771848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260721) (lf 972867685371658276) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 855780693203468336) (lf 2483134469)) (node (lf 100617059360931) (lf 8412535038512355262492) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 7010456384819777716246) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385041) (lf 119856096297000) (lf 936859778536783942) (lf 385041)) (node (lf 7449600047) (lf 1026920777309929512) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 126458467762266) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 7453223280784909303834) (lf 974903) (lf 974903))) (node (node (lf 47830836387863) (lf 14228217940) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 981879282807029804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 7010501413119470108680) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 8191237162221244547104) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 475160) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8412634131997808754742) (lf 1597507) (lf 1597507)) (node (lf 995415378645057692) (lf 8781559980984648679432) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3309887) (lf 7010555472807673069606) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3473785) (lf 999903583229689918) (lf 319495)) (node (lf 57727649128457) (lf 8412580074508629049372) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362699776136) (lf 8486457146985404858440) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315693613) (lf 828753600967917590) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 11543863340) (lf 1071975465952804952) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1035933474257109032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 5534653800828964536328) (lf 14027448525) (lf 14027448525)) (node (lf 141303956054201) (lf 999900282681540634) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233367) (lf 15436177510) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575931) (lf 8412616112101741101100) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882121) (lf 747672311913824264) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 6272640672762163413028) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808796184) (lf 1035940071326973976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 55531042021381) (lf 136351656640566) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7674701309857208188966) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 999910180299456586) (lf 900799099506311300)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8043744298613848326220) (lf 1679437) (lf 1679437)) (node (lf 17181819088) (lf 999900282413105174) (lf 17181819088) (lf 17181819088))) (node (node (lf 9731940489) (lf 109960491499578) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 981901273039798312) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 7010438362724686807048) (lf 14698602707) (lf 14698602707)) (node (lf 210014640521278) (lf 6272631663363885400096) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 981871590655615114) (lf 1116978477548142616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309039) (lf 119858310889516) (lf 4228309039) (lf 4228309039)) (node (lf 1117012018962530504) (lf 882806691161735176) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309863) (lf 7453277329477995986980) (lf 3309863) (lf 3309863))) (node (node (lf 6644129827) (lf 16643981336) (lf 6644129827) (lf 6644129827)) (node (lf 125908377247941) (lf 1026930672914726970) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162274341) (lf 7453250294686092181516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 7969930279830390702118) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p37400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a3e9c8550fa51f863e087e0a4ef1efc93ac8230eb91dde3bb80c8a4e71ce406451bf86a203248df816ca21b12cc06484d9221a1cda938d247073d49be08182f0a4db06140ed526ba442076a934c05b01d6027c0399267a43e1cba932c115028d09b61a8826ca31b019c8c65263858a0e32930c08d04d945d63559174a4bf0d9416c839ea4bb0d7c1b88398a4b706e40db917306ae496643d87af90da1eba92bd1e90ed94956421878ea4a7018c8bfc04722fd44e60319138a4a31ff43e08734a49f027c926c79110461cca925c103053e0bc2924c09102060a7c903524790b61f1a922c10d03e11c464118710a4870b0c12152418dae48fe379885910da21aa3c2c8490f0948f606780db23d91b6635584f10ad2169c36c47198e32201a8c6c2c3231948ee1d08388a2eb1acc36b481790da205a43fd1e90f191eb691987ad10f245d242dc85d10b51cfe39f80c8901b2034413887e900321b44005139821247b23c4c78922720b72902c1fb240a466a8b4c39922d21eb291cc1c7072148de31b90f8a46b477c1de523385ea0dec1ab51df8202477a38ac0ff0e29464e06780d5232548c61d1810703d148a69148390a45f017c39e877d0192199411e522d84de46f606491bd0f1548ae4328788a4530d141c6522787260e22912c1fb0c3e08f2911c8550ef548863b6921f90aa1c8a90ec06503960c948d8521b81fe01ea90cc39305c5485e0ae81daa42b017406491e70299484e43c87aca423043c0f8520f81c60e42906c1c1074607c28cbc78b23de0b7a03ec04700f91cb6433872ca1fb465c16f484b8d361bcc87e884aa41721dc37f52098d5645cc43bc6f321fa21da8d3c6030d36469c4145207809e02ca8fbc08d00be07ec8fb920584de480e3bc920190ce1e2a8f2d1e50ef547fe02f91f6a3c306a40c380c901421dde39b88650e551c56048804501651c4e3f080c90e2a1d02384c7770efe1c24389871f0fbe47828fec73b019147868f08074a3f721543ed51f98efe208c3ef45db8992176a8fbc1fb046d47d61e28539084947ce0388005028d47c604f82dd0e5a47be433879aa3db011c03d51eb812e130c07351e3a3c603228f4c8550e8d479e3a391e590aa1cea8f1c73d225a051a3d0c7130f4147860048420a3bf02440ce9192a3bb21943a151db80ba46ca8ecc05d007603cc0ae919580e203248ca871ea3af210c3ad51d58fae1da28e9c045222547461888388a35346a43bb51cf8362051a8e6c2cf067d472e0ce81e8a39321943bb51c780a645028e2c8670ead1f5e43287d6a387032439b870923831fd426951bf8eae46f64338738a377070416283a7071946968d2873ea37346543b4417f812605fa8dbc0cf05e146d60e083a3071946ce06487370e121da40ee51b1823205528d7c74910861df28d6c14700e246ae3a191a990ca1c7a8d3c8791095469611a91a38e261dfa8d0c77f01921c4c39f519f864a0e8c1c4519d88ae462a0c1c0930305466e0fd8234830704840c1519985ba465e0648799232b219439b5193809a02ca8c8c0d10721463e03382cf231b0804121518b80c602028c4c34b0dc5461e1a386e2a30b019c16782010489460e35986fd21de1b528c0c04b220d45fe083807aa1e7024c0c1438b8d6643ca1c4c38b01c20e228bec0e3071945ee1f987ab8b72149a38dc71b0f5545e6105820d0d51453e2de914ea2ef15dc37046d98a1e201c36c87198e3221828bac7c30735064e0b581928e3b215c38e887722e71acc37f471790b61c5c3e38398a2bb073c8ae838ca2e31b2438083470dc945be364870306921b923e4c7c9073545b638086e0a2d7081401a51698e3a1f0a8b3c7c30e3a21dc8b151658406013c11651638d7e1bfa8b0c39b063a457e3e187a390f21e8a8aec0e50bb1456e35586d8a2b316d437b515782820c72427c84f0d351d8e3b1880390ba200a3a8c7190ea1206640c88270f65205643c8814a2ab043417851538e2e1e9c18e480b90f2202a8a8c2ef05d2039a8a7c1e7014e06928a6c1410a79452e165827ca29316e41ff84a2a28f16d423b84a2a28b1afc1ba831aa287007401884069c4338841479044a283018c084807aa27f1bd40f681eb03820eda89ed13d1b8210cc6d7513da266371421b8daca2770b7c3bb913990ca1e6289bc0cf01a6175a3dbc8650f6d44d606980e303d544ce22484311b6501f6031810700f944c60048005000212c4218852f083e0524897c7dd225b210c3a4512b8386175a894c0d901be00d2893c6f3105a21744374205840a081c3545125820e448e0df81e8a2431334073511f823e14222a7c69d0d46153a88ec4c52237070c2e951198e061ba288bc6c50dcd4456083911380c601ea40dc865103507ce08c813683db07cc06781eca22303840f7510f89a61f5c886c8650fe9154e2a9869f0a9944160e181ea8bab025c1e391048ba3175407185d0a217070c884c4c50bad441e031810b08aa01f2882c491098611f2881c6f3073221ac43687c4a20308ac1118034a1ff16f437b50fd90f221a287dc20904f943e635586d70c0643de42c882b90da20aa87ac6f30f2e212443850f38dae43c637e90ef90ae43b643c8876a1d71aac35b85630db143a635586b90db113f627d84fd0069439e17a836d21cb0d7c1aa50e384120b2412550e18466098236ac6ab0da9) (ReplayFast.packedGroup 6 0x210c3c7874b84ea07e43a4c30d1ecd1d0e08a81b301ea0d4404682b10eb205cc0b6818522563fe43a1815d1e1e04048824743836603d402d8351011a0ac493287430e921d1c432884310aa1c7c3a5878f0f7609c416c928a8e97016c046874b10461e449608274a25717142e392148eb3016c04687590eb6215442187470f1e4994138815d04fe477c787423b8e1a017c15d823b25de0c547208e731a0a39b404581b304a603d41a881fb04ea1e343c5879110aa219c41187750e721e6c3ae80c9095a49d42c292031d3e44ac8f28e4ca40703d49015275811605cc002830d1cb20a0410c423b8576017c11d8d1b1daa3b447208253011a07ec0db928523363acc3bd88550f1a477c13f826e84770aec02f808b036608ec1a881fb04ea1e343c5879110aa219c41187470ef61ce43dc875d23364a2c97a875524ea49de6bb824f1eff0c347bf52758b0a06cc04582bb00be4c223aac1b3011605cc97e81151ce508ee0d982bb201639b46b5928504a603d478b91ad0202404c0b0819d220a08ec93b92f28e1b49d438687551f823edc6ac8ecb1bee0ac4046835101ea00e414182710f161e4443388230f361ccc04f8185030e3c3c980839303d94c0615882e0a5f703d402d82b12407171c0644755862a4bec720470da4ea480c93a8755011606cc3868fc11f6e35647328df705620d4402d80f500720a0c138878d0f161e4442a886710461d1c3dc873324ca4a2c04f815d072606140f68f0e8e1b06cc045805f05764c046bb900b1ce6381c1a881fb022a03ac01c82750f1a1e2c42a88670e1a1dec39c8017047a032420cc419208d4c0615d805f0366022c2c2930106a207ec13a878d0f16215443387470ef61ce43dc919b25164c2612982db072e34140648d31022a053495684ad223714a488d8dbaa60306cc7368d6b250a094c07a823b1e2d4bfe0fb828f043108ee15d81b301164ab411d90228b87170c06452ad8576171c2e292aca4eb3f7481c8ee32032364470d82af011607ec12980f5050648168cb826e8eab4c043aa92039d96346c76a8de11da2017c15d825301120a0c9024755a60249d404581b325fe06cc04582bb0eaa402c739835103f60454813c1730eff495413a4755857606cc045875507261dfc12980f525ee480c94291ad1e2e058493b823b8476070c98493048477017c25684cd0476407430f9026a613070c15d819f220a44d408785d9203e14a495684b120394c1e15d85d70ba212b429492aca4ef408455d85a309fe13e41a5857c8eff06cc0458d6b1a0a0d44945811524ee05ca3aac1b325e61d543bf825325ee480c9428f17038607b40f8819f01a64c123bfcd6b06a22e3a3aac2bb00be06cc045839725fa480c08a877f1ad637fc78b80f50072070c0f681f1030a043c0b7901f0eb21d5c3aa885510ce219439187390e5601d406484d101414c162eb85d9260713fc2d0477f8576017c0d9808b06a21dfa901c2bb00be022c7368dd706a2466c141920304e14bf615d81b30116094c16c8d6b1a0a0d4408a92fca6034c0476583151c814c0604581b325f64bfe7e08fb71cca37dc1588351022a0a0c97ec17304e2495692a875aa5f7022c15d83151ce634147368dd704a603d41a881fb0506465c13a52759db6416497792751f991efe41187bea5ef0aec02f81b325164bdc8cd52758576017c0d9808b202639e497a8351022a1dfe8cd817324ea1dfa97cc6f5076d4bde3bd88550f754bd681782531b054bce32d86a30b464bc65cb837117514bbe7e683151cf11fbe3e087eea5db138c25152eb90ca1d52974c08901de0a3c01f809e8e23005c388877ea5cf00c420651ed80c647b2972c1bf01cd4b8e100822ca37b46f413a52e180c6012403f52df820e07c296ec1bf03e14b6e07e84b301911cf639e80c8a5b3011488a521b808a018c90d52d78092445296ac18502d949fe0229140956b017c93f4ab395662ad2969c11125a3131407347778eee028a967ca3306ea290a966c06523d902160258084a36301948d852cb8fae1c7a964d1c50fb14b1e0c281e8a58b03243f38738a5871aac1c552c1800e01c295fc06f09b108ee11d80c8a57b0ad48cd52bb8fb21f9e43387e6a573016c064873710ca1c7c03a800725250bb617680e6a56f04340f551e7875a07a23edc0c923ce052239dc0c90e6e1cec43288550e3e1f6c0398009083d4ad622084d2a5674a3c03c52ad8366022c95652b1862a2392957c31523594ab608a831524294aae13a801102d94aa601c80a2a54f487c3c652a3a5460322952c777013d46968d280c8a5471cec90f80748e831d040645287a50e4a72950c5230af54a7e2918582a53b016c0ae8148a5370e4c1785289819e0354944529986da076a425d21f0ff10a16142884aa52f1cdc0645295886a1362949d1a1046d2136436884d0d352ace1b88ab2a5230dc45cc4b9586ea2e52947c72310aa1db40f1528d80b6093c01d8070a5170d441c0479da43e1e72944c49d01694a1e29485d0a50b05740798253055e46b28f9c05b007a111c03951e5872e0b8a8d6c05b0e96208c3bf82350022001c8d6474b80b61c9c3a591f28477479411d528386e22e5a3dec8430f7946e606491b903c54a0613f82f0a4ff04540d8808d06a20c540b6926524fb47a43ac527b90461e4291dc325247549e603281cd0a86)) (q (ReplayFast.packedGroup 6 0x1bca435c86b0de521a643486f290a721c4379485190de1bca34dc8530d351c3e428869a802f1c3c00b470b8e16005a383c707002d38be079805b1c5d490e1a881b3056e0e02918c05f2579473e08a805d239d481e0289288a2ef019c921514b838248c287dc6c522ed438e04a914a88fb025c23e40bb812202ea05bc091016d090e03382428497019c125424780ce091a122c06704890926033824884fb025413e478b812a43ea0aac06502a9056e032815a8107018c04140b5812202d2059c091016502e604880b882b301940ac415780ca055a03fc06300fd05f6049817c82f7024c0bd4181812606020c4c6c522d9032603390e2810302040c48fdd20724a2c7998ee30352406404580c88f131e2413740c9823203e40328155039a428c064873985023e3c1869058819307ec157805f04de1e2c43387390192078e25e909a8313020490381e303123b546bb8fc12016381c15d81fb01d60464817924f1e36061c3c88fa185123dfa171c16303b90626158928b03123b2c68d8de11da23acc1298089050607ec1378fa122750626158808b03120b8c6b58dff1e2e03d41298039072e061c8f8828f1eea0c348094e2fa4d601c2171c05f0366022c158806506a207ec08c827502aa1e2c0e688670e721e6c17180f50192094c07a8e2f05060b7a717ce2f097a38928cdc05f251a01c401c9051861a37ba171c2b11a62466c677418981160ac47db8d591e1e37dc1a880f5030e00e4141818883c7481c04081e31daa35dc7e0900b011606cc1a8805b057607ec13a878b10ce1ce41718f1b01e6032408c806502aa073482884bd208d0b8e03281bf02aa044c94341e3a40e02041718ed11f6e35ac04581b300be094c94581e31e2d466622592b28e6f17c401a41e3823201341cb82b100ca05540ac80cf03c6058c80990210e6e1e7e01d8797861a3dd20f1c39701ea078c07a82b10ede210c3cf91e48e6f03d40488543203a408c25e80c923321cdc13f8865016e1c7c03a8435085e407c24e901a8eaf21243cb42e3a40e020495580650eae017c0fd82e31a363acc08c81551db6073477981ad01ea023415892f310ce1e2c137828125f70c3475f52f38e72032425e8eeaa5ab464c18682a285c707ec02f808d056201940d9835104ea1e2c43387390f3604640aa81cd25aa03d412980c905c60e5c7a784bd1e850b8e15882e2a5ab07340d982b11a6236ec07c80c9097a36aa3abc08d056201946ac8ecb01ea06cc1a8811902aa033c0e68ff925e6219c3ab878b04ea1d6c00892d4a5e7016c39c80c925b712f47f552c18ed6076a955c081251706fc8d8528782021dfc0c281eaa4eb097c7fd5265820207aa927c065037e0552903d17f0101481612a9024a40715d436386e0a3df095477a519b81de0a0c0c38790a2ff0464032923d02a91e46046835104ea1e4441187330efe001404f513b856203e41cb82dca20f09bc3c5879110ce208c3cd873305ba027c1c992c6a04f0a0c1408dee8eff02340d983510efe05b23b5c08d0ede1dac42188670f1e1d5c9554fa1a3de1e2a0c4d24f04e102060c480811fba40e477190191d0a017c157808b036207ec3a38f3301f2486c70d8283030e09bc3c5879110ce208c39c87330192027c01b80412126441c84f84b121351d1e96c8e1b0e8e1dee96b8f8e8e8f0abc04581fb050609bc3c588670f3603bc12682de8103020476a8fc1201639cc04581b306a2045402f82bb03f60c5413a81ff0f1a1e2c3c8885510ce208c3a387b90eba0c5c0a6928b02da0e4c0eb85c5030a3c6c8288107038607a2040c2b124361c3402f877b1da239b46ff831501de33547ba804925ae3c5c1cb81871f42057c810807b8116018c03d80810216115c80f901b203a121c02084b123c13e860d9831724ae076a66ac0ef00be07dc126828f227608d23ddc79905bd1dee158808d03f61dec7208dd703660d44077828304ea1e343c8885510461dd4399875d0f7639340c3809f000a05b23ddc28303f64b5c72c824d007e08623bdc1fb011a0ac43a5877b1bc23acc0778283072e09bc3c588670f360b823bdc315036e07ec046805f05620d4413a878d0f162154433877b0f72466c945824d072e1d66780830d1e491d2e18a81fb011a017c15887231bc20a0c137878d10aa1dec8cd824d222a012475f4723820e0c540db81fb011a017c158806306a2045413a81ff0f1a1e2c3c8885510ce208c3a3877b0e721ee43ae814d233608f4945816d049a0e4c16d85c5030a01ec0f480c90092070c20e8fa08e1b0ac40318fb71d9639946fb808d03660d4408a828304e21e44411875d02da061c8bf8f0e862f06cc02f831524c906260c48fdd20723b8c80c8d91062e41622e1c1b101ea135e39188550eda077218bc0f503f6022c12982af240a0a041424313a5b612cc39b88650fea135a142c30d1f1d08ee13f91de83ff022c81341898e1a08ec7e08fb71ab23b2c73282b1011a0d4402d80f5036604543a192ef062e0c4c3ac817302da16142d587bb1e1e05740c481ff1ff20a143c688550e8e4a1a142c08d05621d2a0ffc115011a33542c385c304ea09c40ff82848f77061404682b102021d6c3dd91051ff11eee3c588670e724bea3adc08d012209d413881f904fe481c7b345c38f1a1e2c42a88670e8e1ce42e181488eb30d4404682b10eb6) (q (ReplayFast.packedGroup 6 0x1c48d591ce8ef712d426a472385a60e3a386c1f904de0e563c682e18eea086211dc7010dd1020604083110e1a017c11d82e120723b548058cdb1c0e0adc1a881b3011607ec13a878d0f1e480493d922323ae1ef4399823d07021aec3918f1b030e03b41ca81710efe1e4493985c7000a0a3433286fb014221ec2d488408e4740e40fd82b706a20c4413a878d244608d4929927725e90b8611d870d0e460b8480c90131bfe3c5c1cb8ed1030e1e5c3a5c2af049a03bc01f828f23c10b86391870d055e08ec0fd874b24021e6c3bd8ee31d6637841cb80ed05060b823bdc70d01020c440fd82af04761d2c3c69223046a0954126878f0f7a1c8c88d8f250ef6416288dd0a524860e5c3bec30d1e011dee1cb92428e9709bc8f882831bc11c8e38687230e9609341298f7525ae35aa3a5c0810e1a1c8c768823b1bfe1d2c188877b1ad61df48094cd58682055a3bec77d19aa1e5a88ac10f09d5335601c87790ee64bfa3bec2af062248923bdc77b25ae3dd23bdc0ef055e00fc0fb828f046a1de48e4872d0f32027c16e8185072644923a5d01906220ce4736874b1ad6094c18880ef055e06cc04581150e9635ac01c91f50823017c11a877d234644b4393873f029a01d4208901c8e970abc96b8cd51ee91c8e38682af0476020418881fb0e461d2c6f0828304de1e349118235049a094c75f92d71a351d2e0fd82af23e21e343c792230f7a08d412682530e961dec6c8474b84a609340fd924307260b6416d874b0eab350c18692f48e97449488a818500921e446f747238e1a07ec157823b01020c443918ee31bc23904141874b04de346c3c682530e8f488c918472383f60abc8f8878d0f1e48048f4922323ae1ef411a82530e461d1c6c8472384a6093404682af00be0d440d9924305b649cc25687231a0a1d5408a814d0b0a4ab488d4723a5ae1c8c72c51f184ea09bc1a882831c3508ee38680810622486c11d90391daa402c6bb82b706a207ec13a878d244608d489dc24f1efe40ba39cc15d239d08ee90d870d010208ec76890191ad6022c0d987391e2e0c444278e6d0232013480c80f504a60abc02f91f102c640848099279204644ec912c23523eb07dc3cb513b872e1df48d191c90ede1cfc3cc84b32276407c13f81e1020a061405951f18622213c7369019072e03d412982af23ea08d400381f71c5e01c47ba81850e4e47c43d0827f227547d6188884f1cda40641cb80f504a61df48d191c90ede1c9c3cc81db251a44ec0c28f7504fe47c239cc739202604040df834503e11ce619c819d25aa499211dc70d055e486c040831103f608ec8fa8d9104a648c43bc92010e7209ba8fac1fb055e0c448fa82531a62346c1cb8351248647de13a92010f7147d60fd82af062248c43bc877d24021dbc13a826f06a209fc1408d1b1d663afc07a8397109e06b472091f1030a07828f8c11923260c2c0ab830d06831b3c19d423b83f60abc18883411b22094c11d434186220d040df91e5833a49921a0c10103f60abc1a082531a3634141a881b3022a09d43bf81ff0f1a06148f4814d0b8a44146dd434183f60abc11dd2310ef2480411d826e86730ce435083408e8747e4210470d81020c447658fdd1f6e3f041a882b70e8637dc14180ef04e21e3c90087bd0f36490c1c983971e1e3f343868d59061a3d9c12c82de8e1b37dc0778fb705063b2c38692d7224a3d9c0c281f90f211d0e7658fdd03663edc15b83511f820204188921b1ab21d0c787839707021ee4900827503f23d9c1868fcc8e873b2c3a18e65037e06cc1a8819d02020adc0f4875b07261e3c3de8380862703f4189512b837644aa8edc1b523b5466602d91988f130ab43c44791856e1e428f0c08923e11dde0448776a3b3017c949513f857a48ba899c0ed23c121e60d8925a8e1301843844875835647623bfc2b70efd09b6046826c90e703dc95a487189661362436c2b123c921ae030922490cf12e48fa4865811249a242ec5bb227d21560d5929c909f06ac942484981124aa2423c2b523ed2116225913280eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c46058d5a18120b6c08b02d908d602f8234814702240514273811a09ca137c08d04dd05be045816e82e7022c0b9442180c2108204fc089013d11ae047846a883f018420f442580c21092211c061084505c604581708473017c11c423d80be08f211bc05f046d053602e814c829301740a4414b80ba052a0a3c05d028d11a604784688143022405040a581120292288c6af0a21145635785148a271abc289450f8d5e143a13ac08d04e911b6047846c8daf1aac36b46db8d561b6a286c6af0a1909c604682708c0f1ab430346018d5a1802301c6ad0c05210e42e884e9073217441c47a790ba1e9a3a7c85d0e9d20b642e882c908321b4435479590da1e523b0c86d0ec1204e42a88128eeb21543ba482790ca4a5a383c8650e0d1f9643288408f9b21943f247cb8f9a1f2a3dac7cd0f691e1e3e687868ecf1f343b347538f9a1d4a403c827100d1fce41387f28ecb209c3b2483b909220ea3f8c8490fe120be424882e906b21e441a47c18f82211a41fc7c1107d20963e088248ffb1f043fe47d58f821f52411c8231089208642188208edf210c3b7470b90ce1c2a3e8c8670fa11dce43387728de721d4379486f90e6) (ReplayFast.packedGroup 6 0x20420c82e100f60abc7688de103f60a0c04680f923de1e2420d81d7245e4bea20dced11bc20a0c186870c80f701ec3888dff2086057420d50438072061c12981a901f2387e26b80708e230abc0fd871100721c2a388c253243a375c0ae928520a101ee07c82af00be1c446ff8d6b1c3e106c0af9021008e01ea70fc711240a387a739c4870141387e3888dff249e0a3c3cb47119ce61c4401b904f2086387c8238255243a3a82827c71101f20abc8278cef0506061c91792f2a09f057c01b8e1f0082411c12a918b21aa115c85a504781f20a0c9324e1f9c3e07ec0d4808b01f20abc8898e31021638ac9548e248e2307ec157870b19de1c44716d21d1bad1c4615781fb0e161c4470fc2551c611c4615781fb0e16011c0af8e2d022a022c02f918b1c62115c70f87111c4939ce0fd81a901f20abc73982551c620a0c0c3826f0f1e1dbc0ee5043a43a3412813c10b222539ce18682a1204e2602386c2a113011c2e07c818705064892170c419055e0e5404082e11da2378475981fb050603bc3858d1b04a6465a385d2d722963afc0c2922e85c31064157805f072a02043aa8dff1e2e03bc1708d6b04a6106c1d181c1011606c49088dff00720e8c80f870b104e1c7c03a844d20491c2e0e084ad096607b4811819f2609106e90e8e6c85c303bc96b914b1eea06140fb828f049a00fc04f82e10e5d1066765870d1f6d0e56040921b072a3f0476a900b1aee446c78d8e730836413c89d8e7301e606a404590430e16022c08a8418a087041415a81fb00be00dc01e9043093a02dc13f826f108e1e34900921f24e601e4209904688330ad40fd805f00e21c7c8e488270e0e10648ff4e7382ba1c2e90e8e72883703cc0d4913b0116106c01d8f7e88370ad402f80710e3e209c2589046802f05248968016872b486c04083951f6e3b446b582af0116094c07a921d1cda06c408a911b1e2e1e5c0ae805f03ee4a3401d871f0e421c2c8ee91c9029208dc20d901ca20f0344067838c872b486c90c92bd07293e8e08281a3093e02d27cbc78d220e47a418891ce872b486c0408395253a3e8c1ca80f9243202048e9921d1f2e0574932828124ad3e5e90e804d020a4a14987827f016602dc0c2849d24ae4a1407c8f97007a170c0384f97861a3e5a914c03d00e13e8e0408fa301a2033c914531586220e42989c03308114c4607480cf01a20ab422680790efb1c7c3be8726a61f03e49324fa3a432486c7d192bd84a609546de52a7840a08b27d1d21b01020e547d1929d9a364874720815d250a4bea7d1c395243202048e9804d1f45495e1868e589f4748747d18ea102ba4a141868fa49f4748740d480f903f6017c156808d1f46057474e844d232e09fc05b847f238644962588e929f47487407c9285224a09fc0598185061a3e8c72c844d0b8601e21cac081072a446c75952278a5a077492b8148a4331c3476551d38e1a02048e980d1019e03fc0fd82ad07220c449188779240248628e9c70d0eaa474c07c92f303f64af290cc26f05024bca8dac4b11b55441e0d4878f0ede1d62192c311064a1eec682477d8f4248649844759a44e076a3aac70d072a09343ac8253049a494c3aa43958e1a07ec1ca80f50efa4a9c3be83950e1a020488380d101ea07ec8da929d1c254c360e0838ca61701c401c8e12a61307ec8e49301846a0c441c3520d9bde0c34709512581ea4992883c70d03f60e5404081c1220e1df49068e12a20f03d4156808d050600e4883477da24a1df479251f1a34647c23bed1250e1a1df41ca52ff83f609fc8cb477d81ea4994140877ca5fb487c03a52bd8502465a3bdc0f508961dea942c0f5055a0a0492d43958e1a07ec94283951bce0a0c0779196872b4af407e80ef19de38ac8c08e1f03f60ab496b90271bde09bc0218394a57b07ec95e929d19dd4bd66c192f3861a350a95ec107257a4b560249112a57b07ec8139196a56b12c47a147478e8e1e32959d0d50c364302956d0810c3641ba955c32507111c4630d83c10e2247fa954c61b09624762841c3c108411c8e84086190e46420a953cde7253b0a0c8cb5297839646c2949c7cb0de54a260e081e8a50b4a1490d8d30a50f138c34352858102486c6c183a3020249de0e081f0a4cb07ec8cbc2ad232e09ba8f8c4bd0e7d1eee91891af239d1c36040870d1e1e1eec8f892651f9949d604f800704dd499607c81a9055a486c6fb8283030e48bc7b3804924ca462c889810b1fea4874732805d02be3fdc22b8fe71fd6010424384b10eed499615680f9243637dc1418187245e3d9c02481a9011a487491e91131cca0344085805d1fea499404f800704de480493984b11fd5499608a81a90e5e1cc48f4876f028e076c1888393070d1eee3868f0f01021eec6ac8fcd243a4994732469b8e361a6a932d26505021d22935c105093a02da934c44d1ff5170e0ae85c2a4cb0ab407c815d0e92496e0fc803b04de4a9c03847bb8e1a3c3c0d4921b1bee061c7e682ad1e1e03e46fb8283245e3d9c024808d010248748898e65021601747fa8feb0f7612c4413524f854a2602917c03f03f2489604f924d04dd1c36892870d24a647c693a8d588e1b1c347e651e5821e07aa3ddc0ef0f751c366fb874905060ab401f870ca3c31bcc3e5839aa24b020488dc1c123c940e61e583c90d51336e0da88268f37)))) (q (q (ReplayFast.packedGroup 6 0xbc28cbc01b2225452e95a8f4ca27717943055123830e3c92890c1a90362393288dc2b503f6023402f91fd24464c02805c1c1074e0b1415a81fb070e0c448e787451ff70bc49008ab584fe09ba3c8c169056a01ec3c881090206043468d8d911a6233bc7f38351030e3fea3c8c16900f61e447718d1b156a4b347204ab5862a49fc6f08ab5056a07ec144826f0f1a488c91882511de92ad68e38ebe8f6f0eb476d479182d20ad403d87b70f223f9c885900b056a1c3455a91c71f1d2ad615a870d156a4b348e38e58a2170ad40fd81871a623ccc1a882750f1a47a418b92cd1c991e4615a81fb011a017c85a92531b220d440d98791156a09d413f8d050f1a1e3c900928b24461ef49398311047a387c3328dbf058e0bc285ac2b503f606149298d9106a209d43c6878f23d21ef418b8e1f22463412805cd911a620d447fdc76b03b91ede03d8169056a07ec046805f1ff6402c7f387b71b2233bc1a8809104ea1e3490091e924e60c5c2568d0500ca039c0e68dbb096613046db90518cf636fa3dbc2b503f649fc3db8e1aa0173fec0b482b503f6023402f900b1b2233bc1a881b3012209d43c6920123d249cc18b84ad1a0a413e03292e4a01705a415a81fb011a017c03192d91c360d440d982750f1a48048f49273062e12b46eb81bf1116039a7fec1b303623a127fdc07b1fd70b1c32c4fe7836606a479947b786a24b3413a8dd70f1a1cce8f4831684e7061402680b282d301ec7658fb7201635640b48df704e61ccc7fd8f0f0f6e0ae47fe81a901d600e426b8fe68f6f01ec765900b1ab205a46fb82731ff63c3c0d4873301d600e43db81111fea49a426b80728f6f01ec765900b1ab205a46fb82730e6603ac7fd8f0f209e0b1401c87b7209e06a439982c501d600e402d808b1fce3ff4178827f013e1cac41384bf1fd5413e1d08fcc9ff701ec8dd82729fcf01cc33d8ffb089a3fd23dbc7210e5a4a0404f4733830a061c787810d208509ce8058d5902d237dc07580391f6e3b2c03d8fdd056e0d4439982730e561c7c04f80a100e609fc23f842724d23fd43db81111e1e35dc1c982f10f73039427547b7a01635647db8fdd056e05a46fb80eb0e6600e476582730e3e01cc39580a1013e09fc9348ff5084e11fc0d9805b011601ec086875b01ca12b4178873d0f7a387a3adc10d09d51cce7658fdd03663edc1a882b7201635640b48df701d600e402d808b00f606140c38f0f021a1edc03984270eb61ee4178827f04e2480493d92730e6612b4424847f09a213ac7fa47b99d9637dc03d81871e1e0eb47e6475b821a3f7402d80e10eb6387c0f4475b9fba06cc1a882b701161ee43de91c524021cf413a875b002216140b947b7830e3c3c0868fdd03660d4415b80eb00b6022c38f92eb24561edc413827504e2004413f81730b0a1d6c1788e1f87260eb4921831125164bba3adc2c71ffa12d42608ff522163fe20b4d00b1ab23f340b4874904ba3fea0b4c07b0206402c6ac805b1d96022c7db875b1e1e06a407981691c3e00dc01d803d1ece3f9c924829f034602dc37b849d1fea49a433c80791ffa1c7c15c84b5104d387e07981a91c3d1ce62dc86f687ab09cc38f8071000a001c3bf427386a20adc975922b208e004413a416981e6040c02d808b030a49247b3804d03f200ec05980b500e209fc38f872124b64774915877305560adc139821b1fba05ac0b4870707aa0e340e58e6523a21ce21eac3a90dee16e42da84a115fe0f547f3475b833a1d6a823c351036605b23adc07b02063b2c7db900b0eb63f74821c3a725111d6e6ac92491ece00ec08182b706a21d6c3c6921f00e201dc07b8ff51f9a040c1d68ffb088e3f9c90381e8a0173b2c03d900b24a63c3c7e68df701da061c0848fb7208e3f741d082c505e2410c10a82a6a08f0adc3869043a38e3d9a817c2a705e1402e93f807a9f8319f437b4fa1858a073c9694f7fa4920a7c92580b7075243fa78dc137023a0c3a76ac5eb0cb5381e2b884f722f535de0d492c08f030f0420f40818cda039a03dc07b010240ba3bec7c10f01020603d808120251d5681c840a8e4700e40c38e2e8e2316b4379470b846e005421045c3866a0cbc3544419855e1864334439585a64482189c5e50cb50b868fc8422810301ec76d841903f60abc040828304de49ec077808d00be01ec3aa81a9030e1c2c39f841b0082360c832918120f612c4837408180f63b6c03d8e130eaa06a407c808d08320abc02f807b0102486c6c1825305c2058c0ae907d1cf2072c08c815524f20c4483f923123e241ba170c1a9072a094c07c8e7903960c4c068810520f6170c17043138396094c02680f903f60abc02f831320f64bfc05980b7030a1274832803d1c5e01c41c9871f239248c48ff83110e450c4e08c804d01f202348cb827f016602dc0c2847f062641fc388927920f91c4622584d700f10e561298395020a41ec98890808b8703e4157877c872b094c02680f9072a4c3c13f80b3016e061424e85c3245241921cac25301f241ec987827f016606142e182e180f210d4837407b81020e5403d8fc11daa402c70382b505c21c423c4c0ed0e421c94396876f0142076c2d491028e233c6c0c380ed1efe1c36144922e85c3402c0fd82b51c0e0e8c1708d7703da06147d0841b807203ac91242e18746070496f407b872a) (q (ReplayFast.packedGroup 6 0x4349444287a43a39b40d883a1058a040c925804d1eea07dc01d928d0f361c8439283110ee61dbc14383870382077478b4287830a0a1a170c037202600dc0b4821d00f60b841cac25720490b86768901903660aec9578e6d05c237fc01c80710e421cb41be809f04fe104c18883948827046494581551e2e0384067929b0e450df60c281871e2e04346bb42e1a0320aec76881b305c20df44c2898306da0e563cb81f7251a46a411a437d87260eb478b879f1c5d0b86081818524923dd40fb803b251a1c843b9804d050f02cc13f821884730b8411c428585fa0c3a139c2512049087601b807b227235aa063c705077100de0b4807b04e6087401b80c71bc2104c01c80710e3e3b6c0fd82b5245609bc13f82c5074246dc98440c7806e0b14063824f1d7e3b6c1d0924a818f00dc76d82c5056a0e849258ebf251a031c38f81a72611031e16282b5011a017c946871f104e4c247cb81cf1de500de063825721020e8401b81b1018e4aac7f540c7806e06a40d382c5018e0a146f3803900e21c7c8e4931524610a160638285006e069c16282b5074e0a1a063c0372376040c04881b50352031c0d382b522423d3c03283951f423d4c7a68f430c3e10d438491fe850b00dc0d881a9034e0b1415a83a126121c7c9468071007238b41d082c5249639648cf8f00806f0ad40fd8037050a095c1be908087ab061c0ed437d86fa033c1d0926286fb0e8416282f104fe38c420d818506fa061c7a8437d87424a22142c03706fa0a121d4c4b3104d0a16142930b0e4a1dbc7098e251e490df601b8285058a0ad41d381c1050f4c2438f930a850b07ec15a83d504de09fc16283a124760bc40679309070e1c7c18880710f7600e46eb4037858a46ec01b87250ede0a1c127828507260e847c38f2524da4922143c2b5006e1c7c0fd922b04de09fc392876f239248c418882871e4a040c02680b3030a1d621bcc0650396039a143c0370e3e0ad40fd922b04de09fc08182c507420bc201bc103058a4a3401b828507520e847c39249053e013c87f80b6806f4a3408182c500e201e401b82871efe3e1a143c103058a0ad40fd808d00be0e8492582f104fe09bc42392011f3649ca142c25724963e9210ec27302d20ad40fd807b050a3b8c10e828706f21c7c915837d04e90de66f08039082601c2143c273050a01ec0b4821d0826378415a81fb07aa09bc1448ee6843b3b8c10e8413035a3acc143871f251a1c1c75f4287856a07ec8e4922b24620de413a421d9dc60a1c759841304393b9e75f830d1db5087676d82b503f60874773871f0e4a4724915876f24624a6413a4ee7a51a4bea10ec103056a07ec0c292491d7e496c946827f0e4202cc3b980511dce3bd401d85fd04390a1e76d82870827095c77a428782063b8c15a92af1c8206746bb428584e605a403d8287020604342098e1b050a3cca852c2572149424e01c8441090e411e0398defa4ce0282142d059056a061c386828488273f9c15a81fb06a209d43c783d50ede093c4458def03ba3c02143c27302d20a1c12b84130366429220bc44b00e61ca43fe84d8882709cc0b4828704ae429403d816904e60a1c1278257082e0ad40fd835104ea1e3c3b7841311163e946f7c30d03ba3c92445c88b061a448c709488b9bde061c780441382d2017c15a808d03f60d4413a920124e612b43c691e9062e1e3c3de91d72446487c03d8273050e387c7f58065037e4a2c0f48311030a08f48238665000a222c03980e708260b1c8624feb849e39641868e789aef06fc8f34417a14a0ad40fd808d00be0d4413a878d0f1e48048f491d70f7a49cc18b8ea1082e424c8238171022635dc1c98fa51fd6492a6bbc3511aee490c2e383111e9e466e0e68154a12706149248fa4882f06740df924923ce3e1a143c27302d201ec20b828703663f9c8498e1b007201c438f91c9235a48c2849c1b31fce0ad48f891de850f01ec0b48273082e0ad40fd828707aa09d41a88e1b007201c438f872523921dbc918831125163ccc712c18703b90f5615a808d00be1e34900921f244649cc038807923fe00e42098e24850f01ec0b48273082e0f5482c83d5212604e416a8985050a0ad40fd925b251a0a1c38f91c9245648c48ff82750d820d4c18e9199a2be0e62849c39323f2424c8cc8e1b0e463cca8ccc2b503f60d4413a878d243e01c401c919b1c25424e1c982b507aa3ccc02691f1016e02cc0c281db1c5e47bc3b6803d0e06487c8498079093a109c84f929f233242821eac2b503f6023402f835107aa09d40c2878d2402492490f922324e64a3403c91ff1f37104c7cd51f987260eb482c92f7235b0c449454417856a07ec20b8e8506a20f5413a81850f1a487c94680711cb200e48fc4417856a3ff48d6831520b2045420b82848e0f06749244417856a46b418a81fb011a017c01d928d0e3e477441387070292105c84d51f9a492375a8f8c27f053e496c7c751ef809a02cc3c8c1a30ded09ce0b4807b0f2209cc89c8d1a9f2f13042598ef70cf63bba139c273019e0424162838d0742360a139d1ed04e6341491d8d8284e7360c16282b503f60e841398cef201634c40c38f9684e70e8416282b503f6402c69882731f2f3e5c55a427383620ad40fd808d00be09cc13f826f009a480493991b51b6e474e7d18fc09ff73fec9394ab5956a) (ReplayFast.packedGroup 6 0x1ccc84f8cdd214612cc39f88270e7a468c93d87f5104209d41a992bf246247fc18886c1063a05643d285290b96426c2c3861d10991cce0fd805f00fa1ccc25984bd217d1cce86984b1218514ee3a48fe703f6017c16a874303a201f42e0873303f60ad41a882750f1e1ef43c691e91e9a3934258811502c20c543bf81ff029a490c1b386bd09ea14ec1cf87cb101d1d267f382b503f6017c04687490232055418887b70f76427c85184b3104e1fd494a909a8f770ad40fd805f06a201f413a878d0f1e488c8eb87bd2462490c12b870d03ae05c42e390d68f6f3f9c93c87b700fa3ccc0b190a08f6f452c0b190d1096243023a4c1fb0e863f9c02f807d22961cce0ae87328e873ccc0ae8e848e67449474e470d9e9a12cc7a7441b864a0ad403d841b0f6e1c3408680e1038206fc0e18ee31c823bcc7cb87328e1b1c3476d4733856a07ec02f808d036e3fea386c10d03d206140ce830d1bc21c3475f441b80f60c943a1831700f60c9405f87430e66043415a81fb248a03840d381bf03861d240f68185033a386c940841a8e9307ec02f807d0e923a7c3cfc4c10f1319ec751474983f60ad41a882750f1a488c0468115062a07fc918912b0f751d0e15a81fb074e1d22399c07b064a02fc8dd879f0e6641640fd805f03661e22399c10d056a07ec02f808d0e6603840d381bf0386211c84f87432145222e93d8ab4908f0ad40fd805f06a201f413a878d23d2488c3cd8115062a05340ff92310b8a1eee12b90d68e67043415a81e9030a06743dd830d0e651eee08682b503f6017c1a881b300fa1dfc13a81150f1a488c3dd82c7108e4a2c188923104ae0bc413f841b1c61211e6eb870d24ad1eee15a81fb0f764a2c1889231047a093c332830d1f4d1eee74e84b51d451e7e15a81fb0e930eb43a490588f373a742598e9e8ed703840f840bf864a00dc03d876b017e34c46c18d1b0f3e0ad40d4879b1b22211c16283a11b7a0ad40fd808d2496350c12887bb23b2186482847bb8cf636fc25f8daa8f371e7c15a81a903f6017c1a8807d0f3609d4682878d24461eec423487f8b761bda3ddc1fb056a04643dd8065095a044404880e7039a36ec26090508f77038416381551b7e0c44332823c8f3f360c6db879f1b220ad43dd8103108d1eee0d487ba908f33bc0c3870d25e51eee1d082c5056a07ec02f808d236a3fea3cfc1a903f6017c8da807c8f3707ec15a835104ea1e3c3de8115062a1dfc0eb92428f13416483d906f096201f23b5c325056a07ec03d810d24a6346c3b58789056a07ec04681a7038206fc0e18d911a0a36ec1a88115062a44ac0ff478983d206140ce8cef0e1a4bd23b5c3a71b221d261a891f71c3d1d0e2598ffa8e67386c3868f8e864b00dc03d8ecb017e356402d83251e1e03cc0b1815d1f9a3fdc7328119243a49e47ee8ff925b63c3c0d4807d002207e40b48f67030a49244454325817e356403d832501ee03ac7fa87591bed0c961928fcc8827023415b807d0e8200543f0841e864b01ec08683ad04e637dc2098185064a49dc7ee4325856e1c343a44317858a4c32139c3ad03bf06740f64169811a0adc8df40bfa27201ea03ec08d056e0d448de403780f605a401b80e9017e077c768807d1ad603cc07b80eb1e2e407c6ff804d0ed6477c0ce8fa3053e0c940f78f75038206fc0fb90191cda0c5418b91af046901f60ef803700f601f478b80ed24fe37fa03ec1df006e030405f816900f64b646ff80f1203e09cc03e91c72302109c7ba901b203a40940fb861b07821d0c11b4273a5ae09cc7ba41df806e01ec0ef80f301ee03ac3998eb31dde37843acc04d033a3e8c19281ec8e6700dc0ef80eb01e602fc074816900f61ccc6f387591c36384c90e900b1bad1d660fd835104ea1e348f49223062e375c94583112462093c9064733806e077c07980e902d201ec3b587590e663c941d0921d1c9a47443dd476b849e095c7a891df053e3e923acc03703be03cc0b480bf00f61d64799835113051d660fd91df033a09fc137878d244648c4188928b08264bbc82c432587661bda0efc03702d201ec0ef8d1b24fe37840768eb3043b4b5c75f82891dd63bd430d8251108d077e01b80e902d201ec0ef8325227233bc0768d311b06487410e4325a4fe360c16283a12496350c19282511b790c961d0832507111d1e0e091ca8e67067482142e185c203b407d8e2a85c3379c0788f4c843b402c68241df806e01ec17081df227233bc0768d3083bf0b8410e8169006e02f405f807b24fe34c40fd8d9106a209d43c787bd0f1a488c3b5898303be08f492183931b7a094430c8d431b7e0b1c92541df86ea077a170c07b02d200dc1708715a4a6360a170c0bf01d244e41d692dd05c108760b4803701d201ec85a910b043a44e4677421d80f605a401b80e9216a1c546c180bf01d242d48858185259a087238ac04d22723644698835101f607646db89b71f461c1e1d786f688270eb40f6421d83f60874170c1fb1b2234141a8831710fe09d2143c74704e90876709871504fe09bc3c690590e6639e201bc16900f600dc10e82e1050e404a1cac2c5021a0e9c1784287872a0e84162836b1da2336416a921d1cda06c408a82871bfe00e4038879b0e3e1c8418892eb0e5a104c04f80a102da05bc1b086610f120e1c0e08f1688270e840c281871e2e))) (q (ReplayFast.packedGroup 6 0x338a780c32f02a93bde0b0814a9deb071c0bd4ef38d761bf2778c1c101cd3bbe08681c301cd3bae160829b1dcf080c13e4ee3806239b427e8136926f18f486f90030c3e4332494c3650735247603285528d27015c3aa431f863e24741ed8936863f0f741eb892884e709cc20f431986321a4c18f4edb8072120c0504ed18b1211a275fc283013e49349304eb3a3ae1cc40504ea3836204540b64ea1858a0bc274fc2c5071d3a7642584d49d27025416580e69d130b3c12147db80ba1f6a742c1b102da49f40a44e7980ae00d20fcc1f905124982736c5ed1ccb1b343544e59855a07e4140826e9c9b12fc30b84209c87040c05b4e418772067c37b4e3186f643a487786fe9c5f0b141c84e2da1da1bea715ca4906ce2fa270fc5df0c0520d641a88289c37177c8d34e138e061bda6ffc7010dc537de35986d89bcf13fc2ce4de1823605ea6ebc2eb077936fe29386a30c1536f627c917a99b313e4293440f86be3362202c4050042103a6dbc7010ded36ae02884991aef0f1c2034d598dc21a743064d438d4a1842698c80710dd3376400882b0c021a542864cd986e20d6255ac2270c192616367855493071b3c19e488b87fe1842435c5c10b39211e2f28654901f16d423b859a8f7f1d9443747bd8bce182a3ddc3f90c151ede2f480348f3f201c430915a8f37200c28747978d66456a3c7c7d10fed1e2638286f68eff17a42f380348eb713e42cd42ed85ce0bb22e6c5a70b991d26923839a8e8f216c874474385d61a1a399d23f0da91c562bb916c8e1b216c8ad461d85ea0dec1ae45cd89e2163a29dc05f0fbe47ec8d191fd001a08da268c0910202039a256c5bd229e039c04881a4883716d42d0441180a202d21c0c41103620e02208c4111c7e06e47724411836e06cc0dd8e42870306d40d98e8886fb1cb43ec435388424b2c03a43258386043c9684317807a03d412f844700e90b862f58654850f0ac41cb873f0f7e0e0213ac03d085e1084139d2cb00e5087602280b483ff173427f859a83bf0714090817a8253015c116803302661032093c12702f502fe0e28154817b046c0de819902f501f60788041090e028a03dc17b02fe04a42cd406b8e5a480493a403780f600dc0358fb7227235ac03e8f1702c6057480990211cda02fc08c92792046487480c82bb01e63b440d4808b203a12f405e92b90c36409205ec43b204901f680991391ad60eb405e807d017f093c3cb40bd81d6077c6ff407da27235ac76880bf1bfe00e405e8e6d243a4a2c1be901906220aec1868f7503ee08d403e8779234612b43968727014201d423f842709a21d6c80f40bda27235ac76880bf1bfe00e41d6810d011606c408a91f5017a49dc80c40bd857602f205fc3ad021a022c8ef819d0e8e0a7c6bb90191eea39b47fe82bb03ee00ec08a80bd862a104203ec08b00be0aec0d991a480d700dc03d832500fa03a405e806b01e603dc07580bf1e9a07fc6f340bf817e08743ac8e12843b08741398de0843b0eb415a81fb04e608746eb921d2516386c1888351050d087608a81f103da07040c2877f1c3502fe715827320f502f605e807d00f602fc89c8d3101da33bc0ffc04d23a502fe05e807d00f60b8405f927f01f636da05ec715064a02f468d92d9043a378205ec07b075a01f407492dd00fa02f4074832500f60eb49298d05062e04540fd8d9103fe1dfc0e192c6847b116404141ff856a07ec6c88dbb06a20c5413a81ff0f1a47a42e2814c817f34c493f82e080fb0c9415a81fb00be023401b807b017e106c03e8eb302c6057476d8ef11c82046490e92791dc63bcc0d6823d1dde3bac25e873f234649ec13a837b056a21ac33d8ef6847b3b6c0ae8e41243a3b8c0d681631de2046493c8ef3056a07ec02f808d09661cfc41391a324f61fd413a92bf06f648c203ec41b017e0c9415a81fb00be023401b807b06a601f429d861d023248740e5815520fe3c9418881af20de12f439f91a3255a08f230ec2b503f60234890861d02ba3a7c75082570f3e476430c87888c3b448415a81fb011a3d3c7a882570cf63d4c260861923b114ee39981cf058a448429d815d1cf20e8475082570e1a446a29dc1cf0c39078e0e785d880fb01ec01b8325017e106c1a982b500be02347f3853b00fa428c0f1873f234642948ff909b0c3e19ec853407d86a63f9c0fd805f00fa19ec3a184c1097a43123a1d0c3097e436229dc41b1fce01ec01b8325017e0d4c0fd805f0a7607343a1807d0e921e3a39bc5f30e6d1e3e0fd82b506a209d43c691e91c9a045418a814d03fe14a42c285d08a770ad40fd853b0232055493c83110f1e058c850835104ea1e3491192b304791e3e7f381fb00be3ccc7a1807d097e19ec7a9453b9fce07ec02f874300fa14ec3a4c15d0e1b3a4c25f87888a7707ec15a83511c9a04540ff8585260d0d4e15a81fb00be02341a982c50a76033c0d381cb039e1c340ae8e790f361d22386c2c5011a1c3479287498e7e0e84445453b86a60ad402f808d0a761d2490e907f1e4a41ec0d784b3104e41bc3fa843510e11d2616282b500be0234890861d02ba3a7473c879b1d3e0e84413911b0fea01bc438453b86a614ec399c119243a49e4792816320f914ee1a982c50c3a057429d8e788c3b0b14792853b87420e321a9c2b503f6017c0468fe70e9214ec09c8119039a) (q (ReplayFast.packedGroup 6 0x18c6e28dad1b4210b449351f981be03348ac84eaa3eb037c06d85d90a8203340f88f49869637fa47cc8f91e92472636f90878a421bda7a4c8f9115e037c066908709d63a6638087389b87057479548f9915e15ec3638dff115e224c03180df019a009400c86df11f23a646e184eb1d5b43fc09b4e999d3205748e48f5b1e9210ec45b4e9980ca3ab474c843b124d23e606d80cd23f122be449857511f20d2c1a380db01be176478980dd071e23bc8fa88af118547d603280631a120c546cb48af9e2601944578ff984ae3ab247cc89301b6037c2ba85d91e2647d48fb88f9118608cc47748f981b6037c2ec806511f23fe44a348af81b603340ae834b03e247241a388ae9e27036c066806700ca018c6ae8e6902ba3f4c78991f9869607c28fbc6c51bfd47d606e80db00ce019419c86c91c7a0e328f8c37522c647be1cc91e78f9622028e9c24d1af5474679d84471ea93a9e74a843b1d4d472e11988989a4f348c12a8d269e13095c12f8f08a393019c0318f131a66095c7ad51bf85360bc28dec5b70ded22be44288bd028222ba8dac253049e3dea8d6c06700ca0bf419f51a980ce469e2f18630a34b018c6c082532059468e39287dd086a107c0048072a33f1944329862aa33b0abc29d5197855e4762384c709046d45ee35186a7042545861e0842b083d455e26992fd0ff1446e022911aa2a7012c8ce514b9e3a094c78a512b878e11f275fc2b301de47f2398d179048505b61a882830e6205b400280111d7d1cc63ae91d724f61cc41368007013d05ce2c481729d7f0ab475f414d836204540a6512580ba06e439f512380aa1024206852308c544860cd8de083ff16d423781fea23703fc03f479384de1e4c3e086688e8f1d1c334510b8e921b6a86cc8030f8d435e03382450056039a869c85910561802868c4f7218b1b3c35450c3808e462a85fc57722f542d634a850ea14f11dc25450a58bc6182a6bbc60d0c16015c6bb50a38bca09dc32b50a18d9e152a84fc0b10549426e1f583fd006941fe00e92e6a0fb197c1b2821705b20a6283dc05101753b5604b80951da941be6a88fc920b310bc7e5426190661e1c130505184663f52821c8bb051940963628e3c9cdf39bc7de831520510a36146890aa047405c70c8283206540863ff880b0a79404e04b80950d3a196a805c5af2025237e30686a5061d0a3614688df12c93eee10b860691bf12b438188df0dc61b1c4a248f38aea3e5a391c1a90e45237e29488f3095a036406b80d511be174c1c88fbb06f6417a7fcc1411cfd3eee2e2894c9ebf035c760c02b0485237e2948703095a237c3714e3d8e061b8a46fc0d901aa025c049869f0bb2168a387c1eb07710a364798f8f095a237c3878ec11d7222a44a686ab01ae024404a802b012616ac0b582f506c23b3c6ee8e3d051a1bcc3da8357062a090c7624ec18e1e402a4acd0ed0df91c3e099893f11e60bd435c86ab112a15a476085a50b7a16dc49a894d09e2025c04a83130cb625642ee83dd0e1e201c2864ec1927e225447986b91f4e1b644a64ebd8b7a129a49cc66112713aee33186fc9cab19ac3404e399082373e42c86da895b12b445d88de9a4b1bcc3da923292cf025c04a865d0626238245fc091012a3fe245dc091012a0bac15244ad895a242a450c6cb0aa12276804828f1bf91d1e411873e895b0d2c4b28f8f0122025404984ad0f12259c3a3889d20163ae42dc88bf117605ac04e8dda8e8f0c3445080d70056090c13f80951ebe1d1c7b882551ef11d1e04980951d76035c015824307423ccc3a348a181ae00ac121827f012a373c6ef88a11a9a09747dd48a181ae024404a824f204233ec67383a11e66359c6928315030e22826efc0cb232d373e04a80931d860944769438b8d560dec1c549679f1e0d2c4b2802b04fe025c048801b012a39541d083130cb208b43358dcf06a2377c467c967119618dc46749678c7e19144b34ddf9c3a0a247ca4dcf84fe00ac00d822d01ae090c04880931b9e22c447b8645042e3b026e7cdcf051238e475e4dcf9b9e376418a8dde9cab1e2437a834b12ca12b406b80d51caa37aa386c70d10a14086127824d1ac5407e14482811c09395606a80cb03d51d1e72a874711413e9e06c80d5012e024c7d385d90b3d3bfe6f682831ef937ae1c883ba8e8f024404a8deb030e3bfa256c0d701b2035401180930e8e24d42de84ad07621bda80ec85110b61e5a3a3d01d0cc20d843558133127e225447985690e8e214280ec5ad026624fa49cc097012a197c49c4e559ee6395418a8f5ea03713c42874eb9812e024c2d98eb8a0331b0c8ab501389de1574287500b8052006c09b4eb989f2168271cceb9062a38e27fec03900e13fee429882f0c013fe611382a69f0f0c747f386d690ef21dc37e4939862624e276bcf871dad3fae35c8fea9fef1ebc3d24ff5a2a621f27f5c31d22b63f9e38d88629f4f025c04993029f4b00e4039926710913e861af86b905ea0db48b04f9b8e32143a7cbc6c70dc93e3e01480d502a91e6e3cd88509a6334c428647338d561cca7c3ce0d030e3c7a7bfc2c9041209127bac44704ba17f45754f6785863d327a9c051016d3d465818af107b22b927a7c20f04221aa27a6c20104893d0e25b83c5084a4aec2364f33821a0eb41784f17811e12e44134f0f84be3f52671c0ef01f2) (ReplayFast.packedGroup 6 0x10e478850758b82247403280631a0e14e44a14f9f8b82247403280631b5e340c29689429e77018c89e8dc89e2310d421d90da9c5b0ad48ff4937861a3e7a495c71d22e922460318d811b0e10c46c246df9b6610ac6d34621849a465a2e9c523004914d62d3901a8a2348642e9853512b60c7c4b0863d0a22109c03380631e76357c6d3861f0852160c6e68dc50a4218ca29ac5d30a22486418f8961084e019c031862f1e76160c2c08521240e369c21486331b8914462e98511086a10ec21c853520ea256a29ac0670a6a400a288c511063e2584031862112b618f49028dc88c43037c06d908f128617647884535863e2584310861f0daa38b442b45118ba60c7c4b08063127a159436f85111b4610b46e4451180ce0c7c4b0893d0aca018c36f8d5b00ca341c6e385d3084e009c00c83d3080e224489e86db10b2215c40090ed0a2213b4348853512861544367920d0dfd224623f8063092236e403380631ab63724448861b12b51b7e18f8961127a15942e9842700ce009c00c843508761b7c203907521b6256c24d8633126d1b7e21d842f2179174e18f896100c624ac2e9893d0aca1b7c6d790b12453111c86645d3a432174a452c371120d174e2e988930a42018c83387891a5e24540eb81331149481e31e864312b63fe44aa45d380c6174c9028dae8ba724ac21380df01b6033490290cb2162110486384eb0b72149c27b85d28e97036c06681eb03e206140ce83930e96389a79dc427253d24ae18f8961084e3cec49e8565253e0c7c4b090cd125618f44ad4f3b863e258479d852307fe255432190cd240b0c7c9024f3b884e037c0668027003213ac20385231fda481c2af89431e761b3c3658f44a40f109c06f80cd09d6009c00c84070a463fb40318daf20e647d618692071f393fb60338fef23ea3fb27cecf9f08963e72912d225089611348665225a18e113c8645219912601bc461520d862a23ba903c24f11854816449856b12c125ae3ee91fb225a47f40058148919b198c03386170c5e25ac32488cca3f310b46d04da99b9a10b46d451d38bc618328e5c5b9004946a6351869d0aa13ab68e98d5e804b009400c8eaca267022c89950cf8bbe1802847c6cb1e7541d621380df019a10bc21c90bd21b64374275847f0922224486a492b81be036c86585d90d9624aa833c78920cd22461e284b701be036c30a85d90bae14a42c28891084918ce33b86f68c5f18cc34e862ea0cf036c06681f09d5f06ac7575021885e419a7fcc6cb23513fc63318fbb8d661bea789c4770ca9350629485d891d716642eb48b7816212aa2e9c4f90ba51b7e21386de91234aec234488f86e245ca372c3c508d11b7e18f85828d8716cc37b435391f2360218fc8910dca0c7c44983530aea15cc49380db019a07c445b86df0d86230a36fc0631b0210cc6c546c3804a006409b8063004e1b7c18686c31b6610a46d390ff080d1b0e0338063086635041288d5686a73c4c44786e50aae0c7c267806311d6249c2bb845f127a0f4c4a186c309de40842884007802a001c1a94f13912623ac0a0894291d746b4477488f81b60c7c06f85d9111d22de032844d086a3a6c0ae8f4a913301bc32084151b6522461a588b70e061b8c36288eb113241d403388911fa5393e1f18db18fa21c8267ec65f1f7523e621a844120c522de381834b0dc61b1447590751e26256c448c61b211d0d2636483491c79223e031888f219e11346d8488f886a10cc6e548858d8e3d22372c88f063e133c031888519fa224437280671ff24002448c6e500c633f46e3488f8dca0c7c67e80631b8e10d4865488989de1432442c463116d1b9603391ad110a1c0c1a586e51f2e23e467e86c51122222478891cb0a5e3fc2442c885063e112c267806323f2393c0b08463111d46b636483472359393e06d80cd03e2019467e8e4ea3f3058c4494885863e133c0328063110a340c2188463124d221644980db019a07c418f84cf00c6057c69988eb08c6221213ac3c104e947d603380630862112c6ab508b924e15644a14ea7849a093c6bc42df8f3a0b7a442c8931eae3cec753431f910a23ac18f892b81be036c03285d91256175a7abc893128615844934f3b80ca3aa627b85509d4f24f42b3892691d7037c06d86c70bb12216475834b063e3cec0328ea91d4e3c4406d80cd03e23d5c0ae8067200222147fcc25721b93cee18f8ea71e76422c7fc51d18fa20f827fccf1100ca019c73480db019a07c472781631ff1472e03380651cd23fe67fc8884a117019c0328f3b1cd20c7c475834903123d16477895b0466230a444c8852396222279dcea70a5e0c7c7888161110a019c7f88257219d3c4603280631b8e34242978db09d4f019418f8553128523ae18f8cfd00ca154c033908b20ea39fc7e9852f22da1b14364894711d608cc45e4cfd81be036c03285d90bae1b1c495c4ff0aa123e606f80db019a019447c8cfd02c2058c73f892b1c9133f647c80df01b60334032908b1cfa0574794892b83e21c0c7cb85d891f3037c06d80cd00c623e40f887031f2e17646c448f99256019403188af9b0e057c67e431f912622bc18f88f89257018c694431f81be036c2eb85d90ae615048fa8dff0dbe47e48ac8067004e006420392051d4e3d547a28f3b1e22474430d8921125646a418f4ea780ca05747538926a40b))))) (q (q (q (ReplayFast.packedGroup 6 0x22da977c5a70b5a3212973c09d032d48de2d688528f6f177c35a92368803184c30684010f6d4afe33192bea5cb1b3419f52df8af61b8296ec6c722d94b6e3e3874f02c94446086911105e134c63578d30813302640cb475390121d4c0b252d98aca43a2963c4e30cfd4a1635a9284a583013c05d52bf85aa1a0a95ec7010cfd4ae62ad8cb2a56b044417852b3a1ea0a5a3f9c09d10de1fcc24752afa55e29f42d88c76a55f16b42d78a72a55b013c05a4a83950616c463e4c2d985a16c452c52ab86ea0e6a954c2d505454a7608280b4a53743dc36d529999ba373a94ac1671bcd4a3626184cb0d094a1631b86d6a5031974713527f8d9618aa93ec45b0096118a93bd1270c0549d6324863d163949c60eb89fa825b025c27e8527078e04b401a526d8d7a1714905492d804a24b2934c375240949960e3838ca1e700bc87944e589ca039a930c5010069496e938915aa4af1afc1ba86fca49f1b2c2a5524d8d8e152a2e6c8190b9920c64038830a4870f3c1e3860aa47f0844101860ca3f347e443e523b8d461a742a5523187ea4292917c8590dad48a62f19228a457093431152298d8a18aa788c5030d5121167888844a44f171465a52258c8624aa90cc71d22b5481e02b84aaa40b1d2487451ff89c60fd422f51f990b645d28fac1bd01cd3a961758ea4a397210442c9174938b271420a89cca34b1acc87c51a390b21b52490c0251241467692c86fca2af03dc8ab416d856205b2718c6bf1c61452e0d7922682d306cc0b44fa981ee3ea2713c6371c4d407e07b91a29e133c248a54effa03e3bfa75fc0891d7d414631f905085c703cc1714fff899e3ffa0c9c363032522f601f88bc99e310ec678508fa11e47fa0b9c1b502e5429e2da90a69ce703c4739519783861762742c1151d09424e078909284db0adc136487181f621c2436c0f910d9219e030886690cb00e443248eb839223aa89ec1c9128d22de2de88b69baf1c146eb50d3837e055a671c0f519c543061ba9162817f048405f484981d621224b3c66112cd3e8e0268fa28f170b243c540078c3e001a85cc4cd059a039a859c71921d5422e10082428df71af437d50758ae2149a833c63b042e197c70f50638586092239dc73b0006003c139504b8402091a824c5e50c191c26353833e8173041405c4007800e1c22715c4cd039e175a63ace2b06be0d8c52c497f98ea19845b7497592ee25d42b2897e93c327842d589769fff10d43a54fef8d9a178c3154f119e2244f2422cf111b8a21146e44f119e2248927f6c3dd07b62b8a7d4c44b09b1087607f821c9f3f011c0f94f9d840608b27abc4f90b393d1e0e48de0832716ac0c94f3b8bde00d2752c7050d09010e021843f0bfa0f8a475c4c911d53a5e2f884750ca93a5602880b28f1f10f424380f109620f043c7910f22c11e3e21e8487008203c42ae83e10f1e134a3bbc55d0ac6329a09fc3c10962121c020807d0eee1cbc09f91fb083d39de32e86009c4f1ad42ef90d30dad36e649e8da98ab6250a3bac65d21f1086e3978775043535e6276850c9aeb169c278850c9aab1bec877915a8c4307dc31047178e2e1b6a680c66b0c5d251e2cc817c927710bc85c48cd90021432284c5090d5122460dc853902911d2e4488441088e4322288c5b5094d0166396809e804f12140504025884e037c066851100b2009c90c8d7909d600940318db300ce355c49d86771b6a1864033862f12b5009621380df019a13ac033806500c612f46dc8d551a02369c3a581b90a72186c6968e271aea19f433d80250c5e36a44a385731199389e30d8255055e03e429d8425001e00548cb4db9884e037c06684eb00ce018c2168d5f1b7219dc49d4db980ce018c3178da90c3e256a6bcc0272432018c6dc8d791b3936e66788da7085237126bccdad087e36ca683c6cb0c6133c621991f89277421c0124937862a213a45ec28f01452246857844d21651d2e3a590668ba707dc11a4027884e009c00c8891080e01642e987010b05224629180589107220c6c0844520c5220e21c842b1afd21d635b915a80b30164213887501be033427586f5239521d602c8511112221d47cf91f51fd921d62e0891d084e018c43a908b087210c4295842b127614946d048758b822474033806520ea10d47ff8ea5061a14e47d4824f11791d2e06d80cd033e07aa02cc511240e01643a58f3b00c648123a5c8910b8224740328f111fda1d2c2258e95209214b46bc474b9fda0194863904b1d2e12cc12982af061a3e743a58f47110621d202cc511240e33c468385c1123a48a4033806500b210ec82990031b723aaa02cc5c1123a48a421380df019a13ac033806500b2412c74b8fef23fe03d40dc8253055e124424e90c11c4e023c25c90fd051e24da683ccf1240e14442e0891d00ce019468390731cfa3f448188db98a7235e612988bc9a0f14442e0891d00ce019421c8e771f96469429688bc99e3481c28885c1123a109c7ab842701be0334275806700ca018c02c8d791b5e341c6ad84bd03723724216861b04aa368c248849d1b7233c443380ef2339110e21b84431b3948a62138f56912322449148439210b10d48425229a0e648362259070a40f018c7e08f3b244a481689e8db29e77018c788913d1e7610c46e251ffa3fe42c422790b2a3ff1114914508f885e10ec21c90bc9e23) (ReplayFast.packedGroup 6 0x183404b8d77078e11dc49091009be337c48068e0905123e026f8cdf105020a3c7004df19be20a0c7bb544784d2103aa22c37506e22c8aa21c37106ad43169f790c4924713142ec4921924200946ba8922a883032c06b82f0a87f05dc8fc50c589fe4312a11c0e5284550f616082c70cad50ee7758656a8730b0413e54378096462aa1ac30d211950ce2c19431869a4172a17c0cf26bd50b60e28156a85740a4706828f1f094d069a08565285331a431f8ae8a84f16f42dd9420a36f03848db5421a8424122750d1071d41508e06982f0a83704cca0d4e73808239caa0dc7050dee506c1139422a84b0c341de54238b7a5084a0d50a18bae4282a10c5e51aee502aa0dc70528361bdaa0fc3c7006950765fe85651819506e2de860d0c26179c02a8406a8332c041198ca4801705240058826a82f0bac1545415879a11f2a09c33f0676072c0ab4501a80a3c44280541186ca4cea2c3c7af109a161c1ab540f859e09124ebc9d70b41213e7ac8dc920a63aac427900291af235c89d540d86be0dc41cd540b8bca211c32d820327f1502617e8cd4a80f0d7c919540585fa4312a01c36124653f867f0903d1b2a3cd44278e8699ab335419c54018bce00cc23a91b4a7f7160c2a953e9885a36ba9f2c1750b394f8e36693ef0d514f2611391d29b574f249f248d791ae09fc8248609044604cc6d591b4a7970dc45c84ab3a7d22aca8dad3f9108d446e9e58d3d236a3d8a092c33f024a1aa246bc05122364f8c93588d7020602dc1ff858327f54ffe219844d1b013c463678f1091af235c0998daa91af4f8c935868300a2024446b93f7044618249fc53fd825644029fdc84516b94fe632d866f04f94fde30685e70bd24fd60958034a7e70bfc1808034a7df0c0c9f7526b80a249aa9f8c5450a7e1aa29efc99d267d4f2e9ef93caa7df0c1401a53ed898a13aa9f1c22727c54fae81f8d9904a63f929f4c37506f62b129f3c2d104894d0e9a18c5ca1e31acc8784d558d6635529f1c13327c54f965fa837b17614f8e02880b1080e179c306533fa67e329a9f0c1770b414f7e12c824d1aa14f766c5903304a63f529edc6cf0a060c1435453d986f62fba948d2910df94f5e2e08b5aa7ab089c1545291a4ae4a429e9c0b11d7946761b8835f233a0d625cac37117294f466258c3b0aca30a2872c37121c94f3e64b85c519394f364f985c513d54f2e7de91b51ae11cee030873a974b2fa41bd8ba4a7930dd41b88b9ea78f16dc9e2c1750b414f0e3d3887ca783047408f86a8a77f048c354539f8d664e7a7ddcfbb1f7a095c6b853bd8b7a12a29ddc5b70b352ad62f28ab4a773230c31f895aa76f258446188ef20a2256a9dad36f1b6e16dc23e53b385ea4ec61199144a75f048c2a853ad963608cc66553ab8b5249b28fcc5070b393eee12a825f1aa12d6e8fc8fba933b26742b28569133526765ad856b13394ea6365862ca74f15448cd854aa4fb118c93e911291af009446b53a581a2033c1c7514d8b8a45329d1c6cd0c59453627a914ca7330f749cc4e219c423e6240ac81510d14e861a6830ea73f1af435f8bd0a73b0d2c1dc539ba3ce1bf29ccc3db18b14e5e4fd856319654e561b282d9261d4e4e5e285a717a54e4636586a91e7717b479d52ed87e64bb2993d32700694e3e2b189e2a71b00cc116538b8d7a0504860880d901a14f290cc6b324314a6e94d8602a6af0d949ab5389871e0b4c167862ea70f494426953858f9a1caa7cdcf9b0db54e0e31b864516314e062b4855b13d54a4e400850e92530d949498928a6ff0f741ed8c52a6fb0dd41cc537b868e37fa9bcc73d1042172a9bbc347222d4dd610b8b00a6e70b6458053718d8e15d48b651878e021b248c3536f8b7a36da272c2330c45137626e84e48e9f1d3c3e3536d8ae606229b5cb4f042e2b629b4c687238e117a9b3c2d10e614d962e0892a8ab31564631855d13a54d8e86c8514a6c3034c2ec50f1a1e2456a9afc0e309d54d7616c90e08a0314048804e69824a05624acc2331cd11ffe4ac87fea6b714043544815902a16322acc5590ace27aa9acc6e30dd21b1c2bd535785b247c29aac66324fd4d4e2f1927ea6a3215c36b534f85a2090a9a6c6cd0c614d269779348a697007c0198406a69331dc2d48c9ca68f178c7325341a68218f431f8ae4a67f4cfc4ff53458aca4d0e2b489d2a683317c3248b04a67f159c635533d8b4e330299dc2d907314ce65e2856517694cde2d38c4088df131423784a293af13242ec455f8abe275c99b455f992e329c2af8c5c93af156c2b28c6293ab261c4ea89d70c7e460a99bcc6b0ab232da386c6ab0e194cd699a85630ad6318a99ac9d30abe27aa999c1f103494cc606a85d6a3df47bc37e46fb8b8a1bea997d25706ea47ba926c4f724994cb60aa8554a657198c340524d8ae64932338c7010ce218bc994c2c30d014c9e36685ef0d514c962e28cb6a64733042d58a96a643171465950f7a1ee1b5298fc3c7263b0154204501d8d56407298dc6cb0d511f263b287c8a6332a5c2d88c908c4303e43105167a2ce0e6a98bcc310b62297298ac5b114294c4664685b115254c3e1ba9102a61b0b64881530b993a16ac53e53098cc60b5434253078cbe210297ec5af25f94c0629c87daa5ff208c3ef52fd8b4e2a2a416c82d0f8d4bee02b840aa5ef0f7466e52f589c6)) (q (ReplayFast.packedGroup 6 0x186c7e34a039976280c2ae8cac87a311cc1e8548b82164b3229dc2af0c3614ea769c08d01163b4a5d7cbf306f62eba003c4bf000d393e01e83c3090a393ca44c0eb00e9521e0d680fb0e8140ce873836d22d13dee7bd8f89206609347ea4f7b9ef6096c1288fbc9ef73dec12a8f62a90b0f6473b421b807e0a3c10d88bc9d833b040734071807601c267bc25f00f122be457816302ba39f218fccf702c60c7a67bcd4502be33daa41c039013d520608a8148a5a71794969547f822a05ba969d43d25a551f62648599225551ee0e3807aa8f3132489554778356057406d5475879610223cec79d05b938fe0d68e3e80e309640384ef5830a3bd2a39c3c5096e1082a38c03900e5274629789d086af0bd41ab546f839205eaa36c1cd02b5376e046808b1bb551ae7e5831520ad51a63ea8734847b042c11e5109839a4422a33c0fb03b9518651e8a1504662a52104c2090592090aa16d08b0092034488953b98d8a1b1c12480e102b54ede090942ca713014c971453b8a761084007801523b14bfe21884d2a5a34bfc33452ab8c6e1892951c477083548be08c8158a3ff0b4412451ad8396056a16fc0f505be01d238cc71910e946262d785149f3713bc2ad8f9aa24f16dc6db47538ea6145287dc4c908f9411e1b392aa9ff326842b48b70903b172c0b791c510393fd660f837b17b53d5e2dc84aa9e8b17ac3164e6788f6166a731c6631d49396e16583909ca7140c2a84e3986c621026e1c6ab06c616c48e54db9868a0a126d4c2eb19f31c141dd4b5b8d5616c41b38e389033015c700458d903216324b0c55b28d21e5a4adc61f0c3241da4aac6bf1fea458a4a4c0fd09a9250e02d92a2927b45e412348ad812a024415088ac926312c42979160924f042c03181cf25a1247604a82c901cd245625b83c5083d23be2228485208d237613e82110ca9230e0d782e287570eac37b48a58bca195a449c5b31ead0c7e0ae8e5a83b71f4c1f140df9cfe370c6c440dd85ea0c6a06dc0f303b648840394065a24e39da012cfcb0a723f4a00cc8c3003225848d6801912c20094493937112861c0406d806500c623bc06f891501ba1b8c4498141063e3d149c483751d16095c67f431f80ce01940318cf91cd609741868e5281bb037c48a88ef00322584012892726e2250c18f80dd01b6019c03286c5071e3d141ba8fdb0a72398206fc8ef00322584012892726e2250c380831f00ce01944498141114a43ec38a8f4501be14ac73148a580322584012892726e2250c477889302821c0449e855d2312037e00c896100ce01943628f451cbe1b7473340cd85ea0db418d40199b52256c35a93b9245e20ac6d4895b27720064066895520ce237406f85c116b624ac3318907114a2452483c70505d61a0206fcda912b6177c9dc86b50dae217c41d86d300ce037c7a293b7069a188c38282eb2655037e0128927123a15c449e80651126261427f86d91291033600c8da927722004012892700c647fc49885e50c160f4c1fc893d0b5a033406f80db0b82175c49584ff120e5014477490786f6241a066c91d0aae145200cc801004a249c00c89550bca36e200cc943105600944938da92772256c36985df00320f4c7fc8e7728c20fcc49840199b52256c83388dd0bbe009449386b527720334031801908be118427189311cee1dd41ee8215127a14840998fc1016a0aa2a32c5190d513fe62ef88011056009449383d31c4e39dc376893111120fcc49e4db99286018c30591ff07a60fe4498893d1b7216b44444da980c60094a3389270c8a51944aa893d1ff2178c30591ff1b52250c1e989310f2e16b4a34c85910022222a33c0670c5e198c961836b28ce23bc1c58906a8cf019c03286cd269a1a941a154658c8a2554a31c3f9214951862948db912c14ef633c82a8a03f12c480f530b81624ef2976c5b925d94bf697e930aa8bf1c0494348bd81de22f2a1fc5b7287d33662d98cd8a8bb04648694ee380663b8a09fc05d027d104e0d98412a3c701748f14287835a0a1a8edc08b23b525ae02e896a84e7110401e8072800b057480f8435225a2154009800504e54c1e3569306a8b71ab442054598b522142a2bc05528ab450c09b545383ae1d8a3a4c7490dad1d8e2d584f10a1e1d8c0c95451858e3bba38ec71d0db5513e32b878b0c69382604980911c1112a6048809709514fa68478da327d23722a26c1510aa1512e0a8833ea1974374865843b1b8d512625c85890dc93c469f78f10a88f03fc05b54278bce0fc4305416d81de05b2314c6290d51507e2788512934b0dc44d2541b839e0e3299cd33917bd235e55a88d6844317a4110860c8ed703443b55325a64a33029adc6cf26b54cce7d68dc9049e400a46bd33311ad24b60d2812b1259248617e8e6c91af04cc490933f1242509ca0d88d727a24d048ba88630f9621643d785e5283a0dc4a0692c303a6198c0d2865702ce511aa00c26902ce0d62490c133124143ce3358656925b024c01a4921924224b42f290f30c154cce2f2866b0cae46d63c5862ea1e71794879940126660c4c91f91b4a667179404b93fd0c1943ce8798407078e502c82450f384564122806c1c1220e07c2804cca70b5a32427bbd0f304f937f677f90091bfa0a3c7b94e09819603549994e01812e507a490c5e50f2e2164400860d281604ac2f2860b07a6) (q (ReplayFast.packedGroup 6 0x95c690493984ba094469148dd91ba196249ac37106ea2e6248fcadb03ae285248dc5d71f4e039a3f5cead123e1fac48d8ead123e1fac69d492d8216020a47dc8fb185124961ba93ca923f3ab412d825d04a2353a48dc2551a6d2466a1e89138cde1a02488cc2906ce0d7c522490f832241f247fc65d16b123f61b28367144523ee8f88bb491db0dc45ce48e5886a10a46d348cf9aee1012465c4970b2251e2463c223209122d62d785b118f522ce27b931a91531aac88147ed89de156c287402380460244016801b005616943f688b3125a22a2459c5ab129900de01b809506261dcc46748b1926a16a44a6486781220254153483f9272259c5b447ef8de61f2ca0647ed9d72008c048802d0052006c01581370b6e24b23a5c34b204918ae35086a50c55192e01c864b291220fc39443819e3e057473a417388761d2a01bc03712ca461c0b988b3298e0c3406b87ed01aa0e1c0b988b511620db40658091012a40bc03588ac82e705cc4338eb9012e00a400d8093070216842db81368703219c06c80d509fe17620b9c097012605cc2d186a302e105ce3f6802301aa036406580d71d82095c3f7838f012e025404981731d863edc7da85891206244c1b688ec82e71fb401180d501b2032c06b8ec104ae1fbc7c78093071e0e0402d80970122021c0b98ecb1d92376471d8ec7097210ec0758539056e1c4c48a41739f1e1fb406b80d5071e095c01180d901963b0404b81731fba39847ed85890a7210ec492937112811fbe06b80d5071e02540498fb91fc605cc76647ed8692410a3f5c25704be09747b0438d81ae03541c64425812202541524037862600da1c8c61b1b6907e630d8d808137232c04d8ce5050233a204dc283051234ea035c091012a37f201bcddf006e026c035918712d901ae01b809b118e186c035863b230e2342035c0d701aa00ac4b4890f06920e3448c8371048a354a01bc09b118e07e430d8037012e025432c403791f61afc06b802b0496018406a80970122021c04a80930cc600dc25b83912086246c488837524ae0d7c9cd8ced1a2e359c4408187035203b415a81fb0f9649cc035933b23b107e606b802b0496035404a80931a9a343c1c88d53208605ce1a888fd06ea23920b8c097012a196a04dc0d701aa026c0b886cd072105c604d80d701aa0e449bd89648137231c03080970122021c04a809312ca257c7c78d19084a0e040fc8cf519be33ec6848d050b1212f41e2846d056e16241a887ed0fd61fbc93d91d70e8205cc0b8809b002209b2212c95f1f1e346406c802d01aa032c04b80910036025404988671d7223fc2128ce71ad64c142ec86f50b6a480c275840d123e35b2212c615056e0d4404980971a360f1425b886700c2036406a80cb010e4c142ec86f50b6a16dc294920309d607ac2128d1d1a1a25163f0948691ff219c75c80d9005a035406580970036024c98285d90dea16d490184eb081a33c447f486781b24cc20fcc95f23ee3e3c68c861501220254049886719e6347c6b78351056e25143ec920103f20c346a34945812e36ec1e284b7005a006c21284210a5e109c21690cb1b4a23de291840a90cf185404b802d0036025404984bd0a72219c68d8d6b06a20adc47b842508460f042138d9f081649344a248f7812e02546b5809119de1f6490081f925e5219e30a80910126219c3ec91c511ee340c6708351022a05ca47bc8670fba44b429c80950126344408a814d06f623da681c61510ce47ec25e81b700c2021c04982b71a0647f407780f11a2634747af867b0c5d346630a80970126364468b8d1919fe340c6cb4d19812e36440488ced01b200b406a80cb0036024c98285d70bb21bd42da8eb9240613ac2068d93123f33c4241891e9a0714e42c48f4292bf1b149bd48f7812a024c6888cfb1ade219c96481729197339c69c828f1ac5231e46389650d8a37fc1a384ad01ae00ac1218d570126346404a8d6901aa00a40aa83871a06363c1a892b0918f257ca6588cb0c76231a465d4c701ae00ac46582451aae08cc1a388f6a99725a431d88d0a99313fc2d154c7a02637faa62c6a1061d530e52685af181951be0188505083651bc2cd54c1982e16ac52654bf94ba16ac62054bd8b622932189c095012e0c4aa5dc2a7020602d29cdc37127365032a5cd1c7077952de2e0880e907b1c6c41e48118fae2042968d2d108454b2e9658914a96b4b2c03b54b38fae1f3aa58c49d082152be2ef8ffa84e703dc13954ad8d721d22a55c565194552a62b489fca94f1e8c43454a589d21a1aa51c6bf06f60d8c43b54a18bd6195a272c6c109c9527e8ff90630d0152767ea8e81062a4182954c35f06da439c1cc82692551526e1b6835f22054ebe9d793a684170b3c8c7824304160c3a398c2cf0e61526619d833f0396049486881569e8f106c7a3859aa627007c9895497809a02eaa4ac3650731524e8bb918d29230bfc1874f119e2200d2a28c4cd28a1523e1bd86b91fcf18fc06e8fe722e952361eb85ad288f19743219298a1e7133426482e09edb13fca0a40dd84660372756cf6d1d5a35227b6cf6d04a6093c7c14f6d9eda09647e2479d80b601740308d0280e301c412c879c901b1af440686fe808b0114a23477986f60bd41aa47738bd643ca10cc7790ee608628fcc11b23f141d627b9074997719ac1704cada0ae) (ReplayFast.packedGroup 6 0x198432e8b80859b00cc13e82cd1d2d420e2f98eca8e2733bc25f87129d67010407681871d6605ba7d8c02f003a08b27b7c04923153dae1b1870c9e073c0c2fe8f3c929b25348038fb1049e37324a6c94d1ac209747b74d479ed6095c6a350339976467c3b947438e0a1d0a040c66f010139de1ee8e76a05f1bd4255501b80a636e2807c1d707361f2c2d886f29ff3075c8854fe38d223ab27eed061202e0d447704fb985fa178c28091d29f6f0d9c1af8a4a9d5b16bc3cd4e0b8b5e29a23bbc7771f6e15a464b4e03a9523292140cead1c1637cc1408e029f6f1ddc65b4fa59f4a27fa2edc1c90bb53e969c089e29f131a7c353833c9f074f9c32b4f7181c2091278bc2eb076d36be69084411b5d344e0de81ea995f211ca3a8654915f019c73c480b915e344a3f9c3690cc21fca29ec3690cc202742d892b2828b198c452413d82663c5c0a28f711e2e0514358855b09de1e5c42b90ed101604f48b1853d06f63e2209ec1450ab61e5c42c88011e2e04f47c186c50b8232bc1bd88d7246230142d687ec995f32bc2db869f0b3a059c0a2855b0f2e215c3d18f17027a3e0c87886631f4a18bc1178f8906313e962ad90f10cc61e5c42c87af05ea050c1ae4f83983e3d144fd4caf828a04f436586cd195e328c65e92b90b8a3bf67fa9218995f1b2c78b8caf028a1b1477e8f4325dd3bf634e896107a6182a0a2c6cb028a304a435d003062a3aaa0a2cf170d620bd41bd81450f4a21ec18d86fd045e1786331862e828b1b2c78b837b027a32cc64b87af270243c433193c916f60d843bc814384d2229209ec6cb0d6204f442c86d70c8a2c2c358915b0ab62c0209ecf17030a1aac36586b10f5e20044358f831dfa0bd41bd813d0ab613bc3cb8feb243243c44268857028a050c2e285e10f460c6c15e8fa50de21fb27d2c779246609bc92a816e827b3c5c77e86cb10d63e0c3d78fa50d962dec78b837b05ea06149c089eb1fd64864878813d02761304331881d24660d7c4838c3e9f4b20042d384f12702143a77ec6cb1e2e3e0c4008fa518263d8477e8c049f4b1b2c60986cb27021e5c78b8fa51f6b171460b4fa589de215c40586b10a7a3e260a089be9f07325c7b8cc0d13c63d161bd82f50282158c7f5486b9e2e1b2c7a2886b18ee3bf4657cc97193a4e3c358879710ae202c8a689e290d73d143d78f170d3e32bc2ad8f71260e16947c18c0510d64bba7c1ccaf1e8a3dc4983855b0f5e3c5c34e8efd1f0521aea01837b02ce21ac90c4f838b4e305c3bc837b04d243c47bcc6630cad3dc62ad87971e2e0d847b88c051dfa305a7b8c85710161ac48a689be995f3d143658c81195e0d846094caf8d964c1c2d38efd195d3d1640086cb1e8a19145858f6116013d1632f86cb1e8a325c2d683dd270233727a2d17510ae197c4008f170d623d844f1937521f21a5c7a24f5f86ea50427a2c7a30d62050418e837b18193c5e36586cd179a3d148ba885910023c5c5ed8133178a3d7c7b0c55b1e113d7e3668bbd1e8a45d442c86cb179a3bf45e2855b10022f4c9c9901a9e2f1b1446b8f4522ea216440086cd0d962f3434e9231177a3c5c0998bc49e8b1b34362869d1e8a3d7c5ed87bb11ad3d7e3668f5e9e8b1b343658bcd0d3a2f142ad879710b2200478b8bbd1e8a2f6c7afc64515793d163628f43a462235a78bc4ef0ab616b428683d307ba182c5ed4efd8d961a7c951880f02ea3bf2784c4ef07ba16b42864efda1e61762778c365260d3b368c091c70d0d3b2e23b865a9d932a5c2d78ca69d8f4cf465340b3820a02ca761c6a50d3a0cea0ddc4b30376209a760c2d31de102de081804f016e49242de878924951df607c877c92db25b41ba837b136d3ab6756900f05123e0a756c28f05063de21d4c0fb075139e61008d269c9347ec6dd4307860e349a6fec2c1237d377e21a87929bb345e4122496b8096444a3bec2b323f91c2e15784b10866186c3be87f923f6488c38547db896206ac0af84310a5e25ac00787da92d7057c21881ab0a5e25aa6ddc4b10852420a6dac5e50c2136960d78f169b3f111c4c346298c4e18a26cbc64f0d51212e425877c9b2706bc8864d9181e6058c039496b92d6107a6b7c7291adb1ff44384d6b88521e026b4d1ab00f1359e1af90329ac717ac328862c9a9f14e42114d4d81ee250a6a5c4af078611aa005c7f90fea47a40054d3d830a05ea69dc1ad0562209a69cc08d056e47f269bc4c70bb1349e81c8e789a4707340ab479381ee01d23bec0fd09b10ae615c8792846f1df411b4d219a42368c21a90b69a4310a42178dc09a3f4cfc9a193450ad6278a68ec053026d346e2b48ca29a33097c12c8fac975f2ebc5d6837b17e12ebe1ba8371173523b65d7837511d9345ea228b2506f62cd2689cf291a5205847244d11926a4f645d54d0f8bbe4aaa686c0f3242d342624b87069a0b3fe45c44d03a7de260a67dc5b727c933d62de84a299e733cc7b882b11ee533ce15682b71ef933be1e08e4c99db12c421884d899d3015c2064ce781d63e9220bc0f7082d3396362866b1e891f6e3ed896b19c3004c20f4cdf973a3e247ea824f1b152e765ce825704a234f25cecf6304ba35425acd06304121dca4d2cfbb27b925b64d289a692d33c246938d3492bf0c34371494d84a2095c6a5494186ce0d7c526491f923e263a49cc9391dfa)))) (q (q (ReplayFast.packedGroup 6 0xd9c8f0405980b21f6219bc0490196444a198c4b509b1051e22b91811bd20cc409c83370fb6051c86d90c90a5e046c77c811f0092444c90d80d11c663d340c388a1025625e23edc15f2869051e19b811b022637a419881ab285a0c4422b8427028e47a43b687db1dda389490d8e288fb7044c0d58311028e1d343f080fb023e046c182820109623c7430a8423084214bc00787db0c52437c8e382b320a53c767bf8ed321610cdea168049066e444a3edc1ab09621f6c8f181151df50cde10080630196034478e911e866350b40318f55259a04641988337019639e27aac30d1d013c763668f4c9d6f046491e81569bd3494c7a591811eaa12c422b8f590092080403191c7285a444c90d8f1d0622032c06880e91bd23d3404486cd223e044c18281190236047c7288eb70c5214bc0d88f5d0566485288fc30b1a4d3abe28e911e9c8b12842084e3b9c7606a40d88e449c773abc71d4e3f8be609e432b4d6982c235a40a44e379c6e06c40d581b71d6138de71b81a90366392a71bce3f1c6d4906355924086fb35ac1be807c8a9f153c9d450b9812a42e266dc08b19b54706296914a9b4b12bc07d8da5238131ee0e3812698af315c63d83db1925542e0758006aa1343a48779256a12305e42e78de692b742444ad8fd495072a0c2d785ad14f1541e1b48b3a818f072c0df80c7236d44be897914aa96b10bca5a5505811a0ab48fe55038a52540699a8c6aa96b1e0401e94b4a5771b9495d8914a9ff075c9cd42298452088484d462d8d421a943164e95894e3a542514b8da9fe32543308b8ca9ff197c32e8b6ca9fb197c32e8b68a90b18e42ef9484842709e42f98212a2bf457c1cd54dd84d20d628ccc36d23324eca7fbd4dd1fee4eca3d6c36d0f5953eea708858a9f32eb432e8ba28f9319ac96341938f92064aa7bc6b50c7e1b5aa7ac37129dd53ce265847ca9e3075c1cd54ef873653b69239174845308a430554eb84ee1962a74c2690ee5539e52185ab17d9539633a82e084531dfc1148612a9c716bc0b584f10b1b16341ab4d0381ae4fbc681516786ea459a967d2cf239b0dc4a714d038d9e473468154e386f628d27fec0eb1ff953864008534a9bf0db48f054dd86da0d5aa6dd4d506e2530aa6cd0ed1de5535e3529392a9ab30ec2d78a5ca90f15a463b5445a88a1e5a15bc1d71499092e15d82b71f650326064824b05a2229290cc371243146be1ab8355229646bc716417b82f61682712c1a91c494bde32e92f6a443043ca434d4f807a488269bc1cf1a6d1c2e12a870a99db12f46a747db81f61f6a472c0fb19d910ce21988e4a8df11cca3753b98d924ee2687c6b51a1d34360d58d0c99ef03d467b54d3838607c24a4c4b5129105b60d9816c9e1f094c78746e5896e1b92a58c4811a95522638286c29ad712c46b55165853a4592a38c0eb28e1520e17582a2923b00e4a44406780ce24723adc5b30eb5467e0ce919ea35706648d54ddb8112376a0c1c1c503053b8e08294b0805b00b4771413f885204fa209c061082504961828124850f03e4143412d8b7604b2a21c35f288511be2da846ea9031c0496352758c8649d22edc5990bb545ae029916a9c4b03b4712514b83625202858c247048a0c4415591e2816f0a7c05b50af8506520a6d7c1c71d2536860af914a99df10b467747098d3e1c22690cdaf1a4210e4218842b1b4136be6d790af088a10f46d650afa15e112c6ce4daf9b5e42c21a9c35320e10b3e1678248a9a31b1c2b986e0a99f42fc34f8714a99b1e9c18d40dd8d820372a65c49b0e0d529638282ef2949531e2dd9074a4531b1491491a723a60b44845482da0ce20b492f501985ea40623cdc6af0f3520562d5816b102952a60eb940ca5ef16b497b4ead8d5e3ab2a46c6cb09ee152a8e5c6ab239513962ef84e4a90f131c7605475a1b25032859c5af21661fb2a34c1d721d65116923940ca87b19041198ff2a18f1594a464daf9b5e431a78bc7051e2d0e061c08d7c843309340fb828f007e0862a01ccd502a94f960d781ad0e3933ee2e78cfaa1eb0da404e85b121ea0a629eec5e511ae4f661fa860a8ab3156462e89e30ac2325a916c08d245923de02a88f6a797178c98d539d8aa204649d35393867a0cfc1678dd8a71f16946db53819e16397c0ae8d50a6f70d1c142450185fa14028afd15f06354dd61bd8b46909b0bd4426534589fe203a9a1c83909c94cfe25884d4a67b01041f0946901413aee2ee868f1d76195a99dcecb0d464a8a389c0610e254cc67e38fcf1e163f2c7de8e5f05621f6a993c7370cb54bbe99392ef0f114c9e169941a800b12c400252f383560772977c5b71c554b2633c86f686071a9418283032136182a7a3c4f908ee3d1a95cc70327394ace1fa861294434acc510835f143d4ace1b2836114854ac61b4836716a13d461b48363168d05ee0bd81810392166a408c8111ea22be2955c01f005e04da7a8cf5110220f5c575529d826204ac79d4fed80aa1d52408cfed1ea115b625e852b083e20442b64db184ba17f403b8db107c94986261847ca443111446192211b21495615d824f1a993b4625c8ed0a42f047c930483d81ba20f427251f185fa248499351d98efe182a3dfc3630f7e064a8dfc04d253946ae08d81bd02f9467e0809179809a02d28a6c5070a0a4402886d3f30d512e9e5ca8ba6a1e7) (q (ReplayFast.packedGroup 6 0x47c2488c119067d04960929412908716bc54947b1a42e4c6a3d6c11b026d0fb627e83ec8ceb37249998d1922ee414a2fbcc5114ca29a22f0c13b18d514ce0e0919103d50d5e94a923282770d5c5da853302762ff4633948918ca0d8c38286ab1a4a197439c8c52827704ec5354533976a0d5c382813b0a6625d44dc8c67148a317417a837b0d721aac2fb8c650cea1e9442c887b06364a1437e822f0bc231a233ace3922b2197462945f786c61aac278816b1a4a48cc3d8885b108617dc8ba4533976a1ae41ab813b0f2e216442b87af0f4619d43d6837b05ea38c41b190f11fd60c6c919877902ce319c4888533148b548c62e453383f604e426085c10d721aac7b58e0b0cba0ae42ef884d09da14cc2ce85b527f6313a488c79710b21ebc1b18f4524651eb609d8357176a19d43cb885910022ffc5fc85af0e0a14d428a8bfb07ba45645fb46758f2e21645368a4506f643c4331890714ce1ebc7ff8a2324661de4983816704d219d499d95248bf313c42fc435782762f944888e2d176a0d5c5fe8c2918ce29ac3d681d713a50d5e488879717fa216442b87af1e6a0d5c5358f4582d63192716cd1f1e8921e62e0888e8f5b0bd435c839b29de459c9cd8fa10f5a457c3e286370c8a1304296887902d61ebc2e58779103e488c7164f4597ca0e24a19413b8266347c09d8bb517fa0dec17a8feb027238c42e085830f1216dc2a98c629c170d84983413b826604ea631cc650b8a318a09dcbb517ca2ff4a998c2918ba061468f82f50d7243a47189509288a3fac7058859098206bc7a2813b0f5e1b6440e9442aa670d7c6144e0b85ea43a47189509288a3fac42c886309821ebc3e58779288649741568e0aaa6302c42de81a49e6b0dec876921322c6170479a8356a3b7459c3d685c11e6b059c4494e0b81f2476a692c16b0b56349262dc2090c5d25d6533856912e926e65fc8569137119d67058a670b5e16ac62d46738ce619d40734be5924a2e84492837b17c93a1e7438d9502ba3cd2a97c5a50ded31b631f8c6caa5b197c386552b89ee4e42628c5ab0b623142532c5a914c954a653585b118a535ee6bd83971a69549e0df815aa6bb162495d50b9a6ba2f941b28b369f4b1a8c31a4787842e419c16c88330f0e3e92416c1d71059006600c90b89c8f00647234e29803238a2313c0190c4d0f3600c83cc92f300644bc516b803245aa114c0190451340e00c8d02a44300649104daf803236ba993c019264d0c0e00c83029f7300647dc514d803245328ecc01923b1485e00c92169e77006479d539180324e4294ec0192539443600c910ca3e300648f84081803202028f5c01923d5349e00c8d26860f0064183481980322062760c0191d814f8e00c93e28eff00643bf491b8032246a969c01925a5514600c9450a7ef00649fb4e0180323802862c01921894ff600c93fc8a03006428053f380324fca9f7c01927dd137600c84dc88030064200412d803204b284dc019213500b600c802c9ddf00647774e9380323a4a176c01905d9134600c84d0864b0064192515180324542880c0192201039e00c80e6806b006401a44fd803213f2807c36703ae0e7a52ac367201d23f647e8a5506d22d2247fc65f11fd54962d785ad14c9548e2d78a6a9a63075c8f0407b80f6167a348cd310d221c328d1d2f72345373e2b48dcea89f17aca274e0b8b4e382a2fcc84d0bf235d2a90c0b1054d547e35c924090870bd435c8842a733191431b8aec9b9f4bdc6e7535d86c20d7c5a44c6f8c7e4d72630cc61273231ba733c019079a399c01a551d8e6e1aa2a8dceb90e6f006439b48319cee20c4784551984d205121f6c3ed0f554fd600c813127e94e8e12093a2aa2f04640ab550b857a542aa8ac3c107c1544e11388deaa231c1434354598cba5162a87c6f5077954367758680a0033eac6e3824f2001538e71783b8a96744b480f546b86c6538aa16cfc71afa095c83043a5874a1bda9d4c6b30b6249029b3c19f1bad4d6e2bb9251869608ea90ac63b219d47d62ae8888a3c724e47838d35049e3c5288fc3430d4e1542864c4b1083d42c62c2847c9253197c4944dc584b209346a94c7181620aa238cc55b0e3216bc63840658cba177c0324d5ba8d63a0a666cf130d46203a638c55b11112c8612c8d5a963f0d841b18a30927724ec58f8ccd0c8e31c258fc6410c7631ba49dcaef163e18e459044338866371449d90c88c571a9435086a70c624d9c3154fff86c20d8c51144339ffe10cc6d94a3396460da45194dbf87f215dc37086f51b7d3f9e11986411abd3e9631d90e09ebb1a743dd4f55848e3c762f482010c193c461b68fe69df3120c4244eed80c60a1273cca8b0b8a2a1a723c09323e905b60c3816c9c67474c205406380c63dba2cbc487008210a41e08dbb29660f8a264c59709925052211c4bf084538a6367855123521a9c4bc4de98d5a1abc6554dd3895e120c269925101453746369877692f34d6c78847778eee3e92490c9211c8e03bc6e8492181f203b46e9449389261bda313c6a9079b141c282803480c750b48c38062828f0f344904063a85a012488980d11e9a042c06581470402018c313845b05fa18a427e92170af9189e02491130216471c34141478092018c8c08147006e471ca16911301a23d3436682fd1cf24f0431386829143156c58547db86ea) (ReplayFast.packedGroup 6 0x26f2abcd57917ce0d8c52b557986ce0d7c52355778eee4232ab6d03900aa10325d2cbaf0cbe345a49ac9351749550e2c0908c8047032c06a81f1004552e6a5c85af0b4e28eaa5ccbc30b5628e2a46c37b20314d4e365958ca04f1184813845a953b55b4504836915394b5e96b94b8945b28b45278369168528b61b08363145917b62f68a4f06ce2fc22f6c35f06c6297a1e8c5ed07ce14141e84c7390864d3c9a949d993b2158c639524f8b82493a721c29f1c85496e0ad91ad037e0ee240ac4f50b8a20523b0c571291902668ad925b10b20b543b0809905515506abc85b12aed2a06aa08bc4941f2a0450785a914252a062d885ab15e922d654088b52a8556ce50b85b115f156c65df85b1147d56be1b18d24ab5b1adc35c8bceab5726c41ba89caab5339d40b08d7cab4f0fe430955a583ae1f6aad1c21f27e955ae31b88ecaa83156c5e65513869a544a5f9c63713d92d165f9836506be2d12a9ad56b2a8129d653a9534ab4326bc2b48bc4ab3f489c65f559d8d4a0bfc180959ba136182aaccd2b327b2179c9fe5597ab2e2b3c31b8ad0ab2f191431f8c24aa7354e46465545a2a20edaa9ad53514fd2a0645a8a80a8ab51548f04b53aa8a2d4c52f553faa7e18dc3228ade94a354cc3dd4a2f94a228bc1b18b4494a30da41b08a50aaeb55d4505836514092986acb8a2f06ca2982acbc36706d22d5268dcd1b13f556560188021026d564e0e38de0ab230d845f7558f8d9615c4ac6c4f727394cb65de85ad178933ee67d84ff287e4cb29cdd39b160126661b08998a75f1a9c9d7558b861e04c49f95589839e072c2a94b8f8afa49f2591cb8f06ca0d7c5914b8f971e0d845925587947a16c45de4c2d985a16bc2d68a56aae355c45e252bfa62a2bda53ac5af0b5a29d2874d0e910c61f2ca8492bf26f9347668e830eab0b304c2b189be9a3b3ec468e554daa9a2ee42d88a38aa9b16bc2d68a36aa9355342d7954890871b2c8d340b99086328a022c0b90089560e54c85b1192556062d88a94aabb0da450c53ff8b5232fa6d6d55d0545367608082a499e30fc417f8fa0886f10dc6c7417382e633c46ce843f1b5941c69ff8d85087641c2abfd0730876361aabec105255955ee2d885ab177555e654685a914e92d4e1b48b52aaef16ac643557586d20d9c54f557395661bf2ab8c5af147955be1e68179083555b61b18361140955ae1af8365168504ee369813aaad30464691556796e2169c5bf43ef87de182a161cf7f058555969e08136aac702a4253556194162b140b58ad8a84f0fc4a135555879a166aaa9cc8f0b5a3292aa6caf10b622842aa4c5ad141d54ce2f395549aab1a7435286a3272604640ab80e103963552a14c11906850b0e12282c3054522864508b00a84f178c2019190a56316ac2d88c88a1eb17949ed4303a1ea50a418187bb0bd200dc1f5d4271f410c0e87a9429006e412489d822307d64fd487a9429209200dc111913b2136046418148cda8aa3122181d0f520921b4ca1488cd060607b42f282231f0600dc280857d061a0ce4958910724f94ac687a88cd0bca41241118f8306721b4ca148303006e14042be8227227611544058ea1134a263a7c1cf7f1f050c0e01b94a520360d146dc82232aa60c0c2be92b127cf426c8ec52b1806e046493e92b106710c0e6dc8223068a406ca52803706061b3caa495332226426c958845ea65319b48954fef8c7e3082761c24527ce4ca26aac5e9048a3b0a466c6d321ea50a4aa7803706064294a3186cd23a6178c1e983fd0446189c9a4954d0eee4d1c2768fef0cc61e5c6aa8859119a4f3aaa7c3f5227555261a281192a915136367944ca8ab2a540eb89fc94ef28bc3308a76a8535154aa79428aabf0c34309555da55a0a92aadc12f220155667b794370c2554ce19d824527ce0ba4a995557a202179c28055558bd23e82910c9070e86488478b5549867e552419e446f88de1762aa9d3e71ece54caaa8c4e709be039aaa7c6492a9718f458c55499e3a503aa2ad0f5006e1b3485291d30bc6015caa586d321ea235c85291d32a92015ca2a5549aa9243d2aa6c5e3006e1402aa5d4270c6209048c85549a14a474c02b85e30d9a00dc1f7863104824f0401a554782ae0cf24f2c9e5196555161b283671459011683d804508c93266aa28c990ac6279aaa2c5690ab627ba936c37124d9550e2d68a76aa832d4c1b08bf097e72d541b08bf2aa7f313431f8adcaa7b00cc010822caa6b16c463c50f5a1ea4e0ca9a8b16aa774c8465e55398b5a328aa9bd31515f554d631f8cc699f713fc67d53999c0618fc31b8d1b132149d60f283b898db49d49cc927518da2baaa99c7050d0154961c29523868a3c5aa19c4f90b6605ec08d85a0a7f7545c19f539b8b5a2bda9b0c0cf26c14c6e335867ea5630e141c1916694cb299434144ab8b720fcc255529589f21aa27f5c5ef1fd512ae22f921b0955488e1fd804708c9464627e93e2a2cf138427480e6a1eb1b348194a21a56228827ffc365168100b6010802c9fd717b47d0c13517fd3d162ec8e3983921682718c5a7182d38b637a868098cb1a8c9a6418182360602628c5c5111d313e33090f497ff04bc01a4bfb85b249725fcc4ef1d5927962b1855b13c92fde2d785a7151929a6098929d2746189a533c2412699299633190f093733cec3134975879a))) (q (ReplayFast.packedGroup 6 0x16f446b8404886710cc1d08731826615ea219c3a10e624944099855f1172275446b93e90bc249442af9389086635824eac3a124a204cc2af88d71b7257a2398c3450742494446b81330abe57a21d0d0c30e0a0e8437b4243848635121d0c3a10a4a1cc418687310696220c398834b0b021cc41d084ad15420d2c66c93e90ba2160463189d521763eac7ba8dc698b719ac62d877288131ce42044aa195de2a82561c66b289d264e4c995e115852bbe2f48610954318442f38fa090d72b8c5508aef141a16c41b491ca909f42ac435884e9a9b13ec7d04731a1861cc23ded20d20e51cc61d087bd1b720c3c35386a10d4a1c1437b87310a4214946da8d4d0cd618d23dec3a10e0a1bdc29283a10e0a1bdc89d8e150f7a19ac3b98135120e3e7270ac521223137ae441908c8f7b16043de4d6186624232398d4930e620eda21ac4351aa1355e92492349aab149437b47bd9a9a088c6aa87bd1aad35566aa860a9aaf410c7d04883910654026a6d251066233644ea888327d12756a808c630ba2437245cd2211bad220e99a95e28ceb3f440b08e5e8cdb220caec441d9a9a250c0758e14875b0eb430c861b20f10eb67e586171fad0e461c88d570c2e35821d0c3a1074f1c147b780831b72034406782ef020e37aa1d0c7050dee16941d38db91d1241242bf855f074238b433591ff06621facaca93e923710e861d383ad095a3a242af857f255641246dc870505de45dc1d0866d0cfe4c6c0408331108a069c6e486751f5a433486d900321562b9c45c8aed083a3d1a336c55f0afe3a9a1d6ce890abe15fc8248db91e3657a21d3c7050dee27541d3834506960eb42bf855f1c5a1a1c3369115093644ecaf443a793aa1c141d3868723ca0eda1d3c9d52442408438286f7074e3bac9ac8773210a15fc7b3867b067250824eac705284a1c1437b82eb05d227541a2834b0afe579433d9421908a178489d9421092e502aaf2c67f0abe15fc77388a51d4f3a9c2f049d58e0a40841dc836b2bca198c335867b26b215fc2af880b108a2752af2c2eb1dd6421645286570d4a3472839d073210a361a21acfcb086a3f3a85ec6570cb2025c39b50b786961c0c1de4243a0e2090a7e1c7050e86505c7d186f69f033d646e4815d1d553da685e90b7089a368a753cfc12bca4fa2744c34b298a38f26a2d1771d120eea590cb211d4e35141298f8096433f0c5908f68abe30154ab2559580aa565420555ef80aa102aaf6c3450bc147960e091e4abd71a8468e4ee9908a1782711cf411dd2388c3918da6abd34fa42f0522191764882af3c2571f963c2c72f8fd31f9e14e400243918c320e42af2c49b0809577602982050d5245ac2f3822ca3732b9c5728f9b15dd40b6aee8f26a05703b48dc4d71a05a40ac2178d70a7f7417c73f83151fa54e369c6840aa31f0d8c40a5089a31a463c1db4f6b9ed60da44cb507181a203840f55021a45e0bf4aed443385fa1b3419d838505fa1b349fd417382e610ca36fd08f0dbd12b61a284ac997332e42e28cc491f341c4844435386a623e48108d84abc727fc2b08cb6a41b48346c284311b01483621c920ca113362c844843520ed57860a08b0cabb357648344d7f82822f7a47cc8f9085235fa907c0e5241d577e0488097094957762208f20abb70c3c02981f2abb3361c2179072abaf1dfc9f790d0a7ff4ffc64755918b5216c45454a25944a16c42d48a28944b28942d58b669873564461785ab14ad2fde60385b1149d284650985a71421296652c85ab187129fe5fb8c9f0b5629faaeac5ab0b5229caae9ca950b5632faae8ca150b562c3a736d25527dd1cce7368f3b27c51a263448732ab9f30c41ee8c3aa8df27242b48c3a946b2e8c2d88a34964b51bc5924fe38dae216c7f145f9900217e2300c82b1002180434a8512880316bc20055918b6216a452d4fffab220d7c7ff55cd9946169c65e55cb981a468c60248b19d7222c2ae4d4111709571e2d68b68ab8b03dc0394621a7ca1882200c5a714b50fbe1f7910108015646ac88b50ab8707b4796559b806600c42f3959aab83160c9d348df8da60d3446f4ff986ce3fe2adfc8b71c024f4aadec06f1af956ee10b8b38ab73085c56d55b786be0d9459c4b4b96960d845f353af8d424ebaa69c92d085e362a45fc8bf27ef04c49fb4229917e04ac114546f86ce0d9450e527183ae27727fbc12f026a56da636ca9324e2311a477c0eb11dd24ee1af8ff6866331b449d40fd81fa0cc2788c6b51e2142be07590aea5ff03ec97f41e181f60782002c0f3000910061f78400a74717bc9d14eaf87923aba92ac5b528dd465608794d287df179c1f74de98d5637a27f1c6ad10a13d1e01d9254907b1b0441e4db180b6465269dc03b1b611fce2d887f28d131a247f1400b80ba002a477c04111dd20760da881c827f03c409f4c998b6a3d1a501c0f91a750ea60d783a8857b3264501407181ea01c2003c2bd000d4bfe25892fe83c306bc0f055b7917e4762969c31325a54ff69fe958aaa0f41b483b842921113c6e02a8f1a949329241b19506949329241b08a2697d30d8c50e4b4d86ca0d7c4cb49b7936e2d341b08be8936f0d941af8b3a92e326dc1b3835f12e12c9651a8369164926de4b98363136d56d652e836317dd4a4e2779292ab1b563452b8369169556361b28367144926f6606855b0ad2) (q (ReplayFast.packedGroup 6 0x2dbe50f85af1675289e51385af0b562dba83cd4071f32439a839c6b50d722f72513ca270b4e28a2838c5ad181941160eb8a2a94b34b3c8e58c5514b2326473d502d8f9653c2810c2d526553fa632e86f29fb753e43bc8bf10cba2f9a7e1c66b1f5717ac93f4f9984d2059c99d4f978d56490431b945518913da670a8a969c4343cc6434b739c422dcc5ab4f578d5a52ba5b9ce2116e5273e4e78e1514c529be6158bb70fb629ba7a8c4e307e63d5a7a3c35f10821bcc3e287b525513cf62e08f1b8cc6333277dc7b727fd392e725816302be33fa725cd2b02c2392a5cacdab12da158c5ca4719a59e24d45ca87191b553ba61f48fa09d4f148caca4e7ba59e16ac978837506f6539a62ad3a917252fd65fa8c549cb70f6c4768dab12da2ebc5d290cf0d6615ac87b4e3582f21672344c68912d9371e2bf8dc69c5f17aca728ee70cb538b679a88569377291c0eb89ba9b833cd45f34b9397260dec1ba8be697272e4c1b88ba29957160c68f90aa992b34a46e08f2097eb0d841b28bf498ab2d1c1af8b568c2f186430b8fda874f38748548487212d0b362f882cd074d2fae3c882a6969756dc5a54ba78d7e1bf4a66887c972b2e9c1bd8b9517d52dce1b38a3096c70dd49e84b5f96e6197432f8b6291ff23fc62a866116bd31f6a5d82a298f331f464a8caa96e72dcc3308c7894b34b3c2d789348803100452c4c9587ae0f6c64a4c7d87b20f6c63e4e298cbe328a711d5a920b938861b4836514c538560eb8c4a8d1336ac49a856914424b3c68b8baf1b5637c449a865f0b5e1a226f8cbaf2ad636aa6e3c55f20b937062178f229b6b1a94678861098cb4fcc1668c649b471ab493b4d61a05a34a26a2d3f90ca9342623d943298cb1a941d393f2984f15a44ec49e193c216bc2d3897a93af05c44bc43a788ea196a1d0c9d70b39090e6c58f2d02ba3a020d0c563190101c61d381a1048601c48c388d680e301c412181a1163e36e480d86df07412c7e38293670ded0e863828243034204ac1d086cf05fa406c6dc8071163e3e5c97195dd16ef14fc19f4b1f83420e84367901b05fa090c0388133025636e468f858325c657746328d608dbf00ac11641a1848601c436f87050dee0bac6eb8f1703420a940f28e5a90d7568cac546df848601c41d0886b0dbe235a435c24300e20e8458f8b7702624e3436f858310d52dde0998242963f090c03883a102660c3c09586a70d4238f4ae049a39daa183a4cec2fd1a3922ce58f8f5114a51c3e54d8cc5184e56bc5f147079cf6416c18a8fce8487090c03883a10dbf1b1c71e424380e20e8412182eb0dbe36e480d82fd0d9e1c1c2c195db23525592383c6cf05fa13dc86882050bca08b236fc24305de1c1403886df01c61c3c36f80e31c5e090a36fc24305d60a3436f807107421c1c17582e905de039c06387050772160c77785528e0f0e8417582e9051a0bbc07385832b111b7e121870500e21b7c071913529c51b7e121807105d60ba4177828d01ce031c1d087050dbe0ee477790870aa51b7e12182eb05d20bbc14680e707421c1437b85212b1114ce9f6855284871c1403883b7077a07041d081eb019614cc2c1824320360bf4868812f0e6d14ce3828071076e0ef40e081eb019644d41d082431b72406c17e86cf0a6607cc0a8833309ee5264a8d90a08a671b3c19f82011c51090e3828071076e14cc1de407180e2090c1d7c5bd0f11090e03882430696235a121c07113aa01c4459834b02e704cc2c1407180e20d2c1a283a102e6090ca658d09075e45242c189a2875f01c41d7817304861ce4aca4243a27622cc0b98071075e0d2c36f4173848605cc038834b0e0e147c2c14173861a184c12181730a4610120b9c99d02e60d2caf6499d80e2090c1a58fc10a42160a121c30d133a0d1412183a093470c34121c2430c192676038834b068a22cc20285251f823ba2459c34b068a21ae22185e080e30c34038472380ae4e3236fc7390b05110e9f4908f08861b7a307c5eb0f6110fe2f588b281370a04227809a886726745bb85671345090e351869d273901c63828070817700c42054071868a01c4838834b0866160c68f92ab04862c847e191df017501c61dd921d069610cc2c1807107421e248ac8e2d1c56154a219c73900e102ee13e84ac80e30d2c38280bb0e0a01c41a2928b07460d2c2198d1f2556515c1218db5087d12b66f88aaa887f2c8440890951d1e3fa418a8abc88671c140389135222a41c4256812f026a10cc3bf8d550c2110ce09a812f07420c2425683452a5609243f58d5506960d142f08433074b1c8c4c74071869601c405dd0870b0501c61dd921d06960d141d08393074a347c955945704862c8421f804d017609fc3078e8f1b463fa482280711e7910fe1a58d1f1642515c90e83a1072610fc307c8112352183a21fce8f1b463fa48228f3d1c4201c67cc82af02ba01c21d2c135074a02ec8df8742874b04d409783a109ee0eec90e8309095a0d2c1a29391074a46a430643a5877648741c99417074a0cc42d98525293e1a1c3f5942f02fa10fc6a28c6711fe21aa6a2c723132226241ec8e228e4715ac58d443f9b923aac7ac8e351df6057439143a1a1860e82219cf69086610fc2208dc88867370422390da87430e84398925108652a862dd85bd08092756099840488671e2421983a10b76) (ReplayFast.packedGroup 6 0x1ed438d8869203a1acc5678abf142e34941bd94a31622482479a831d8b820c7217fc0710dda1694aa495b320ea0f4cac78e272a6d0ae62a782b905fe1924322863f027629d4ac7958285ff153c15c85a5144245d417f885910ae218c49587af0f96170438688152a9a30b4a088a2506ae2dba40ac2ff125617048ba8857071228841a68f85042e289444981df1cea205479a8a35132a2874a77815f1ff1205659c85b1143d1c36aa08bf714ea3cd4ad842b985721acc51086ab0e1a472c434864521da2ebc37e86631f56264a15cc2b90c8a25ba15ccba5144253f48ba88630f961a2440a8231a2ea215c3d188590f5e4b0c49584c10d66523c17a8779063609a4118877311be0ae2386ca210d561c348e586f310d21924322863f0f9643b409d8baf22e617043b0953f28222e2a386ca21174a53f4386896f8c7e3f0c5c588df8cc2324a386c6b30d5645d4495885910ae218c3e586890e1a2056a7c941116611c3687687af05ea3cd43bc8e2104d23aec2c34689980e19845a1454fa57e2acc3598a210d5614a428482bd241221dc80e86f310d2170433187cb0e361ed4344870d157a0c762ab86630a520bd418d831d045e186409c91af0a9e15a4582470d95661acc5108abd24660bd479a831b063a558430c91af02be5032344cfab2b2d0af6a7e82bc8a131acc8ba924110b20af4983865d15450c06519948f145d0bfe5108d17259e2e4c3308c5485130a2417f83010a1222cc6f48b8d150621bc40386890d4a22cc6f48b8d150621bc40386f30f6a1c6c9cf8981136a0dec3bc88770d1709a47bc468994a6304460a900b13810c0617f8289171a22cc18086ad19910c0698c886918461a2c79a8bde85ff0a2417f850914b20e241a68dab2b3a371a17fcdb50a110af6556866115f10a2646f828905fe20541808689057a22d4aa4954d0f6e523c10b8b6e857b1acc15e8a4913f228ca15ec70d248218dc15e4689945a29d44f2901c86031acc5af877729fa0c022b1d48f16510c063768b65162d0bfe17f862b0a110bfe28488df05120bfc1808159048e0c2435987050d122a243788a33145a2a7451787b70466158c10b8e5f12de0504a478b3c95131acc53c8efb257e561c988870f1e6a19149a84a79a4821c349cb86451ed51a2636194fd272e53f4a9d8efc8513237c284830105fe1a9435086891a8a0a243b982091ac51a2651088df0d66142417f86a121422b0c5be94fd1df61a247cb48df8a12237c52cd59d00e109766a3825d04a235724f4d24113274e6480e45099326142400e93a1209241fc4f449f9953a28bc71387b7291e0f74add49e980e215f48134993825e14224c0c9e9193652345e448158e0a17ac3b9891924fd1c3ea5e8c048d17322c3458a9b152229045448a790d5a0dec9d5468ba73e1a2c35688690f461c3c5e8881517b11c3e17a837b1a4a27e418e468b8e1e2f8c6628cb90d160dec0b5858c8a13316c28446898d6639ec5ca870c8a131b442848a591be255b43448071026e011c2be84608d131b442848a591be20a261c4949702b204dc955834d008e091c1448dab1f0a3f1c6be8e75049e264a144c247069a0e2451086891f0a3f1c7068d7d049e2604a158289287240426f8c6d10a1229649d0930b00e1296609a873725291a265d28df114b114269ea85bf0f124f5428483890d1215f43bb9430a7ab1b4409a93a10e0a146e37b851b2a39142636885092742569c038530ba556426c30948ad82560bf410f93f51a4e051c98540d981aa0362284c5e50a11036604a80cb01ae036486b911311594f1604a88ad806e024445653bba556091277dd2bf26223bec10b8a24a16713742315069826e576c08f9392954f1cdc04a8c7c915b0a043f588ac954b138c22e4a05a436471c1524981954a2814553898121662ac27b5cf6b16353186630906896072c0c6ba8b10984b2e2c1b08c249c87013c72153b3a0ce34129d4d39117b548764c78b010ad248728d1cca52346323a9cec6b92b954e465e291a317794e3642087a5276541ce8399240a6cf15a44df4f878d720bd47c34be9942a0d8c5664a3394660d845f453358466306a995c35f06ce282224fc0d105ce0b2c6d682a5093e1a12645cc8b152216a453c4c8b8b6216ac64552f19d723ba466c527fa55609f293bc2171b4526d65e88a41201626d2722c2eb00e2089ca5293d51c8a184a932c24720965242032c3dd00c948d6187821f1f41320e8b38ea496fb2c5c5ed8c47198e3c4460f4b65a2b6216440087ed19062df45b2864525ed320e32f866119052dee11193e68ac74e5c10b89a10ac62dea7b5cb0b0ac6263a4b7cf6b12dd48868018fad2666093489c90529cbb3c1c72e815d1a91284650885ab0b5e2bfa450c8a11635487658b8af716024e0c8d1493b82d624ea906c5b50f113bee98c8efb26213cee65383dd192132c679d946493f332c40a089f89d7b16f41e6847308364eec9e2819b12463af28dcd1b91895142628486108f7f16ac3df50dba0ee41b4a69950698f30b4c86d4c3d8d5e30f2630cc7918c1302e04e8c0aa3cb09e463e51b986ce0d7c52951778cae19642f8847c9bbf00ec6ef514987e23e82284d0390a1144d6026813687db04d41f68fa0a23315f4abb50f78102195a86dd2652836167285dceb9214334247d0508f8d1e368a842c5df0c45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43b43e586fd20420e62035c8b103160a34824823100d60bf41ab90d12622259c14443578316412453a806b06060a34460428986062d4c8e5406b83164124035931106ad01ae14686d3071241240c58baf05122384a20806a86af0a34824818b0bda2ebc45482d505520a8c10e820923961fac1ab42319162062c1469049134613dc118940518da1a244b3c135025e2a9a344c3030dde41243444231a092062c45886ef051a268c4b38baf071208c45048a350f8643b43e387a70f8a1ebc35989bb0dfa198c71f90bb18b6565c91980cd02d618646614a09942e192431f8a6d2b1e2a624b3c6d312ce0a224d1c6ef1162062c1469049145a0c0c36782fd141231b468d92ab22161b6c1b588630f960e7c16a82a90546013413b813713460914a144689a9ea1a22516c6ef1162062c146904914122ebc1c48231146a1f1c3e1885b21da1e5c3598a2d27321bf43519354946b0e6416a8b170552096c12f821d1a7d28b63e387c310b643b43cb91730aae493c9cc4231a092062c3778c1f162e08c45ed4a09831641245574a079102495a4ddc18b20922f6a460c5ed239522c61469049188e062e0c5894103160a34ada489fa9f61b6a289c3dd0a25062e146889f1162062c18191cb262e1c3ca7a927114e522c645888c103160bf444f828d29fa04d40978aa721a230c44ee8c0528d23202460d2af03160c0c8e588b1255e227c1468c770d6628b461894fd24e20262458ca73113f062c181889f118256442d8897d22ea218c3e592bf11620a3498b870f1a120dc4a7a8bfb2586411433181351c7e2ffa4d5c09d20f9230632e818b06064abc8e5489f831619742d4c30323950bfe2f593e2857b16c4523418b8316250414695b5031716a432288c1140e0bfc4d586b90dae216443187af0f960a341ba889f0736062c15e49ab851a28dc8ba8863172640b44d542ff940e23042d4864522ea472c43187cb177a0dd41cd864522ea218c3e588590f5e412417f92a91375281e46085a90c8a0a345d19175140e215c6168dc11871281e14688c1174616a4322904922ea472c42c87af17ce3f6c1c5948f04d2198ca508c349183281c2d888c10b521914ac386b90dae216443187af0f96227e1ba9411113e4aa4526489f8da6227c14448c18b52191414688c10d72281c2d88c2d18721b5c42b8f351485281e2d4865d0c8a472a460c65d0b5219141468a35239516a657b865d0b5218dc14681d9a62a2b6c55e8a15118223140ec45a9902a55242d885a9140e284c35c8a091c5a1b5a40ac65d2395076635587db06ea440c0ea81d9102a482415984c10e8d2be63558fe30d1e3fea55fca3d06c62e62165c0e1059643da557cc8d0cc22e121ecc3d918bd139631d84e4955b0bf49d74a83803a2a0a45fc227117d2a767ae8dbe83270d8c0c94a9b8aba2fe2389c42d0e2514ee12a853a951303ec6c94a8381aa55ba4fcc9f91ccd29662238d3a8f2306a475940d980360362146c28d14b22a0c3c890490c8a18dc6dc86ab257e241c331866b2b2e286457d8ac10cba528a541c28d05d61c1434094170cc64b0c1b5919f1b5129661468a590f220c0c146904905d6520ca0b8209043a1fac58b4a599b724124646828d14b20a343c8c7050f22505a52cd417043a520c104826905d6412452c8a830fd6285a541d48304120bac8248dc30fd62b3a52cc6ef209245d442c87af14b21de45ed4a59a092307a523d08f24810a366dc8c5b051928b62b489dc944b41245c2460187ba16b4300494587ba181a18ecaad0c6e2aba146c31d0da60a3409982888ac7251420f431d8d66412418e921d0e0a1bdc2d290490c8a18fc5c58c93195228043308569184a407218ec6b3209248748ba885910564124369831d1a364ecc701431da2ea216418e8563105628945ba8c0f2aa6382a512d0671656523c59d4563a2ea216497b882b0ac6554c5b58e0b1811158e833856316710c7682495390d660c748398c25143e0d8460f4a1f9662523c5a1431da2ea215c3d190491fea1a249d480dd198d0bfe377831d05fd27e604980970b3d27963cb88591002279431b8645162635d458249e5960618fc6548d751985276675c84f927c526d67009554932f05449c9499581e2374a4c9c661239526062f2865b265222924b7c0e522f9237e35194d6880713dca26840307e2575a45ac5d91246133434248158d561acc43b470d839a224a2a7c9d9184e156c4ed4509982e35d4606430182d60d6215ecbbd1862501c60242b989da5012144c28920920ae415e83010c8a18fc7e18cc686030ae435982bd00e245d442b87a305fe1424519854f06020dec1c582f50d9624ac7c3831b0cc6170409c822f1f4a15522a7d17510b220ac2a78a490e1a2ce497b8569132d1c361b48cfd07ba291a2a7d17510b220ac038958f145e419c5a0450985fe45d442c87af0d660c74920870f2b0e1acc92085a522ea21643d7882b06f648cc3bc948f1256059c13485c11bce289467e83d320ea1dcc45a431d8cba197c59c8b290ef2523c134877316d50bfe8ba88570d6628b438692410d1208c45988661177d08c61bd8230857b1aac54e82ff0a120af443483570c6e153c40a831d1f862b0218ec6ab0de61ed438d901d0d660dec904831d10ed20567e195968a9f01c4355958f2b2e28645608d251e6a2c4a1abc6ab0de6) (ReplayFast.packedGroup 6 0x238613c874691630bf401480d5071a551a450c14719751f2609595be8f63020464144758b5a30ea1c5c6a712f102b603d80ad0b7a0c04369838b21fe3f0433b84251d2e1b2a1c5c07b015a0c0436993d308ea025c36542c198b60cc2056c5f50da601ec18080ad09c604ec321834d0266316c1c540ad815a0c0403d85bd270617ac3b9866b0d063c4c8db82c124de45547bb81a48bf311d41f38cf4815b0c04369807b22ea216441585bd0bea0e241a68e090bf208540568f9d0ee641844768ba51c3d1b2e1a6886a815b16f405692068bf34e840988c64871717d41c490611cb624d2180c07b0bea0c0431b86450e0a1bdc2db85bb0b7a316c9cc8b0515f60f744f2430180f604cc18085570da60e2c14682150eee187cad0865d0d721edc87c86cb1c06177410f822511764ebc3d8438b8e0a01c418e95a111c20e2a180c07b02661c1403d83af051a085437b85b718b61acc36a885910561f24180865d18ee1ab445085f9273922866448c03291e2bd23e4ce1f23451d1e2db943f13f11b2e2ab85f50da60a347d887771a0a380c8ba86cb10b24e9c27f93491c160c7238ec30d1015187ea4389dc863b4d9c60643018d664e420ecc65f24ed05ee8c18f3d0e3901ee03d8c5b270501ee03d817b0c2a17ac3b98269063a07644a095b483b345d443187cb10ae43b442c87af0d660c740ec929106020dd4860937d21ce0e6c0d784c101f20acc33487c1121224143a04301a2ea21643d78d1117a628f41808b9883b30c745d581d917dd05ee0bd86b30dae215c3d18941063a22c45d5417b8d661b5c43187cb10ae43b418e83890c3e4a44331817b0f920dd4860937d07363f9426082b301f206bc02f81ff12ba1d1a3e4c6b30dae215c876929117ba1c661c48d1103fd187e18e861f1892215c3d188a08c3f0c745d541ffa13a187c7f2417b848e3dfc106865680f71b4c18e81170b6a11dc7d38cbb02f6138c237914707a60fdc03d915901521c640ff407b822e451c2da847707a611bc35986d710ae43b474a80cf0f92188c08b831d08de535403d8e2714c22be203dc31d022e11dc2da85f500f51f2618e811708ee16d42fa8b252ae201ec57c417b822e11dc65d817b22b202a435986d710ae43b408b87c90c461f2435986d710ae1e8c18e88b19892228618e8bef15b6344406e47c98bea04ec5e68bdd063a0e2420a8d11213905ee18e81170d661f240bd87c9022e1acc36b885721da188c3e4831d022e11dc65d8b55153e523c59a417b88ee32ec36b88591056197c450817b0dae218c3e5837528222c620bdc4770b6a389c1e99147214e02cc00f801d1a8a1a8c0bd48a195b6419c62447c9822e11dc65d8b2f0d661b5c42c882b157a419c5ee4673a0f23c4c3da8663140d07fe458892b0d4652da054c4770b6a3e9c27f81ff2606203c0e48673094e02a448d808129d519ce33b94eb2aa1188e92b8f3d218101ee5d2936500f50c76311811700e2191431b86430bea1c1490689bb0f921ce497e86b327320c74450952c89bb17ac2da868b08ee4954a7282e11d9609e401a8a830ce61374ab149bb8e0a0bac943813a9347138c3a148e18cc64b1a458cecb06ae09e41e6468b815e0fdc853462380e2045c458917510be20ec38284e30f921a2c75286630c460d8c5668abf09ca3082311c6b3152a177ca3086228d1722c408b87050e7201c43e4917511c20da44d1868b16e1268e8ba8117241a22c438280710f9223841b4896786c62cfa470c859105628ac50a9067152911be23b84f91c0e0fcc3ad92a3039211ba460cb7f0b5628aa458d17510be20ec42c81170e0a48343c480710b4a16e427193070f9222c4752866311820e2c61084e515992306ad08bc522ea2164400853517a522c608b920d0f1216e45b88b7f0d171acc36c89a08bdb13e41abcf13101e198c9eb41d9a2ea21643d7838b0d161de208bc5f503b2045c3228af6822f0d5c2fa8099042a07643598b9322ea216442b87af21da045c87c86971d7609a4abc83550e1e291a08bd17510c61f2c42c87af0bea07641ab8b932586198c49584c10dde045c30a94a104d23f6ca778399035e03e415986690f8224cc4978740822f1bbc8ba88570f46217c41d8785013217d40ec835717264b0c49584c1042a24cc57b8a73177a323c61890e10466199ca5693b105b6343c18c81d503ae045c980435786ae1a242f648a9a70e01f22f6c5f503b22bdc5de8c8f291e30121abc5f518b60764a7e8099042a1edc64741d98cba0d5c31b86450bda2fa40ec45ed86ae17b434493828bdb0d5c32286370bda316c450d55d063917b603883570c8a4afc32e8abd0d7217b43698a792b1e4e0a2f6c3570c8a4afc322865d0da640749cc8fc311410d5e2f6835711521b4c0f6834d12e20e24ada8d1106be0adc78f48a98132085432e8a472b22561c8ba88571e6a52f21abc5ed0cba026410a92af06ad17b62f686890cba026410a87b7152a370c61046898cd6241a2f6c7890b4a026410a865d23961edc62d8a2e86af291c35986d710b220ac30383dd18e90266824818b191a01ae824818b01320d5c98885a9031641241ab9311013201acad686d314f10d5e1469049031617b204cc06b0cc20a340c590490dda311c37786b306ae4e5c63694450132293a1abc18b14490a2623382690cb508c6377885710c6)) (q (ReplayFast.packedGroup 6 0x1c2c0218ae30c3607dc1818b1b04b6095439841f7a2a601f438583110086486c7ca8e1d105a07dc1268219055e08d2416cab71fc91cc63988f648c370c340214321823208e681c916a80fb1c2c188804300fa20b402594372302444c21380cb02122b9481d903f206e0c841968329096240e47df861b02323adc01a852903ea08e4128830d1ef920b689c807d2436381481a903d23da042c81d878f206d01f690d823d22a6430c213807d238e018c81d8e05206a40fc81b8fbf01f612c430d882c80fb430c03e91391ef901f611e807d227240ea03ec42722a6010c11e870b24362b9c89c8e05206a40dc01f85fd090e0f042cb83e30c2a186c3e98fbf0e5e0ca47bf889d00f92b9e89c903e95cb40f40af8e70913b3bfc44e813e8e17010c571834d03a644e467c453b896214ea021d21b1c1a03b4385823d20b6486c706915320aa121c8618047084e444c830905701a212c41e084bd0ff247ec3e98421008618546568f4d1f091c2e82e815f1cea48f48d892cd0212042c814905b20ae41843858eed1f8d1cc67c9873102be0ca472b4ab7a1562adc0af83291d1504fe7c88f731f1a37b472b8f8b19e63bfc09f47318e623e4a56acad515c747b489c810b0e021a1a56ac34706124b749174ab7a156058c0af8d9922fe3a2a557c36526192a860e5951694d7024404b84a6948b360c6c485891a2927561818a46922740cc3668c5a8a37244c28d416182be058469a49139226025410189c3a27604ac84d49b5a9fa2aba489c9b511ae146e0298f9c888f080c13e8eeb122510b628d842d088e34ba4dac9c3136a01c438082031bfa09f43378684938726d4380820304fa039487f84ea936b034477349a985d60a94a418ea50cb21254abe499b8d5e48da246c6ad0cc220ac3ca884119fa123414c4987931e15a458048fb8a8e1524102482d890e443c6dd473182be058c72b917f1a7d1b7636386e681df03bca8245f78e024d62240c4af090221ca25ec429267d110e8ee87d70a7212f4670889082b705640ad801d019e444a184ce4b1d0d097612e87310885097612e8071069a0c2400d8029026e06242908db686130c24038834d04ba1b14221857b025e04d4658451b9e7210ec696444380e20d340c4825d80e2097418682a181b2219ca20425d861a430c038834d04ba1b741508701061204d4097851a84bb01c4150834d0e023554221825c85430974038834d135217dc9b790c3080a0a822fbc25d1352430caca82a0863f430c22142a18af6110a12ec25d00e20d34380831f0dee26a491790c3105a4dbc55085b7034615642bd85d118c60a8480085f6905b430c12e8071135256544cd425d80e20d3438086f70a4a26a4038834d0e020c7c37b85b318c617442dd81ed0e72430c09a8c7d0412270c48f825d1f5e372c1279004863f0c7c4d48071069a20b49b789d4905b0c7c02a89a900e20d34aca812f0a4a3a6498988ff048e20b45758a0d130e2adc56a8ae30d5a0dd452a482d80e223f4a1b87eb05aa46dca1185d9136a318c47d431f80e20d3418f89a90e622d74038857b1d3223fca948b311852319c5358c69105a274a18fc31f0266430c03889a9133517de5728987156e2b9c40881410aba3a3a18fc9a900e20d3491790c316ba0c7c95582470ab229142fb8aeb0cbe2cc22fbc1ed266624e4636863b18d10c7e74c8cd911fe17dc2e88c6303da2cc418f89c296632bac5068ab715aa247c35687da933715642bd899a8543082483182a08177007405d4a2f945e2b72594cabd02822c2a4cdc38917ca42ac84a8f931eea365218fcc6d1336085c18f49c39e7e3c146998f751eb526a6aaf92a100e20d34380830d1ab1266e4cd89a926ae270a093c0cf024d1ee606887b8964b29ac0eb8c2896273844675842f1c1d2c0e02d80611b01217642e950e824b1a7c0924af99f9612f47e94ad786064b0a4cbc0530446265c28044ff89fe14fc0c18ad72ada409a56bd14f222642ca561c2d9189d2a9e1138284946b0bf43648911025e28d414248df8d3a237a0fdc1fb056a48b254fc57722dd265e35185e70d9e4fbc4cb8034953336746d64a098d9e2822541c70509c60fd49b492b28807100c66c4a7984023e0a386d3f51d7a1c32484c6cd121129d645c938894c31b3c17e833b14c229d46eb819f075529d64c58db9203608b47ce82070e0a2374536c2ef21ed298617e86cf067e0544382901b0a36576a527c33928ba0ee2521ca1b06c62b4a33fc0810cfd28b63668ac291631b2445885730dcd22c61a486c91161244617e8a2d1222087c1424a379602169c5874a2f95ae0f6c56a4a2d85fa28bc5164a35a82646147a6833d01c2055a517c2fd050a04c409592e3282528b69558911945a503c4889412945b0cf419d8f712a2d237650383bd076e079c1c188dc93170e140a98338931326241ee898a8b8714fc2e14a25805e007401893db232215ea504c305289526160a981c31f12261246ec0e701024a3446e4a07870a49d2386c5d1264a4372092c6a30d4e0492059d3b70e1a26ea032c6ad0b5a0192054c0a922b1013e02780b293f3571c5b843d98bea315c1ee83d893cb34ac6f28f0d1e62542c79b49bb8b6626ea00cc80f1e263b2c9519361039200624a0d591128126ee27c83a092f31ab470d4941abaa3212484d2e50232504a482d3371875) (q (ReplayFast.packedGroup 6 0x346c8ba94f506e221640e987170f5e54c4253c2d502ce537484f43d18172129c45f8cc90172129c8048ec7006e16941e886f705fa04ac58d863b19961b343658225043e26e2365c6cd05fa02c49de8a6887a3129c05c9009117e3b1c01b8b1b0c76191c66585e107a21b2a416c3cd27c200d2253c0b90b4a0c0c416890508ea22fc0588477188e129c32184e30bc120b618180b9105a4d2445f80ad2b9920b605c882d110a22fca9c4885905a19149cd482d860602e445f80ad17b6188c60f887b0f5e41e2339d38f1712559c4fc8b4116a20dc441685c10ce62cbc78d8ad68ce7203c3518672905b4e3c5c486b32ace27e45a08b5106e21bfc43d87af101241e45974809860624aa3f8c1770a0e4a8a23ac47518611eee8388c048ecf0aa415180ab11c11cd60e689228e0f38c4606467f817243fc4fc40b98cfe1c1c05c807b271e3b22398c6bf0de20dec37e887b0f5e1de47cc92328e0f1c1c385c5a50f111c1e33f9571255e4bf4a6a85e50ce6530a33fd2fd255e16946db8ec9060645d442b920d21da530ca6d94d5111e18ce79e8ad68c371b2496f4341a7de0d022cad3dd130244ea114c071045239122c9c51b0ee514ee1a386c900e222148128a9f1221132e6d580ad175d123e2cc90fa880f0f0c2428ed1270a02821d0d22f1d350e460c38e18862b146c30642f180e20e22164c1cf1d250b1e3318ad6855f1afc18d93c322c5094e80581d728e907461a3825c832f0dec06e416d8d8a461c380825d0dc5053e82a8fc720ae35f4814803d055e10bc12982de8193025c0039243019211f489d904901ca034c07184cb130219fc341829b0e0a0bc2064c00701921a0c326860d0cd629e400380c90d0619343069243012e556c0cb814f2486001c06486830ca21934265866f0cd6025c306860b00ae101c21386870e021bd48a68227221a4404095859d25821b4484885410a92246c23180e9020e0c3471b816d0e164cc473786331ab61c1c29d949c82db40c482e90151c2e3ca40b68edc832f053c00380c90d061934306860b00ae490c34387010dea025c8628197080e15f48a6927d019e0e820cbc00701921a1ca8886830996193492187010c16053c0e8860d00ae025c862889307f202cc9b091970b024b840cb41d1812e001c06486830c9a1834305805724864314343870111061eec3bb4197862221147f0817998520dc45fe414f800e032434192430c9a23ac04b814f287e05e46f0414fa2021832064d0491dd603242ca92c9114903262f2860d0bca490c00380970c16015c16484cb0cf20b1c06486c3263635dc1c89151062a065c00387432486390c0d384271ece3bac6ed8097238e123c0a7942d0b25053e79981d1029e44022c9cd7d20be40447e38e0d20b60ad401c84b30839123e8e38e43294a109c7b385f524fa15f4369834b285a35f4706864b20c10c56a5290c506922e3a0cbc0972486001c30583d300ae0b2433c80c9237a1b0c265952f2592164c98d8d77072252948a89101221a1d0c2138f67058e390c23391c70e621cd495c834b03a6413c18a8a33177a186c5e28515100a20243f88767091e065c3308a1c862b0dec18a8a4d168202746024735a38e069c7b38e431dd6376c1e9821505aa1b440a781d103a63ccc39a93fb06f60dfc18a879d105a16446058a52905b1c1c3cb84b301e221648e1880109161454524901c8e6b28cc39a8a3917922cac5dc86ab189d1cd628a8809100e1d9c430879714822ccc9738bc08e63155c231470bab422f7a319c37b063a308a18acdd5062a37d230dca3d013a2cba2c8d37516650e461138007059219e4921931b1ece1b0c8de952f058e198c72182d505e24554084859102320c3419c83911a223b5a1c8ca21259e0e044b989770d5e0e422c8c09722010e9e0ab90c502a90e461cc91030f86536453b42c98bca50ea064c5910ded001e89d9049098644ac00380c905921b344638819023247e437a830d1d860ce2164d13b2092015c04b83c70bca0b22064c09709861794824913b22560f1c02b80c90593453488640c9859213a489d9049098644ac003869f0192088c6808453103204642a986d1061a08ea064d18d0402032440c8e550ee61bd471a80668593412411185e522764124261912b119e001c449811b103104fe038834c800f44ec2f28007119e232c319913b012e179432b923f2291001e09f92d3098644ec89585992092015c1e385e50992025c213845508a613a48b38923010243dc164891904f6428c86287051032146c02281ef000e15249df4007822614a471b8d110612086400390ad2082366c7468ce31ad1001e10c89e5000e05243a6912d0fc21c9412d8d8f1b320e44211425b81e601e2003ccff1d0639844908006827f44ec4658633027d08669f581f783ee097c12b8fbe83ef35cc12a8d52827f038482485e50cae089c773407d8d9e447a031c0f9051e4ba40eb82dc808707dc03e80f92436010c84b8e1d23da042c85483a70c363e5445e8735213a1ff425e404380fa086412a825b03ee03e416a870b0086486c8f6810b00c60c346f68f8b1eca121c1948f8d027e12f47bf87f90c2a3922031cf9100c63f7a10cc219046b042c8f64219846a1c2c5718219215108d60fb84cf046a116c861423595c601f42678b1b0aae0b54532421986062c6a0fbd15300fa) (ReplayFast.packedGroup 6 0x3f3203ac42700c63f3c21a8fcb085250dc7e44063822204140858fbd1bea354403a80631e1e3ff2031c10b04f6018c7eb810f1e160b340d781ad035206ac7e98fc71d8a397c97781de87ab3b9c7d942cd859a018c7eb810b020a37d40878f0b02223ef4074847509be0f52273c185030e3b1408d894689bf1c84396921f1aa2016c23085d50ca23ecca8290af15f2061c2cc8ec4897719447d944759f9a3f2c1668fd10e3e1f5c0318fd70222033c48a85290a563f4c33b88b487ab042c6a881111f7a3c3c57442cd80c63f5c0878f0b059a06bc0d681ab1fa63f1c72f85431a6d0b367e587250ede1c7c8ee807500c63f5c0858d5100b6043c78581051bea04447de80e9019e0b3425b8af91f9a0f5429485431cbe452c239c8eb1d890f5669b85db1f8e3b141cb83d4859b1c7c3eb921f0112280c0778fc71f660b342948d371fa6110c1e8d5171cbd0b3648a82118ca23f3203ac10b1aa2016c0828df5007202240878f0b02223ef406780cb02c64e040ba8fd12a2e046429485431f962be47e981af059a01d438f921f0fae280c0778781083e3f1c7d98fc9077e170c108805500690b36085827b9aa23f2c21d8fd480eb03a4787807480c7042c6a881051bea00e408780e900c609ec7e883d11fa641bc1668073088b4e042a19568859b3f2c25f83d11fa604447de82b30216354402d81051bea02240878f0b01d21c7c166882703523b121e8c0631f9204447de810b1aa2016c0828df5021e3c2c26081af1d7e487c18b8fd484f7018c7e481111f7a0acc0858d5100b604146fa80390112043c78580e9088a364438f827b1fa613040d7882684f703a4088810b020a37d40878f0b00c63f246a88039088a364413d87210e5a058c7de82cd1d8a061c47790af013e3f347d9827f00a6194c3058f9c859b1c84396871f00c63f240888fbd0566042c6a8805b020a37d401c8089021e3c2c07482cd1406209c7e381ab1cbe048416e84851f9a16640c142dd9dea0282166c4bb1f9a166489b427b8e4e1e84390872d243e3ef41598d5100b6446c7b188bd25d20a3c2428185030e0b747e68ec503aa046c75f913d09823f4a031c1111f7a0acc0858d5100b604146fa80390112043c78580e91f9612fc0318fd10872364438f87210e4e280c413872d0f423f1c0d781a903563f4c7628e5f04f63d8c974828f03aa446c16e427b8242032c8cd93b70d9e0cbc10cc8fb1a4d018e7e584bf02223ef4159810b1aa204146fa80390112043c07480cf00c608647878db12a2e4e0210cc10f1e1606bc9b08fd280c7043c7858063035e06ac7e985431cbd018e7e584bf02223ef4159810b1aa2016c0828df5007202240878f0b01d2033c0659273104e1cb43cc82191b624e040ba80630a7e15140a88f63040a0c2c6934219821635440888f0f1f7905d68d8938081733c749a740ab8fea3ea2033c0ab017205d410c80b90e16019c37889050e0e57341b686bf146e0b64130cd672a3247ba10cc21901720c4405580ad271e3b1a10cc0b9015605d60ba84770de20dec3988663199a19642e0826922c649643bc4175817202ac385806717de2b347af91e70c4502e6130821902ea02e405585a51b6e3d0c5ef80ad17b509860ba8067173209841b885a5157a0b646db8bdf29ee491ca4a426182ea1c2c5d5421997ba05d610c9187017202ac033827f02ea0c0c2d282611636332431d8a2d199505d605580b90b4a05d4130cfa72b32235a0bac2610b4a3e9c033870b0de205d46238c1f19920b641b88d1b0e2d05d605c80ab00ce09fc166821707a205d43f8847702624fd40cd932704f6554428843d1815611dc033827f0172169499d93030a3615f43bb8fac84c302ac3858b1b159a2b6c1b88633101108668c38a3704323b1c8ba88630f961c2c482806717f61c1a10cc303230e3b1a055c70b08ea4e6c9c7900900ce0b64055932d060645d443187cb24ba1eea055d38f20121c2c23a939b00ce0b6413f80b90de24df43e3885b22ea53dc32295532a72164c8e9407f84c2419a033c0b900ce01fc10c80ab00e20d14142901b043e138c3e440ab80fe019c90680670172086445f80ab1d8e0c04ae6421980ce1c1433f40ab80ce1694709407f80ce27e42d28db7201201fc9a480b90b4a1bb47d38ab51b72406ca9c8215043e04ac3db89752aa501fe1808ab52a71019e9c7867300ce1eec23a83d106e24d2480480b90de245d449592c310c6170433187cb1c7e0e643a382d5015608941544067a71e19cc365870d015a02e42d286f11d8e312c4b28bdf184636ac17a86f702562c6c1c48833044a087c01a95bf079a11cc33e84e309be139c9e3909f00ce01fc10c470da71e19cc442870c90675484638826905aa45a41aa470d92ca3b1c36580b901620f4485383d3113a20cc3e580b91d8e308c23b93d318960f4492e82d5213e31c402980a909c6347c2c182790e19227676384770dda433c65d8cca910b4e3c33986cb017202c43768885120a11dc8538cbb07a6389c6244885a71e19cc36580b907a21694376889d0e0e242c0958acd063a02a42be8885042a089410f87b712ea308244ed38f0ce61bc405c83d1094d221637b80b12a4231c49de8fc1244204c43e493a31efd129e8ba94f506e2216443181d30f5e1f2ca9884a707311b2e05c88bf07a21bc46238cc9183e)))) (q (q (ReplayFast.packedGroup 6 0x151c19040ab80b6280c055411181de060c6fa40ef81fa3f440318fcf01de3f24088878f1f9504460778fc9031a032c069800f01a204447858eef1f7a07d46a880fd1fa201d40318fcf28e2339c38f872905061f343fe8fb30ef63f5c32894b11f9903be0c680cb01a6003c06881111e163bbc7de81f51aa203f47e8807500c63f3c138947119ce1ca414187fd1f661dec7eb865101de12bc7e64271831a032c069800f01a204447858eef03ea354407e80631f9e033c33a9517023215242a3903922d60cd47e5418d8196034c00780d102223c2c7778fbd03ea3544044805b0b8201d40318fcf01d2334c23f84830912122c2438fcd1f920f1ca3c848f1d8a09c47eb84b505660b34a38871f0fca209c33481b30d76482c148818d10c90b360fa8d5101fa032c33a8055062e046439b427188fe003c0318fcf09063f342438fc9078e123c76294790992232c06580d301a204447858eef1f7a07d46a880750ca23ecc1568283059a09c40dd878c862f033c065805502320e9a166c3511f8e0eac63c411183ea354401c80fd1fa2003c03a80631f9e36440b187210e4a1ca4396876f0ffa389476283171f92044423f84830599044603a80631f9e03a406780a109a612bc088431783ea354407e8fd1007201d46c887290ffa1c8439680631f9e003c0678e73090204420facfcb01fe37d40838f0b01fa3f4400780631f9e032c0fa8fc900960c5c23f84831f9a0f1c2649479091e1614762818703520f440b78113022a547472f85491a450f463af87fd11c90c5e0318fcf0962041c78580fd1fa2003c03a80cf25fe1fe43fb91fb0fce1cb41458009083e14a429783d0851703fc6fa81071e1603a406780a1051606140c3858502ff05fc76241f5820e3c2c07f8df500ea018c7e780e9090e010497f87f90fee47ec3e9872d126254540508e5f0a1606147cf40fd801e3f2c0fa8df501fa0c5c7e4806302121a0c03080631f9e12c424384691f8e108c7154469820e3c2c0848fbd011201d40318fcf01d20ac40d691c28847018c7e78487078212c403080750b0a108c76285991f9a4aec2949360884701040318fcf090e041c78581091f7a01d4074818722661e4499e82b10226142c7e392ef008e04da18bd15301fb07d46fa80631f9e3f2c258800f01a603440658d5101fa3c2c7778fbd062e03ba1eac0d300c63f3c07484bd0ff247ec8cb85291ad50cd67de8f6308ea499c45e43178196034c00780d11f9607d407e8f0b1dde3ef46a88df500ea06ec23f800f03ea37d40318fcf09063f342438fc9078e123c76284c90196034c0688fcb01fa3c2c7778fbd096201848cb85410a861aa472f864d03623afc7eb40fd9bea35440318fcf096201d407481d301fa11143b687f904de3f242698e2508fe120c16ecec5059b51f47e6428b81d2033c05086e5022109be258848709a907d6007807501fe040c0808d511f7a11140fa8cf71fa907d60318fcf001e3f2c07f8d5102023c2c0dc81031f7a034c39387a1134a21b40f18fc6837314a42a180051cbd060e07f8d511f96040c7de80631f9e12c403a8fd510960c5a090d361001d03be03a80631f9e03a474e84de801f3f4c7e5800f1bea060c7858107021a029c13d8fcc814f041c6a8810d1f7a029c0318fcf096601d407480ef09a61fdc3968849050612ea077c10d1f7a041c6a8808900c2018c7e784b300ea03a406980cf019611fc24386510c9a3f247d983c722560ab4077878d240249ec90f9273224a11d40da8e5f00ae3b1409083a681df0a0c156806104de39640fa8f63103206ec07781b503723b140908e5e8377487c26f4183811201840318fcf00ea2a2405380631f9e12cc03a818f1aa204247de82ad1f660f543fc87f723f61f9c3288fcd078a120c48a8ed108d214e476285850306397a0c7c1af014e198c0318fcf096601d407480d319a600e407e872f0ff2207c269847f0906122424584871f9a3f2489586510b0a3ecc12585cb0d7a21dc145818f013d03f601c806903a601d40318fcf019e032c8fd921f28e236449c081751fa20464a8b85290d9e14fc86483bf22d60a12053cfd7014e3ef40868f0b00c201d40318fcf01fa21c43fc866700ea033c8fd842319da14a41e840fd9e1602240318fcf00ea2a22053c08900c2018c7e784b300ea03a406980cf05aa0acc07e8a890ff21fdc3fa8f0b243e1cb441381bb19b6041c23a81b91f8e3b146a8827b1cbe00e47e6812105ba11fc2438155276e3f2419a8f6d040a2062007cfcb1fa6003c7e681011e16040c7de80ff1aa201840318fcf1fa612cc03a80e90b863f24166847f014e12842698da50fee0ac43f38fc7289251ec76245c389021fdc3f394b0859b3f3404781011e16040c7de806100c63f3c03a82cd1f6613661568a88859b040c07f80631f9e0b3423a829d0a3641ea23acd512236377c7b142cd8e521ff4166400f80c63f3c259807501d2003c26c42cd80ea018c7e784b30599003e0808f0b01fe354403080631f9e12cc03a80e90ff21fd48fd85c3075211d466d800f27023b1420f85db8a524eda2e1c1031f7a0acc156851189763f5a273c1871d89137e787891c88eb016c3fc87f5243e0ea4001807287ab01d40318fcf059b03a426c427b9aa200e47de80631f9e12cc03a80d1090626548ab827f05060f5488d411189ce) (q (ReplayFast.packedGroup 6 0x3c78583c10b2e0f8c1d687cf28a21f5c7e98d6b0a7214a48698e5e809712d42598fd728a23f4a007c001001e00fe8f68d50804b0004889400f801e01a40e981631fa211147e993811f962be40258025007e576c28585231f9241bc01e81cb1f8e3b1404581af023203cc02d830f042a018c92480c71dd637d413f824b030e4a92031c3c1007a022c0d780f300b601a47de82b1140647f44a187cf23f63eeca8a83e5083e108432e85290a6214dc0ac897906220d3c143403f839603547e981af023203cc0c2830f0266016429f8545047200fa02cc1590afa1b2419d403f80d241bc7e48af91f960464294853f0a8a00fc6fa804d2a390096025806903a6058c7e8844515f2003c7e981af27020464079805b02ea055c36785290a7e4fc402c8df5012201343bf80911f960c3c1029165254e0a7c6938fb31f7a3f2483780252a09016608c815727e214fc3678ec51fa603cc01c81871d8a0c3c02c80371fa90166102916b1a4e0f3c7e484071f99012e03481d302c63f442228af9001e4e0408c80f3038a44846fa8d3d276e14fc05f811900d200e429486cf01263f2c187820500a6555c69392a71f9241bc13f80590f01003e17e800e804b47ec3c0400f801e37d4350806903a6058c7e884451fa606bc9c080f302ea4a5c05f922f01aa3f1c76285291f962be40c3802519f6012c213806f086a41bc2ea8fcd0b1201c455d8acb06da2b62025cec51fa600fc7e4805527e60efc1e3841f1f9a1f642c487e708d900fe7628fc7007202247e9805b080e1e047e691fb1a7247f47d982bf0ca23f5a012cfcb00d20c2c0128fc920de0f0420f87e10e52337c48e40258d4a1a8429195f0801f1a94350806903a6058c7e884451fa606bc9c0811901e6016c000804d004a072c0e28ec505fa48bc00780b50616559444585230ae2493483785e0801f2be47e5852901163f1c0268091030a068c007820f006a0efc01f841f23f647f415882bf1f7a4b247eb403f8002109c21a906f093a4d7a007cfcb01163ecc12581691a721cfc009801123f649ec136841f04fe10d4935906e8003033c00780a7000237d407f8025000237d407f8d5102063ef40258fd3014e3c2c0318fcf00ea02947d9803f053a446c6b7825a814b016c04684d8807f003c06880aa804b0bf40ba400180963f4c0538f0b00c63f3c259807501d2022407784d30fee1fd43fd872d0ede00940f080a1000200fc01c83a91ec635448e38fbd05ae0292012c0a71e1600940678185030e05fa077c0631f9e121c0778fc882034e1c05040ef804a018c7e780d308fe120c8958fcc8157083c13e40a7804a012c7e9800f23563b140da830b019e034406984d11bea02240838d51007204347de80631f9e012c7e984b300ea446c7b1891d083a0a3c39082b3055a1cb47eb8fb31df20842012c04b001e1a9c0318fcf0b0a00940538ec50b3a16d40558df5030e3c2c083810d1f7a03bc029805522363d8c1548fc9051e121c55140ef801e161401280a70096224c0c286a50d425592055c04b001e1a9c2c280a70b46032c026847b27e5029e0078025030a049a012c0251e16043408380ab1bea012c7e9827b1f96029c7e64025815637d40318fcf00963f4c259800f00ea03a406781d3035e04047e380ef1cbe04447e480250b9620943b881dd2702057c090402580960092088c48702134e1c739410180963f4c0d780631f9e074c0558df5011212cc00780e9019e04040ee81e1072e3ef40848d512702016c09181570a524de40c78fca8203012c7e980631f9e01d407ecd6d0ee102ae0318fcf00963f4c259800f01d2033c07f8103020235447de8f0b00b606bc05580ef1f8e0e5c15881e10ed2206c66d85cb0bb63b12077c1231e0102ae0808f0b01fe03a472f938125e61db490f80ee80974d840318fcf0a52012c7e480ab01fa3544139871f0fae35ac7e540ab815603f67e5804b1f9203fc6fa804100c63f3c24385291ad61f643f3872d051502ae0258fc9001e018c7e78fcb096203f4091854323363f44197878f1f8e02ac6fa40fd80963f240318fcf1f96034c06780d1270213446fa848707a9012e0318fcf0076012a077cd5100ea51c412d8df502062692025c529001e018c7e7804b01de3f442a18fcb1cbe04448a98d5101fa407c785912d22963b1463d81e7201904468a9800f019e0344222811d00aa148c09b81e705fa0e1a077c04b0aae003c35086a70aa2003c35086a7065e048c9d3404b81a603440658fc7015637d40258f0b020e3bbc7de82b101de06cc05ec0bd1d8903be6a880390112003c03a80e912860c2c88d404b9f8e074c0778d510212012c1da81110243454c7e8411181de35440848fbd072e0ac40d680ab1bea0224294800f00ea018c7e780cf019604440af8e5f23623f2c9f78061077e158a088c089111a40aa077c1ad015637d4044852900ea018c7e780e900b600e407e8fd102c603bc6c8871f0e4a4774413876f06e638941718ef71d8a06140ef8e5e815701d40318fcf01d203fc08181011aa23ef47858397035a03f47e880ef000602aa07ec1b91f9503be0b1928f1b21003e0318fcf001e00ee2588fca801f03bc6fa80fd1fa207d46a881011e16058c0318fcf082e048429481111f9203bc6fa81011e1607d46a8800f00c63f3c065803b1ec63f2c0028e5f0a92) (ReplayFast.packedGroup 6 0x121c6fa919f009a45e4785818503363b1405991131aa102ce0d480fb001e135c13940218a420082025d1d10e4100866db8580802b003c0008015018e3f240108fcd0786012c9f680b3047a41bc4e940b39fa63f2c285800f1fa210ac2b6404b818e00847e680f10166336402540f1884e3f241e1850b0a5241d47d18df5008212141f087cf0fae24547e540b38042146429085710096041c3ad4021818e3f2400a850b001e000426184eb00423f4411e85710aee354489d8fd51f960f0452c8f6301ea498468080f100a6146400780b31cbe14e47e9919703c63f1c19c86d1254e375c4b640f580423f4400a8001098613ac2b8847b0097003c2e8804a8043005400084c309d6031c285855719b211f4a0a8033006200841df83cf0a4e3f2c09680f50a5214bc2958e5f1a463f4a07acfa31bea1bd47e58557084e130c04b800f1faa118448c810124a63c2c2b68fd3227a249c0e68ec51f8e0ce41dc8e5f030e473474240c7802a003c291851d1fa23f2c07f842708aa0fe41f48fd5018e1754261823b01ea04040848893038a15344f54109834e35447e8800f091e3b140e181cd0b9e3c2c72f80f3022a27b44f886451ad1040601b8fcb0002039c04082ab1fae0eb425f92d081eb14a4297852b01ea397a063c0ff1faa11546a884271f96148c7e885250a3a142c7e681011fa6031c29485d1020f38e449140c7801e24543f0872919ee031a080c3c5001e15b207fc01500020154a1787b909d647ac2638cae81eb1cd47e940ef887201d2074d14b1d8901d69659470802b1ce423f80151e1601d47e880e9230212741f984911aa237d47e680391f9610e41e284b71b221c7c3eb841f0e02540a074cfd10b72003c7e484a90f56336434f86a309ee047c09281591cbe03a40778d51008e47647ea86e71f9618c429780f193de2fcc4f840ef884e3f4423f850b007a364438f872123ba1f441f0801310aa14b42e88fd281d33f44007892d1f9619b44e840758a1608f42918d511f924164079803d001e01cc031cfcb0e421f44a8a40158b7211fc285800f002a109c1f98e071f9212a4a2e8e5f00c611646a88fd51f9600f4a8a87cf0faa1f5c221872919de3f4c67b8fd728a23ef2031ce07001e36f488e804ba79a3f4a00ac5b9001e00542488fcd009614742cd8fd323563b142c489f280971c148ca4015925a35440078fc91f823f544d28d9e801f003c78580631aa2005433a81bf25160464a04800f1e16018c6a88015000219d40df81eb033e00961d581f0802b012c6fa80631aa203ac02d8089002a3f3c0078f0b000201d40f59105034e07040df8fd31f8e397c012842708a63f2c57c8fc90a720f0420f91fb23fa0afc1588fd7015719ec7de4025801e3c2c012807580c635447ea807508763f2a052cdb70b0501d603a8185014a02aa063cfc11f7902ae7eb8fd5006e018c00a8fcf001e3c2c31783ad15da26948dd8fc70df23f4c8ca82e9064902960258df500c6354401c80eb002a3f3c0078f0b0cf6131c7de911509be11fc6f74075809637d40318d51007200547e7800f1e16000421384531faa00dc27080750cf63b047de89a51f8e0ac416f827f01070a0c1478fb30a363d8a03acfc91f963f542138185009637d40318d51007203ac0078f0b1fae0eb425f8cef0fb21f7c3f0872d10461ca404f84df123a09fc7de8b9d072a146c7e3824b0cd1018e00792531e15012e0078f0b033a003c785800103d6486c6a8805b002a3f3c7718fc9001e3c2c0d381bd038607047628fd31f8e022c3ac919f1f7a11fc24a80f505623f341e184b9258a3b4200ac00f1e16000402581eb038207b400a8f1723bd012e00a800f033a3c2a012c07103d900566fa800f1e1601d40de8ec503863f4c7e58015099e10d40318e5f0a7202947e681c11f8e009406a804b01e202ac04140b5833e4b22055cfc71d8a19442098fb2802b00547e480a7800225aa052c48326b9020e37c8fd680eb00940078f0b248a00940078f0b076600048dd8e4103d5018e0078f0b28ba003c78581bf236200547e48025001e3c2c7ea803700c60f241e5940480c701548dd8340804b000400a8fc912d63544012844d1fa9009603181851bea000400a8fc912d6354401c8fbd004a3d8c88d92e924ce1e4a012c063030a37d400080151f9225ac6a88fbd004a3f3404b83c709be1c8439690af00ea3eca012c063030a37d400080151f9225ac6a88039090612bc012407584064fd2031cfd5000200547e4896b1aa23ef46fa80f1001e3c2c7dd8063089a137c50687270e521e843fe91051fa612cc26a809d03da0e4c1724063884e3ef46fa8089099e003c78580011aa23eec01c910515f207ac0d381c1083a0ac47e3402581e2040200ac001002a109c22080831aa100566fa848707a6133c0078f0b002a009403a91bb00c501d60078f0b0096121c078807504fe22a203ac00f1e16012c24380f100ea06140844075801e3c2c0258d51090e03c426a87f90ffa487c48e800f1e1644441d991bb1f8e354402d8089256e069c3a0824b088e337a031cfc70126025404b8ec51f6612941a88900804b00546a88fbd1bea06ec243872f0fd21fe4424894905063f5c7d986511a963f3200acdf5090e0104012801b003a01247b18fd50bfa018c7de8f7b117a086c397801503b5018e7e584870082))) (q (ReplayFast.packedGroup 6 0x3d8c66f85fd1c9d001e0028fc900060214213800f047a35447e584b7000e01d448a94b51bea1f744d28cdf225a00249244007800602147e584b7047a35447ea805d011e00147e484270a5214e47e984c5000e061400991971e15004e262803d1f9600dc02e800f000203cc0d5947723e609d438f83ad25d6209c69b82ab1f8e039c1b781c91d463b12003c003010a3f2c25b80051f9208f46a8803d1faa023c2138001000e1c7c3eb9473075a34dc7e391051e16280c055400b9cbe004c72f8fcd000a3f240428427001e3f2c48a87d90fba1cb4896914b1d8a002c0c2819903363c2c6fa804101da009a005c00f010a109c7e589150fba44b48a58ec5002a1eb2003cd51001e01dca3889a519be49246fa4005800602142138015001e015422984551fa235447e580051cbe14bc0038fcd00ea24546fa87dd1dc644b4004c19b01d1001e6a88fcb1fa2397c297804b1faa0f1c261840d000e08ec08095890eed00160018fd5006e015400a80010232001424883c709861cdc206800705960de2002c001002a02140018fd5006e00147858fcb08aa35442298fd1084e003c7e6800b038a00840c2819b001237d47e98075098a3502010c1c5001e3b8c6fa80750a5214ac4918fd28017005408c8055026e000400a808500063f5401b80051e163b140d48fcb1f9a12dc22a8d5101e6114c7e88427001e06140048fd3098a073407382ab1a821cea004c52b0042230a002c11900aa06fc0f9928b28ba07c436782fd050a3354aab903922d60e0c27f4003804a3f4c0028fc91f9e003c004800b1cbe00ec001400b82324a2ca2e88950d9e0bf410c82848007000c7e8800b002714bc7e5400b80123f2c00581b10179002e0018fd11f9e0214213800f2262002c38f80132b8a3542009d2530013000c7e88fcf010a109c00780011e1600249668fcb1cbe14bc25881ab00161fd4472400b8fae477420f8013029100267e78f0b000a3f2402a80031fa202142138d5100b200240058df4801303ec000917908fe12647e684af09a61fe43fb921f0fce3644004846a80b335447e78f0b004a3f4c0028fc9010a109c0c2805b00b237d202dc0fb001e00e4a3887210e4a1cb43b780a11db6389423f82dc80b306146a880031fa23f3c007819b1d8a06a4a33876f1f96407c2948062804b000c7e88fcf010a000402d818500b2397c9668d51004a01cc78540258002016472f811900b6067c94581bf05fa009466a4073884e03f4461405980063f4429681390b82003c02c405b80063f442e080051f92015400a800f03e6397c29680598aa627aa005c015001e1eb4273897c800b000c7e88fcf010a109c007800100b63f4c25980051e16002c72f92cd1aa209cc6a78729030a1ff40398872801706bc07d84b3001e14b402c85cb0b0a002c7628115238236843a681850ffa01cc269400b801e046c03c807302fa134c0e387f900163f1c8f4837f029501e60c2819b022237d202cc0fb001e208441287fb0ee2134c02c92f2800b0004059805b1fa6000c7e88fcf00f2397c296800f000a3f2a03cc001037e4b3403c405b80b63c2c929800100b63c2c0e18fcf00f3354405381ea80b70f4c00180850002016c72f92cd08b9016e02d80c71aa1016e7e780fb010a109c00782730e4a1ca43b787fd25e6061403984da80b3061403940039f9e000402d8003007d00168978d6a8007000c785800500b101ce000847f090e45e46fa4059801e3f2413987290ffa03ec0428427000201646fa917908fe136a02cc00f04e61ca43fe80fb084e09bc7e54005801e000c7e482730e4a1dbc78580fb030a424c6fa819b1d8a06a40ee40039e1603ec0428015001e115c6a88fcb01de06140018e5f023249e47e981af131e077466f876f0616407c2948aa100b1000e0428fcb0962115c5818d5101f6109c00781ab000a14a429c8fd301e21c94a38807300f237d400189a519be1cf415580b681e317442c281ab030a003c8eb876f28fe34347628393023607248ae940912da3f1a077c0851f9612c422b8b031aa2015478580fb084e005400081370f5a044c08f81191d8a38ec72f808b000a14a429c8fd30ba2161407791d702de061c6fa84110932106a077cd51001e1c9439e82ab28e201e46fa89a5016e337a02dcfcf010a109c00a800f0002016c7e4805508ae35447e580ef220a04dc0f98fd30226397c29c94b3112103be7ea80371f9e354407b800f030a06746fa803928e21c8439680a11db611fc7e683c727fa448a02dc05b24a6354202dc00f0002016c07b82730e3e4774053910503d63f4c0df81bd038212cc72f8ec51f8e473c66d8377137d029e0078185033a029a059cec50332344a042c0150bee0212053d0931be9021604280150b0502167e880151a3e1b747e880150ab1012e007849d092237d40778fcc8043475448a4015801e00547e780211fa2012c4e98001087a112c7e480851aa1018e295852f1fa655a472f404b804200542318021002a029c22d4021802a3f3c28580010a463f24059802108fe00fc025800f007a018c13940b3802a3f3c2918fc90096003c4e9404b88523f2a010c0210a463f2400a8fcf001e00042b889db090e37d409991788043148c7e480151f9e142c00785290042109c7e583c10166031c6a8803d009609ca063c00123d902ce2918fc90002) (q (ReplayFast.packedGroup 6 0x3a603789be81a730544e08141173d031e7a58f41085e34d2060cd7f196d02de2bb80b713fd01ae23f806a816f02fc4fd80b7060602f60568133022d02de2ab857113d621d405b85b925da11dc4f987891392215c8768c51137d02de2ab80bf13f6277432e80bd13922d6c05b40bd93ba197405e8300817f0fe489d40bd860627744df8dc3016f04cc4be40b389ca20d486740abaa4e46b41dd40a783ae1d4a050cee107223cb204fc15d1ba9025e1b391ee810b1aec8f740838bce184203cc5b10cc2214203bc077089e10e484e4077886e366203ad50d114901ce5a3837116ad018e1d6895a80bb2d8c99c405987de102a025d04d1fe63a6c7a5909d126e36ca024c3d32275011e1198000807f102497d4015808e002e5e280152832002c01f834b007749940004015807e1d2c005c03f0e022f1461d800b0f8a21ec92b86630d020b5492e8c0c80172f1461d800b06ea1ebc606835f05ea53a41aa400b994a0124651801516e2002c01d4049802a2dc4113803f0e022f148e99419293e00fc00a8b710e0235643098c3b160222fc4f1915314fa07b40eb89391e29011e8c3803e801730ec5e28b0120965064652801516e2089c1128ca30c76011c01f93710015011e5808ca5194618ec4f18c5d231601bc6af403f9602011c6518ca7002e0c040568c770cba2f1461d80670c8a00fca8f4047802a2ad45b8402186e22b5a00bcca7004230ec00a8b71002e0c0c606803f29ea019c8e5801516e2197463b84a7009229f2010c01516e200843448ca48043329c35a83030c2a00545b882eb0e0a24fc55a86f7068a36e480d8ca314ea4be4a87819f042a07cc2ef877514c20dac38488df18ee20241ab93ce802f2ad46514015808e30ec0338b01002e328c32f8217002a329c180805913a9005600b8ca31602011c61d874b069601c46528dff0c761b2400a80211789005e0238c3b0e0a012c1a48bc50e965064a4f80168097011c61d8ca700960c0c02dc071068a001c88c404b98b6012a02cc3611819012e5808ca7178a3294a478c0c808f011c5e28c0d06da019c02c8ca30d5a012c5578b0080b34dcc0238bc5181a0db41b286bf04c1012e0238bc506ca09fc32f8661194631dc02c8ca720921c0489d940b09221afc34382d50095016632f8ca3008e2f141b286b926e6012e5e28c0d06da359c1cc82690f86229487686632521011e8c380470cbe328c2f2866118ee4f64653830306ca235c8ba8a7d10c61f2c9b9839f0093075c4f14047994e0c0c1b28067239500ee5808c3b0c76185435d803b194e53dc43187cb13c63034033835f29ea497492081d705aa197453e82a9016231da01fc35f181900ee9bd8701194a30ec5e286ad00ce00ec7a38c0c80772f1461d865d0dee31dc2da85bd193a29f449d8c0c804f0d9416c802586ea47ba010cb010d3a1b14a0c80251c520082012d3d918ee198458094190043335c0338017272a30ea00bc34b000100563628701293d004e05f946d1cd21672005c9e3192e2f140a083751cd646b47f24007800e210c8248313132d001e82480070a52109c100800b0c2a31cc1888b030026024c04a8091012e00dc70c8d8b202e420483b8ee101d651cc25b87dd23f644b40a68e81066641840d98d388027002c2f1904904021404639400ba092412c7a680d7132d001e00586130c1a0ff422b91a9000e04643bf4007801600a4003400b8016012419b8b7a801f44dc2a9400ba276002ca52896a801744ec22b860907ea01248898ecd019e034c37a93db274a032400581190aa5002e2eb930502ee3782004ccad20c1001e309860d07fa25ac065877e800b1bdc380857880073d142e84001801e00040428427000600147e4800700120614005847f092a37d402080131aa208f49668fd11f96397c297801501421cbc39591e90886452c2398fd2802b0214001800f084e00240c2800b08fe001c24a8df5000a3f2402080131aa23f2c11e8fd100024b3472f852f018203b48b08f0b0fba066489680e8802751c40758dee8017000c00480051f92021400a800f00263c2c0cf800b24a61182005cfc1047a44ec4d2800a80273f5400180131bea00240c280051f920214213800f1f960f0400b8fd1047a3544a3888650e3e09fc3eb8e4d1fae19ec0418fbc802f00147e48085000e002400080131f960f040308df501da3f540208089030a109c007855708c208ec9668e5f0a5e06ac010855311d63b1408a914b1d0a005c3a2874d0e5a1f8404f8e4d04d61442010c0150eed004e0048003000a3f247d1819d03363c2c37b8fc11d8a06a47ea86771f7a022c7eb80f905661c4c7e54009800e000c0008009092a45e2004c001007e37d40048085001e00147e48003002a138c89d800b93122642004c085084e003ca38871f1faa1f5c0348003000a3f244d2867b1fae33bc7e54007800a3f240428427002a00047e6800702324b346a88fd5001604dc0268053001237d2005c0051f92000400392cd1aa200f47e68085084e003c0c2800b1bea51c407584851bdd002e003800b1fa2046493c8fd31f9a000c7e584b71faa00049668d51000a3f240078fa3033a066c7858ec50b3e03cc2c48275131a0eb433d89a48017000400392cd000a155c2308084800f397c7e680051f9202142138fd5000e3f44005804d008e014c6fa8d510013) (ReplayFast.packedGroup 6 0x61e099806683071fac4c7417f844e0c3a0bec35f29bd05de4d0904516a105d6a2080d882e31ab461e416d86ca197c3ca890f28b5036e1c98071084e036a07fd18701fd01d603a88470e0a0e2406441698cba180203fc63b05b2085c03f415f86be4e32001c4770006203a0acc58321b905362b380148297159494c4149868e28d209ec1ed123e031e21680c68273265c2f18500804f1afc013412d83822612093c5ad0a2504960b890f6824717bc53341218b4e507a08fc42721b50476169849e822f0d7c8ed411584562dea089c3752449044633a8d508213109c2194107860645d2080c2d50d0103d65bb92a680eb01d482440f3a75a2f7a078c2cf000103bea22800a81d703c49594049809203a629e82890fe5034627c90a71932066c95140a98bca0c548de8594812f36e41a2901b0a36281c46e812b0e6e29b202dcc71226a0aa2005c00b17de02a4611805b183e0c046dc8acd0c8a45d442c885721da20041a286b312161c1453a878914c216946098a4f0fda0dac00a86ff0d863ed202dc0a91846002c5f78097121603441818a5100b503460548c232092088c04b80d1184231cc6099231180a2ad45a086ab121626fc875885b00f2270c526407986d201e2068cacd1732412411186150466091c18680008153002c5f78acd0e960d2c610834917324994023400b815203a460f80d11846002c07f8c2080172b340058c05012e4dc460986150bbe18ec0778015106215744df40d181d2307c0548acd07261b4c03d80ad01a23014610928107ba04cc00a40e981520e4c56680f501d2308c0688fee81d32ad45a080e9159a0b641c98fff01d602a45cc80f3012d03d655a80eb01522e645668393012e2d047ff82d901d2472c61180f3953a0054357930e81d7025c0338133298211bc38740a9959a0e4c8c38c23060645d442c88630f2a1f2c0548c1f20922ad410a8b411ffe0b6492f80e923960a640338191020d03a604b86612a9e3012054cacd230e308c181917510b2200441586b301e608540748133015203ac00a8067063a42d2074d18718460c0c0748393137e0adcae140f3850a03a6566918718460c0c8ba88630f9621843a888591002025c4df80f3042a085c5a080e9149a062c15b900f04b2059418e8e072b0903a64df809702660054033831d1b9e03a428a40f3a30e308c181917510b22004485830d01e604c4099801500ce0c740958f9b0a1e1cdc15c8c1281e726fc1c981ed056e3c1a075c0970c0a1dd4074c3d325ea3012054cb410b26419c6104097959a03a461180a9283a2ff40758c210c7a1ad436a88630f96025c0389049044e2fbc5a088d7137e0adc92f40eb815203a46118067002a025c48590a507a625846098071159a3ee406840e98152025c38080e91842474c91480f30c3503a65fe80e90c2a03ac56689bf012e2ff403780f52ab203cc6a440eb81d6085404b890b27ed03ae10a80eb00e22fbc56680a900ce00545fe810107a626fc03782b70ea503ae054801501d62ff2080c613012d03a63208acc815304046118bfd159a1924054810918421ad436a885f0f0a025c0388ab520922fbc5a0821505b203a413341098212025c485904905fa08ac11184fd268d04260848c21159a040403880d0821304046118bfd159a19240548b990d721b5442f8785012e01c455a904917de2d0410a8c6e8203025c8c3922901dd02a60548c2317fa26fc2b080fb182502a65fe856b137d025e5fe8c1f159a191c4df806f015204045cc8097002a0f6c2b387010016301432e92f70f061f8c22880ff099e308411980b32612099204bc09701dd02a65fe8acd137e01bc0388bef183e191c611856b0db6216443080a90ea204cc15b8164820f04cc52640a9937e15ac4008c1f002a019c1ed90c723ea3bc42848c05182602a45a0410180e22fbc5668bfd068e040409989bf03da0adc03790c31a5104061a38bfd159a307c323801507b641b407ec6c905fa3fb207bc7a3105103be4df8b990e0230840778c1f29a2304c0a08acd0c7603dc9ad80fc81ef304c6108b9917fa105407b40ef8e0230845cc8a9d29a22ff46098415159a527ca1e400b973202b4611870100162ff40778bef22b2305c9b88c13299e005427789bf0aba17149c540ef8e022b345cc874b06963084a4f804680172b34323800a812f4db40b6400b9732040403d8c2301fe30843608233012e20dc842866329022ff4038800b042e2d0471f82470e31025e5cc810100f6308c07f8c210d8229342fa882b01de419ca40945f1682198c16a82eb17de344404b4101a6de02b461140ff8e0219ac6728b590d0103465f78b9918461ae468883890bd603fc60f8ab520922d047178223004e3d7c33187c7114a216c3c58ee728721b5c06881f725c24f6406440ff984617ac6888645015a045c961813d0cc6195c104863481fb2a7460f8577159a2e640c48715184208cc31d8d1107123f949dc8e8a81f715cc96e40f782820e8207acc21137e2b346098bfd2ab22262079c7010d8e1b8c1a3937117fa2b344df806f1ede2e649148c2120963f9a078c70107ea138c9b440ef983e2ff4610882b290a30140568c231056521460288010e02456474c801507b61424075c567137d002e5cc8c210bbe1904075882b290a181460283db015a002c74c8c2281d71904119878304c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd2493288c512ba011c4784113a30e332c089813303da0c0c4668f2c822704cc8c38ccb0e0a29d4527836b070a564c4dd959f101103460148031246a3ec205ec07b026602f4056806701a200549bf813b177a24cc62992d90c8615940a5885910ae218c377882b10021e8c3e5850d0d2a1a640aa81132a1249a49be8605228a18542608620827702b400a80bd26fe019c2fa865d0276052e321814a81a302f418086d327a2019c0568c312b9e0054a238c28817b02f4068816d015a0c040d98c3081a30c040688c3f02db01ec09980d1015a05b432281b50a9e2bcc43a8859100202b432280670d5606e41af88410bf6222457841b9815a191456341b58c8a18dc0da81b3836600520dacafd0cba019c35583dd15920d7c37986910f6a2a0487394e9196906ce35b8f610ab61e7a0b6c067019e2054489815481a33f0c05e81b302da019c32e938301a106ce03d8133002a05b432e830107ba389c7e18c4882db0c04056816d186106c63b380530e8d05b6056806b16d2003c0338fc302ab02b45de837500d624bc49983010da6323c31b928512564b0c43184c10cce1f2c0aa86ef073253bc07c81af21fa08cc1a6803a82ab18dc068d1cb019f0d7c005406b819e04cc0aa80d10602033c035865f04fe17d404c82150f6e0d1417e9389152a10fc484415581a20c04067806b0cbe09fc2fa81551b7201c41a282fd042a4e2470387b712122a52068c0d102ab04cc06740d180f6041c42c882b0cbe1acc181827f14424904067806b0bea01040aa8a0b14ae52fc0688cfc82ab01ac50a807b020e218c3e5885910560c0c0678bfb19fa530438780d187a60342067c0cf02170d8400540cf8da6055413f810b00f6033c33587730b26082431693a082ab0c0413f85f51b720d1410a938905fa0c0c0aa80670cbe1acc08391cb21f21edc42c83610d2a20044de850f1212303a0aac0670cbe09fc2fa815506061b3c0b68db9203608549c4822d040e042c3db8361063a1b6c94d88590d2a20042878631181d05b60aa810b06ca51bc0aa810b06c20d94562815502160c0c36d8859105609fc8338fc31689042e181810a82ab316c067410b80ce197c8e540cf8602033c35980670cbe17d44f440cf8cbe0d9462495b90f6d01ae0c2807b00d6085c10a818506060da46dc891f15b653d4005406b830a01ec18183690cbe09fc2fa8a47019e16c417e806b00e20d1480d9389045a081c8d280670b4a01ec3db83030d1e1b5c42c882b0c0e0f4c83a89092ba617b464740cf80f60c0c1b4865f148e019c6dc809922ea2164431882b0f96180c2ee80cf021617b4a5f40cf80ce0c0c2f695d080d70da432f807b0606291c3db953d22ea019c32f885910c620ac3e586030bba033c08594bf00d63122085c16d24bd033e03395d1163201ae02989d8808301ac10a804100f6197418180cf02160da415e410b819e01ac10a804100f60c0c50a8a5d06ca0b64083848d10b1033e0208a2b00f6197403582150b6228844ea4041970a198423f931116a601ac10a86ab0de621043e588590082297c50b8f5f020e28fa020c6ab189e311c16c8b16807300e409981ec807305441a68039026605440aa4039819e04cc007815119a200e40208c672a5206cc03d865d14dd0106007931f1bc604cc13f8041098613ac0858c94808314a40208f268073033c6f18133001e0544294827f1e4a00e4793848303660106791843106fa3ca47538f2080733c8c79280cf1bc604cc007815104fe06c402080391e4234a4a458523036906c6a1787b9071e3c7c49681b0836b042c29941b19a5206c42928f21192a12140d9cc6700f631620d8cfc11e323cb4158843b04be0b7a067c133043a003c0a8919f22f246fc06781b1236206cc0aa8d610bc106ce291880b0f7a274a0d8c1510699062e1a681ed1e5a05560b1807b18d9053e1758a991bad003e00783fb07f215c40a884f70266062c01480cb01aa444c0aa9043029e032c06a81e9005205541a6880b113601ec44b418b8316087c774800e8317219c099800f07f60fa470391e51f41053e3638550801f15c40a8827f20ea531c66c958f0dea06c40da81b903660d347fb9265001e0e240a7818b1b55003e96a917f001d06e683a81b503621bd42b8830d284a4b5c42e810f08b906d60d8857119b20a6c8e38e07036a138433d9176836b15c423241b3861a23ca0d8c1b10d8e1c520d8c15103620d342b88aad061d06c61759075298e381c2b882a9043a3e8c22e41ad8e0a21fa0d5cb2523c506a632b94f30cb5054627b94050be217cc17e843f026a04bc7d091290196035406b886711760e3486b830d2806260a00ec1510d9e007472941639ed227fa00ec1630ae21b3c28181510aaa06a4824907f08a6046c1828031003a00a401781ab068606b417f8244835b038407292a30bad06ae6dc81cf2836498c16986828353058c22986cf0a0605442aa8305006200741868d031412260c0038f4d0c52073c9538683256e375c9314163806206a409795ee82c33e040b08162835300742818151060a00c436781a91a0628249e58dd8835305443678e53068e4a7a049c037012202540498fdd204623520cec5df0c7607620ccc20920c60a8a0b1cd0b02c639420c8ce770d2a049a028c40b00a20aa20c7d21b25aa0aa20c6c2cf20c60eda0c5c07b175d) (ReplayFast.packedGroup 6 0x4882029c06b16b9013e4e981ed164a3cb2025c173286a04cc68f401f85fa0c3c9bd801f005f00144e982fd26f60c3c574807102a204cc2c0888303da48841948160803f00144e98ae900e2160c68f8dc924423464194832320a60584655810d03e2070c37c8158800b001400f831e800b00141a3801f00e216042c1813302a207b418690c3018e008e8248058800b007c038802f06a619b40118c95242207b40968133033e0012011c28500a6007c017866d06a6008c58980910096013c099857b027200fa025c285005e007c1a9866d00462c4c02a82fd02fe02c402540559f46041495681330149008e0118133003e00bc33691870b0500fe36782fd25c603d2011c03f003e00bc336855706a60a14038891f00962a9c0bb92b51ae20a4416c8293230e273c2c0901d004604e2025c071123e007c6368647023d00fe142801f005e19b41a9803f01ae014c03887b9009616040b1858302720544019404b85fa1b2474c867120d100fe00f802f0cda0d4c09987b926de160a017cf6f0509007e00f807100aa1b34017803f0652469a01fc5e30d9a0bf49a382fd20722a9c28e95f127fa0e34a208092805f0154366943705fa048c017903900fa00dc036402f80aa007c194934d079623dc02a801f065218bc9a683cb00ae048c366943705fa01c4422867b0cee00fc02587eb0c9e49ac017809b095901f683b8d8b087223dc84640578d9a0bf41a380fd222e22c428b8feb0d51015602a9437003e0bf48c38057066201f409987550d9e0cb488c407d803e50dc8c380571d4e0bf403e86cf065a37aa03ec07103da565428e94371d4e211481c86a9263a1244a1991092476220c7ac8dc92196247c03793cc80af046402a88d7253e04dc422851d07fe50bc0ab86cf0a9613149f685d70196100a01fc057007d01b681c8fa11fd901660b1803382ee01ac636401f81760bf400f86cd024600cc81c804b286e01c402a8e330266148c7d080950122032c06a944103d20a040b08886809740e49e48fed10ce3e82019c01f0d9a02ec17e8033026604c481c8e32806700dc02a801f01760bf48e99595025e1474399401f803e148c00f810900b1007e05d8059068e50dc17e8845003e0c9c191803320923fb2019c04b1d5200ca025c13300e20e3435183cb00aa04bc7d08f4f0efe3b8c038943706620a9c0f681611d42060a019d2951d5e1aa200fd437108a02ec02c834705fa0c44068834300fa1a7400f800d286e21143ce80710066157c150804b27ea0f1c306833120064ccc85590cd1b923aac7d690d50576263c03681b70ba612dc8d0404b8c1a5652019c1330a4a00cc7e080d8806750dc038914907da0cc404c89ff03da058200fc02b0066007c099860d0a4a50dc038833103da3f0402540d180b20bf419580d1048a00ac019820d003e147435440d180b20cac05d82fd01ae08fc81c8fa1209257ba05dc30d00b30bf403880590d9a4b9419e8241071a0c3c45781b301a202ec3048a25222d06ce12086cd286e0bf445780d1017604e42af857f2afe4232068c2fd284e034202cc2fd00b20cf44c183390d923dfca6280571e9a0b440d988a525c5016617e80590d920cfc8c2937a80b30bf418782fd230a0cfc367943711f201c41c6910712de06cc75089a5131e06d4111805900624fd4944880b0a4615fa0dac07106621c8c1218133251106cea1b817f066241dc6c584392a8501661f784ea805f3e84a2093c4803f00bc00f8059269504261a385828137026c084419ba09606620b6c70325ae3a220aac1b90ded053e2e28bcc827727cc0eb8c408237087c120827922f503361a5874b0075031634c880c8187331c58b823317b5023e2c2800f264a161400785d1030a023c0f6808f02d63b7c667800f017e0d141d883a30e723b941bd8be317a22f0432e918e811f05ac76f83630b56003c75a808f068a32dc5ef84f506f61632047ce1513fd02363578710811716dc3c4408986ca067203bc3690339012e0b0884f0096274c03b84391af62712006c13b01122164083800c810f0d34000400d801623c4045808d010e04ec359919d011221643d2800d018a030c0668d6702aa45d2044c00b0f5e05b4043c917010e04ec044811b010e04ec0478c5b12ba53dc464411b922e046c462813b010e53dc62d895c811f021c083813a8113041c1804087922e04ec043808b011206d4382808f241a255c18083451b7229d48de8a610336293c0a7829d2b263772047c859102e1ebc415813b011e36e418088f503662432047c00b0276023c18081b311e9023e3c485a5042a1c1409d80870116023c0468303068a29d45308a4f06d60d641ae86ef0d2e1a64301858f129d06e62f280bf27b216fa08dc11b027506d609d8859036a046e181807120362ad46dc8223010e1c149f3811b088e3b4a0dacab50f5e1e540058071209208540da81b311a506d60458089011a0d841ad8297052a0bd433082d511d21c1494341b38116023430e41478d9a4f040a38034833717d40458089011a406c1a28db91f3a37ec76791210336464a0a5c6ad1fd104ee09d89170016022c046840f0f661d941af89630296022c0448701114e1bdc2d2819482db022c046840e8297258c09d814a82ab106430c8255046d052e89381330116023c04689171296002c00a85cd081d04ee4b1834b0e96)) (q (ReplayFast.packedGroup 6 0xe4c08388630f962a2c09d940d001503a603e8c4080f3412410a85e5156a1aac3058115017e4f641e98981122609a403c8a13155203a457a40798d5601e431f8b83151e31145618c8880f3250435580cd22ea472c431885b12fe1f2c4b080fd21ea040403c8a290cc229c203ccb7f0d5601e47af8c2e820328ec596853d177503f65428b790a7a31fa066c1011f6e040c1b18acb17da03f460e853b019a1d2c99a8b9681fb040c1b18acb020230647db8bed120603f437786b300f619146dc901b042a087c87c87b70bba306ca91814706d60b1c32a410381fa3edc08086f10dde228c5098a5b151a040c54886b300f6191417e8db92036085410f90f90f6e1774547860f0d9a2a143548f9b1a9a29ea081ca13020214ec066874b147608cc5474101956a03f607e8967145103f61b08369149503d611980cc81e31c140aa40eb868a001438287891e2e04741b5838515ae459c73140418082563202fc303101239e49e681a11ff230c202bce2121e6197c5b34053862201ec0298bf106222b74a478c5b1899014e02b831100f6331c1888c5a809f1f04411804f00a6017c18c4057862201ec075807b0d721b5c43187cb10ae1e8c42f883b06ea4b0c332892b12a62a4c1b390470732075c0ea805723d22c5c11993b106321a5c17b88910c4903ae31f8b1681a302fc00240b986be1fba049c9ff009a0014861806f1b560e246be408983ae402c86c9046809b013407f8092809b0134634406d8d5a197c557404d809a01c461440518cba21da026c39315d2185400280d118ce18ec0bc8389009a01441198bb480a300148258fe4809b0e4c002809301120e2438086f702f22ba431d861510ce0144119806d00760744363804d16b23f92026c2a9054601347d18279242e365c3424051872600141c48ae90c76024c0288f948113024c02a89d315d202e463380eb0112001459382330d761ab407888ff02be2cda078c0930e0200145938375072643fc51188fd03ae457c17a8b3681d701c40688c67169202e457490b90339034602a8092817316946db80928143177c1bd82f50d7608cc31d8197055e1e943d4884d107614c4312409f8dc21ba436381d08127024c04f805d956a00140388c5b00b9027e04f8b61000a17840639512813f01c40028ae918562edc16c80270cc630042f081431acd024e00285e0810f0c542ca405d80aa00143598f55013e024c02e915b10c61f2c0438d112821021e0028087165e08cc5c3405da092088c002831307d601749ef934129da5042049c05515d20e9402a88d72aea027c00280930cc601d400285e50caa44ec24890e91579027e56d800518922eac02a80051eaa0d34828409395d22af41ba954b2585015602a80eb01f9015602a87010126027c95e84cd01fa480c2ec409f812601543808923240603f2049c055039e032407a405581e20d2405c82ef05d22ad438085f501fa109c54e920301d648a4049949f069605b4744922f1e92410c11581151c261a7c34e80310c164ff43d6810101a2168c95e927f08f2032476080a104860d2c06f879d0da6033402a95e70c96027c6f140559a5236146b282b500a902861a5922f02da263c4fe897d01420334af381f881fb01c4078d1870e0203f4078410184460c348a486e908a64d6207ec0b9156a46dc74f904928161c0406484970ded03d68248ab5281502e638080b91ab20c3437440d987120324a0540b98e021bdc3808687017215d42b986c726b20c4c89d849b22864d2c183904881731c04340918701721a1c11e80d9005b00b43f540d98e021a1c06c845301e3184c305869d12bd036611e857b026601c4574851f0279034654e80eb0b7d032e2498684818f1c1411486f68177040498740a58c2e07fa04dc3f10105024e72181031ea6184a048c01f000901fe08d8d4c80fb0d1445c406d8466185435086a7127a18ec0388be51fc9014610b82150c2a17d43568b2700e22e8403e806d0d4e0bcc352893d124a2e441af8db70b4a01fc13483550f6a1ebc44086f302961f1477985ff1766497433185b91d2e0b5412680511fb101fe35d82a305aa3de48f7406d80e22e8410b8b27042a18544928b9106be1c046db8199042e2c9c8618dc50b4a274c10a85f500e22e8447386ad220619742ff8bb3042643fc03681ed164a3cba03ec6a10d8e074418740598c2a0dd411980f120b9003600691b280af00343be4055801a2a22029c00d2249013e00687408097003439e402f801a49ca011c00d227d007e2f181230d9a0c4c89d93c121350016011801f000a00bc002918718d500be1818071061a013a016c30d1349008e8c388d7003e012c1988a2d0266007c0258331060600dc0b98d1f0d9a0bf4349830d115a318200fc00515d2008c9bd90c3005a00bc09988d70b06347c1989221003e3dfc86f82a30cf22faa017c023005a430c9bd800515d201c402982c304424aac198802e80a7274c0f681aa805b008c43380052792319c17e90c326f60a144e98ae900e201540f68b2523c600b419482411f4257bc2c18d1f00a501569bd800515d204cc2c18d1f00aa0904910830318d50156011886711424fd2011ca2d0045014e781816080474dec0028ae900e2008c117904915d2319c0298c2b16c201fc665402380e205d486187eb236e49148f1802302664fdc2c18d1f0662) (q (ReplayFast.packedGroup 6 0x16402ec5b51b6d01661c489ff069a132c71192530049010e02b80430712016400a81ed0016344482f8ad512fa51ac4d740438b0a0604917838903da002c6888011279a39e4184816b00863ac202cc389069a132c82f405789c612aa029c2fd068a2422027c6a30715012e2da8010808f227c008402780ba02f402580710da60b040138053147e011c0eb89b0804f04cc013404b80e2009c5d6813300a5011e02986b3147e2eb41b38baf0e91009e0138071008e033c4e54047804e1b4c038804d29560d34025835f069a0134861804700de2b3a013c071009a52ac369879710c61f2c42b87a321da0d3401389b12b56272c8b190f1240a0e644c782c109820acc9f280f9009e160c02c8668804f2f6c02694ab0f2e218c3e5802700ae0dd4ae48b1680af01c402694ab0da60d34025cadd218601bc023c5831b0d009e038804d0da60d340138baf21862b741c495bc804f01c4029804d29561e5c43187cb10ae43b442c937d24ae430416a86630b8238fc0d8801129c20052012c0431e3d0046008802518810046038801126e2004402a802518820044381853b06961d2c0c6804b004e2f2c58480471969012e008874b131e26b407a89f6804f2f4c0088703031a17440a08027161e011cacf4025804a32f402a8010804b00448c38024805f0694a0082a4804b2f4c5878025062200bc30a819b0c7608cc1ba839307123f92017c01101fe32fa012c02f030e0092017c37516fe01b458740238d5a24a2008ccc1004a0044011802f04fe01245ea8c190096330ca478b10809700bc13f87730cd646d2017c02f00462ad465e402f804600940248b808047330405e80119982041c43187cb10ae43b442f883b10b21ebc18183110d66015c0128185009601845a788d9167e0d7ca7a925d0042223c0d782b301f21304011802f245a471400881fd02de510a030ccc1020e012c012804900d6218c3e580570205012e005805718820014660810710c61f2c42b90ed10be20ec42c87af06060c443598025030a0d7ca7a925d0042223c25380f9035e0b5433182b309821a0c270802304d245da011c37106be43941ac869705f60be40b7875d23ae208c011804b0cd20184312405780f2027466083010bea00946dc82150f6e02a41d7805681530d1458f8024814336e41a282eb084a29d4530409d998201e4180807d198201e418085f5203636e41168207013a1b3480d8db925c618c204eccc100f201ac5c140878e0a02a203cc071004a01e49ee8079004a2ad4189959b0bca0c540d4407998323304012807905d61c143c483af051a067ca12407992a22c4466080250e0a025c07e4077800a0972024c5e5010d01161ed804c804f496c73f402580f201240748025004e0d2c92885771a3a1a847a4402781d2012401386c50e2a2c3c012810d00f232f45e98c4100ce0dd40368b7e804f043401280e9009201e4066804500ee2c445c08c4314fe2f5464f82d9004e1abc98786632902015a03bc04502120094587809d188a100403b8b4e813b2c3c022810d0212009404e8b2d17ae52e403b409d961e01140848025013a16bc5138787194102761ba8b0f0d5a0094074804900da2e0c9b88b7901422cfa022c10d02120094074804900f2033408e869f0d6242fc02b811f0d5a011456c8abb131e283cad24045819a01e4084810d01d2047435880490d3e42fc0128057023e01145eb8c4517064ac40824045819a01e4084810d01d2047435880490d3e42fc0128057023e15dc022863b025a2ea46178b4f26d608cc04e8df3209637e2096c079004a015c0868109025a2cb4abd8076825b1ab401280cd0f0e0dd44cf88c11a61047e5888c4313ea330c5ea8c8706ea075c1198a550d1a457a08ec0e90e2a0122084c0e914b604248c38a3a8213284c0128a2905b201e4546865f0d5a012406693570f0e4c3c2e08a8f1cf21d84033402581d203fc084804913463104086810901d20124066945f29020b543318025265e2f5a012c6bb021a03348f78025250504368c380e8821301e465e80e902120d2c45c410981d2461c4a086ad18822a2c6428bd30276040632e87da80930124002807102022c5409f8092820b0dd40364101820201c4002804d00f204240828a8d17aa310c4fa8c9f03ae01bc2b381650e9e411a082c105020204244f08071138e00144d6837500da267c4bd80ff0712066c4fb81ed027608cc786410582020424038804d00de041452d8401002a0f6c2b3813b0ea504160268101021201bc0028105147652e45e181d707b6159c3a94105820a075c5454105820201340a6804d0202042403780cd06ea0412084c071000a013403c8a1316222b6457f8a111576263c0eb83db0ace4d8c8234105a5b60e6a080c701210e027a074c049198101e60248055198101260248079000a553c03c810710c61f2c0748101020601ac5148b3f169e52a44cf4103962230645c08bfb1885040603c82fd000a012407483451b721c146ab8f511a3901e603d810100f203f460c407980920c4c02e8a8300f1040603d8049162217949ec805c809325040818099042a03a435580cd0b52472c03d8c5b02022c445098aa915ea17940244101806e01ec31f864919860404026410381d2015c02e80e900ae20fc080c0f100f103f65ea948f18b6330a074cab501d201ec65e40e981d2) (ReplayFast.packedGroup 6 0x640108003143e2e2a013c0170da6021c0138039802e1b4c01c83130bca183402493dd010e0c5432d8657019216dc8a68c788073002c0018017007216f43c4810710c61f2c0108b8517f6311a01cc003008e54d401c810710b21aac03389b51081011e00b8705203636e436f8096807304cc00b40338032008400194f717c1005e03d80170072005c03d8ab5000631b40198151272e01b2019c00318da346c0364017802e01ec1818047006626d402f4033802e026403d810710ae43b411186b30065011e0238017013201ec18186d3068a1e242d9807d06261794280911880fb267403d4047802e026403d8043008e406c078953d1f3a08b42f981a8808f005c4a0809900f6010c51085a9107e00c40238ee701ca19bc23e8847136900c601881152a79011e0d485e51369005e021805700f6041c43187cb0606008400186d300fa553c68d8017170a011c636925f188d01f603d80030086015c55a8d1b00fa31b4036407b80860084359807b20922ad404894f710ae43b4111807e812301ec8248223156a006435980432a9e02fc701879721de00ca03fd54f006501ee00c8003198e000c0108bdb00eb523c005401998b60bf400c405f80062d4c02f4019945a3f0c2f586cd0d5213b40838075003201fc03380910bd61b3435485071daa046c03d89748123215c8768859102e000c048407f9daa17ac366807f0d5100667e180751daa17ac36686a909da041c42b90ed10b2205c0018043023601fc00c806701230044a9d858b08ce3fc4170407b8262089404c407984ae361a03ac66b008648c4048807480d731cc100884280bf4c448e54047a41a011a01cc8bb01d500cea0580c906d6438c0a286fc80534d1400840278bca009c9ec80788043010c001802915b62c5c55a8aab06ca000c58b85e5017e4f640338af70cc20082014c7050086000c58b80c715062aac57b86f70cc216940858021a03a02fc4c340038066000c01080290d4613ec27c805f0132087c01c81a880bf04cc0104029817a00a432e8021000600cc2fa8303020e054442c882b05fa04cc04c82150c06387c2ee805f1cca044a02fc0210266000c1868098807302546a64029805200840018039035a30c201cc07b000600cc014807d186100a61c98029000600842fa86d3006600e48ba885710c643b43e5800b06e24b0c3318e3f017a01ac02180b700bd01ae92e82d5111e1704a548a73190206c4628801080bf010c09992f100bd00a618180bc804302f4035800300520084181810710b220ac10a809d015230c4181810710b220ac10a80a9000629cc181810710b220ac10a80a9020e218c3e58003001652a44ee409d8052008410a8033044a087c00a86b30606041c42c882b0152215c87680031862277404e86d9002102763a38879001501ae3698016804300cc001809910ce0614014810710b220043d78303026204ac033806b0b0a00540b487ed0c3e143c28a84ed0d3213cc8f8800b191e573c90c94430042199440e406b80060c0c0838859100220ac369801100d6064400b406b820e2164400861f00d500a603e8032800700a400180430066015c369857d013a010c02b80330da615f427188b7015a36e4009409d813a138c050829d205e129432880ca8143281422e409da38e2a92014c04309c6000caef9147002200cc45b8057015a041c43187cb10b220042fa8fc3014200a4238805b013a0054a37853480b7015c95586cf09c60bf402d822513ae1934341405b80b60a8c32993c0813b1b3c17e82d505ce0bb40a9809d06d64eec1a1409d87320e741af82b712e100a602180ad09c6000c8a3801100ae041c42c8801094a486c014806b8a6a0052014c0430aae2a92001c043006602b417e85f500063f0c050801d005600a406a80d7071a219c122830d19a900761f383f700ae00742de80b10dee0106435830d27ea4ef471f401d803a04da001c04307ce0fdc0198057015a374403585b508ee48340208fa7105a1374001406b815a0f4c0838859100200446ba86d30086015c00b40198d16189a001c5b51cda0f34951880f0032000c0ef915d0d3a03946ec8342808309e4841403380661c1418085f51b72406c1a293891f6208b47ce802b217a198c5308ad706d6293a019c033008202f404e813300d60c0c36980cc808301ac05e810710c61f2c42b90ed06060274400818500821b4c06c805700162d4446d801729ea008492e888f0cc603e415985c1035e13040068ccd0ad214d400840d9800a02f204ec859020e02f2019c07b060601042fa806b16a2002c01994f48083027408388590606010c02086f10dde26dc3598169169603642b48cdd07a6138c36c80e9a28e004206cc00b169a2662066c01702d22da204ec09d164501062fa804300ae04cc02040a98cba251204ec311017901e606c904880db03bc623406187ae013202ed06b20ca162476c40599a4211740264043800a009a009c00b0026015c02185c10eee018402e805880c327fc90c89c880bb018403c40598bea01eca3680588087004c02e85d08027002c021801300ae01b44ff8079802e2a5c65b8253189501b6021801300ae0c0c036877713920dc490c817b279901b6009804300ae018608388630f9621643bb8067002e4a4c54394a9187d010e00985f526ee0522009c5f500f6010c00885b50026)))) (q (q (ReplayFast.packedGroup 6 0x7445b80e9094640bc08e81ed2556046c90d805b015e0b9c925804f1bb211948f18557002e008401c9453013900d6aa78071000a544c62d810d025a02dc03f807505b202cc005401182ce036400880d5006900de0f6811b1e51003e00780fb006e000c04580fb006e003c03d80710266062a026d1b1070100de00780fb00f613dc041805f11ae0134291830d00e207b408d8f2d1e5200dc08b8092809b235c29380710099017e0998087001e03ec03d809b218601c402f409b81362bbc1898fa0809b0d340f6811b1e423c8c026812b012608f46944093869a07b408d8f26810f01ec00780fb027e0c3c043807b1f1e33c2043cd4300f63e3c04184f70a4e54cc9f8408380f6149404980870c22020c2f48f8f1f41021e00780fb010d024e07d800f0a4246a429286110a4216ec1868071218607b4071405982620162043c30d00e2024c048400f817e021c07d800f026603c407d8003019e03ec0078091042e01fa067c0fb0266023c001810d0bbe015c00780ef0276368a043c57126a601ee06886cf02a213dc09a80cf254e36e40018151026613dc3678135019e040c09984f702a21b3c09a80cf011e04bc17e9405087e1cdc0868087033a01ea067d2a726f5026605585bb0b7a169405b80a1001600541b886af019e0244557807f117e026400140cf8cba198400188bf00fd02ae06780b68133034c27880ab1006049a032c10d00ca0424048406580ca026209ec11b28190196032800b016e0dc408d81928247295408e4065820a031c00a804b0142043409d8064821318ec2d285bd0b76002c080c0a10cba02dc084835f1ead038e405811c81b303640718010818b03144aa405f823a07b41a68523101500de080805f006e3ba40918c5a80bf017c09bc0030117042c048405f81220404a3183ff0f7250bc8e99181006e04dc02f813d0c5e19ec045413d820200dc10094272115022e46b808b12d104de080946300e10406080810d026e0fe4001813b8c76024209bc101021a043c0484101826e04ec2299251027a0404624863b15b5040635684e30266050c31d8af7257e247c0808a1482871ab46478a952b022334080413d80aa27ec09d845324a204dc38094d100aa32cc0a08311188e030c1ba83190e3622048609321018e1bda09dc13b027a003458c413d80aa2c5a09dc055021e042c6634137a30e04dc02a8bdb0c762af209ccab90c762f3a09bcbdd22e215dc0024131898642c2096c0550121032621380c8809b10a4026412b885e0132092c43b0099045e224804c80df01bc026410f8c820132085c6470099041e2b3804c8023168400840ff88ee0042071c47b00210366282801081ab141c00840d38b6e0042063c5b3002102ce1af919881571ab4a2c408f81aa019c02b80d9020e01c400280b700ea046c08b408b80e2046a040c63b0165017e087916711ae07ba019c07105d61c14344810d294a020413b808b01c63dfca928033291206b400780110ba203fc05580c71b52391c047803900be034c4ac40c79b5e002c047c08f013100ce019874309c60282019c0c70006197423f868901023dfca5282770116038c3c482eb024a16fc0958da91e2e391c0e1811d031e04c42be877700660c345904033813a005c0858a9b006504ae3c485bf294a020413b808b01c622ec17580c70e0a0b241bc8daf0382063c095812d026353243288906825b04742be871d237e0aa2095c6850ca2168ca64869f0d4e15f4ab68058824b5294040827701161e24175870503ca0ef418681a30551022e45d87b081030bac151808101c6529445d87050116138c3428125061a3c5a092cec12849022e17582a5294a1e240d18dac810352943c488bb010204944d48ea50cb217c404585bd09c211f208fc1d7023903e617a86bf06e20d7c42088692416526c0be87a5242617242e380f9063607ec873400380063322060c0030181024e0018092811f000c047411d800627fa079c00301e5034e00180d28237000c0b14073800601ca089c0030b2104360018cca8217000c521410980063cea083c0031845041600191b88207000c5b940ff80064c9207ec0031c2903d60018bf481e3000c45940ef80062e32075c0031b550366001932281ab000c98c40cd800622aa065c00312c90326001856e817b000c65b40b78006312a056c00316d902a60018c368143000c648409d8006286a04cc003152d025e0018a30812b000c5d8409180062c6a043c00311a101fe0018b8880fb000c5ab407b8006238a03ac00317bd01b60018b4680bf000c5cf404980062cca023c00314c5010e0018a528073000c569403380062c32013c003156100860018ae08033000c520401780062c1a006c6390099000e0138ab5007200cc001800d0e0a311a006c0170266218c3e5885721da009c00b8185003200840018cc712a6002c00a8f1106e2223ca06925d17b62b5c2e084c1035e0acc16d8663001a04c471f87471bee0042019c003002e1aac43f80670066002c62386b300720d7c1b888590462210201cc0190042000ca7b8cc68067009c3a1802705d6005c87f828d117646f402184e10066459c0f29424806709dc3379176804f011c0138039002e0064010800300922e6c0198be106c2218c31f87cb17f62eb43c483af0b4a264c5df4049804e00640018cc700ea0082023c0270072) (q (ReplayFast.packedGroup 6 0x15e004893480074dbc0014055a902000a029d45f0005013e0c48002809b45b400140498aea000a023c6c90005010e2bb800280831c04001403f80122b7201ec009187d00ee0048c308073002461940378012282a01ac009071100ce0048c46806300240f6402f8012272a015c009139100a600489cc804f00244d3402580122eb2011c00915bd00860048baa80030c34000401fa6e2000a00ec1070029003e00180012392003a00dc009189100660048ada802f36dc0014013a30e000a004c0030696000600191870006006c00c80010e0201549b891f7047637fc8d685770d42008490781e30012410c74494a511724b5c07380311a3a48e40d381c1030a36dc9b793b501a633a4522805d002600f479580df01b500261c480018036007c1248001002e008c00f80091631006600b82f120ae0bc400b90c31afa0494830400980361854124801905e2005c00440198006006411d40138026053a00cc01b0c2a0924031801b0c2a092400b8009000637fc907801d09d219ec8098ec1003100760018dff0d3a1a8400e8389000637fc35080550aee05b474488b90f12117c68e84970251007600187010d0e196c775830e8037000c00e82d3041600943a5801b00c62c6200dc01d04160094162801b134900961c4801d8006039407080d7002e1c040108023131e0074aa2876a80474184117825104aa50b47c291c7205100860009265003f47dc0014013802608cc913401d802e0094026401b82da000a00cd0b70711005e00c8003002e01c492880050aee38f4af588b9002d006600180170e060dac1dc819f1c25005e00191871a21004e2e28b0a8023157400a400f80061bd404f86f5001e1a1c911914108c5003e00186f50dd2003c03b82350a4a1182003cbaf0c762aca002c0550007000c0088007017e0344009800f069a220c00b4003800e04cc00580050142000c3568019004e004c05b808f0091006600c801300e60064009801b008e0dc4021401b800a028400186ad0026040c047800501de214c3ab8013012226ac05b4019800a006400980b701de023c00186ad155e02740478003023e008a00cc0ef0026000c356807d015a048c04b4005800a001c02b8136800b004c0038057001e0014075838900ee418200bc013000e003c2c080368027001c0388057017e004c6dc8345203604bc019953d045a3e74015870525ae1bdc99380c70a4a148402c4013806601c4003800f18b602fc9cf8012802304cc003c0170032001c3bb80111b72001c08e922f0afa030473e40198122005c008870500324224000801b000e15f496b80792231006e00387768033001c3bb80070022019c019801500fe024405e801909de000c9c4850f100a20bc8338053021900660088071000e032c3828223022a007c08c8ec3023a15f496b911900f20442003c0110066001c00c802b0036410c11682848033001c0088071006600646dc901b05fa4e24367898b06760e0c01f9167294a49f200cc019000e004401987052112000400e8d1d0c5603ca00ec0110e0a422400e929d1a0d00760088705211203cc0004019861e18ac00c4007802201c4824800700d60066079803a802f005400c8011068a047405e8075006601fc03386af002e002c1b094a72919006600883451f86043435d8033061a4124009c003021a01fc005807501e602441bd82f5063603dc8334011801600440148ab51bd2005c0338019002602f405b835f24d900660338017017202da009c029156a37a400982d50156019c00b88410f8a497405b4013802600a455a8fc3021a074c0338017013237a400180ab10d2484c05b8371005e0244058863b0201004e0148ab51bd2005c047810510821f14009813d008d004e0148ab51bd200440098105002e023c00a918f02d621bc4038765000a2ad4001827f09e21efc0908127032a1e6c07683df01461cbc40980fd0191004e0148ab50022004c0828de9002e09fc04788410f8a007404a80350031007604795af008e033407c40138052004455a8de9000602dc0338017013203ac1af910323c221a443782d503a6484c403802f016200542788127014100460148ab50006005401086af0052019c00b801301d602ac4349213016e440c16a84250142012c03a80ff1e8e501c10f82250021004e0108029000a00e4082835f0082026470480a9003a004a01cc0210d5e019c00b8853105e001405084e301fe03a465d83d300720432024c11b01710106082835f25ea02a2010c029004216b4357801707ba02dc1af899b011a21bc41787b5100e00e4086877304d201048738074808317ac17e8fc30d9a1aa43bb8d78807348540484035a9520472014c0290d5e0052014c0f500ce002c00b88410f8a01fc0488bfb016d005e01480170cc201fa00bc017014100a600b80a1004f1974010cab50005005e01a8017004e0b040108033071203ac09f9060804f001400bc021002e00d400180138066138c00985bd21fe02c470485f90081004e2be8012802f009c00b803301d63f0c08686bb0016043401a80030bbe02440148074804f005c01a80031f86043435d85df0cbe01b40898049004e00a617a86eb0dde08cc06e82af0f4a17042c38028802f00d400b80330e0a43fc17e83451a39005e00b8021806a000c32f807e802f00d40018fc309c61b3c03286f714d6) (ReplayFast.packedGroup 5 0xdc01884ef06ce075c0538ead0bf634d201bc0570df6538443d403580060124011c00509de004c5ed808927162a4c9908056801b008c006402f801a185431d82331b9a47fc6af40238056008c014c005002627ec4d780278c7601fa011c91313f9003e009801c801b001c001801900920026009898f00e62af45858b2906ea02240628a150b8a015a003c007009a011c027803500ba3652003c005009a011c6e48009000e3652004c04d008e00d2001c03900260014489800f0006263c017802900160144013400380f2430c489800f000a00dc001808f00123634037803f0046003484b403780e6041c489800f000a015401b802300e2462435d807b0ffd003e00290c300260174031800700b6003c0378da7011e000c04a40399226004c01c804500ba001400189fd00aa2b045688a19003a1afca7f4055800a01e4861806f00aa00c4085806b1a5501160398013008a018c35d807b00ca000c440932b0f9601641cd405580f2430c03e4045821e001403c90c3002601fc0228ff500fa26c2022c013008a015402d806f020e019c053800300bd01562ef810f00fe01ec35d80130dfa000c43d887d157e20ac41c808524561812028c07b00a900e603980392186004c002808f00a2018c003805b001e01bc6d34051800a023c03c8051021e0184022909680c3043c03f808f00f2430c00989b1177e01bc0308d8c80a3001404780790026024403d909923fe425c7ec800d018500e6009805d0072020c5608ad115f60014357801d0d7e0d7c2d68051163900e6009805d00f2430c01c808d000a01bc045808f012e363201cc01300ba01e486186af000a023c01c8d8d00de28044d989df003a1afc32e85ad00160d7c43b403980c2024a007c00f0071002600780088023003c0084075801e01d2033c00f00cd01c60078070812f003c1ec4095801e5652049c00f18ad0246007881080830104a4f408f801e1012046c00f13cd022e0078ca8810f003c5e34083801e2c1203fc07b04660dd492b8ba710fa1a5c9a14015801e00542ae803c80e7003c00a40558c76177c41e401d8cc601ec03f8c5b198e002c00d801d001f010400786f6803b0d7c356804100ce02ec00a89fd00821974647801700aa43fc025801d00e61d8c54a407f80f6316c5ee407b802601ea03ec06f1b3101ee03680410c2a527c01a80a480f3004c17840438086005202bc0d3002d00e602b80451fe9002600a804500c200e2003c009000d01de004814280eb00240b8407380122332038c009145d01b60048d1080d700246364065801255ca031c0091565017e00492ce80bb0024476405b801225b202cc009123d))) (q (ReplayFast.packedGroup 4 0x3e0028013198e2f74007802300ed003e0018073001a007c007803719690036001801f0019008e00080032272014a00bc01f00050056034800192260002008c023196500060018001002a007c65a801100e6006c009800f17ba00dc0448a94801f0014007401593fa00060008007802a263a000c003000a004c014801f004e000431d8139004a021c2ae80228003000c00b801f002648bc003802700f600bc01a824f005a000472e402d804e01ec0188001033e00b4964894c806b000c00f90071f8a00d4735815d1e2a02d40184035802648ba017c2d5005900a6001800500261aec003801f004e00a40398075007a13bc019800b8bbe002a014c23300f6495c1ba807f10fa220412f87a70f960c640ae839c804f000c00f801900130034004401780260102003c003003e001a00ac9fd005200aa003c007001b155c0278073001a00542ae898f005227f200ac005001a004c2ab804f19662c2c65a80271799003600a802a800f00140038013003a00cc010802f1226006a005c06d00160bd434d9018800f000c0038043000600140038049001a32cc0098003000a00340038049003a2f34017891319690036002800d000e13bc01a8013003a00dc01c8a3d2716495c2e2887b1002005c784804b14e500e60028007001a00d40338013003a) (q (ReplayFast.packedGroup 2 0x1c0048013004200ac00b803d09de1afc019804f0016006a004c007000a01d2003c9130006003c006801f002a00240038073002601ec008863b006e01fc5e640158006001c039801f001a0054008c0050021005600a800f001a008c004800700e6019c009863b00fe28f45de83dd014d0026001801f0011) (ReplayFast.packedGroup 1 0xc0008005002601cc003802b0066008400c8017007a056c0a0800908ae008c00e803b0cba0f740408e910cd6006a004c00500e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37400 : (runProg 6 (evenMask 217) (s37400,get4 s37400 0) p37400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h99 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7627,(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4889 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5530 u93 93),Z1757,Z1757⟩,⟨Z2581,Z6978,Z2581,Z2581⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3886,(R (R Z7757 u28 28) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨Z1925,(R (R Z5718 u48 48) u112 112),Z1925,Z1925⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7255 u28 28) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4380 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2123 121),Z6756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7405,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4751 u76 76) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1574,Z5286,Z1574,Z1574⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6841 u28 28) u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3754,Z7674,(R u65 Z23 65)⟩,⟨Z897,Z4924,Z897,Z897⟩,⟨Z1788,(R (R (R Z5567 u48 48) u93 93) u112 112),Z1788,Z1788⟩,⟨Z2633,Z7012,Z2633,Z2633⟩⟩,⟨⟨Z269,Z4064,Z7783,Z269⟩,⟨(R Z1123 u94 94),(R Z5061 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z7281 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨(R u74 Z2175 74),Z6779,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3352,(R Z7445 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R (R Z4777 u48 48) u76 76) u112 112),Z693,Z693⟩,⟨Z1637,Z5431,Z1637,Z1637⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3550,(R Z7549 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z7704,(R u1 Z42 1)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨Z1831,(R (R Z5625 u48 48) u112 112),Z1831,Z1831⟩,⟨Z2676,Z7182,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4161 u48 48) u84 84) u112 112),(R Z7819 u99 99),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5097 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R (R Z5821 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7318 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4592,Z503,Z503⟩,⟨Z1392,(R (R (R Z5228 u48 48) u93 93) u112 112),Z1392,Z1392⟩,⟨Z2221,(R Z6799 u99 99),Z2221,Z2221⟩,⟨Z3390,(R Z7466 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4824 u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z992 u28 28),Z4986,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5670,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u62 Z2792 62),Z7218,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R Z5125 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2062 120),Z6715,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7360 u28 28) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R (R Z4666 u48 48) u112 112),Z555,Z555⟩,⟨(R u62 Z1509 62),Z5256,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2251,Z6817,Z2251,Z2251⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩,⟨⟨(R Z782 u48 48),(R Z4860 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u57 Z2516 57),Z6926,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,Z7601,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7634,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z4907 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5537 u93 93),Z1761,Z1761⟩,⟨Z2596,Z6988,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3990 u76 76),(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨Z1939,Z5727,Z1939,Z1939⟩,⟨(R u57 Z2933 57),Z7262,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4395 u48 48) u93 93) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5157 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2131,Z6761,Z2131,Z2131⟩,⟨Z3318,Z7412,Z3318,Z3318⟩⟩,⟨⟨Z655,(R (R Z4757 u76 76) u84 84),Z655,Z655⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5296 u48 48) u112 112),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2310,(R Z6845 u28 28),Z2310,Z2310⟩,⟨Z3517,(R (R Z7529 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z909,Z4929,Z909,Z909⟩,⟨Z1819,(R (R Z5591 u48 48) u112 112),Z1819,Z1819⟩,⟨Z2657,(R (R Z7020 u99 99) u116 116),Z2657,Z2657⟩⟩,⟨⟨Z289,(R (R Z4096 u48 48) u112 112),(R Z7789 u116 116),Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5065 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1975 u118 118),Z5774,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7287,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨Z2189,(R Z6783 u28 28),Z2189,Z2189⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4801 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z5435,Z1641,Z1641⟩,⟨(R u62 Z2356 62),Z6862,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3577,Z7557,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7713 u99 99),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z4969 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1835,(R (R Z5633 u48 48) u112 112),Z1835,Z1835⟩,⟨Z2686,(R Z7192 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z317 7),(R Z4167 u84 84),(R (R Z7825 u99 99) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5106 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R (R Z5841 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z7325 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,(R (R Z4622 u48 48) u112 112),Z515,Z515⟩,⟨Z1427,Z5235,Z1427,Z1427⟩,⟨Z2234,(R Z6804 u116 116),Z2234,Z2234⟩,⟨Z3427,(R Z7471 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2417 63),(R Z6879 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3618,(R Z7589 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R Z7744 u28 28),Z141⟩,⟨Z1023,Z4994,Z1023,Z1023⟩,⟨Z1893,(R (R Z5688 u48 48) u112 112),Z1893,Z1893⟩,⟨(R (R Z2848 u53 53) u56 56),Z7224,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z334,Z4327,Z334,Z334⟩,⟨(R u120 Z1217 120),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),Z6720,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7375 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z605,Z4688,Z605,Z605⟩,⟨(R u62 Z1520 62),(R (R Z5261 u48 48) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2258,(R Z6822 u99 99),Z2258,Z2258⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩,⟨⟨(R Z805 u76 76),(R Z4866 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1740,(R Z5511 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6944 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7608,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7643 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4911 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5549 u93 93),Z1770,Z1770⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z6994 u28 28) u99 99),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4014 u76 76),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1090,Z5034,Z1090,Z1090⟩,⟨Z1951,(R (R Z5736 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z7271,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4404 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5166 u84 84),Z1341,Z1341⟩,⟨(R Z2160 u10 10),Z6767,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩,⟨⟨Z667,(R (R Z4762 u76 76) u84 84),Z667,Z667⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2323,Z6850,Z2323,Z2323⟩,⟨Z3524,Z7534,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z919,Z4935,Z919,Z919⟩,⟨Z1823,(R (R Z5601 u48 48) u112 112),Z1823,Z1823⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7025 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z293,(R Z4132 u84 84),(R Z7799 u99 99),Z293⟩,⟨(R u7 Z1137 7),(R Z5071 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z5794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7298,Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4526 u48 48) u112 112),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1381,Z5216,Z1381,Z1381⟩,⟨Z2200,Z6787,Z2200,Z2200⟩,⟨Z3376,(R Z7454 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R Z4807 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z5441,Z1651,Z1651⟩,⟨(R u62 Z2368 62),(R Z6866 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3593,(R Z7566 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,Z7720,(R u65 Z68 65)⟩,⟨Z974,(R Z4974 u93 93),Z974,Z974⟩,⟨Z1844,Z5655,Z1844,Z1844⟩,⟨(R u117 Z2761 117),(R Z7200 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),Z7833,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,(R Z6309 u28 28),Z2031,Z2031⟩,⟨(R Z3069 u127 127),Z7337,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z535,Z4628,Z535,Z535⟩,⟨Z1461,(R (R Z5240 u48 48) u112 112),Z1461,Z1461⟩,⟨(R Z2239 u99 99),(R Z6808 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3437,(R Z7477 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z754,(R Z4840 u76 76),Z754,Z754⟩,⟨(R Z1706 u99 99),Z5479,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6902,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3633,(R Z7593 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z3877,(R (R Z7749 u28 28) u99 99),Z162⟩,⟨(R Z1047 u53 53),Z5004,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),Z5700,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2858 120),Z7239,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4343 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5138 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3193 62),Z7384,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z623,(R (R Z4737 u76 76) u93 93),Z623,Z623⟩,⟨(R u63 Z1557 63),(R (R Z5270 u48 48) u112 112),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2270,(R Z6829 u28 28),Z2270,Z2270⟩,⟨Z3475,Z7501,Z3475,Z3475⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4874 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1746,(R Z5515 u93 93),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6955,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3675,(R Z7615 u99 99),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7654,(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R Z4916 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1777,(R Z5560 u93 93),Z1777,Z1777⟩,⟨Z2620,(R (R Z6999 u28 28) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z247,(R Z4030 u76 76),Z7775,Z247⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7275 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4448,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1362 u28 28),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u74 Z2166 74),(R Z6772 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3337,(R Z7434 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z679 74),(R Z4771 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5424 u48 48) u93 93) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2336,(R Z6854 u116 116),Z2336,Z2336⟩,⟨Z3545,Z7542,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,Z7699,(R u1 Z36 1)⟩,⟨Z941,Z4956,Z941,Z941⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨Z2669,Z7174,Z2669,Z2669⟩⟩,⟨⟨Z297,(R Z4143 u84 84),(R Z7810 u116 116),Z297⟩,⟨(R u7 Z1145 7),(R Z5093 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z5805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7307,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4532,Z493,Z493⟩,⟨Z1388,(R Z5224 u93 93),Z1388,Z1388⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,⟨Z3384,(R Z7461 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4814 u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),Z5454,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2391 126),Z6870,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3608,Z7575,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7735 u28 28),Z88⟩,⟨Z982,Z4981,Z982,Z982⟩,⟨Z1862,Z5661,Z1862,Z1862⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7209,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4221,Z7841,(R u71 Z326 71)⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨(R (R Z2055 u48 48) u56 56),Z6469,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7354 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4652 u48 48) u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1471 u61 61),Z5247,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2244,Z6812,Z2244,Z2244⟩,⟨Z3445,(R Z7484 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z772,(R Z4849 u76 76),Z772,Z772⟩,⟨Z1724,Z5486,Z1724,Z1724⟩,⟨(R (R Z2452 u112 112) u127 127),Z6919,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3644,Z7597,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z166,Z3881,(R (R Z7753 u28 28) u99 99),Z166⟩,⟨(R u117 Z1056 117),Z5010,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z5711,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2913 120),(R Z7251 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R Z5142 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2115 121),Z6751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3231 63),(R Z7390 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z638,(R Z4742 u76 76),Z638,Z638⟩,⟨Z1565,Z5277,Z1565,Z1565⟩,⟨(R Z2289 u112 112),Z6835,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3500,(R Z7510 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z4881 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5522 u93 93),Z1752,Z1752⟩,⟨Z2566,(R Z6969 u116 116),Z2566,Z2566⟩,⟨Z3691,Z7620,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R Z7628 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4896 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5534 u93 93),Z1758,Z1758⟩,⟨Z2582,(R Z6980 u116 116),Z2582,Z2582⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3947 u48 48) u112 112),(R Z7758 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1928,Z5719,Z1928,Z1928⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7258 u99 99),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4392 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z6757 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),Z7407,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,Z5287,Z1584,Z1584⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6842 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3509,(R Z7520 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,Z7675,(R u65 Z24 65)⟩,⟨(R u90 Z899 90),Z4925,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1790,(R (R (R Z5570 u48 48) u93 93) u112 112),Z1790,Z1790⟩,⟨Z2635,(R Z7014 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z270,Z4092,Z7784,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5062 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z5768 u48 48) u112 112),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2961 121),Z7282,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4482,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5208 u93 93),Z1372,Z1372⟩,⟨(R u74 Z2177 74),Z6780,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3353,(R (R Z7446 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z696 74),(R Z4782 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1638,Z5432,Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z6859,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7706,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z4966 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,Z5626,Z1832,Z1832⟩,⟨Z2680,Z7185,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7820 u99 99),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5100 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5823,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z7320,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,(R (R Z4594 u48 48) u112 112),Z509,Z509⟩,⟨Z1393,(R Z5229 u93 93),Z1393,Z1393⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨Z3422,(R Z7468 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z4826 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z6875,Z2412,Z2412⟩,⟨Z3614,Z7584,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R (R Z7741 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z994 u28 28),Z4989,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z5673 u48 48) u112 112),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2825,(R Z7220 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R Z5127 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2068 120),Z6716,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7364,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z564,(R (R Z4667 u48 48) u112 112),Z564,Z564⟩,⟨(R u62 Z1510 62),Z5258,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2252,Z6818,Z2252,Z2252⟩,⟨Z3454,(R Z7491 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,Z7602,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7637,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4908 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5540 u93 93),Z1762,Z1762⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6990 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3996 u76 76) u93 93),(R Z7763 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1084,(R (R Z5029 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1940,Z5730,Z1940,Z1940⟩,⟨(R u57 Z2936 57),(R Z7263 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4396 u48 48) u93 93) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2136,(R Z6762 u116 116),Z2136,Z2136⟩,⟨Z3319,(R Z7413 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z656,(R (R Z4758 u76 76) u84 84),Z656,Z656⟩,⟨(R (R Z1602 u93 93) u127 127),Z5298,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2316 u61 61),(R (R Z6846 u28 28) u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3519,Z7531,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7689 u28 28),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R (R Z4930 u48 48) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R (R Z2660 u99 99) u116 116),Z7022,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨Z290,Z4113,(R Z7792 u116 116),Z290⟩,⟨Z1129,(R (R (R Z5066 u48 48) u84 84) u112 112),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z5777,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7288 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4494,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨Z2194,Z6784,Z2194,Z2194⟩,⟨Z3372,(R Z7450 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4802 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R (R Z5436 u48 48) u112 112),Z1642,Z1642⟩,⟨(R u62 Z2358 62),(R Z6863 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3579,Z7561,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R Z7714 u99 99),(R u65 Z65 65)⟩,⟨Z969,(R Z4971 u93 93),Z969,Z969⟩,⟨Z1836,(R (R Z5636 u48 48) u112 112),Z1836,Z1836⟩,⟨(R Z2692 u56 56),Z7193,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R Z7827 u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R (R Z5845 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z7326,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z518,(R (R Z4623 u48 48) u112 112),Z518,Z518⟩,⟨(R u90 Z1433 90),Z5236,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2236 u99 99),Z6805,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3428,(R (R Z7472 u99 99) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z4832 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5473,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u48 48),(R Z6881 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3619,(R (R Z7590 u28 28) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3874,(R Z7745 u28 28),Z158⟩,⟨Z1028,(R (R Z4995 u48 48) u112 112),Z1028,Z1028⟩,⟨(R Z1894 u53 53),(R (R Z5691 u48 48) u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7225 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R Z5132 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2078 u112 112),(R Z6721 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 Z3188 62),(R Z7377 u99 99),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2262,Z6823,Z2262,Z2262⟩,⟨Z3470,Z7498,Z3470,Z3470⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4869 u48 48) u76 76) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1741,(R Z5512 u93 93),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6947,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3666,(R Z7612 u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7646 u28 28),(R u1 Z16 1)⟩,⟨Z859,(R Z4913 u84 84),Z859,Z859⟩,⟨Z1771,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1771,Z1771⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6995 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4022 u48 48) u76 76) u112 112),Z7770,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R Z5036 u48 48) u112 112),Z1092,Z1092⟩,⟨Z1952,Z5738,Z1952,Z1952⟩,⟨(R u57 Z2941 57),(R Z7272 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4440,Z387,Z387⟩,⟨Z1353,(R Z5167 u84 84),Z1353,Z1353⟩,⟨(R Z2161 u10 10),Z6768,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4766 u76 76) u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1606,(R Z5420 u93 93),Z1606,Z1606⟩,⟨Z2326,Z6851,Z2326,Z2326⟩,⟨Z3525,Z7535,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R (R Z7695 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z926,(R Z4952 u93 93),Z926,Z926⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7029 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z294,(R (R Z4136 u84 84) u93 93),(R (R Z7801 u99 99) u116 116),Z294⟩,⟨(R u7 Z1139 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R Z5796 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7301,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4527 u48 48) u112 112),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1384,Z5220,Z1384,Z1384⟩,⟨Z2202,Z6790,Z2202,Z2202⟩,⟨Z3378,Z7455,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R Z4808 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,Z5443,Z1652,Z1652⟩,⟨(R u126 Z2380 126),(R (R Z6867 u99 99) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R Z7568 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3841,(R Z7728 u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z976,(R Z4977 u93 93),Z976,Z976⟩,⟨Z1855,(R (R Z5656 u48 48) u112 112),Z1855,Z1855⟩,⟨(R u117 Z2764 117),Z7202,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4195,Z7834,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),(R Z6409 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3071,(R Z7341 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z538,(R (R Z4649 u48 48) u112 112),Z538,Z538⟩,⟨Z1464,Z5241,Z1464,Z1464⟩,⟨(R Z2240 u99 99),Z6809,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3439,Z7478,Z3439,Z3439⟩⟩,⟨⟨Z758,(R (R (R Z4842 u48 48) u76 76) u112 112),Z758,Z758⟩,⟨Z1712,(R (R Z5481 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2449 u112 112),Z6906,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3635,(R Z7594 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R (R Z7750 u28 28) u99 99),Z163⟩,⟨(R Z1048 u53 53),(R (R Z5005 u48 48) u112 112),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1902,Z5708,Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7242,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4344 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5139 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z6728,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7385,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4738 u76 76),Z625,Z625⟩,⟨Z1558,Z5271,Z1558,Z1558⟩,⟨Z2271,Z6830,Z2271,Z2271⟩,⟨Z3489,Z7503,Z3489,Z3489⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4876 u48 48) u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1749,(R Z5516 u93 93),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6957 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3677,(R (R Z7616 u99 99) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,Z7661,(R u65 Z20 65)⟩,⟨Z887,(R Z4919 u84 84),Z887,Z887⟩,⟨Z1779,(R Z5561 u93 93),Z1779,Z1779⟩,⟨Z2623,Z7003,Z2623,Z2623⟩⟩,⟨⟨Z261,(R Z4044 u76 76),(R Z7776 u99 99),Z261⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨Z1961,Z5759,Z1961,Z1961⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7276 u99 99) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4452,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1363 u28 28),(R (R (R Z5176 u48 48) u84 84) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2169 74),Z6773,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3339,Z7438,Z3339,Z3339⟩⟩,⟨⟨(R u74 Z683 74),(R Z4772 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5425 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z6855,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3546,(R Z7546 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z7700,(R u1 Z38 1)⟩,⟨Z942,Z4958,Z942,Z942⟩,⟨Z1828,(R (R Z5610 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2670,Z7175,Z2670,Z2670⟩⟩,⟨⟨Z298,(R Z4148 u84 84),Z7812,Z298⟩,⟨(R u7 Z1146 7),(R Z5094 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7308,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z496,Z4554,Z496,Z496⟩,⟨Z1389,(R Z5225 u93 93),Z1389,Z1389⟩,⟨Z2210,Z6795,Z2210,Z2210⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4815 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),Z5456,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2393 126),Z6871,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R Z7576 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R Z7736 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,Z4983,Z983,Z983⟩,⟨(R (R Z1865 u99 99) u116 116),Z5664,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7211,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4225 u48 48) u112 112),(R Z7844 u116 116),(R u71 Z327 71)⟩,⟨Z1199,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1199,Z1199⟩,⟨(R (R Z2056 u48 48) u56 56),Z6509,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7356 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4654 u48 48) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1472 u61 61),Z5248,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,⟨Z3446,(R Z7486 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z779,(R Z4850 u76 76),Z779,Z779⟩,⟨Z1726,(R (R Z5488 u48 48) u112 112),Z1726,Z1726⟩,⟨(R Z2453 u127 127),Z6920,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3645,(R Z7598 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3882,(R Z7754 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),Z5013,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z5712,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2914 120),(R Z7252 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4352,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),(R Z5143 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7393 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4743 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1566 63),(R (R Z5278 u48 48) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6837 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3501,(R Z7512 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5524 u93 93),Z1753,Z1753⟩,⟨Z2572,(R Z6972 u28 28),Z2572,Z2572⟩,⟨Z3692,(R Z7621 u116 116),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7630 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4904 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1759,Z1759⟩,⟨Z2584,Z6983,Z2584,Z2584⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3978 u76 76) u84 84),(R Z7759 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1080,Z5021,Z1080,Z1080⟩,⟨Z1931,(R (R Z5725 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7259,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4393 u48 48) u93 93) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7408,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z652,(R (R Z4755 u76 76) u84 84),Z652,Z652⟩,⟨Z1585,(R (R Z5292 u48 48) u112 112),Z1585,Z1585⟩,⟨Z2295,(R Z6843 u28 28),Z2295,Z2295⟩,⟨Z3512,(R Z7522 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R Z7676 u116 116),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),Z4926,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1791,(R Z5572 u93 93),Z1791,Z1791⟩,⟨Z2637,(R Z7016 u99 99),Z2637,Z2637⟩⟩,⟨⟨Z271,(R (R Z4094 u48 48) u112 112),(R Z7785 u116 116),Z271⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5063 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5769 u48 48) u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),Z7283,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4484,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨(R u74 Z2180 74),Z6781,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3355,(R Z7447 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4799 u76 76) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1639,Z5433,Z1639,Z1639⟩,⟨Z2348,Z6860,Z2348,Z2348⟩,⟨Z3574,(R Z7555 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7708,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4967 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z5627,Z1833,Z1833⟩,⟨Z2681,Z7189,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7822 u99 99),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5826,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z7322 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,(R (R Z4596 u48 48) u112 112),Z512,Z512⟩,⟨(R u90 Z1421 90),(R Z5230 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2225,Z6802,Z2225,Z2225⟩,⟨Z3424,(R Z7469 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R Z4829 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5466 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),(R Z6876 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3615,(R Z7586 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7742 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z995 u28 28),Z4991,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1870 u116 116),(R (R Z5680 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u63 Z2842 63),Z7221,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4316 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1208 u56 56),(R Z5128 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2069,Z6717,Z2069,Z2069⟩,⟨(R Z3120 u122 122),Z7367,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4668 u48 48) u112 112),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u62 Z1515 62),Z5259,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2256,(R Z6819 u28 28),Z2256,Z2256⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩,⟨⟨Z787,(R Z4862 u76 76),Z787,Z787⟩,⟨Z1736,(R Z5509 u93 93),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6937,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3661,(R Z7603 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z7639,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4909 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1763,Z1763⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6992 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3997 u76 76),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,Z5030,Z1086,Z1086⟩,⟨Z1942,(R (R Z5732 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u57 Z2937 57),Z7264,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4399 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5163 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2157,Z6764,Z2157,Z2157⟩,⟨Z3321,Z7414,Z3321,Z3321⟩⟩,⟨⟨Z660,(R (R Z4760 u76 76) u84 84),Z660,Z660⟩,⟨(R (R Z1603 u93 93) u127 127),Z5301,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2318 u61 61),Z6848,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3521,(R Z7532 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R (R Z7690 u28 28) u99 99),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4931,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R Z2661 u116 116),Z7023,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z291,(R Z4124 u84 84),Z7793,Z291⟩,⟨(R u7 Z1132 7),(R Z5067 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7290 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z473 74),Z4506,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1377,Z5214,Z1377,Z1377⟩,⟨Z2196,Z6785,Z2196,Z2196⟩,⟨Z3373,(R (R Z7451 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4805 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z5437,Z1649,Z1649⟩,⟨(R u62 Z2365 62),(R Z6864 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3589,(R Z7562 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3835,(R (R Z7716 u99 99) u116 116),(R u74 (R u65 Z66 65) 74)⟩,⟨Z971,(R (R (R Z4972 u48 48) u93 93) u112 112),Z971,Z971⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨(R u117 Z2757 117),Z7196,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R (R Z7828 u99 99) u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z7329,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R (R Z4624 u48 48) u112 112),Z519,Z519⟩,⟨(R (R Z1445 u76 76) u84 84),Z5237,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2237 u99 99),Z6806,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3430,Z7474,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R Z4833 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5474 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R Z6883 u116 116),Z2438,Z2438⟩,⟨Z3620,(R Z7591 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R (R Z7746 u28 28) u116 116),Z159⟩,⟨Z1044,Z4996,Z1044,Z1044⟩,⟨(R Z1897 u53 53),Z5693,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7232,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4340,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R Z5133 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R (R Z7381 u99 99) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨Z1554,Z5266,Z1554,Z1554⟩,⟨(R Z2264 u48 48),Z6824,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3471,(R Z7499 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4870 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1743,(R Z5513 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6950,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7613 u99 99),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z4914 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1773,(R Z5557 u93 93),Z1773,Z1773⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7772,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1097,(R (R Z5037 u48 48) u112 112),Z1097,Z1097⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z7273 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4442 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5170 u84 84),Z1358,Z1358⟩,⟨(R Z2162 u10 10),(R Z6769 u28 28),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3328,(R Z7421 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z677 u10 10),(R Z4769 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1609,(R Z5422 u93 93),Z1609,Z1609⟩,⟨Z2330,Z6852,Z2330,Z2330⟩,⟨Z3528,(R Z7537 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z7697,(R u65 Z34 65)⟩,⟨Z938,Z4953,Z938,Z938⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R Z2665 u99 99),(R Z7032 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z295,(R Z4140 u84 84),(R Z7806 u116 116),Z295⟩,⟨(R u7 Z1141 7),(R Z5089 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z5797 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7304,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4528 u48 48) u112 112),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1386,(R Z5222 u93 93),Z1386,Z1386⟩,⟨Z2204,(R Z6791 u116 116),Z2204,Z2204⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R Z4811 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),(R (R Z5447 u48 48) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6868 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7569,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3854,(R Z7733 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z977,Z4979,Z977,Z977⟩,⟨Z1857,Z5657,Z1857,Z1857⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7203,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4200 u93 93),(R Z7838 u116 116),(R u71 Z324 71)⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6425,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3092 u64 64),Z7347,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4650 u48 48) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1469 u61 61),Z5242,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2241 u99 99),Z6810,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,(R Z7481 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z761,(R Z4844 u76 76),Z761,Z761⟩,⟨Z1720,Z5482,Z1720,Z1720⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6907 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3641,(R (R Z7595 u28 28) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z3879,(R (R Z7751 u28 28) u99 99),Z164⟩,⟨(R Z1049 u53 53),Z5006,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1903 117),Z5709,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R Z7248 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4347,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5140 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),(R Z7386 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z629,(R Z4739 u76 76),Z629,Z629⟩,⟨(R u63 Z1560 63),Z5272,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2276,Z6831,Z2276,Z2276⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩,⟨⟨Z811,(R Z4877 u76 76),Z811,Z811⟩,⟨Z1750,(R Z5519 u93 93),Z1750,Z1750⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R Z7667 u99 99),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4922,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1782,(R Z5564 u93 93),Z1782,Z1782⟩,⟨Z2629,(R Z7007 u116 116),Z2629,Z2629⟩⟩,⟨⟨Z267,(R Z4052 u84 84),(R (R Z7780 u99 99) u116 116),Z267⟩,⟨Z1108,(R (R Z5059 u84 84) u93 93),Z1108,Z1108⟩,⟨Z1963,(R (R Z5761 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4470,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1364 u28 28),(R Z5178 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2171 74),Z6774,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3341,(R Z7442 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z689 74),(R Z4774 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5426 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),(R Z6856 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3547,(R Z7547 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,Z7701,(R u1 Z39 1)⟩,⟨Z943,(R (R Z4959 u48 48) u112 112),Z943,Z943⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨Z2674,(R Z7178 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),(R Z4154 u84 84),(R Z7813 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7311,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z499,(R (R Z4562 u48 48) u112 112),Z499,Z499⟩,⟨Z1390,(R Z5226 u93 93),Z1390,Z1390⟩,⟨Z2212,(R Z6796 u28 28),Z2212,Z2212⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4817 u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),(R (R Z5457 u48 48) u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2394 126),(R Z6872 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,(R Z7578 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R (R Z4984 u48 48) u112 112),Z986,Z986⟩,⟨(R Z1866 u99 99),(R (R Z5665 u48 48) u112 112),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u62 Z2789 62),(R Z7213 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4226 u48 48) u112 112),(R Z7849 u116 116),(R u71 Z328 71)⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨Z2057,Z6577,Z2057,Z2057⟩,⟨Z3107,(R Z7358 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z551,(R (R Z4655 u48 48) u112 112),Z551,Z551⟩,⟨(R Z1473 u61 61),(R (R Z5251 u48 48) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2246,Z6815,Z2246,Z2246⟩,⟨Z3447,(R Z7488 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4852 u48 48) u76 76) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1729,(R (R Z5489 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3647,Z7599,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3883,(R Z7755 u28 28),(R Z189 u76 76)⟩,⟨(R Z1070 u93 93),(R (R Z5014 u48 48) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨(R u120 Z2924 120),(R Z7253 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4372 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5148 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7398,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R (R (R Z4744 u48 48) u76 76) u112 112),Z647,Z647⟩,⟨(R u63 Z1569 63),Z5279,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6839 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3503,Z7513,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1754,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1754,Z1754⟩,⟨Z2576,Z6973,Z2576,Z2576⟩,⟨Z3696,Z7622,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7632 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4906 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z5536 u93 93),Z1760,Z1760⟩,⟨Z2586,Z6986,Z2586,Z2586⟩⟩,⟨⟨Z194,(R Z3984 u76 76),(R Z7760 u28 28),Z194⟩,⟨Z1081,(R (R Z5022 u48 48) u112 112),Z1081,Z1081⟩,⟨Z1937,Z5726,Z1937,Z1937⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7261,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4394 u48 48) u93 93) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1316 90),(R Z5155 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2128 121),Z6760,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7409 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z654,(R (R Z4756 u76 76) u84 84),Z654,Z654⟩,⟨(R Z1600 u93 93),(R (R Z5293 u48 48) u112 112),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2308,(R Z6844 u28 28),Z2308,Z2308⟩,⟨Z3515,(R Z7525 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7677,(R u65 Z27 65)⟩,⟨(R u90 Z908 90),Z4927,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1818,(R Z5575 u93 93),Z1818,Z1818⟩,⟨Z2652,(R Z7018 u99 99),Z2652,Z2652⟩⟩,⟨⟨Z288,(R (R Z4095 u48 48) u112 112),Z7786,Z288⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5064 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z5772 u48 48) u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2963 121),(R Z7285 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4486 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z5210,Z1374,Z1374⟩,⟨(R Z2183 u122 122),Z6782,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3357,(R Z7448 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4800 u76 76),Z705,Z705⟩,⟨Z1640,Z5434,Z1640,Z1640⟩,⟨(R u62 Z2354 62),(R Z6861 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,Z7556,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3825,(R Z7712 u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z967 u84 84),(R Z4968 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1834,(R (R Z5632 u48 48) u112 112),Z1834,Z1834⟩,⟨Z2682,Z7191,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4164 u48 48) u84 84) u112 112),(R Z7823 u99 99),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5104 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R (R Z5838 u48 48) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z7323,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,Z4602,Z514,Z514⟩,⟨(R u90 Z1424 90),(R Z5233 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2228,Z6803,Z2228,Z2228⟩,⟨Z3425,(R Z7470 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4830 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),Z6878,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3616,(R Z7588 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R Z7743 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z996 u28 28),Z4992,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1871,(R (R Z5687 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z7223,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4324,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1212 120),(R Z5129 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2072 120),Z6719,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7371,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R u62 Z1516 62),Z5260,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2257,Z6820,Z2257,Z2257⟩,⟨Z3458,Z7495,Z3458,Z3458⟩⟩,⟨⟨Z798,(R Z4863 u76 76),Z798,Z798⟩,⟨Z1739,(R Z5510 u93 93),Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6940,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3724,(R Z7641 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4910 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z5546 u93 93),Z1764,Z1764⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6993 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u76 76),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5031,Z1088,Z1088⟩,⟨Z1949,(R (R Z5733 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4400 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2159 u10 10),Z6766,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3323,Z7417,Z3323,Z3323⟩⟩,⟨⟨Z666,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z666,Z666⟩,⟨(R Z1604 u127 127),(R Z5418 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2320 u61 61),(R Z6849 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3522,Z7533,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨Z1822,Z5600,Z1822,Z1822⟩,⟨(R (R Z2662 u99 99) u116 116),Z7024,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z292,(R Z4130 u84 84),(R Z7798 u99 99),Z292⟩,⟨(R u7 Z1135 7),(R Z5068 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R (R Z5789 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7294,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4525 u48 48) u112 112),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1379,(R (R Z5215 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2198,(R Z6786 u99 99),Z2198,Z2198⟩,⟨Z3375,Z7453,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u62 Z2367 62),(R Z6865 u99 99),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3591,(R Z7564 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7718,(R u65 Z67 65)⟩,⟨Z973,(R Z4973 u93 93),Z973,Z973⟩,⟨Z1838,Z5654,Z1838,Z1838⟩,⟨(R u117 Z2758 117),Z7199,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R (R Z7830 u99 99) u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6281,Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R Z7333 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z532,Z4627,Z532,Z532⟩,⟨Z1459,Z5239,Z1459,Z1459⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨Z3434,Z7476,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z751 71),(R Z4836 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6901,Z2440,Z2440⟩,⟨Z3632,(R Z7592 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3876,(R (R Z7748 u28 28) u99 99),Z161⟩,⟨(R Z1046 u53 53),Z5000,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7238 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4342 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),(R Z5136 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2086 57),Z6725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3192 62),Z7383,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨Z1555,Z5269,Z1555,Z1555⟩,⟨(R Z2267 u48 48),Z6826,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3472,Z7500,Z3472,Z3472⟩⟩,⟨⟨(R Z808 u112 112),(R Z4871 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1744,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6953,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7614 u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7650 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z877,(R Z4915 u84 84),Z877,Z877⟩,⟨Z1776,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1776,Z1776⟩,⟨Z2619,(R Z6997 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4028 u76 76),(R Z7774 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,(R (R Z5040 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1955,(R (R Z5754 u48 48) u112 112),Z1955,Z1955⟩,⟨(R u57 Z2946 57),(R Z7274 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4443 u48 48) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1360,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1360,Z1360⟩,⟨Z2164,Z6770,Z2164,Z2164⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4770 u76 76) u93 93),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1614,(R Z5423 u93 93),Z1614,Z1614⟩,⟨Z2332,Z6853,Z2332,Z2332⟩,⟨Z3531,Z7540,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3786,(R Z7698 u99 99),Z35⟩,⟨Z940,Z4955,Z940,Z940⟩,⟨Z1826,Z5606,Z1826,Z1826⟩,⟨Z2668,Z7173,Z2668,Z2668⟩⟩,⟨⟨Z296,(R Z4142 u84 84),Z7808,Z296⟩,⟨(R u7 Z1143 7),(R Z5090 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z5800 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7305 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4530,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1387,(R Z5223 u93 93),Z1387,Z1387⟩,⟨Z2206,Z6793,Z2206,Z2206⟩,⟨Z3382,Z7460,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4813 u76 76) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),Z5452,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2384 126),Z6869,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3606,Z7572,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R (R Z7734 u28 28) u99 99),(R u65 Z71 65)⟩,⟨Z980,Z4980,Z980,Z980⟩,⟨Z1859,Z5658,Z1859,Z1859⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7206,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4206,(R Z7840 u116 116),(R u71 Z325 71)⟩,⟨Z1184,(R Z5117 u84 84),Z1184,Z1184⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6441 u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7353 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4651 u48 48) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1470 u61 61),Z5245,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,(R Z6811 u99 99),Z2242,Z2242⟩,⟨Z3443,Z7483,Z3443,Z3443⟩⟩,⟨⟨Z770,(R Z4847 u76 76),Z770,Z770⟩,⟨Z1723,Z5483,Z1723,Z1723⟩,⟨(R (R Z2451 u112 112) u127 127),Z6911,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3642,(R Z7596 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z165,Z3880,(R (R (R Z7752 u28 28) u99 99) u116 116),Z165⟩,⟨(R u117 Z1053 117),Z5007,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z5710 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2912 120),(R (R Z7250 u28 28) u99 99),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4348,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2112 121),Z6750,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7387,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z632,(R Z4741 u76 76),Z632,Z632⟩,⟨Z1564,Z5275,Z1564,Z1564⟩,⟨Z2282,Z6833,Z2282,Z2282⟩,⟨Z3498,Z7508,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4878 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z5521 u93 93),Z1751,Z1751⟩,⟨Z2561,Z6965,Z2561,Z2561⟩,⟨Z3690,Z7619,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,Z7673,(R u65 Z22 65)⟩,⟨(R u90 Z895 90),(R Z4923 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1787,Z1787⟩,⟨Z2632,Z7010,Z2632,Z2632⟩⟩,⟨⟨Z268,Z4056,Z7782,Z268⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7280,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4472,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1366 u28 28),(R Z5181 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2173,Z6776,Z2173,Z2173⟩,⟨Z3351,(R Z7444 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z691 74),(R Z4776 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5429 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z6857,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3548,(R Z7548 u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7703 u116 116),(R u1 Z41 1)⟩,⟨Z954,Z4960,Z954,Z954⟩,⟨Z1830,(R (R Z5618 u48 48) u112 112),Z1830,Z1830⟩,⟨Z2675,Z7179,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z305 7),(R Z4160 u84 84),(R Z7818 u99 99),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5096 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R (R Z5818 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7314,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z500,(R (R Z4564 u48 48) u112 112),Z500,Z500⟩,⟨Z1391,(R Z5227 u93 93),Z1391,Z1391⟩,⟨Z2219,Z6797,Z2219,Z2219⟩,⟨Z3388,Z7465,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R Z2396 u112 112),Z6873,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3611,Z7579,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z4985,Z989,Z989⟩,⟨(R (R Z1867 u99 99) u116 116),Z5667,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u62 Z2790 62),(R Z7217 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4228 u48 48) u112 112),(R Z7851 u116 116),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5122 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6714,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3116,(R Z7359 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z553,(R (R Z4656 u48 48) u112 112),Z553,Z553⟩,⟨(R u62 Z1504 62),Z5252,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2250,(R Z6816 u116 116),Z2250,Z2250⟩,⟨Z3449,Z7489,Z3449,Z3449⟩⟩,⟨⟨(R Z781 u48 48),(R Z4854 u76 76),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1732,(R (R Z5492 u48 48) u112 112),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7600,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3885,(R Z7756 u28 28),(R Z190 u84 84)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨Z1924,Z5717,Z1924,Z1924⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7254 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4376 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5149 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2121 121),Z6755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7399,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4749 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 Z1571 63),(R (R Z5285 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2292 u76 76),(R Z6840 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1755,(R Z5526 u93 93),Z1755,Z1755⟩,⟨Z2579,Z6976,Z2579,Z2579⟩,⟨Z3707,Z7623,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37400 ok37400)
