import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 8560199086184591867974) (lf 155653)) (node (lf 57727649128487) (lf 126454307012636) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 8855446067257749012544) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 828747003226963980) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 868392) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 1117004865827848268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 7969759133148945661972) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678052057092) (lf 13691347020) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 101166210785318) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 7231871359099246788634) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 774704902646890524) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 8412580091001303466042) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195205) (lf 8560172046994641551398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 12214255656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1117004865827602504) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171752) (lf 7231871351402665394188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 7527109346167288709164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076770979996205891734) (lf 126458065109076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315186360) (lf 7453376399873705295892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 8264979114614571089974) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 7305541231908302716936) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 882796790993436704) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 7896026204447548293148) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8412670162993851039802) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243881) (lf 828759097586614280) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391821) (lf 855785096081817648) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 126450682888232) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 1035953265466703944) (lf 1745107) (lf 1745107)) (node (lf 16175145137) (lf 1044936278015803404) (lf 16175145137) (lf 16175145137))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1433759) (lf 1433759)) (node (lf 1466517) (lf 864785693569187884) (lf 1466517) (lf 1466517)) (node (lf 123709622509781) (lf 125359358771296) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018097) (lf 828753600967917590) (lf 17249018097) (lf 17249018097))) (node (node (lf 118757323341960) (lf 1117018061242564708) (lf 118757323341960) (lf 118757323341960)) (node (lf 7084410014100092207262) (lf 1080963973643829302) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007363) (lf 8559955857719852957704) (lf 15504007363) (lf 15504007363)) (node (lf 3424553) (lf 891817184522125344) (lf 3424553) (lf 3424553))) (node (node (lf 1368227) (lf 8412580074508629049372) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 7305766411889671651336) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408225) (lf 972881985465417790) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 131950455947304) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 954875278302806092) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 125353386082376) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8855355984270085161004) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060556353738) (lf 1080990361923174502) (lf 122060556353738) (lf 122060556353738)) (node (lf 3178761) (lf 8191237156723686408214) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 16107044875) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119024) (lf 8265105215404137693238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 7010456377123196321800) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 7305703377987562766374) (lf 3359031) (lf 3359031))) (node (node (lf 30239321546787) (lf 8412634117704157593628) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166948361) (lf 9150503900445091135552) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 8560199052099731406856) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3285391) (lf 1044953873154637912) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 8560262138778398425162) (lf 548875)) (node (lf 1333122667058085896) (lf 136349911810076) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14832738507) (lf 125357211287616) (lf 14832738507) (lf 14832738507)) (node (lf 62129856929871) (lf 747674506507845644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 918834388870463542) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 6863008545114027376684) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653084887) (lf 8265105231896812109908) (lf 135804653084887) (lf 135804653084887)) (node (lf 1117028512710705334) (lf 8560081965106489327636) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312403) (lf 1035944471588290644) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 125355869110316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 855780694075883568) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 8781397861293667696666) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 8264916049926136627228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7305658325498614562824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 8560199068592405823526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 102261695397928) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1026937269984591944) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792527921200) (lf 6494019602851450667020) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 647185) (lf 102263910105146) (lf 647185) (lf 647185)) (node (lf 1080969475564863632) (lf 8412553061706957799468) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 9150666041026793046100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 8781541973183208931348) (lf 1007723) (lf 1007723))) (node (node (lf 14429708439) (lf 1035951068658057312) (lf 14429708439) (lf 14429708439)) (node (lf 35738356244535) (lf 7527136373262611120182) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 8559919828922833928200) (lf 15101321433) (lf 15101321433)) (node (lf 3522845) (lf 792726996127137824) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 7084387479601361141788) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 116560715481146) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 7453277314084833198088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391829) (lf 972878686393663536) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155205) (lf 9328721960) (lf 1155205) (lf 1155205)) (node (lf 15906218125) (lf 954875276826345512) (lf 15906218125) (lf 15906218125)) (node (lf 14430134467) (lf 15301640264) (lf 14430134467) (lf 14430134467)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 963875879145439243) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 918828887084433452) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 15033253984) (lf 15101272279) (lf 15101272279)) (node (lf 17248952513) (lf 6494019608349008805910) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269787) (lf 1080990363735162982) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 7896125297933001785398) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139264581) (lf 6124994647185017716744) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195179) (lf 1044942872669356064) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 9150449837458353291292) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1008911876090298432) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033582820) (lf 7305793433487435923464) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375461) (lf 891820490707484740) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 1105960) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 8412724216084984234060) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 855765297221861396) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 131950724382792) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8412670155297269645356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122059885199514) (lf 136354877866086) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293449) (lf 8560262110191096102934) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 765686706262507528) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 909828290939273254) (lf 3359035) (lf 3359035))) (node (node (lf 88858040197222780681601030) (lf 8265096193911231774748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532535098123534344) (lf 8412670166292385923136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742797) (lf 8781695088973470040072) (lf 7315742797) (lf 7315742797)) (node (lf 3441009) (lf 7969885257028256448574) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 1008900880973791272) (lf 58827831861283) (lf 58827831861283)) (node (lf 14832738501) (lf 12885770304) (lf 14832738501) (lf 14832738501)) (node (lf 13503521126143398363182) (lf 891789696731185164) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695639569) (lf 7822239236948668891180) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631495) (lf 8412724220483030745172) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583256) (lf 972878684514615316) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220741) (lf 1117009265149542484) (lf 1220741) (lf 1220741)) (node (lf 105015911211163) (lf 1116987273641803820) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 5460866824533992112136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 855785094605422618) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 8855211860285916020764) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 7822338323837052616762) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 8560036922513145774088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490121) (lf 7010555475006696325162) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 1008892087766876188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316686594672508940) (lf 1008911876090232872) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16107962572) (lf 1008923970718318664) (lf 16107962572) (lf 16107962572)) (node (lf 17248952559) (lf 828759097855049740) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187979) (lf 1080966174479351866) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 102266124582956) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 9150593984532266614870) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 8560289130689348747284) (lf 893021) (lf 893021))) (node (node (lf 10134659209) (lf 1117015862219309152) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148527) (lf 8412580088802280210486) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564942040) (lf 6124985639985762959368) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 882802288551657504) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 8412553052910864777244) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 8855446063959214129210) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 882806691161735176) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359063) (lf 7453367408067613327408) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 117657073008680) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 1008922871206674472) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 131948912394312) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 8560181039900245147660) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1116987273641525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 10404098780955983101962) (lf 15435874315) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738221944865) (lf 8855355989767643299894) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134604257418583777378) (lf 7231799291609604079624) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3375405) (lf 1071984262045827104) (lf 3375405) (lf 3375405))) (node (node (lf 15235113123) (lf 1008892084880998428) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 1116998268757803072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030211084363) (lf 8560172030501967134728) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506533) (lf 1071964475802632260) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106507) (lf 864785690750451719) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1080989262411497512) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8486529206778466173004) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 6272640663966070390804) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1138760) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 116559775957036) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 136355548954736) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 855768595756744730) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 963856087935942684) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570617411) (lf 125356540198966) (lf 5570617411) (lf 5570617411)) (node (lf 108203214755541699262988326) (lf 882780298318970888) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 116561118134336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584194605) (lf 7305577262904345001996) (lf 7584194605) (lf 7584194605)) (node (lf 3391859) (lf 8781695118660283990078) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 85770966892555) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 11543085096) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480269) (lf 954875276826345544) (lf 15906480269) (lf 15906480269)) (node (lf 16108085422) (lf 6272640659568023879692) (lf 16108085422) (lf 16108085422))) (node (node (lf 112711552835717) (lf 100064887128118) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607919) (lf 8855256905078282829868) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 1026937270387376212) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185305) (lf 7305793440084505690132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295474325) (lf 1035945571099918422) (lf 14295474325) (lf 14295474325)) (node (lf 102816283967642) (lf 136350985551916) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038111) (lf 6124949611188743929864) (lf 14967038111) (lf 14967038111)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 7084369465202851627036) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 918836585679126586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 7231889363602151653384) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260747) (lf 1044936280029069354) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 1080949681804935196) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865974057410572) (lf 112155286896680) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16107962512) (lf 1026943867054456904) (lf 16107962512) (lf 16107962512)) (node (lf 132507057856689) (lf 8560081960708442816524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302667) (lf 105557948628999) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 14362165334) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 8191048005539336503318) (lf 2105581) (lf 2105581))) (node (node (lf 14564139159) (lf 1035953267681312868) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405487) (lf 954863182198407222) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 107764488110112) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 8855464078357723643962) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 999900281473581064) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211615) (lf 8560181059691454447664) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 125353654517800) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 16107044936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395718072385586) (lf 7305586274501646270484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 112159246352456) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 8265060173910305767468) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967087259) (lf 15301689444) (lf 14967087259) (lf 14967087259)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 868363) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 8412670160794827784246) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241507) (lf 8191029983444245594120) (lf 15638241507) (lf 15638241507)) (node (lf 3506477) (lf 8560054953404329705510) (lf 3506477) (lf 3506477))) (node (node (lf 1876141) (lf 1116978477548503068) (lf 1876141) (lf 1876141)) (node (lf 57730333745223) (lf 8265060184905422045248) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 8560181037701221892104) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 1044943977549987910) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 94562832187403) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1117019159478976552) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 125358016593996) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 8412724198492798189612) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 792710508485935116) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 864793387868880954) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 999873890375434248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473729) (lf 8560145025396877279270) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981061849222) (lf 123155772080156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 117660629778496) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 7305586270103599759372) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 8781541999571487998020) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8191327255104513048646) (lf 286725)) (node (lf 57727112241161) (lf 1116978477548781596) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153036) (lf 123158187999296) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957921293) (lf 11543085067) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605737) (lf 1117024657037197352) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 13691076684) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 8560054943508725055508) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 963886877550231636) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 1026915280154820652) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 101166210834470) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7305658335394219212826) (lf 3326223) (lf 3326223))) (node (node (lf 86321998758028) (lf 7527046286976412385308) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 828753600028393480) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 8781532975879558823974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 819740903416971292) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 864793387331960872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 13690830920) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510992432) (lf 7305658327697637818380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046286980976582794) (lf 12214255627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080961229026328720) (lf 7822257251347178405932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 1080980466318524500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 7969885233938512265236) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 8412553067204515938358) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348640) (lf 7453115184498247565320) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391773) (lf 891803990382395424) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 954865382698156090) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 7010555456314998652936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 882806693846089776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122437) (lf 94567328481320) (lf 1122437) (lf 1122437)) (node (lf 11879686285) (lf 131948912115752) (lf 11879686285) (lf 11879686285)) (node (lf 14295916739) (lf 125351439925320) (lf 14295916739) (lf 14295916739)) (node (lf 17248952497) (lf 7305766414088694906892) (lf 17248952497) (lf 17248952497))) (node (node (lf 783713206245867654) (lf 954868679756480519) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1515669) (lf 8855301941074556616748) (lf 1515669) (lf 1515669)) (node (lf 136903762043093) (lf 126458870415456) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018081) (lf 7010510428015306260502) (lf 17249018081) (lf 17249018081))) (node (node (lf 118759605059732) (lf 15301640203) (lf 118759605059732) (lf 118759605059732)) (node (lf 864796144299327662) (lf 1116992771199664182) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007331) (lf 8781316786604770230280) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 1044939574134423584) (lf 3457321) (lf 3457321))) (node (node (lf 1400995) (lf 8486367050803601473564) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 918839882200711232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 7453340364479616499720) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440993) (lf 999903583229689918) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 131950724382760) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1035951066443415592) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 9150539935839179931724) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 126452897726536) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060556353690) (lf 15435907174) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211529) (lf 8560172038198548529174) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 16107266160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140750441922744) (lf 8412679167994082541622) (lf 140750441922744) (lf 140750441922744)) (node (lf 1062977070778040516) (lf 7453178234893030866952) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408183) (lf 855785095410728998) (lf 3408183) (lf 3408183))) (node (node (lf 30239724216359) (lf 918820093004709916) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 112163071557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8781559980984648679432) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 1071978769453793374) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 8560289168072744091736) (lf 286739)) (node (lf 1400875) (lf 864785690750451752) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 1035933474525855808) (lf 15906480331) (lf 15906480331)) (node (lf 62129856929839) (lf 792710503452639244) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 954863185889493046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672337) (lf 7084369473998944649260) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 963886875604074580) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 116557561544788) (lf 10537312389) (lf 10537312389)) (node (lf 94905178115550791936065562) (lf 1035922479409578028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832738461) (lf 107764488511556) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 6494019610548032061466) (lf 3162391) (lf 3162391))) (node (node (lf 120956816359564) (lf 8412490002516081475612) (lf 120956816359564) (lf 120956816359564)) (node (lf 42336097181763) (lf 1026922976333332538) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 7453232278088559411208) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 8560262118987189125158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 12482723880) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079629) (lf 116555346772040) (lf 16175079629) (lf 16175079629)) (node (lf 16175194349) (lf 828755799320117260) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 1026922978950807610) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 837764095804915756) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 131955623329876) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 8560199058696801173524) (lf 1007675) (lf 1007675))) (node (node (lf 14429905047) (lf 123154631311456) (lf 14429905047) (lf 14429905047)) (node (lf 35738356244527) (lf 7822284278442500816950) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821471) (lf 8781280757807751200776) (lf 17248821471) (lf 17248821471)) (node (lf 3178785) (lf 101166478606368) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 837755297430192156) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 117660227125306) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227529) (lf 7969786148149640167432) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424597) (lf 999900284157935664) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 116557292929064) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1026932871938015272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1080990361923141704) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 8560172032700990390284) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 105562445267008) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1026915279751938092) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 131956428636256) (lf 16711885015) (lf 16711885015)) (node (lf 17248821441) (lf 828755799991205910) (lf 17248821441) (lf 17248821441))) (node (node (lf 32437673631771) (lf 1117019160485757030) (lf 32437673631771) (lf 32437673631771)) (node (lf 860289795624386718) (lf 8265060179407863906358) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162520133) (lf 6272568599774962565128) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244331) (lf 972886377069330464) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 117661100425350) (lf 1026926274868215872) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355080093924) (lf 7453367386077380771848) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 972885284000301124) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 15033172008) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1008918473831350348) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 891794094777696276) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 136348770959432) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 954857686116761644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1117024657037197418) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8781695096670051434518) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521691) (lf 819740897712603164) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 792708304429383688) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 972878685722574886) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 8412670146501176623132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098123517960) (lf 8486457142587358347328) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742765) (lf 828743704692031500) (lf 7315742765) (lf 7315742765)) (node (lf 3457393) (lf 8560181067388035842110) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1026915279751708712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480325) (lf 9150666030031676768320) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058031) (lf 972854491231813644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 1026920777309929483) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 8264961094718503436332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 1008922871877861460) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988130267224) (lf 1044936278552674324) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408773) (lf 14227767307) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 11543593004) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393488019486) (lf 5534653800828964536328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 882806692369694746) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 8265060181606887161914) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 7453277332776530870314) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 1026906486276390940) (lf 872488965) (lf 872488965)) (node (lf 11068532865974057410602) (lf 1026926274868150312) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15034056848) (lf 117654858416200) (lf 15034056848) (lf 15034056848)) (node (lf 141303419363505) (lf 7231916387398939181068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187975) (lf 1116994971498381370) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 864785691287486508) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 1026938369899003990) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 8781695095570539806740) (lf 892989) (lf 892989))) (node (node (lf 12416376981) (lf 15033491552) (lf 12416376981) (lf 12416376981)) (node (lf 34638576148511) (lf 8486367065097252634678) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 891809487940616224) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808796176) (lf 837755299711893532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839556) (lf 9150593969139103825978) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139051561) (lf 891813890416492552) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178841) (lf 8191237171017337569328) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1026937269984591912) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 136347495776328) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1116998270033264704) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 11543314476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 126459138850916) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 10404224882845128286218) (lf 15436177510) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1441187619047702576) (lf 112162400469046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13134604255219359170628) (lf 7305586267904576503816) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789))) (node (node (lf 1417379) (lf 1026906483658915868) (lf 1417379) (lf 1417379)) (node (lf 48933166964805) (lf 12885491776) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930565173291) (lf 7453376393276635529224) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539301) (lf 909835988728627270) (lf 3539301) (lf 3539301)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1026932872340865100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 6494001592850987663380) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 954875280248963148) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 8265105209906579554348) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 76974068596748) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 891797393312579610) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521677) (lf 1008892084880736284) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644359235) (lf 126456051843126) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 891787497707929608) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375425) (lf 7305766428382346068006) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 8412724189696705167388) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 8265105220901695832128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 7969660049559096819724) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 7453376426261984362564) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 117656804573195) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 864791188308672552) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1008918473160097864) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235950) (lf 6494001588452941152268) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552966797) (lf 1080963973643681803) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 100067101294636) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 9150611997831264501844) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956054201) (lf 7969876226739257507860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 117657073172566) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 7084387493895012302902) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340830) (lf 6493884492663606050824) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244315) (lf 8560145018799807512602) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 819740898920677404) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 8855355991966666555450) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 7305676339897124077576) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293515) (lf 8560145027595900534826) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 116553870278696) (lf 11879686315) (lf 11879686315)) (node (lf 1728595) (lf 123152416637000) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 855785093665898508) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433739) (lf 105557948629003) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 8265006130714777223212) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 136353804124246) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 882787994900365334) (lf 2105565) (lf 2105565))) (node (node (lf 14563844233) (lf 1035953267949748324) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405471) (lf 963870381587365942) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 108863999754272) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 125356808634426) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 1044936277747367944) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277151) (lf 8560262124484747264048) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 126452897726504) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 16643981384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 7969669061156398088212) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 112155286896651) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832722075) (lf 9150666049822886068324) (lf 14832722075) (lf 14832722075)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 10537361555) (lf 1138794) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744825) (lf 8855392018564662329398) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789637) (lf 8559964864919107715080) (lf 15369789637) (lf 15369789637)) (node (lf 3522861) (lf 8781415882289246978086) (lf 3522861) (lf 3522861))) (node (node (lf 1876101) (lf 10469572636) (lf 1876101) (lf 1876101)) (node (lf 48933166964745) (lf 8486421113790339317824) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 8781541966586139164680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 1071965575314260038) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1269899) (lf 94567328710700) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 15435874344) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 1035940071595622476) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 8560036929110215540756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1080976070084001868) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 1810645) (lf 891789700288266252) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 6494001596149522546714) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 6715389547731715719196) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 1044909887320227848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506497) (lf 8781505954281794551846) (lf 3506497) (lf 3506497))) (node (node (lf 1035927981531652230) (lf 1026906484061798428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 8412724209487914467392) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 8559964867118130970636) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 8560262135479863541828) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 8560262136579375169606) (lf 155659)) (node (lf 57727649128457) (lf 10469851164) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601103884) (lf 1026926275271098432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 11543863340) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055115281) (lf 16107044904) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 7231916391796985692180) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220755) (lf 1008922874092453972) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 8855464070661142249516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 101166479220778) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 7453232287984164061210) (lf 3178773) (lf 3178773))) (node (node (lf 120956816408724) (lf 7822194192156302082076) (lf 120956816408724) (lf 120956816408724)) (node (lf 15235375299) (lf 8855301948771138011194) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 7010510420318724866056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 837755301926486044) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 918836583665713192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 963886874261880904) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171696) (lf 7453232280287582666764) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046286980775231620) (lf 12214951990) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8855301943827497320592) (lf 7896044227642150830124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 1117009263874359380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531562716496056) (lf 8191246162823429537812) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429642899) (lf 14362435670) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 102266795671606) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098144) (lf 7969624018563054534664) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440925) (lf 909818389160312864) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 8412535038512355262492) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8855392020763685584954) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 7231916385199915925512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490125) (lf 891813893100847152) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 102263909990440) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 136347495497768) (lf 15906250925) (lf 15906250925)) (node (lf 14295916691) (lf 1080989262411497544) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 8191210129628363997196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187857) (lf 954868679756480523) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 9150449846254446313516) (lf 12349489300) (lf 12349489300)) (node (lf 14564384981) (lf 1080987063388291168) (lf 14564384981) (lf 14564384981)) (node (lf 17249018049) (lf 7305658333195195957270) (lf 17249018049) (lf 17249018049))) (node (node (lf 118759605059720) (lf 15301959780) (lf 118759605059720) (lf 118759605059720)) (node (lf 864796144299327646) (lf 12214403126) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 5682272789415183171592) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 891820483057057824) (lf 3522857) (lf 3522857))) (node (node (lf 1466531) (lf 864776897476165660) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848774) (lf 954868679756546112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664621465828) (lf 8191210127429340741640) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490145) (lf 1044939579503476798) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 136348502523944) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 123152416636968) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 116561923440716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7969687075554907602964) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 126453166161992) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 112161729380396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060556288154) (lf 9150666050922397696102) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 16643981319) (lf 1286173) (lf 1286173)) (node (lf 140750441922736) (lf 117659958689846) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 882806693175001126) (lf 3424567) (lf 3424567))) (node (node (lf 56628540153895) (lf 9150503880653881835548) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745161) (lf 7896161332227578953792) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194667) (lf 8191327221019652587528) (lf 7584194667) (lf 7584194667)) (node (lf 3342703) (lf 1071984267011932264) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 8781695132953935151192) (lf 548883)) (node (lf 58827831877675) (lf 918828887084204072) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 126456722931776) (lf 13758980237) (lf 13758980237)) (node (lf 62129856897071) (lf 101164465258508) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 819749695013699628) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804250415303) (lf 9150548947436481200212) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 882806691967041556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286293) (lf 1080980468130512980) (lf 1286293) (lf 1286293)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 107764488560708) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 1116994970222919738) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 7969741112153366380552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 8560289140584953397286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 918839882200645672) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174915729) (lf 1117009263874179144) (lf 16174915729) (lf 16174915729)) (node (lf 16175194345) (lf 7453250294686092181516) (lf 16175194345) (lf 16175194345))) (node (node (lf 647215) (lf 102263910383674) (lf 647215) (lf 647215)) (node (lf 1499315) (lf 8855274919476792344620) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 136353669906516) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007725) (lf 8191327227616722354196) (lf 1007725) (lf 1007725))) (node (node (lf 118209782145171) (lf 1080987063388209163) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 7896071254737473241142) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305049) (lf 5534689829625983565832) (lf 15101305049) (lf 15101305049)) (node (lf 3211553) (lf 891806189405683744) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 7822257242551085383708) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8412724206189379584058) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227497) (lf 8560081958509419560968) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473749) (lf 1044936280431722544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1220741) (lf 116557561364520) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 112157300195368) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1117019159478976584) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 7453376395475658784780) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 1080969471201902603) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 94565114118188) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 136354475212896) (lf 136904298930389) (lf 136904298930389)) (node (lf 1157561459784024256) (lf 828759098526138390) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 32437539397651) (lf 1117019160754192486) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 828744803935240200) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309867) (lf 1044943972181000224) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 918820090991411228) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 105560230395968) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549880550) (lf 7969876220142187741192) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424613) (lf 999906881764573252) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 1138728) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 1035953265466703912) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 9150593979034708475980) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 972858889278324756) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1105992) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 8855392013067104190508) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 16107044970) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 765696601867157530) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 101164196823048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 999900283486847014) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553286) (lf 954848890023739420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 954868681233039424) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661)) (node (lf 3482023) (lf 8781541996272953114686) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 94565113888808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 131954281152576) (lf 13758931085) (lf 13758931085)) (node (lf 16108085478) (lf 999876089398689804) (lf 16108085478) (lf 16108085478))) (node (node (lf 95118293049477) (lf 1026920779927552054) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491159056) (lf 8412535047308448284716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299993) (lf 7305766418486741418004) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1745045) (lf 14228217940) (lf 1745045) (lf 1745045)) (node (lf 104466155454618) (lf 9150666019036560490540) (lf 104466155454618) (lf 104466155454618)) (node (lf 1576312102153994270) (lf 5682227753418909384712) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326231) (lf 1044936278955327514) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 94568469331996) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 8412634134196832010298) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 6494019600652427411464) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195211) (lf 891813892698193962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 1035913685262712860) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 1116998268757737512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16107798672) (lf 1117010363385823304) (lf 16107798672) (lf 16107798672)) (node (lf 16175194289) (lf 7305703363693911605260) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 7527136367765052981292) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 126458199326806) (lf 53332287332425) (lf 53332287332425)) (node (lf 761917) (lf 6125012669280108625942) (lf 761917) (lf 761917))) (node (node (lf 14563860629) (lf 15033171979) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 105565330604086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 1044931877552914464) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 9150422815860589019164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 909828288926007304) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227993) (lf 8560172052492199690288) (lf 3227993) (lf 3227993)))) (node (node (node (lf 73735) (lf 125353386082344) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 116555346772008) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 868424) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 8560289126291302236172) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 12885426187) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 7822338316140471222316) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570708) (lf 1080989262411546724) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3285391) (lf 891813891356016662) (lf 3285391) (lf 3285391))) (node (node (lf 10404224882845061103626) (lf 131950724382826) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1441187619047702560) (lf 7896161326730020814902) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13134604257418382426180) (lf 7453160220494521352200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440941) (lf 7010528451209908797478) (lf 3440941) (lf 3440941))) (node (node (lf 1876131) (lf 85769021095964) (lf 1876131) (lf 1876131)) (node (lf 57729259987013) (lf 7822338327135587500096) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564976683) (lf 7969885227341442498568) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457383) (lf 972886383511928902) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 864785695783780396) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 15301640232) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573102740) (lf 8855464088253328293964) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 963864885371519020) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 747674511809495052) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 972862187813208090) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 85769020833820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13356277955) (lf 12214681654) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 909801896485847048) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 7453340380972290916390) (lf 3408193) (lf 3408193))) (node (node (lf 819750800901554310) (lf 1008892085552283676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980291) (lf 963875880487796800) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 8559955859918876213260) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 7969885260326791331908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 123154362793995) (lf 1138823) (lf 1138823)) (node (lf 102816082649251) (lf 1008906378532012072) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 112157300195400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 828753600296828940) (lf 16040902830) (lf 16040902830))) (node (node (lf 6346382602072256233604) (lf 1080963975456096310) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 7084387488397454164012) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 125358553464916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 8191237155624174780436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256632915856606773254) (lf 1080981567373705302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124077) (lf 7527109351664846848054) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 828739306377019400) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 792724797103849504) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342667) (lf 8781541985277836836906) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 123151745351720) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 1117015860944044104) (lf 5839167571) (lf 5839167571)) (node (lf 17248952553) (lf 891813890684928012) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302663) (lf 105562444988480) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 8412580083304722071596) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 1026943867457142880) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941725) (lf 891795194289324054) (lf 1941725) (lf 1941725))) (node (node (lf 14564139157) (lf 1080989264223535204) (lf 14564139157) (lf 14564139157)) (node (lf 105015911309487) (lf 1008906378532159542) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 7969660047360073564168) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 122058139484192) (lf 3326247) (lf 3326247))) (node (node (lf 3422871587) (lf 7896071240443822080028) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 126456320278586) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404901) (lf 1071957875511640072) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 1008923970718318632) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 8265096220299510841420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 8559964871516177481748) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 116553870278667) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 8486421102795223040044) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005339) (lf 131956697071716) (lf 14967005339) (lf 14967005339)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567))) (node (node (lf 12550643867) (lf 1117024658043895920) (lf 12550643867) (lf 12550643867)) (node (lf 141300197695665) (lf 9150539923744552026166) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 693629111553441800) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 125355869618308) (lf 7822338307344378200092) (lf 125355869618308) (lf 125355869618308)) (node (lf 57729259986953) (lf 918839884214009920) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 7969903241739952013320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457387) (lf 1044946176573243466) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1400971) (lf 94567328989228) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 131948912394280) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 126457528238156) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8781397857995132813332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 1117004867103031372) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 2039993) (lf 1008900881645305900) (lf 2039993) (lf 2039993)) (node (lf 1810637) (lf 1044912087619141644) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 6862963500321660567580) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1071931485487104008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 7305793449980110340134) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 8855464061865049227292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 8486511185782886891584) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 6125012663782550487052) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 8560289157077627813956) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286731) (lf 3219847) (lf 8781695123058330501190) (lf 286731)) (node (lf 1333122667527872550) (lf 131951865233436) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 13758980293) (lf 8855464081656258527296) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929895) (lf 7969687071156861091852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 837769595577647158) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 16643981352) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 136353133035596) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 7305703368091958116372) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 9150611975841031946284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804045) (lf 101166881873968) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 8560036932408750424090) (lf 3195157) (lf 3195157))) (node (node (lf 120956816408716) (lf 7895981168451274506268) (lf 120956816408716) (lf 120956816408716)) (node (lf 8338874188302428700867) (lf 9150449853951027707962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 7231871349203642138632) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 8560181054193896308774) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 864776899690758172) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 954865381221548072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 1008922871206674504) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138928) (lf 8560036924712169029644) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385041) (lf 864793392365174842) (lf 385041) (lf 385041)) (node (lf 1080969475564880016) (lf 8264979109117012951084) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1777753) (lf 14227947604) (lf 1777753) (lf 1777753)) (node (lf 1153058409375531192) (lf 8560181044298291658772) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12282224791) (lf 1026943869403299936) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 864791188845625398) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 8190984947447971807240) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 1044926379994693664) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 9150539925943575281722) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273269289) (lf 7305703361494888349704) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375445) (lf 909828291610361904) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 105562444922920) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 589864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761491) (lf 1117018059967332424) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 8560145011103226118156) (lf 958515) (lf 958515))) (node (node (lf 1140957193) (lf 963875882433953856) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 1117015860944126048) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952545) (lf 8560036930209727168534) (lf 17248952545) (lf 17248952545))) (node (node (lf 118759605043336) (lf 126453166194790) (lf 118759605043336) (lf 118759605043336)) (node (lf 864796144299262110) (lf 7822338321638029361206) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930430972003) (lf 675614713043927048) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162411) (lf 999906875724562464) (lf 3162411) (lf 3162411))) (node (node (lf 1859747) (lf 8855301932278463594524) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768159698950) (lf 963875879145504832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 8781505937789120135176) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3514795) (lf 1071961177267748926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 136348770959400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 1080987063388209192) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 8412679180088710447180) (lf 121510599237829) (lf 121510599237829)) (node (lf 135255098540210) (lf 101165002129428) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5570256915) (lf 9329000520) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960373571738) (lf 131956831289446) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260681) (lf 8560181045397803286550) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 140750441873584) (lf 8412724203990356328502) (lf 140750441873584) (lf 140750441873584)) (node (lf 61029942616135) (lf 747672307484590088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 891813892429758502) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199971) (lf 112160655638556) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101532535098123534404) (lf 8265096213702441074752) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742821) (lf 8560262102494514708488) (lf 7315742821) (lf 7315742821)) (node (lf 3408241) (lf 8191237178713918963774) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 963864884028997672) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1080969471202246720) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 855760899175350284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720901) (lf 1008906378532012043) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446953) (lf 7527091331768779194412) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 117661971955796) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583272) (lf 891813891221798932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276699) (lf 1080958476085968940) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 118759604789336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 828759098794573850) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 774704904928591900) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 12482838586) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 8191102041038283653128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 828759099868315690) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 963856091224653852) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 954868679756480552) (lf 33538393350157) (lf 33538393350157)) (node (lf 16175079569) (lf 14227767368) (lf 16175079569) (lf 16175079569)) (node (lf 132507192074417) (lf 7969759128750899150860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590002182) (lf 1080966172666970123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 1008923971389489238) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 8560262109091584475156) (lf 1007709) (lf 1007709))) (node (node (lf 7896026205551422750854) (lf 1117015861950873696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356211743) (lf 8265006136212335362102) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821465) (lf 666607513789169672) (lf 17248821465) (lf 17248821465)) (node (lf 3244321) (lf 1044928579017981984) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749213) (lf 8264979100320919928860) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 1008908578226700346) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 855785093397463048) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 1071957878195994672) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 117656804573224) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 15435874376) (lf 1728659) (lf 1728659)) (node (lf 1007715) (lf 7969885229540465754124) (lf 1007715) (lf 1007715))) (node (node (lf 3288473609) (lf 1080969473014235200) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1080958476085690412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 8855473108646722584676) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 15436144742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 8486421108292781178934) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 7010438362724686807048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326251) (lf 1044953867785797664) (lf 3326251) (lf 3326251))) (node (node (lf 12013887651) (lf 954848888547246108) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121478) (lf 1080969471201968192) (lf 126458200121478) (lf 126458200121478)) (node (lf 136355549880548) (lf 8191237149027105013768) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457381) (lf 1044942878038360132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 837764098019508268) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 125351439925288) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 123158993305676) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 1044916484389994516) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 589835) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 9150539918246993887276) (lf 1515703) (lf 1515703)) (node (lf 6510321741) (lf 16643981418) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 101165404782618) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 85766739132444) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 855758700152094728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309887) (lf 1044936279760633894) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 8855392024062220468288) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637)) (node (lf 3359091) (lf 8560199081786545356862) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1116987273641295912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 136352327729216) (lf 14832738445) (lf 14832738445)) (node (lf 131957436235950) (lf 1044912086343483404) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112710479093893) (lf 1035927979182309430) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 819749697295401004) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 123159530176596) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 8560145015501272629268) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312389) (lf 1008923973335646294) (lf 10537312389) (lf 10537312389)) (node (lf 104466155389082) (lf 131952938975276) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321431) (lf 630578716770140168) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 7305766421785276301338) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 6863008536317934354460) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 8486421110491804434490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 828755799051681800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244363) (lf 909828291207708714) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 1080949679992307723) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 12885426216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131956429389968) (lf 14362001480) (lf 131956429389968) (lf 131956429389968)) (node (lf 16175177961) (lf 8191147079233580695564) (lf 16175177961) (lf 16175177961))) (node (node (lf 1433745) (lf 12483387450) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1117010363385987158) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020074998952721350716) (lf 7010456384819777716246) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14563860617) (lf 15033524320) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405495) (lf 918834384642572342) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 104465953177632) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 864776895194464284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 1026922976736215098) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642281) (lf 972878683709308936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277145) (lf 7969885249331675054128) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 125351036780555) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1080980466318344232) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1117024657037197384) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7231799298206673846292) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 12886040640) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 7896125292435443646508) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967087315) (lf 1117018059967381604) (lf 14967087315) (lf 14967087315)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163))) (node (node (lf 10671595675) (lf 136348770959466) (lf 10671595675) (lf 10671595675)) (node (lf 1441187618913386528) (lf 8265096208204882935862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13134604257418583777348) (lf 7969669054559328321544) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3457325) (lf 7305676356389798494246) (lf 3457325) (lf 3457325))) (node (node (lf 1417349) (lf 1080949679992668188) (lf 1417349) (lf 1417349)) (node (lf 40136939708425) (lf 7896125303430559924288) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 8191246156226359771144) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 999907981276201030) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 94567060275244) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 1080990361923141672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7231871355800711905300) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1026932874287022156) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 792710508083281932) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 1044919782924877850) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 1116978477548240924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 136351656640566) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 972852292208558088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 7969849215037097885734) (lf 3440961) (lf 3440961))) (node (node (lf 1035923583015338118) (lf 9150593952646429409308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 8855401031261475225664) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315497005) (lf 7231799293808627335180) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1026920777309929512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1080976068271767624) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 7010510422517748121612) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 837764093523214380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 1035944469642133588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 8560172037099036901396) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256777031044682629126) (lf 1080981567642140758) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124061) (lf 7822257256844736544822) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 7231754255613330292744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 101166210138144) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 8265096210403906191418) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 8191120055436793167880) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 8560199070791429079082) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 125351037042728) (lf 15906218155) (lf 15906218155)) (node (lf 14430150867) (lf 15033172040) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 972878683977744396) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433735) (lf 918839882200645639) (lf 1433735) (lf 1433735)) (node (lf 1515699) (lf 8486367059599694495788) (lf 1515699) (lf 1515699)) (node (lf 12691900407449987498056) (lf 8855464099248444571744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17181802716) (lf 1044917583901622294) (lf 17181802716) (lf 17181802716))) (node (node (lf 101165137297544) (lf 1117018060974129252) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309471) (lf 1026920777310076982) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 127555697704992) (lf 3408169) (lf 3408169))) (node (node (lf 6644097059) (lf 8265006121918684200988) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 12483117114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 7231979435594699227144) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 9329000488) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 117654858416168) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 8412670172889455689804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 6272586620770541846548) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 117656804573256) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 918828889097732140) (lf 135802505322647) (lf 135802505322647)) (node (lf 14966939803) (lf 136354743648356) (lf 14966939803) (lf 14966939803)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707))) (node (node (lf 12550660251) (lf 1117024658312331376) (lf 12550660251) (lf 12550660251)) (node (lf 106115624272048) (lf 116560447045686) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 828747002958528520) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 7231916401692590342182) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8855355995265201438784) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 8191264170624869285896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506539) (lf 999917876880851032) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1663115) (lf 1080958477897957420) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 136347495776296) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 1080976068272013388) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 6494019607249497178132) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 8855446056262632734764) (lf 16711688377) (lf 16711688377)) (node (lf 1810589) (lf 765696606900404250) (lf 1810589) (lf 1810589)) (node (lf 3260687) (lf 7010510430214329516058) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 7084324429206577840156) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 8265006138411358617658) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 6272640657369000624136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8191237165519779430438) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 125354795368476) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 1008911876761583680) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 6272586616372495335436) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 8781695121958818873412) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43c747cf8fda1f3a368c8170da11f5e40b87d68ee31dc43f247bf8ee21efa3dec7bd0fc51eee3f087ba8f6f1f843db47318fc21cc2367c8070d9d1e0640387808d6f205435b480f90261ada405c80b0d6d202640486b68fe7204435b47ef901e1ada32cc7f30cb11b463f7865880231b4400846cf8d9e0042857c0e500ae42ba894c18f2251436603090d8a0c701f4831506580fa4192899c0db0871029603c80a4814301e405041f580c207d21fbc07f07ed07f603081fc83f301840fc41f780c207da0fdc06103f5089e03e8226843f01f410f422180fa0882111c07d0445089603e8224879b018c1e6412f80be04ba04fc079013d027603c809c814701e4051416380f6058a1e7c063079d41a633e9068a2630df4823406d808601b2897c275018544b62ff86bea25734ec0b68d22a25301cc0718167029d449e36686bea18b00d406790eb21891d5e3f68756a24b033c86251238d9640a2890c67f0d3d447e2af83aca23b059407e4f2582d23c921e8c06307a1446e28d9119888e139a3b7c7bd0edd445e35d8360a22b04c4162479d8ee21e7238bc8050e2d444e070811ca22307040ee510f84de1872886c0db21691bfe069803f0a5502be37f80aea17f42fc046510b8c0e2a12884c2cb0da9441e3c186e0a20b0fe421a41ed83da02ba881c7850f2b201c3ca5097815e425c08f510185b60d2a87fc0dd018543f616581e8a1f700cc04650f98a3a10ca381c703015d43de02a811e8df31be40575099a13207aa85bc11908e51fc640687f10cb11d76372875ca14303340ff825103d11d7e17782e68e77015401b83e300d115e62bc861c83d301543af87bd0e7607a4005800321411d7e02a86e90e2642da0f6c75f03d943d632082a2a1e7190415350f184520a7a877c70f0e3542ae00880af21561b3a3a6c7bd0e9942b603e90aca1db09a430e478d8ee21e3285fd0bf015d1bee37d80aea1d71c1c07e50e98dca1bc2109c303042541860309060a1cf099c1a350e580ea084a871c32105060d5a3b5c80d0ed543861388346a1bf1d343de86f4a1bb0354121829ea18701e406a82432185436e3fd8776a1b309940fa50d78d1e435635b87f9101a202a3a1c7ed0e85434e09983628db71b6c3d7506184ca4182868c28f06a5433e387874a8ff71ff43fd47018e0202ba3d4c80d0f511da608682c48dbf0d4c36f8768a19b165c81947078e0e201c37150bd81a642f23a3c8050e8d1cde3fa8736a1971cbc372c7f50dc943260b381b2a18b01640ff90c48247015c05790970245431e40b8768a18b00d403346ef900e1bba81ac6590d6e40d43f750c38092027285dc07500b206ec85d82150e6a1d2640387488ebf1d7c39b50c180b242ea85fc6f9100a1bb285ec079007e027237ec6fd015d1e1e3fa8786a17706ec0f550b986de11fc1e350b780ce000408e50b5808614aa859c07f018542c684b80ae8dab1b54057470f8fea1c3a84bc70f0ebf1fd437e46d58daa1bfa36bc6d70ebd1c2e402870a8e3b019c05790970dc11c463f0871c8dab1b54388811ca15f065c08e4733900a1cca38cc8070e3142b60e182268f0720143c150ab900e1bea854c72b0369429e06890a5836602bc84b872aa14702d414f47398e221f8439c50a1823a019c38588050dc1427e396909d900e1c1a84dc6d70e751f6640687d8a1331cec05786d70e011b4e37886d30e1203f284bc8050df1425605b834aa12701841389061838207d23f5c2f10d411d9e0308271038207da36cc6d90fd50d16022903e86870d1406083428dbb12ec2da9060839b1b743b341cb8396073433346db8db62002848c12b05d141ae8358768a11f0ab4162507d8d6e148c83e880aa11b1a0417886a2a1171a0436282f50d4541a636090688ee7412401846df8dbe1dca844c28f1609421e0e1804903b942160869080a1070d5416887730ec3205c3b05081855e41fe17e82c4a0fb20343e0507b821e061283cc43f098a41de284810f08dd41ce17c9072a0eb0abc839c11505891a463348690a0e313f435f506f8cfe132c36282fb85f61a8a3d5c7fd0f5541b602681dca0d7205c3fb50698b821a7a3d8c8170f61419e14e829901854196136821ea0c709ac11050618d1a417e290905d8ff61ff43e1505b8ac61af423650598cda12ac21e8458a0af005c01683aa838b07140e18318a0ab0c5418c905380fa070c1368220a0a31b0c35343cb80c60f3434183caa09f1f84388504d879a15ce2b9857b0ccd412e35b87cd0ffa203a824c1c5038e199a823c0630795411636286a6a087180c35f40d98b9e172433e866680db017406c806c8a57017403644a3820a074c018449f8946197424f45278a56149c35f504180c60dd41e6503f80ba036c036503d8892112c81c503b8d6e0d4c405880d0ee940e60ed81d5006140de28586bea06b205c40450338cd21a3c2a890318ff21f2e40687caa05f08cc816c6b70eae1fb4408502b8c0640a628186bea04f199432e81a3034a0b9a812c6c305ee408e26986a2a043198432e858d0b0e09cc0fa501f8cd219d4348501d86460c94561501b938e0c844c850198886111401850178be20a2431450158d560aac194831b06092f2680a84b109662f2280acbc709762fca809d013167612ec5b05013896212cc59e5011851217c4119500f83ca081a346c6690d19) (ReplayFast.packedGroup 6 0x37421b525d88460dbc2b683c6a4b7039484b525980ee108437c4f019e0a0fec7805257840a3dba92ac0cb01a2345a929c1a524a30c440b1524f8bda486a926c5372065492e2ab9249a0621a3a923c449092e0e04333523d80be48f28e8c44723a1491629b855491ef01448aa48e1a462030c03d831891b3238446c839311ed23861ca838f11c14356334901f06424352921c321051240ea920c623247f1b643ff523d80c6127a73ec25104aa39f286fc22b0112437c872523b8e221bcc0455239832e03940a7523784ce0a7a91ac267069148ce8748088a1f700f487d523180fa09b4061522f89fe0622383c3e108ae01a438380fea45b1b3c371509780ae425a915c22b03764392914c0510061489e2a092258d0a199a858c1a301e204ba832c487079d1f0e0c890b102411f061889064855313b429087c10f861ea43fd845f08b60f54326868c85430aa405b82a0a4470cdc15a8312a443142c04d818aa43f43fc1b3521d89a6414290dc5350aa1486621e84a908b5485e26992158a0a14c2909c2fd0ed1484636286bea41f140435f520d8a0211b2905c6810b86482636086a0a40f111c271520581d6058a901c65f20fd480639187c0a3ff0c9c1b151fd84da0d228fdc44108d9133626691e6a3f3035c21b51f786fa0f328fac7c70fb50ece36086be87530ea400d83b2a3e71fcc36c8628a3e3035c05051ef86ee0eaa8f6c7af101d47ae36186bea3d319fc17d51e789f6110423751b18bce46c2329c7a90f96153c3298458a3cb110423951e389fa026c0ae8188894b04ac34384a4a3c31a1c1734471887e11c28efc7f30fba177a8eec6610ac601441bc83aaa3b710fc23751d98d0e04ac17351d78d960d8a8eac4ff23a1474e393880ea3a3057427151cf8f5e200434851cd8f56116a8e5c26d068d472636486be880717bc201453f8a7e14f401851b789e246da8e3c4b708b603ec0c551c58882138286dd0db06a9470e1448234a38304f40c251bfa1aa1a328dec2af062546ee0e18220a37301dc0388402a36301dc03a91b0a36f01cc03891b5864605de0d88176a3671fec34851b18a6e177a8d7c6cb0d7d46b602c878b0f0e426c003c6fd000e07aa8d5c07708461be278cc4fd09cd3b761ba90469d73012c04f4eb79d6e065c76e4eb79d723adc0cf8f189d7306740cc81a11d713b760cd81991db946a638586eca34f05bc04451a5806e033c10283e300d5468e06583fb007602328d0c0cb07f600ec406519f8a0a062a8cec03707ae0f048838068a33700fc04f51998c6a185a8cbc1a301e2058a8cac6030839455e04491570369464e022852aa3230674165811ca31f111c27c851709c146360ee82b10589452e1ba914a81ef058c07b84e0a31714bc35f5189835a146a8c3c57f0b06199a8c2c0790311460e28486bea303142c050517f87020dfc333517d8a12061a85cc247217145ee1ae86bea2f30d6413390f2a2ef0a8c3648362a1e70374879517582d206ca8b9c05f0352030a8b8c06922df43a4045463f8c7e1afa854c70b215145b6134829ea2d7190421a51698c8618ec35f50f9a1f206d28b3c2c70691459615a831886770cec06151638c861afa87fc26721fd45862fd9036a25f06b4897515f86d60efa87fc1ad21fd4576074812ea2b706a402f912ea2b306d404591578dde1cb28aac815075d454e27986b6a2a31c24378514f8ab2199a895d12b01f9404637287090e1e4044034514d8066019a8a5c499208d452631e86370d7d451e05b80b5068d45163709124a287092435f514181ae060420b809ea27f00f407e513da18e202289dc2ed069544e61ba83aaa26f00bc1d65135a0920772895c70b0e09444e37c90a8a1f7115c07f50f784ea186a877c11f21de054285fc2af063142ee24a8806a173106405050a1a096155284cc55f075d41361ba83aca03b035c20a80a0a0370dd41d7501181fe12ac08f48178d6e1df41aa481586f60de4333441b8092092420d80a090271b043534811901e1f1429042eb858644aa171c2e30cbe0baa406c071217d202e02c909883db01640f6480780c64132251c1110945084e03a8212900b108485c47fd8322444a3fac19121ed1fb60c890a08fcb01c487d47e384ae42ea035c05500d5019e02a806680d3015403445e18d5217822efc6a90bbd177635485dc8bb71aa42ed45538cd6154a2aac66b0aa9053e039814e811b01c4046421580ea08520a8c07302a1055603981548787016c1e143c180b60f02044c07101110fce03b83f2877f016c1df43c780b60f1a1e2c05b0789054e039815283df01640f741eb80b207aa08fc057023d048602b8120823b015c08e43f180ee0fc2045c0710115117e336845e88bb19b422e445b8cda116a10bc075042d1a3e334868e860b1aac182430b8d560c2a184c6ab06110c1e35583068d2719a434944598cda11623f0d01d20351f3619090108aaf19ac2ab454f8cd6153a2a8c66b0aa11d963fe87648e831ff43a047c78ffa1f323dac80d10151e8640687a08ea720343a94723901a1c8a008c7f500211e4e3fa87b48e131fd438446f9900a1be23bfc8050f251df63bf877c8edb1dfc3b6475b8efe1d6a3a2c77f0e891ca63bf87288f8b1f1c3e247af8f8e1eba3d2c7c70f491e463e387908e4f1f1c39347dd8fda1f723eac7ed0fa91e8e3f687a28f1f)) (q (ReplayFast.packedGroup 6 0x8ac001814f0002002c3a740038e3e1c443a686f30426000c044474f849e437a39ec3850ccd0a4605980b106ee013c018428b84ae07ba142c19701ca059c87741eb80ee17640dd8285101607ac3f1873d05161dc43074285850a08543a787490ee21bec148860e850b0a1c142913d0c1d493e86d8692a3df017c02e8140a22f1a1c3334f598be63d627e8c44307593e5e1c98f7b8a6e153a7bbc2ef211d3d661c885af0a9d3c1e2f684ed096a16ac1c98652910f0c9444348998d7a061c0c280470141225e2b1805123dd221e2fb80870fe61e8c20248638bea0c8414182388c47133c8f345c790da07444728863110e225c7838895249e074447285c710c6221c78388950bda225c44c86c50f961f9c17c80bb01720d2c1b082790c453c1e0ec81d09d6b3f446de83d71fb5221e4a981d103b2221a48dcd831eca0f5c7b3488783ca0be40e885c71f2e074493880bb0c2e0be444388e50b8e218c01381f5004a02e4014807d0cfe0f441a58f070d2e246c4ad8eb50c0e3d6a48dcec31ef63dcc7bb860708fa246a75ac07b06063dac4928eb508fa3c0a783c07d00f63d6478383031ef13e5e93885c91155218e93889628b8f0744938886303b2171a795cf531ed217647b8486391ca02ec01381f503a249c417c8f97113a218c79589489f2f23940e8927105f23e5c42e80bb10be185c3038fe49f2f23940e8927105f202ec03f807d1f2e3e647ee8617128e17647f24f9791ca02ec0e8927105f2185c05d802703ea3cac44c8fe48fd31f1c3f448998c0e2262795c1e51edd23a64a685a110cd239679581d124e2239443189490b4e23a2472cf2b10da16e42d088e49e5707449388f2b0cfa258c4b485b710d93cae2c981d124e20be44558f2b12be218c2d881d912793cae0e88f2b0b5216dc0ec88589e570be42c988ab03a2219c786c5ad03b22502456c67d11571b14350488783a20764443884491171b1426886a2910f074493888b11156221c456888b116522b62d685ed0cea40cc29b88ac9d973e64720822b1f59074645b888b03a225a2445c2f90d8a222a733c67d0d4139861b790aa9c0718b421c4cff804e07d248ac0b900fe01ec32e851b09d123e633282c491cf131c93541d1914a209c44282f9030621040e88915041a17ac155831d00f201f427a8cff1c5605a479541d183a224ac36582f9111702ec05c834b06c5196632c85238f5e1162199c5f90d7d07460e8818310810cc62fb8e0283a323e40e888271115074601282f9110a23e433484f106620aac33a8827063a1aac2fa86b70eb6202403f807b1216083429b81d10da20c9c21d8f1909ce23d488b808704f208d2198c67509e20c7433486ab00fe01e4037807d00f6398440787b50f8a1fe434884bb0962239c15584f1041a07447868ecb1c563e5c1998331010605a492d84210a45398603f80790bc617dc2f58e03128a242c28383a1083923e644284b709e2229418e86690d56407c3fc87b50bc617ac78886c911f21afa6f5ce671cc205a46f5487d8bd221f2938c07900fa0a6c49b525f8d7a092a8bec07900f645f28f4c5010982476a8d9c611227b1ef438048f989d60c743558669113219d427d84f909fa49c447c85f721a746cc3f74e7f80f201f4714816d1cfd3bc605c807f00f649dc740c51b09c9397e29b85509c5f0d2c1b24e038bd623e2413c07f00f613ec3b1c44109cd00964138e2f0ec6060c01280b9025e02ec1a08e5f1c060bf441e4e5f92d2132c93586bb24ed380e0998e029c5f22dc77888278ec6009405c812f1c5e209c26589689c5f1b144b44827817200940978763104d383e3f986d90c4133fe355807d00f60c2c67f913c926f17f41254827a3d225a23b1ce0f116e060c717876310820c9c7408827126e221472f8eed841a256a49bc0b9004a04bc03f807b126d397e03c807d00f637fc776816f1cbd3a0645b8ef10ec51f763ee85dc9c1f1d8c71788b71c1e3a04778cef11149222619488889c1f01e471786bd00fa092c03f80b9004a04bc8c784fd24bd24de49b8e0f088e122c274493780fe463c27d927f126d3cde12580bb01620a9a3b1c1830ec62102740c6bd00f201f414d824a83a31aac18e81d08ec71d8c71780b901760d2c74046258fe61b643124f119e2225542f8887c9e2317942f5887e9d03380c413c6bb21a51dde2d885a910c51d9635581d08ec7060c05d80b906821d8c74088228ec738bc27586bd0cd2060c45b86ab023601e403e82ab0cea3c44413831b05a21d8c3b2876b0f6a1ddc80a835304f208b412588209e2302e405d83411d0301e470181331e6e01ec7884e0380f201ec6f6cded1c0539a633a927c9c5f02e40129277025d383e03c807d060638bc0b68e809bdb37b4734816d1c1d3bc619488d69c07380c778527f896e245293ec2d10d220734401527b80da0d9a93cc7af1002407a93bc07f00f6446293ac03324e701a487487e4a4e3242c25b892aa4df1af40c3526d80f201ec2828186830701e403d810d030549ae33f86a2a39b47343f75269a3da1162933c7cb0f6a193c2a84e6390061a3a701ce6302de380a6f6c16702d237b2709c16d1c253cde71d81691e6d499613581c903ed294e13292629493012c0504a3b94a629241c88a3a83a317ac1068809218e0c120e7c1cf03a2199a931c1c103ed498605a8436a4bf) (ReplayFast.packedGroup 6 0x24a449392b30a3506fe0a780b300c206fc1eb83dd07b60b347578e9f1cf63ac4294843908663f8c1fc840708223aac95f89290ada4af475942cd859a3a3a1b8c1ff10a50b360df83d707b60b347568e9d0a5a0dc420384e108c242621b8c0230026133c1d542cd80ba017c154c529028106fe02e82a9059a237c33f84c70d8634f434f83d3037e34da166c2a900ba0184698814f01660dc449782cd1a8215ac2d7843912524acc49342cd85520b341b8c05f00ba13240a042cd88ee01743078d2e837f47a484c41bd837e06f436841238ada097c37e8787078e00341b9837102460b34164868d0da21fda154c05d1a7e017c0a0852900ba4a4469f414f8166018c030805f00ba014c28e814f11be163c1f58d391a5a34fc69e843908660fe4697819105521354283844108e6101c20a83a11a76344403b841f06de175c1f880c90c82380c3ce8d331cfa1c0a154c05d1a7a01846988d3f00c634e428e88df0046004c23b84c50912183c6a083d50ad634dc1d792830551183e02f805d1a5a0644059843900c234c40318d3900a619047018d331a8639f406884270ada00141e38009001a425a002c7890f0e413c37e8005023d175e02e80611a62018c69c8d41257e17462b5893912950fae2c7851d029e018c02e83eb1b6604f46ea458f8a3a237c0a7806300c2017425384bb096a12bc2e8890f1242252c471868723ce227c1f58d8903ca21921f5c8df0bae053c059805d0586242421c8dbb22920fac275905e87d7237c0a78d77058601740598439121236ec3208da101a201846c18e031b7a15b4213929f00be35340c88db9017a014c2c786930fa2207c3c883eb06d61bf43c392b1078d163e46f814f1aee02cc030805f00ba014c6c18d4d0872064430f89090d2636ec40f8e030c824a7c6de8da1084e15b406887010b1e1ef42de860f127e4b2e29b85e70aa12426059805d029e10e46db80611b06237c011801307aa15ac6d8846909aa0ebc95982a992960aa44844d7780ba35b409e8d769273168c2d78938a593141c8a452c7817e02cc31c85cf0c020a8a425d14910954b168d586e0a58714d42a7484b816610e20a7c14f0586212a2ebc4bb096a045448745d1897612d42578921121e1a0c471458f92960aa434989091002043c3e2883509e214820a7c8df01660184747858f07ae0f741ed8e7b1d623a7c21c84331fc6101c208861f07f23aac20f836f257e4af4759825f0ada053c4a585d10bae0aa434989090ff20e843e5854f12714b0602981910e394afe1b7841f017a159428d847725560f1a2c7ce8f0166018c0308e791d4e10e42198fe307c6080c74c84110b1e3aa495ec6310d7d163e0318ea700c239e4302856910b6162e2c7865b0b154ad628391da9d2710346f84e8f816610e431e928c9d1b10248a4484b8166018c4258e8f087210cc1eb83dd1d1a3a4c20891489097017c02e81451096237c03184d508d24ad495dd2bb07c60f5c7ec52bb9f920f747e752b5816610e40308641256a4adc1eb92bca56b01740318e031d6a02cc21c86410c3e10cc05e82950a363f3214ac3f900c6018402f805307ae00dc7b38ed51e763e9412f80cd0322019c37086e30dd246ac37786d71fa60a5420681b1011638f2425c4a7098a4ad41ee83d70166018421c843310964aec3209099257b3d940ff8fa2a133008c0099098a57701847b78fcf03fe10448b48fac9097237c43282a910954ae693e8009078d4ad60318fd709124ad295bc06300c23d9c101927f0c823f6295ac0b3086610e403180611ece13f4946914922d218c47ec858f24fe3f6c2b4885aa2a301c4019808b0de21bb4372870f0df2019c0f1811c9de705bc8a84e059c0a3bcc0b68e109c0b05bc0b38e04a56716f434192828f870b2c12e87c2a56311dc28d52af8aca1732956c023002617ec2fc83aca557440c1f850b78a1242da954c02325414a9e1b783f0a4b7065c92d52a589f61afa951d2a31a2e05b46ae52a382de059c68a51518116454407f52a18bf60fda94fc25f04a236f43178da0a45b48b4034529d8a3635e294dc06300ba169c1dd8dd8a53317e42b15297806e01a41cc87810dc54a562fa8556a5270a6c1b35291817a146a446c91d0b82223217ac68105ea22aa947c6010d7d467621e84589fbf0a3c1ab491986d64672463c8c7051e24723aec75d0525238e031805f087e128246fc2fd11c601749478db911c64a3c02f8063093e3f7c7eb8ed907b611f446f488d923222340f2884ea51f02f4031805f0a3619fc22384a0a51b02cc21990711fc702cc21c85fb0865253e02f805d1ab20b2c6e248e38996253c34e80bd00c2146c7b6894f11c602f428d869d00c6380c7eb856d1fc5238e4a7869d017a1344265851b0166008c00984390b82170c471890912720ebc1c98fcc929f0bf494780bd0996146c4a7928ca51f02fc03180610cfa1a842c786c10c31253e476894f0776248a946c0631fad4a2e27f815d03094a266b382011ad53c7610182051e394a1e11d829ea50b3a2469982031ce54a0e0318061250314ec2c6527f80c601746d981ff1f49380e0598e02a4fb09448d6480b84a2202a841c1970332420a89ec2b5062944061b583d3077d437e79a81ff1e4d1f8e13891008ee302dc30e474f84aa032c37e471f839607d20a7c3f30c1e1ef43cd40038606))) (q (q (ReplayFast.packedGroup 6 0x7a40318fc9027a3a62313c53b0ac5048e3c883dd07ae053c212800503d202cc031806100ba014c484819f08fe223495d8f65024610e470186411d6a3e8c2b680cf03fe4ae4000412380c23d946868d0b08fe067c21284a700a610ac79c84c909a6033448e881b109e24840918693247e189a446c14f03d200141eb83dd0f222424030813d1cee3a7c49c869d0a061324446884f1d0924e67478e9e9267144c3df87149213017c769813d1cad1e460a781e9000a0f5c3c88909027a24ca484c05f1cae11fc484493392661e441eb8005029e02cc030805f1da63d9421a884f0c823e8a499c1e90166248e264843292131094059806100be014c72b8e771d1e10d431e819f0a5a190440f8e851bde01c400049038a5a45223c8c3dd07ae00140f48063257604f474f437186e20eaa002c1e90046004c00283ab01660dc62678432800b00140f4813d03d21e441b8488da58e18fa3c8c50311190dc602e8371029e017c3c8847f1a5a0f747478e5c8f23053c1b8890307ba3a3c484463fa2f618fc3c8490992060fe421280b300c2017c73d8e5d080e105421c819f1d5637d403b8033018e242492e8eb30c6a3a240ff8251258239ba484c0c700ee018473d80bf00a600843c287870dde1bf43f2825704520884741490380ba0fe4212806100be014c6968d311206101c20a819f1a7634441b789091a8215ac9558804922f1e541f84909816610e402e80611a62014c70186411a8634cc92e87870e9d240e03880771a22103c69d48e380c2018c73c825104ba097c7438e951d520d64317879091b304f40f44467841a40521b8c1e906e214b4446437183d2053c286800500c6017c0598433027a39640cf84071d4210841b8841108c213821b8c063016610cc09e84151be201c420888f30d7e018c02f8e5900c239e402e8d39016610e4029869b0c8613547438477000100160f480b300c6018402e837111e600146d9918b08724adc35f91490d8218c47ec88650b162362002c46711e60dc40f4814f000a462c02e802300260eac2038db5082a02cc21c88e3213236ea471c05d00be35340cf80611b061094029856b100a45a46d09255040249f2002c14f084a008c009846707561054203837103d202cc030805f00a60f744718fdd1db63dbc7208077033e11fc063888d087200140008fac800b01847b7805f1db6008c00983ab080e3f7402986351fca097c002925c91c7119c84c488d91e6462a233c1e908d20dce02f805d027d0dc60f480230026119c20883aa83d302cc011801303d20dc41b9888d08220eac2808432911b018c02e83df87be36cc1f08fc887bf0f6c1e98db086e70dc40f4806300ba3a446db8fd506e60f5c7e54371829e143491e81e906e2140c280802300260eac44682c307bd231e3398690911b0bf44718903097224821efc06300ba34f475183d71d350dc60f486bb25190d760d8852483d3017c1ef893303d20f6c1ae82c31cb50d760a781e908fe143446341e9829e143491e806300c2017c0f48f8506e23b120f4c93300c6017c0f482c31cb107a60a7835d0a1a48f403181e91f6e0dc623d892283d309441ef81ff019e053c0cf835d12660dc4286923d03d243f4163890900c63fa429880bf017a1b2c1a4437190960dc2000c0cf03fe094437c90970dc2000403343718a1a48f41b8806100be22341ee8fbb1f16213c774488d8a1a48f41b8806305863a8a1b8c06307ca0f6c1b88917111a147c7a6437187b6018c030805f08f612bc76783711d8922360318061122e223428f8f2292670f7c031835d029e143491e806100be24cc7ea8ed71ed63ea4427c47f03fe213a499c063029e143491e806100be0f6c76a8f6724fe242623d884e87bf017c02e814506ba053c286923d00c201741ef8939126611e44848917111a147c6b3493380c6017c02e8932927302cc219806300c2017c02e80531b5637546ab8d8d084a067c4258de707aa15ac1008dcd080e10546ee8d25100a032c93e43df829e1434031805f00ba0f7c6ea8d5708fe231e91e892287bf053c1ae88c687b30f641ef8dc8918f143446386c70a61231e286923d00c6017c02e89391b4e354c23d88c70a6124e6286923d08f2248a463c6cb118e213a446c0b30872245c30f84bb12420bdc44649339aa635cc23d851f122d242602e847907b2245c28f8d7a86bb017c02e8145029e24241ae8929817e02cc8b482a6924f249c7fa83e51fed249e1f083e32009243e1eb83dd07b63fea484c50d0d7e14c47f1490784ae4302479c0b308264ab421a48e3896612ac487486983fe21a20dfc5030755053e0a7805f00ba06fc0a248d98b46216a429cdd907a6374240fc01323e211ae2fe86be837f0b0c0df43738046004c208846b0755053e0a781bf00ba0dcc294813d1b711e4605f80b3054d163e46c88f30722241a1b9c14f037e163c1b945d7816618dc20584348b1f0f5c03185290b1d0dce0a781bf0a52018c1b9858f827a3f5a1b9c3dd0a5a14bc267837289133f9c8bc8fb286e702cc1b98ffd1f9a1a748a486bf07d710d42ff85ce86e7008c00983af225a0eaa166cdbb07aa36c20a7c14f126506fe02e8063037e3a9402f82a9029e06fc166805d00c634e40308e79016610e432083711d0d0b3602e80631a723a9405e80b31d4e0f94751852911be24bc21c85a30b5e) (ReplayFast.packedGroup 6 0x654772800f000a017407d82a900be018c0308ec5019a00d4059843308720fe41c68ee707c6080c76f8067082a1b8c6fc86ef05290e3627e9148837b003c00280b3037a10cc7f1843907d20e3427e83f9019a00d403180530d7e45248b486310d360f8c10180670dc21b8c37782951c6a394c7248251080e46ac726469b806a39447dc829521d244921c6c0b308723f8c2198415081a105c066803500c6014c35f914922d218c41c6825f0d360f8c1018ff3258a019a34dc25f019a018c02990011f7246ac8a243e9816610e4219800f00c600140308f6707d2388c20a84171efa45241f18f8687d3017c03180611d8a0384059843307f2033401a816f052a3bcc37884510e1e40443fa8f8508ee135434d928c87cf05bc3698294871b3fe41f19006837b00141f481bd00ba03ec02f8141037f14b449f41bd801e001406680350e5e1b94033872d0dde03ec031806100be0174029919f037e20640a084a7099e1324269882b105e20ec336843d0ce616ec34687ff0fee1e3c3d883e709060e3c1c680e1052a1b3c7118cfb03790fa628e800f019a06d40dfc063000a003c0df84f902de38f407d83e911e639241f083e31c9e213c72843e980be017435f852f028106fe0b280b30026027c28180fb00be017449f8140801f018c02e800500be354c070800f037e37546b98191023e1c3c39783e90a5a2034064880a901b14b428e805d00c6017c6a98191036a05bc405c93f1a410fa602e806300be354c002800f1ae60644070811f0e1a01740318d73016610cc1f4880b007200f469084151b91202e1fc86ef00ba018c02f8d5301c201846c48053052a348420a8dc9081a183c6e98d9b06da0bca14ac16f0529183e0598013047a02721f4c3f9213a1bbc02e806300be354c6b980e102ca0b346908415227e3722179c07503761b3a166c039052b032404541bf80ba017c25380fb0281053e01180130a0206fa091c16f22b1003e007851d00ba018c02f8d53000a03ec01180131ae6064409191ef0a5a14bc26784d3029e10ac1d5881f1b92348401e816f019206d439683f70dde374c1fd808a829f018c02e8dd9029e16ec2da8860829f018c02e8dd912ba16e44324123800a0174031805f001e35cc07d8123029e05020f5c03903d30324779414f8b26001402e80631b6602fc253869d07d21e3c3ff869312ba053c179886521e623441478da6829f017403185291bae1a7429780b3086a140c02f8d53032201846c4889f059637048bc8da701a224fc35f8d2100722032091c005001e03ec48191ee801f11dc02e806300be354c6d980b3001e3754219843902461a7496484d482473f8c0598439086601740318db300be354c0078dd508ee376417e84d5024621942d785a310aa216c1d086268247018c02e8dd900c236242dd929b0402252c6d386350b15003e23d84af0966237c497400580c601740a781e9000a048c0f58295001e04f469c400f80ba0b3468540098ad6080412880d1235a0f1c004800f10150b36166805d07aa24e2166c05f00ba04f46968d2f08fe183a14ac1eb016610e40918005029e018c030805f00ba014c0098d351b66360c6a68db1084a0b340cf847f06d6380c3208eb51b4215b41e3878d11b234748a0914883d7048c00281e900c601740f5881d1ae6017414a8d0b827a34da14ac05d07aa0a546bd48d980e209440658702903b07ac091805d1ad907ae40e8123000a07a40a7806300ba06540f58db31b621094166836b0a5a2364685893f1a39342e37b80b300ba014c00f8071019200ec381929f04ba095c21a8daf1b2e0fe4045816502d2494c6af48d980ba018c6d9805f1a9a11fc21280bf0f1a0f1c2b2856d123a36f20f5c81d024600140f4814f00c6017429688d91b9207ac6ec806300ba372449f8d21007603240ca852f2292203435f493f8a5e24fa0f5c06300ba14bc0f58d21127f24fc35f41eb8a5e0654064803b0d7e02fc031805d00a60084406863b0bfa18ac9548da70442376c6e982511b3610a42b481ea901b02fc059806300ba014c010843507f2180c20582211ba6366c2108257101a08ac1518da6927f1ae40598419103e10d246cc1e9000a048c296893f00ba236469b83d51a82134c1f5492180ba014c490870324aa032468d492184a22482484c425017e01743c683c70aca15b4484861b1bd1163e05984350bf2163a49fd18b03d124e609e8d409243095c6ca491d8c5a186a484c0b30d7a452421a85ff0b89238e02f805d1aa20f5414a8d5a903b048c00281e900c6018402e8d891b06361c1ea8d91052b14b4297869d1035048e0f4806300c2048c14a8f67027a39e240dc3eb0d7d0a560f4881b052a1e46297852d0d7d0a5609181e9052a1e44031813d1cd51e4609180631e750a5605984390c3e10cc3c8803707c6048c00281e9029e018c02980cd032a238c95d92b71c0619040338fdb052a1b84214825f103a1be2471c195019a02cc21c843300c6014c09e8ea711c6380c3208ea91d0e10a40ff80670dc2496437c8ea100e23a4a446c2cb0fd9206e3c883e3024607a440d88d900c63a9c427c69d07d5206e3c88037024600140a780bf0166018c02f805300424aec76a86370bae067c21a8fd31e760fe43018419084203341108e3d1f2a095c406822b05463e921f5c0b30c6e0faa3c8c123000a)) (q (ReplayFast.packedGroup 6 0x136c02e852d0a5214bc26784d3001206440cf8d7880131afc1b7841f017e0174010800907f2465421582210d9e0f5436983eb1af51b4e030805d0da6206c6c846d386de107c02e805300222484693847f12111b3e030805d00a6361c6b880111a3d0026059806100ba10d42c791491b0e35c46d28dcf1ba211fc00441ed81c206fc0f6469b833e11fc0688251212d07b620f80b300ba10cc7f18439082e07b436781910da61a6c068838d1b591b4e8a4806100ba36b41288d908d9f01741c68d7a8d3702cc21983f906de107c029835b922e12220f6c0bf017a018402e83d51b0e35c46d286bf0ad60644068820104a20d6c8b381ec89b7136c03b80b300ba1a6c20b840d0832372c35f81bf07aa10e431e8de08d3702cc34d44db80e601dc03880b300ba347c68a8d2307aa136c69491490bae462c21c44898e1a122437d41e381c2425c37c84770e0a078a31fc72f0e561c3c37c84898772047a080c6390202190c149852d25190a4e8b48101816610d421c810103c314b42979042820302fc05982a2800f18e4154800f000a02cc00983d707ba001c080814f1e92078479890b90c8218fc296843883c301840a78f2101c202cc89286e10e160cd47a38529086610e420b91488203001c00783dd07ae0014070806102023c9c79086cf1c110406003800f07ba0f5c31c82a9017e02cc08081e11e921a7432090f3258e10e4296917a83c323cc1b8841122f624a2080c0070c72003c00281e10202031c0678e0a82030dc41fc80e101660a4c89286e10e160cd424481011c2a187c294843886e302cc011801306e1122689286e30dde00d4244808c85270f740708e0b0d9e3cd2080c3dd006a038489281ff04a21b8c374909d0dae0a4c24481011c2d122611480e1224a1b8438591910dc6427437783dd006a0084045822b02da040477b8f430f823cba0f0c007001e0f5c4348f30800f003c1ee83d7000a00d431c80e10166014c066819103c214b4219843907f2104420b84090dea001c3b78e331f6205bc20f915083c3003c1ee83d7000a18e415480b300a61b4c00384891fc610e40f091630166053c21c91491f690786059843307f210e4029800707ba0f5c399876f03c238ca3b7c191019a038432086351c963ffc0b7842722a11cce059843307f210e4029800707ba00d407087330e1a1bbc84e829522d2040471c4733816610cc1fc843900a6001c1ee80e1017a0cd43fa8477076e0ee4008851b1caa190471b44898322033401a80e1017e008c009851d0a5214bc267873309120eac1fc842b02461dbc19a91911caa39148bc8e368edf033405f80b30e1e1cbc0db834d054e426471c448983220384244870f0e5e06d40db816f069a392c8798e328e6714740c880cd0166004c0a7876f09130cd48c884891ff91b4e0c880cd001e0f741eb8005006a18e407080610da614a429784cf0e661e3c19a814f1efd1e3e28e80cd0166004c3b7c70f0e5e06d40b28747a2860272399c6390a5214740c8800501c2003c03087331c423dfc0b790a906691cce31c8529000a003c030802300260eac1fc909901c2389c7c6829523520cd2369c191019a00d4059806108660fe436986f5080e212c7138f89052a107c1b787138dda1dfc1f846f5816610cc1fc843900c2014c7c08e211c06190403882951f063d7c376842704aa1be2369c0b3087210cc030841522923e020f1c6f501fd001e0c880cd01c244940ff82510dc21b9438587330fea0eec1dc800683c305bc03880cd006a038402986d300ce44ac0c880cd006a03843fe87f503c607841db83b921551bd622884d48da705bc01a80e121d51b3e06380350046004c010855f02020eb40ee870907f208a437887e48c73001407d91ee87d305bc0b38e0683cf0d5c29287c50ef5004601c807101c2064414a80c90de21bb438780110df2079c08e438b8e1e047a0a7c8f30166105421984350d8e053c35f437391e602fc059864121e610d421c8411235d0cd60cf847f023d091e20391e70755040684c8451020106f6144832106ad003e007800500c606f479d83e91e660cd41b9824707161b3c31c8f4c8d9f018c05983e51e961a6e0df84328c7302cc009809f0c7e1414219438b86e6091c03186cf1e9a105c31f437380c602fc0598013013a028428586cf1e9a18fc31c82a2866b018c01a8e11018e0cd41c586f1011208a405f80b306e50e2e0318e11018e017c75e80e100c23c8c01a86e50e1e019c8c882031e8245e47a6433580c6384402f8ebd01c201847918035017e02f4059801f02ca38140b183010d363d040ce825d05964644389876f066a0d3414f822904760e2c796469b803e02f40b18301017e02cc031835924a63cb4878838b80c2018c79181bb04ae031c03880530046004c872874b0e9a1b9400886f500ce1f9410183f907163d3488f8f4487d30014031805f037a3af407080611e46003c05e801f224a094437087470e1646447a083e902ca1a6c7088e0524a6058c796830124551a6e002800f037a018c79d83e902ca03ec0308f23224a1b8437486d70e6609440ff80cf0166004c04e809f04520a4c34d8f4d0d9f0f8c20a8f448d37187c03080631e46017402f823d1e5a0504860869d255d0fa6031805f1d7a038403090c51e450dce17c829e8553001407d8372837b06f40c8805f00c6) (ReplayFast.packedGroup 6 0x27f242ac5e50bce32fa427c6a90bce14dc8ef484b99d617b466b400384a6000a41dc4f7110d20d6028911e905f03248ab400981920022415cf1d21bd1d3e038874e903f03340da43738ce60dca40ec90f124d05560cd81549037179c7cb481981ba45aa406c0dd21e9202e01c91a6900b17bc8dc421384b2084a3fec05b10090a5601c82948feb1b2494947e58cfe24523f1c5e724890bfe17f888a8f1f06a43f1476f89da4862399c4ff23a11c1606b90b88deb031c3f246e98d86239a36bc5f710f91b4e0868f768d9f1aac45b469b808e450233bc01b07ed18fe0ae84e30cca0c6231cc0b7044200bc1fb4637890e3b72307c1c103e9175e339868c8ba309940fd458f838207e226dc6630b19122633282e889070abc18a43eba2ba051a1f4c0d701450a2e0dd828a87cf3f747f285d91f310ee61dc83e70bde17b463943e7877233542f98c7e877317942f485e718e90ede57585f119450dce256843d09050dc61f48e131de90d6e280846e85e719dc3398ce883d316ac0f442cd8d0e1a141e842a9989e181c62a42938d0a14ec2c3425d84ba16742db8a4084bb29142d08c4c843f07a462385b7147d07a62dc85b514e5078e1ca839314710176019805c837f034c8cd414f9306262c1ca89848247070c0ee41018a8600c2059c319069502b62bb83cc80c70724831405f8abe01440ee85cf047e1a643c886bf082210c202ec0c72466019a029c6c105fa1a82010c505003f1b1c235401380e603940cb90aa801f17cc2a740078166004c8c0809c800b18e402f805d000e003c00f80051a8e02cc21983d70042017c2088eba80430f7402f80b30872452475f4005803e001c007800501f600841ee8053015a008c27e805f0166018c0308fe308721afc8a486311bf63b1c775858b02de15b441a40ad80a6105c1eb83dd00be02cc21c814f22923b8a029c0b30865008600f80b308660014003805f00ba0084689816f003e003c07d80b300463f8c21c84fd00ba017c0308d4900c61afc8a486311ab6162c2b588348047142c0c54021800e003c00f805d00be02cc21c8433029e105c6a8914907aa356a00fc007001e001400f83d707ba00d429685290a5e147402f80b30d7e06fc4798ebb1dc23b8c6fb80cd032a18dc8828122803f001c154800f0f2223cc47140118a0e11ca004c0390245001e31c8005001e001c0048021003e008c00983af099e1344262801102020eb41fc80e100ba014c0a78d23015a345a080c06100ba053c68c40118026008c1d683f9075e1144070806100ba00e400881e91acd0046040801300460eb41fc80bd0166017402980111aea10e420f836f0202087c6b5925503c6067c94e421f80c6018402e83730c6a35ec2c585d08203094412f8d6b0c6a35f200fc10106e20fe420883a1052600e4070806100ba007c1f38d66803f00e404080e100ba014c0088d6b1aea4954128841f06de078c0cf8197033a35e46ae8d6f0a52237c26a8477003e1e141e3925d0ad635f47018d7a803f0174029801f0dde0bcc0458d6902ca494a0f1c053002200e4040807101c2017400f86d509120b2c37782f31ade022c6b4816524a64a8a008c03900e203840c880c900220a52080c0e100c20174029814f06e2348c68b8d1907f202b603b841f06de06440568d1b01a209441ad40ad86e2104414940218012008431c40118de21bbc3878489023e02b41db80108043101c1b84009800e18e400280e1001e02cc030805d00a6040426d8009043e064412e843307f210340108d871b4a347c12880d102de0b343778488804302cc219840d07f20644070805d00a60dac01e83d50772143446f8021015a02a421384890dde0a546948e031a5500860598433081a01740f180211a51078e059843307f20644030805d00a605bc064801103c636446c082551c06364a1dcc03d06d6018402e805307d611fc1dc8d270022363a1f5c19101c2018402e811f0e1a1bbc14a8d191a36349c128842503d9097626d821f01c2147429484cf04ba0dac01e83eb0b1e1e421f5c19100ba0fe420683eb015210940918d2687d7018402e805307d636040088d1a87d70644070806100ba03440918d190d36349a12ec19100c201746c38da51b9e0944068847f084a425a10fc05d1ae20f546bd80218bae02cc3c884331d1a10e2004c00f0c72001c26d810105520014070806100ba014c0048021083e0dbc10f8d871ae236946df825103220344884421f81c2018402e8053007a087c6b38d6b1ade09440ce919105961b543869255213a0bcc1f58d68843f00f4070806100ba014c0c8821f1b4636048c882cb04ba1c3436a909d05e603246ca8d1b07d74474307421f83220f5407080fb0166018402e805301a2087c6c88d850d3a0d3c12981ed0c7e11dc0db81b30a3a05bc21984d51a32105c8f2421f81a2064407080bd00a6094436a81ed08ee11fc4a780bf8a52146a010c06100ba014c6ba8d8b1b9636a46e1819107aa0344128834f0596378431f81b70daa14742138e031bc500260078639000e136c080800501c202fc030805d00a600840048d751b16372c6d4819106d600f4068825109121c6437782f31b3a0fac3e0821f1ac60c040b3923887d708a411e91a71a4507b60c880d1212d002600782a90c72001c26d8101000a02cc0f6800908663f8c27e841c8013)))) (q (q (q (ReplayFast.packedGroup 6 0x3eb40ff8f6e9c2f3e2c7c48e169f1b1a1c8484b6b8cca0b92252c4a509a92d765b58b5c9f17316c65684b519993e2625c84b7187d3e1618d830a9f0714148f54f7f81da03bc3334c4b9efe3d741018da09487142c8ca425d84ba290c62585a518ad3e060488186996b19cc3388cb49eff08041028d8286770ce419d4f7d809202827afcf5f097212b46194f5f985612cc6454f59978a12cc5f2440b88161afa7a3c3931d253d0e34185889e8342c40a04f358a6e3d62799d0b1030921de00288769e6302dc05a83489e5f0dd41e848e1885e2382796c5af0b6216a45214f23868a0502709ce130d193c8634285889e3b1aa46534ee7872a3b9a399c5170e653bde066841f12313bd674782389de71b1c28286be9dd70e4c2d587d09dcf0e4c6104ee58a1211ba771c5eb16113b86364906706cd3b7e3418667020315040804ed79b9200c2767c15d06293b1e1cd84729d8b01441d68ebf805e0772753c5e71d4d3ad629b85e71d693af60ae87330a32393a75dc5e71d453ad62d890329d670d2413a82710b153ac622485411b453ab622492269d5717d42f38b109d531dfc3764e5f9cbe1a4a753c5b11d453a962fa85e715d53a8e3468e5fa062397a750c7cb1cbd025e05787bb0a25008e08b809700453a7e15e8dc09d3b142c74c4d438d821a041788d429baf01348884b059bae17942f585e716093a6e08784d108dd3a662fd83b29d271aa48258f7a9d2308dc747c75b0fa53a0e741862892733c1c49c47dd8fe614dc3ee4b0f851e2c3a2b7c5390cf2181c0f2856e9adf20541d64d37896a35ba62ecc5d1a6d3a368bf83d09a4719ac69149fd93fa155a744c0fb094e116a743c2730e3d359e35485eb1acd3a160ae82af20a93a0e36c87789cfb0a0c35b903b0eb639de1938e5b046539be22490389cd70a241438a2e9cbb0c9c72dc20b237939661478ab29caf0abc17c87689cab11243334e5385e2423a728cbd306422b4a17bc2f70d49393e18c91fd062939360e0858c9c971aa46774e49871e4162722c149030937ee0e18dfa92bb19cc4ae4e3da0be1a4271bce370bee17a45754e3798c217ac56a4e358a764892719ce330bd217ac56c4e3398d617dc57e43b7876e17942f58aec9c430a1c8f94e17992e12ec6174cb1850e08ca5b5cb6b096a2d0a646c28306a530c65ab84b916792486058843890c330c4430892119192426276890899130aec1894c31991230c46584c89991232542598c26986312b425c8c309c2b411c2c54cb1987a12ac6584c8d991a12bc6164e138cea19c45b94e118cd2434a705c315062e01f415d4e0980f601f418b42bb85760af40184e0780f64612702c18b01a60502701c6750ce62cb26fdc263044103fe07f909f036937e61bb83f69bbb37742f485eb15c9377658985f719052c5e6ee85eb0bca2c5a6fbc14920f531fe63f85e90bd617945704de39bc617ac2f28b149beb16fc3524a998bd6179454c4df18bca17ac57f4defa08e16326f4c08103150e161c285629bc733ac2f88b109bbb33b42f88b1298ff377463f85f7161d378627884ef13c537762f785f115bd130e21f84c299ab33542d485b51885335666a85af18a1375e6eb85f10bda2c0a6ebccd50bea2c3a6e9c047013905d627881749ba312c425d8c32984b27ec2fa898e90d313c443444c3898630926e4c6850a86199a6dfc6610cba36fa6e0c319062a09b41104dbf83e216426dac669237d36ae1c484729b5340c43464da58bf214ec2de85629b471a0c3334d9b8bce17ac4c54d91856a0cf41894d8d9b1a13bc27889e09b1f363c5ec84f7137d363e27784f11371363663484f713e5361e6c38c6f09ee27e26c3c4ef09e2279a6c2c4fb08823606028804d08e535f6141903a9af317a42f38c5e9aef179c9248f7a9aeb17d43da4d6f87261f467bd85238a461f426b5c65f03ea16422a4c549206935a61ca86529acf0c844074d5f896e2d9a6aec4f30fe5356e27689a29aaf14d433890cc9aa71a141744d49899644826a3c66d24d1350e2e086a0903716bc40d4d3d8cf219ac2cb90d68c7f13fc31f473d87061cf262ec5e718b934ee06e829e9a730ad419b83149a6f34dc2fa85f315bd34de58185f718e531762f585e915b5277669b8c5d13ba13bc4f44c5d89e213dc62e4d3789e613b427a89de9a6b012404f4d3393de13dc63148178362205a697c5e90bce31da696c44f02c2138a695d1ed08bd34961be83f69a471aa429b85e71a43412c2a84d1f8b76168c5364cb98ce632e268ec5a90b56314a68bc4bb096632ba476c00511d9345613681a5068d32fe25b8cbf0d2534460a481869a1b16e43104d0b889200c267dc6750d1d32fe28587f90f52471a61ac6830939252e35485390ce21fc44a54c258cfe12724fec7af0fa1257625690d2929f1f14292494b8ff21a3a49fc7b50ff21a4a493c5bf0a76249a313c5bf0c4d1f663ec89398fce1882497c1f50b1524a606e82a6924f19f42c34921896212ec612491780620af448ac44b0ccd243e8e7845e921312dc22f490387d60512479c5e72499239e292905d0d25238e1c9905891bf12d42548c3291b3436c80f48d18d52477a44fc5ed0d6d222e2f28cda910f1fe4346484f8cd6213a0bac1b102e921f62578c8a90d306c4292920102e921960e4826b044d218625a84b7095230d242dc5e50bce) (ReplayFast.packedGroup 6 0x27da955c4f109da27aa705c03102c2382a954c6a90bca3842951c32509e21ed2747c3951ef515562fa82391d1e1552874d0e90de94a7e93881d0a53b03840cf811e94a312ec5285107a20e46e294dc0d708694a4e3778294a523035c20a8eb89d27179c749500b8cea402a946c6130c89231e37f81408ba3231c2e88644a4170bc49054edb9ede3b6c1658fc4a5070ca493fc6ab063640ea934c487226108ce18e82328ca7194c44341cb8cce16440e59268a4fb086c18c5137803244da934c27105af0b5c0fa5267808e029292ec6ab1b69496e0ec82a088db141c1d0846c9f773eec01850d3834e434a067c055019e093c0575255899e11d207fc0e1032203fa069c03f01a5492602491f09037206c25c8da89c0347a428084c1009e11b2672d24919ca3802926c50908e549260b78e00a48b3efc2b58f6296d719745b5519184de089a33cc67903ca0b3a36fd01506521b7a777c50708e939b633684f50f693996823801b0a5537ce6f98e6502d239b2700ce0d02ce3802672c16d1ddd29de53b8ce514e62a0c2ca8a78999f46443144a77999e29dc538859d14d929de2cb85a914ed333e2d285b10b6e333a672cce519b616846684ce58b3616b4672523f8b66336a67fccff0185389e0ff8e26a47b0b0c1b3523380660222915c0e5023d489634585cea433133c298521786de107c1e05209806601a2903c6750ce62cea8fec01723f90c1e1558306a403069c0b14dff80ea01cc6ff51fd805a0eb2135cf6705963efa0e4c1c904d607d21e8c37d07a147ee8888521855a0bb402682c485a710a4290405980ae016416948c784e607ea3aec12b028901ae067875d00d51b6e36d88c6a3f33ed401881050589448617892089fef0bbc15691211fed47be27f83b28f7304648f345138a26054438c87b8a3db0c9c0ef82e4a3d70bb484751df863e1ed249fc5370f9e15420bbc2ab09e20c7c0bb83290e42431c18347d98cd213dc191893e8bb71f642ed51d180a20d927fbc2ef1fed473e20691f88fbb19ac3ee4f8980ca312c7c451c78ada15a47ec4c8199ae17cc64051bf806a038c0b380cd02a244b40345101884a44028dcc41f06de0efa8d6c0e3031e05428b8c3e107f645c28d4c51f032a207a383c0350e0d426e06d8529086524e62f6893883df426c0f751a78f12413c08f519b9f8e15b47df519589de1482240c43d0901464691f868ea31711fc7b6518589ea36d28c0cd830ada36ca167c2ab06520b3a8bdc5fd0d920a6c3224175864605d2084c4ff0211290e04d8a429d37142474d4f7b8bce3dea8bcc6c3242d202e064880a900b13bc402511789f2445a8b5c4fb23f5409634090248f8701643e146d580ae1b52841c18f2105459e0c88006a2c701cc92d4d758cd635d28abc66b24cd45462a09046a28b0a3c81d4e4989e639228a0c11521b544fe02783aaa1b7133c1ad500ba1b61a3a801c0c10c31375603c807f0839373640e8dcd1baa379a096c12d05d13796805900307ba37927ddcf971f750496194835282070aec018810302b2112c09240d381a6028289dc53d073e158a001c0cb000544b638c86e2a24b06b41a34b5d8d0a16325a1cb4316b940068008c16824b049407c4e558d0e39527f3c1db1fcd44860e08f8ca23f2f5c1c78bc6a23b0ab49134233841a08ca7accf59095a12e45e351178a2e481a884c52b028144160878622a1fb0eec65d50f58d561aa45df50f1873e110c23950eb8bee17ac5cc50df8bee17ac5ee49158d06245276cc07b00fa0c62636cc6d192a13bc6314c6d89da13cc636400589fe00145134c6f9db2325c2798c6e86cb01fc1b250d3835a0c52513c10d0315289651284f3144d3a0688c8e80a19b13b429250c5816202ec14f41098212056c0c4489787ee14f444b4f438b163d0c89850c18b76168c53d50b9888e445a70acf431c29428e05a8432a13f1dc432250998ee210ca848c0510ac541ee06090a2a0c70c8482fc31b156141768a39236a097037421950438ee245b2112c1c3044940d615782c49fa708348174e57816e10ca1b2c3770061001e070811e800b395c00281d900921b242fc86bf0d9201e42858007014202dc05a80d51dc244ec1b24e579cae001603c8fd3000a40c6284811908e6110c80ec445186323b481c4b43986212ec5a14e6f9ffa3eec7375011864232327d4cdb71f5207fc7b5400583b200140ed9007885647c27fbc12b1f1a4784728c27103ed001670b8ff703b23f4c6d284ff00f2001481c810902b6061243bc2750c39001643b80051ca13f5e7eb8b18a0032f041948b769fff19a449f4ffd855a445a7fbc1d90bf23f4c29e85631fee3fe628591489fef006c8f84dd587aa37527fac4ff089e056c1fb84e682af055c2714ff38cbe4a0c15d4b4396722cf425b8b4297130c741908b889fcf40e47da8fe69fd31a147cb86669fcf04241624e51845230bc7288c55189e291c61f8c5b09da1aa42f586710b4a36d27f1c329177d3f762fb82389457313c2d28a46944328845158329146d3f5e677820d17813f4e0ec8fb29f771a1c48a4fb7821200c27dac2b1056600c27cbc2b71f2d3ece025901c9f6306ac0a2494b8cd2252a7cbc2b90061000602c80009f2b13bc2924f3d8bd22f6276cc4ed09de31926dcced91eda3eac6dc8fc3111a3cf246cc329063623627c5cdbb1f13)) (q (ReplayFast.packedGroup 6 0x2c403e807b0b26052c109801311663a1421b831924e233fc16a84d68027084c433801324e23c344af4013804e02ec10781f70016219c10189570426004c0a5926d1262081400a807d0b2622042f5820d063a0bb48f591111a0a0464149891109da0672107c00b10ce080c4ab8213002601f41079271110208341768f52841f219c2c984d712be1a142d692811281004e1808055017602e400e80b100fe01e403e807b19fe009417c8f691c3a3bf47b38f531d82031c019841f06de084410780128427219c4ab800b0406015405d80b9003a02c403f807900de01f403d88d3042633fc4508ddb116600941a083291eaa3bfc70f8f751d863dcc108820f018e00cc0cb80e5083e3982109c6d30295055605d80b902a9052e175883d10ce255c0058205040602ec0138593063e052c0fb81f504260a4c302825905ae1b2c1ac88810bd608341198751218e1f5c2ee865505da47fc1824359817649c430c42d783b202ec058807d00f60a7c440820d1f1e3c2c1618e7e84b320f44ab80bb016201f4498825911a606c40ec829f11020834794425989e20c7c4ab8259033a17942f5895f24e2220212cc66d104e24420cec6050d56255c0ce862512bd067635592711fa622020a5c301107a002c02a80bb017201e4037807b033a0b5c1ac841f06de118c107821104b2228417c834111a60ca470f8eff018e00cc0a5446380f201f403d8ef91c3205b41618e7086b301fc03c807b1c4a3c9478242d780f201ec7118f0302da0b0c73c42598baa002c0ce807900f6164c1ee82591c3637f467a83031c3e0d6441388d3122213d493f425986de107c2ec8211041a083c02a806f00f6031c019814b1e123bec939807f00f60fe478092b70ab62d74876414b82960534855419d80aa01fc03c806f00fa01ec7b48e1d1dfa3d9c7a980c70066052c0a6841f06de083c10890aa801702ec03e802700160b5c0ce81f709b610dc12c8957129a22cc0ec8881041a187423144db833a0b5c2c984d70d02248436187ea89873bb445b446388c615a42b38f5688c73e742b58f5a88bb1a04890443780fa01ec8b2419d85ae002c05d80b10b260a4c0ce843700160b5c2c98293033a09e405d80b100f617e46d286330712136c14f82f51a720bb41568957110222cc16285eb046603ec3aa86bf1c6a1eac275846308761174488419d898606740ec807d2416376c4ab8867116622041068d950506234c1768d96898702ec30c83451b4910de0ec82a285af002c2c982d709861a7c0138e0921b210da34fc0bb01720074058869f03a249c467f86190b151a7e0ec90c489870b5c26184db83b2002a26bc8e912bd130e05d80b1053e376c2e342d785ae130c6ed80bb0172171c1a044c385ae02ec013859303ea10de05d80b900fa01ec16a80b285d7376c45942d780160b5c17588a5086e076444244378652256c03e820d1f220a0c43642eb9c1222da16bc8d700f201f470481d10c02092a16ac65f09b507f603f807b0cba1f9427c84e68017002c05880150a5505566ed83468017055400581fd1276253412c89490b5a217212cc6810b2644820fec1550b2625142cd859510ce1a04890896282ab002c42482590176187405d802703fa01fc6c5807d02aa364c2b3894684b315ac4a941559afe17646c9400b801602ec05c807f00f6164c0aa84e90cba198433285870b1a3b6430c92b3068d055600582590b26055441380b9016201fc03d911b0a36135c27e8683086e02ec05c807d00f60b5433180b31db20d1c17a92711282244447e8957116622041ca820d1b310b5605d80270b1a0b5c333425980fe01ec2c984f909ce197433086650b0e163416a819d0d8e1a84109c94110ce16cc475419d817618620aac827005200541d7415382d206d2041c469075d002e424805b00fe01e40378029002a01f403d896925724aec6a7869f1d6e06746a28d131a9635646aa842506de002c1f883f907f60eb46a8400b84b20c0c3cd87990f3a1d34388870302aa054c041800b0425067695c892f2576353c2b2807900fa01ec0ce8d271aca367c18182eb0f0a1c6491c816d058634fa175c07f1bbe0dbc20f8029002a164c1e383c108fa0f546f28dcf09a20eba0cec56500fe00a400a807d00f6109423f819d1ac6367418182eb078e0dac6e583af09862492175c07b00fe358c03c87850e320bac91c419d8aca1ff43c487bb08fe10940ce85149a9f159403f807b1b86358434f8d4f234e371295dc07d00f60c5c012469f8cfa164c95d86c30a521a7a95dc07f017202c403d911b09fa10ca8d3c19701ca11fc8d387fc925f19f405d80270b261a843608619125d4ae633e80bb016201e400a807d004e164c17a82f10d421ae436082a704960772959c01524e2444285fc6b90495376e03e807b217d225643f8955041a22c2424c849112a25a216ac0bb017201f403d82d50165225603d807f0172164c33e82fd256521264a992b9112a166c2cc8848912b376c05d802710b207dc6c481e505e2225295cc9410b36219a95bc029002a209c1d84ddb80f601fc05c85931bb64ace35086bb0d863a026edc0bb004e1a0430e81fd1bb615a46c452b18bfe158a4d7c5fd076526b695889af09da26b2958c4f109ea2e7a900c02d089a3c6490084e0a55f2f9c27889baa55b36a47bd481b8b5e206a4fbc9ef09da) (ReplayFast.packedGroup 6 0x9bc8dd44898cba12220d0c1a12365349e32d86631d19194e2778395096e194a452c1151149239e1a888e683cf06c40f34d1b8bfa460a404c809218e0c1a68cc67d124e4a04689c2730c1d342e33984b709da38f2682c5ef0c4133fe33691cc99eb1b2c90f91d699cb133c83b4cb1a4821a3a64ac4f31ad10bee33e82fa98970c8c8a24c29871236925dec4411b0a44d245bc6c9116d2eae2f88cb096e733a4678860719dd2cce17791f915cb044484741578a32055a54dc325010e13dc81682388b4319ac3368c288107013c041456f8b4215ba536c6c1135507260e491bd063209c40d2834894771a6435f49f7821a051a3f8c6ab05561fc24d5c4cb24d526a62588ea290a321442c4498198b6258e61f84b1186d16a62d585a918b5257e0c881b492b7179c7a3495592aa25fc18d897c92ab0c8418e89a892a70c941918aba929b19b469541e39476078c1c78a3e8f67013c8aa41e383c628ea3c9c6ab23bd02a625e87b30f261e0c39783bf015602a40da494986522f4a4a3c3e12352432c412470781c61c1a4a2c42107e125063f7864f0a9d03be0778d0a90ef443c43b8312927b0ab488e8ed6927717cc2f48cd8926f011c04f4931948e16c4624492f889e113481c4595925e16542cf8a3e925f29042d58a6c90ff21fc2d78da8924b12dc6da491f807603240b4923b02a11d962fe8764922300ac00b81dc921b3bd42a849058d560c7c70849018bf61b1c81447dd8bce1f7247ec395001d23ee1d1801091eb193c81948eb855a0bbc8ec48e9806204147bb48e5855a0bbc7c648d79f8a3e641818f1491a70ab429d8e6e919f197433282e6916f0a6c1b048478bfa180c21a47e98bda165429a86210fd2153a030c061108d22c606e8438914f10fc23648a5898a476a450c4ad1129227632e8119249a22661c48556912b10f41ca84f308b122268ea8885a1a6146a43fc5af0aad21b61908d7490cf27dc27a84f11929217e01890190736493242ec6bb0d72107442cc0d701392146331865b05c9035606a80490142430c28590dd23920a8a426c6bb03152126206867723e1028e20680a2908f07043dd4845896212dc5f24831886a20c421c8603235d210e20384349083098c943483d8abe0ea241cd10b150115e61398578815b0dd40564831886a140c21c482d832a4962415c477208d16162c085850ccd20a615b8dbf1b910f06213856d07811b7e13186de904b033403446df84762032113c31b0dbd073e0e782268e2b101c69243c58e2a1e341e240bf835a02fa3fec1a9025d0fce1b683f28fd7064c12986f88fcb45fc82347bb902a48a23cdc4071bf11e661218fb2812302440c5477788de41dc90247658bf622623a8cbfb096e2fa23a6c4b715f11b5e6728dea8dab30345de832916e51b3e5b88c0906522eea34fc48d090a199a319cac70c4b2a6c1948ab08bab2fc460184b7182d055e27f81568b47031c93a41e7864613c40f3400d801a0efa26bc319034a0c4a261c4c309ae346c1008d1889af080c1028e1a898738e47138d2887df312c7c5437190564a246bd4341869e2cca195cef10185084694282111a8207fc73d42eb81ea058a108c211040234c216acb5f17520ca45f842a597562d941948bf8853f2f4c191831b135509660b98862846f1a043f5421386420c8c4c0419d8032060e01783ae804b10fc6d1400b904e00940ec800b10da16c44a240258306096401240b98eae08d2012c8851082009417585a305aa376c367800b0cd21fcc3ab8901010e130c11b4085896e0d72012c5a31bb6002c33480bb017202c410981d9053e0a941b88341004a135c2db885f033a211c421820d00fe01e4037807d00f60a2404288891f2102161068f931e163b247148f9107de065c072808506560ca436a44d7921a23ec46788b1113a255443f84f306360aac194876486e302c405d81d9054a376c03c807d05de1b4c1b888fb1072225443f80871c550dc6177800b00fa16dc423885f09ae0a240ce820d1f1d0a7e10981d918fe376c367800b053e0dc436980fb0c4a175412c8633121a16dc42646338cd210f425691cd09ea13cc41442599bb60964412831d1041189615684471c6a3fda2eac00b123e16dc42845a38baa13f403d807f09ce198432e9119001602ec0148593208e18642c388f10b4616d44a445dd80f201ec91745d589fa10ac77844db887a12b422d44d783b2210a16bc5ff05ad118e80f906b20290dc68f5829e86b31b1c90742599bb60c8c192831f114e0964437433186e237ca175c2eb09ea13dc27888f508562412175c82d09e613b4414842b10610b5e28383a11ba90b5619886d715c9084e109800a84b30964005429f9bb6239212cd27103b2084e10988590b6e24f2109c7770015083e26281152569002e4b4800b00520f3400580290b2619f482384cb041d084610182051ce5083e17e86a483fb13e435f41f78c0640da0a5c65f0cc6161a00ec5f12485004e03c807d126d002e00585930026052c00e81f70d0202ec058807900fa448417882a7217e1a820fbc86d003a1a040a580bb016200540138593053e4484178820f03ba07dc30c8292833b376c422401d85fa007405c80b1017633fc0a58593033a07f4350420f8b263e220cec593017602c436082a71f1221b20a5c59305ea376c17c88ad0b8d004e05d80b9003a))) (q (q (ReplayFast.packedGroup 6 0x2f2c4e98c39167e0ca40d88f2c81f303e447d803093a3274427b84f1183527464e884ef139911ce239844508863d5e0eb8f5583a600c242fc2c503ae074c3328d611e410626284809b0312056470381d703a6217a7a8c11918ae0d6c0288fd09e8f046481a4d9f8292367a76cc20d044d2a7e76c8b7906422a7a796cc471796402c59f4dcf8cc219946e74e618a12339408784cf0a6213740c248ed91da3982739c8ed1ce5389e4768e269c4723b47114e5591da39521c1c8ed0705044e47681128ee723b43b9410791da041a694c8ed1a512cce4768b3299eb23b467a48d391da234a474c8ed11d103be47680ee820323b40804edf91da3b7a49ec8ed12793ca647690b28f7723b43dd4f2791da474242fc8ed10bd3c964768fe89c1723b4705453f91da14fa195c8ed0655245e4768916991323b46444f2191da47e2081c8ed02050d9647683649e1b23b47f3433b91da0cea785c8ed1f69238647688e09e1323b47cb4ee191da3b8215dc8ed05753c1647692309e0723b48974f0191da43fa77fc8ed20cd128e47684a29df723b481e40c391da030a018c8ed006126de47690188cb323b4810454d842626dc1928ab284670a0c119454b89ea13cc4e64549841a2eaa2a3c673087a0aac2a585490a8e153432c454b8ce610f46da868d0ff21ea43f8854b23393be629b92ad08a61fc26a3cd470c9a384277ac10d24413bb63019210992b17ec8384523855a1f92007c4f3072a194c325864d0a46003a443cc95110d3bae2fa85e715993a268468e891ca524fe2f6893e8f9b08343e6430586360aac1948675059e257418282d0948319d46fe45978b62165c52047d1887a1f4276cc31d06362aca76bc6a918a93b3e8088bd29d930464945492f91da24ba763cc2d1dce311a761c4c523cd086e0eb821a9d6f04548f3463f806e0334916421b91da18fc8ea821b1c45045e47681171f6d3aae0f88f209d4710f467f4ea185f2475a749c5ff22453a1e36583669cff13e41994e7b887a1fc273cc5fb2391335604382388b37166c9614cd189f64792658c6c70665130e1b8816f0985181e2ce86710bca181c658494f900206c44a74909896e49e448446538be6194a36dc4ad0db6188e27a86228a9315246a34c4d8636367a53cc32906a923e61578ece916f046447c924c8e3f179c7504623895a467214bc1150c45044e14b811320e60acc3328cd5022a0be427d847300a200c4878918c8b33166438f8cd10b66313238fc5a70b36311a2ccca4514e6166453c42ff80da04fa14bc11520e60acc0898cd503ae00c414b84fb1a7d0a5e17c90730cca197c17f8113022a076438f829722f60acc66a81d70062358486d8430852f0be40898297116e02d47708618916f045417c908f20e6197c17f826d03b21c7c26290b5116e03cc09f48b7829622dc30a429785f20a5c13a835e8297198c32f86650b1a3a1c0a5471f8fea173a089c26d20e6197c17f86630cca045417c908f20ea00a405d81d102261c7c2e381d924e234762e7858c84db0454839866508de0be41364ceb80a24632136c6bb06ce01b40a341cf84da073a66ac2b120e51826304862098af142423a45d99fe23fbc2ec8f9a988b335466b8d1d19d5000e0b48002843f21847f041e983d23cb410f8c450b7629c20f4c1e918ae48fc54141e983d2087c2d68a449ce701ec7134c1585063052738c283051e2c52737c66b0cda326a5b2c67316c938b603a807100ee38b2730d01908e5395672a8fba881710242054e398d0a1d7e156875e9c5704c47bb49a98ce626a21c1c07f07062cca714c8650495389e3338e23889e388a712c5050309388e226803087070e0c88e43c585f20d7a090c427078a048250bca83142e0a2451a4e1f9ea23d342b68f269c3713e43618e198a2e14c22a9c7cf0aa538063558bc0842b06ec12b82149bff354489680669bfb19a486b4df982c20c3e22780f885d7069418782ea9be702d421c49cf89ee13cc4e74d339fca471c7b749e59a6613d427989e49bd7030405a81a922ee41ea6f2d035211e0d0a05ec2eb017a13f46ca8fb480cf00d406680669bbf01d412786fc9bab362c88191b882eb05d427891d2921b0c842fa828312192c1e7558b070bd6335a6e7c7e50b211e4e33585ed0f25372e3358e92927316ac49c4dc98652402a6e2cdc50e5d233e4678271091137163878d309b87031c8a64dbf887e483240bc4f1102d36a66788a87051e305a6d1c0c90119367e19483069b3b27c45c9c4f1192d2e4695784f509da26fa39ccb91096e2e4a0e7c65f0cca073a182c307060a34c439c890681e703cc3fe4b658cea2d92089c4c5208d041e08381130061054e0c78152992b17cc64a4d99831e46fa4a3c037128d365e0c881209b2b0fd490042338bd608ca067c075019d066627891b4800706640014d9383fe495a6c5c41f254d0bee36282fa9aff1b2c90a4d698c0641c26b2c23d210d358e06e916c9ac3141c7634d59818e48226aac479220135460b391ac9a9f13ec8e24d4b80e237fa6a2c43f1c01017e0e1805e92bb19b44ae46598cda19626a0c5e71dd534de2768d368fa3179c3e84869864621a2201c4ef08050ade15b8dc89a3f16bc68f4d3f86ea0dfc23949339266001a3b9c04d0ee5054e06481529a63065c91540d584860352695c22b246534a60d2923084df) (ReplayFast.packedGroup 6 0x2b3c18d832115592b3e561831d1709283e0fa85b492f317fc83845b58b6a16ec542434ba0060d2a348ce85198a30045b48aff1f1a2ec2328c6511a8d0eae1d58c510bd62b3a1d5c5e50be22b320fac5af03b207d452d85bb185d07d62d7859d14be07d425c84ad186d07d62d781f50d1600141d5854d0b7639821d5c59d0b5e297c6d283890d16001434885bb07551a465b286910ff21ea450784f512f1297e0ea8da500a2002c29d86831f16199c22587ba941f283c328c65108b125ce27a84ed12e5283e6a3919d141e17ac52f4f93a37a41540d28eb29c5f0c941918a0a9b8313d427689f8875730dc36d89da83eb16bc0ec8f930b3a38bc2d785930d16369402881d5055e370485885f90d9207d41a291c920e213e41d584d506ea162c31a923d0281356e27a8d5a9c5f1b242d78da500a217e42ce859303aa07d40fe86c90d7e104436483ab06ea162c3098635214638ba0fad061251a07d27c9c00b0b5e1a0c6d280510a7616740ea8f8b1c4d3e4618d832115512c266048cd916122eec7c6c20d08c53e2e005859302960f24785413d827a0d8a69ec53b0016164c89d85631bde07c469e4f898d561aa45554f75873a4ac27adc43f0a763ff2796c6ab0d522e0a69ec39f1a793c4e1d092b09df3388c27048d38d52338a2d2c6a919d916764698ef90b4a167277cc5af0a761a140ea82ad0016076c7134ce7864e40422d2c5b70b4a339a2ceca850b3a29ea533c0dd0545295e53384ed14ad34f629d83a71a793b9e08390da9dc307642d74e97885e45ca730c979064628da2c4c6850c2607cc2c44845908a2fcc2568be69c8f38cc25b8e3691a7234c5154d359a6a092a6fbc11309a9375e00585930a7e1eec94c4dbf83aa2cca68fc2e90ece0b9a62fc4c5114d2e0621680c29457430451548d38b5e17e46d288d318be014429d86850016164c5c0913b1bde07c469e4b8180a22e0262fc5af1b4a01441ce800b0d0a164c29d88d31bde07c47848e2691a716bc00588d29703002c2c991dd20ae24f254ec3210646262a4aacabd063a2e02498c95512620c7c1928a9c979700bc00d81dc947f13dc62f47b98d561ee20abc44702ad165e68f85971a3e2f2c51f4d7f82860514020903e9aeb17ec3224d45816a146a69ec9b71e49306619e8c18988f0ad40af833f0629306619f80c2971b0c845534b5d9bae0b1259fc507088626dc08383a308e92a6e28d81a709cd274e8c98140939f162c8a8858892630c8c4aa45af926216ec2d78a74927f1af435d86448983351426083ad1b7d241e330849516b906b60d680c290a317dc54d430f81f63dda134c68504ce09a4428415b82b60c3a482ce23127922563548cd88f731aa45db4793a55613d44f9476d864639b22d8c4491dbd152e2a589cf183116a66248c590b523a5c3ff893f18a916861ca85568437057415788f9043606b472741cd839a316a182c1d7006107365a285a10eda4a7c0e68b8f1afe044c4ed8c490cea1b2461784f5060a385c48285e30be641c46114305985e31242d884ad186e10ac1d48c23072a0c1475082f91dc2069478945b18b620c9c75045b1985e19d43c987f90b621a323c9c76b0f520c1c1828c37112a2404611476d839a16844a48b45053e19a476b8c4913b62f4c3c98c3f0eda205a3c9c9db0cea3b5c2158c230be613dc2d88dfc8e6f1cdc483476d8bce3152182c149222d07360e68113060916c62d88a46860b16840e68305168a19d476b8b8f189230bc70b8c3f09da1a443fc876d15a61b2452385b1001e07dc611476d863a35d2182c1cd0b420c143648e60860b07342d08b450cea31246178ee70d92291c2d88887192a308a0e6c9490b422d140e68b8f17a61e4c182907913010c1618d8509203e1fe43b58df7060d07365a289490b4219d476b8b8f189230bc5e9831b039a385c61f901f09da1fe4708876b1aea17cc1838ad31846052404d850b030d0736363831b0cd23b5c62a85e70f72290469e86b70b6207343b683048f7313cc8b08c228f271b1c73045a198b607a42d08113168a1ee45c78b8d12922cfc25389d30f261fe474b49d392920d0c2d089d31e5a04542e78e46967f25245a286750f722e3c5c685a10d1a1fe459f87938ed60c1c62c89db17a61e4c0b5900a967f0a5c59f47b983d216840898b450b422e345c781191292311c25387b89b3f1b3481b4c478cea142434687f90ed639141834b8d8b422e3c18d811317a5168662d81e90b422e3477c84a7171e30bc70b84ad09f2367c6238c369df33b5c6248b4518b230bc4ed86750bda46122d0c1e909fe16842538ef9021a0be40c586ff028d3be62d08b8f171a367e5a28c2f17a6385c2568e97186e1fe488b876b1b3d16865c78b8d0b42312462c85ed1dae2d1461786750d1a36d43fc8ef918a92e365c68d7e988f1b2c70c4b8d9eb62e340f48c469dcf129c7ba4c47863a2b446238c2d1f12043491085cf07523b9c7e74f8986360be45e84f5b83d22e3c18d8f5b094e2f4c70b8f7585f233d27adcc49168a19d478dc68d0ff21f2c9658c549aff2e3c18f89da99eb49b467a8d7e8b5331242d48c589d2f1a3c33a8b449c8f3a5c0b781671c8e3c6c37f9197028125266208b27188225245bc4c41971e0ca45a24c39a2fe201a476d1fd11d92e2e1778b8a979716946204b8b822a423a59fc29f1716)) (q (ReplayFast.packedGroup 6 0x38f40ca90a4941728c45178a0b14460c74492469197de2e1434848b7916e45f41cf8f0c9d6714e40f283bb0ae12e863548d7917420c6c5204eab83fe3e82675c11919d622da2d4c5a918993a962788ffe9d3f00b42d84e6f98c213bc6494e6195fa3e5456f4ac38bd617945614ab58bd617a455a41799d0a05e458046918d52009456186910bd6249272dc5e50bd22f7a5becb7d041a2ada726c02512aa37f2638c31b06422a825bdcab5063a2dea303cc710c0e31d270dc3d71b7519462fb84f3071e1942164c43d0cea0b2258dc5eb0bd22a3a552d0d51ffe0c6c552494b89de2902448c323064226121b9cb1b11210b2629c894b077615c41648372932f0c8c18d899697e70c8c190897a937b2ae44de8bf31c1317ac9514d2b804a15344e886130da133868758aaa95bb240456e4b0b99c20a2458545a982ce2362134c0c71c11041e332810684cb099413445998d1616a20c4c1190311003e25b800e8b2f165c2cc44c7898e386a47ac0c71a55192632488f49c2345f481845bba2fa16ea705c5431d55365627e8d94861b14f47ba42d98cd239ba0e7c30d039d03ce16c80f29ac3110c6b04cbf89da32fa4a0c66b12811c7602a871c91cf1ad4473492589da24922edc5e50bb5382601d91708a27066c2894d198b7e34623eec6a90fb9078e1fc81e291eb1ab447a47eb81a21faa3bbc4410eed37e67048e0a9a6f179c69b4b61969213bc5b04b8397060c9418e89b297072aac18f898e937f26fc55b831d16f926fe190831b154526664cc83251515254e4a989be96372ae419289bc93772c6c18f899893731f44560831d17051f46190831b1555053e4dc814f1c06221c55b83251375053e2a286b506420c8c4c3814f0fa226124dccde113720c9455a4de186420c8c4c1496392c6272c6e7c325158d36ae6d58ac1064a27126d5c3210646263a6b7cba306362fb26adc31b1739351e18d8ba8998b302418d8bba994719746e74c8f86460c6c4d94c8993ce221c4f84c7b93fe0c8c6044c65a322162a628c1d71add1b466da8a412025114e33485371aee114c3684b6996d213b45ad4aed97de2d6c6518aed1f1a2e9260ecc1d186e12b46174c43a4ee111c76f4c25992613c44f64c1f89ea27fa60ec4b30972323a605c2c31b56155a5fdccc909da329a5edcc9d09da33024e0c9c109e22fea5cbcb5909da2d9a47dc97b09e22a4a158cb4d09de2d9a083c2b1020e23ec7854b63994e39b4502489197ca39b44de45b79bc216dc27b8c6a8f8f2d946fe454f8cd21fbc6fe87c70c9619cc33a854f16c5208e41184f11121243e35a890e9713043c2848184970b3a1456749559d0a25524f9c9f306462fea4d8c9b109e22eb25b7cca717522fc42338af096af0c9c72d823489af051426b87fc969f2bb42338ba496972d2c4f684f313c52d2e27a84f718c12d065b384f113492cf65ac84ad16c5135e0a380e902890d268de84d706912cde2f98c6082bf057c59b84e50cca434a59bc15f09cd29364ba8087149928fe5d084f3172925567c8895492df25bc51f89ea931b2afc4c6832113852afe1918325157d2ba60b08e9e95970af46fc417988ce2ed20adc17902b52b265848b7085d70bac0d2920505892a5e18e8b7e951b3fd46184a8985aa13cc5a98be306522e7252fcb2b09e62ca252eca5d169613cc5ab4a5d89de13b45a34a39980613b45f84a2b96da12dc5af4117822e3c2c16249e19712417c56349d793ae0c8418d8a8893af2c6c18e8a8a8f271e4c27884f71695266e4cd89f109e6279a4cdc4f509ee31924c0cd5b16ae13c44cf496f89ea13cc4f0496386460c844ca41a18852068241dc83b152a179c54b483b8bd617d45b7480f9b36309232cce4d0cb11e4e4ce84ef134516de6f089f48b5f3a9457485eb19310d6e1ad8b4709ee267a1adc4f509e6267215fd2ab0f263242012c025145507d60d890e282f317dc2f48b0a82b731ec5a78add17b63e345cb4063981617ac55f40259dc200940fa859d0d16002c2d785a900c6142408c85bb21e23c3415f8c310272056a031c59303ea00942ce868b0b5e16a403185b703ea00942d78b8502f2002c2ce868b0b5210fc76b83ab0a9a481c70884a7022a14041ad90f1203910fe28088a482f32e14012854d0b5e1a2c2c981f50b3a16a403183ab1dae19a44e8880f0e4e1e940bc86751c22258c25380250b3a1a2c2d785a90a7607d42c98683087e416c1d38f8b0ccd05e64e88a8d1682266c59b8179167916ee284811921e2407423745b7907616dc2dd483b983e13dc4eb4179810e0c9476b840310760fb41c48cd1088213ec27380fb029205e22d7c02503ea1674345800b0b2616bc2fc80051b4a018c89d83a70c2607544db8b850a9a297c77392070d16001476b89d113023842309c613159217a456646138bd617dc60e45bb92de13dc51c45b59dd62b2c2f58c42804b00942da40638a763c4a012cee103ea00942d786c70a020cca012c5af0b76167401284b30976297c52e4025970a16bc0fa8da5074e164c2fc913b0a763c4c005859d18a23fcc012904700c63e4c30991ba80c7411c005853b0b26385403190a31d663222628c5af0d162e140fa85930a763c4c002859d126243d452f8b651bba361c7084b85822607d256dcadb09de2be2507cbad09de2e520fac1f5141e31642db8a46959f) (ReplayFast.packedGroup 6 0x38dc56b8aa1087a118e23185d30fe1222642d805906420c6c7428ab090b70764419c01300b21aa433a802510b6317403189dd029f20cc0a78dfc80c731743548675004a3a1477580631c99216e42d801300b2009444489dd0d5223144738a40918b0c8c4ff48898026216c4ee867500b2009435485e71bfa0c8c644485b802619d402c80250d1e1fe43b586a90cd20434444885b1dce23146268463029206142758a41174217a42e98e7b18cd23163548a0f161e2e52444c85b00b20c6c33a8ee11775217e359851090b7376c15781d703a62156711888880270a5c00948458a02045479988449067009462e8a9d1bf920862678f50888b034c7a04013822a004c4b684448fc30ca4868444580b219d4012868f00262f3c22281d910021f143548d871bfa17ac2f48e3306ba260a222c11503b20c8c190893110420abc82a90b109f62b2c4644331866217ac6cd8af9155206c446c43318d52290422289b08027009402c87e1121e3bac0098ee3004a01643f0890f118a3bac00986a91482111419889b088c3339c8de44458d5219a47c6832915f2205c4c54331804a19d434788030efa361409189ff237a3a941938af9191a2982009c1150a0e358477580131dde11bc1d1844503a600c403d8079066220ca009c1150a0e23147758d610cea1a3c354897f0bca004c42d892110aa11cc0d883a311b2493c0e98bb9064e37e2009c1151ac2141c401877d0ff21dac4de86cf06a609e40098473020e217c230813903a603e40a48c4d177526f608a8d610a0e376c83a82af03ae11cc09c81d308c203e40b0803092ff19d434787f90ed6290408a8d610a0e209c239810710be0e8c230813903a603e40188149189a05844d8490f8fc2016401288c50cea00943548eeb1b1a37f4473c5e918f1231619188c513fd1f8633a80251d761f8443a8e85159121d608a92208fc3009433a80591d7621d43f086a9004a3174742806314811f8602c80250fc122760eb89b68fc319d434787f90ed61f846268149171121d633a8059022a009434787f90f961a2c359831b0da21f844aa8e851e6a31c23f0c50922fa045433a8473071235dc7648bba8da314248be81cd1d0a0abc2398c51113a3122311c5e90fb1182630484f315c24a2c7c68b9a8c134a2c576456f89e62b62288c8e7199d018e5078f8d15b5016633a80590da2144403182970d52009434787f903b22b0c4e58bf11b9e39b21b9c60915861aa41b98e6d0fc238bc2b78abe86e72fbc5f5856f145d018e33a890f0a223d64012868d0ff201640318da507122fc45fc87a90c46272a031c6751eb2009434687f90d52272c0ec8063157217ac1b940638cea009434687f70f621ffc3ea86a910ea13d40318db50a9a0b244c64063804a17ac03182c91565243e28885f906b21b4236dc5e720651b465e480590d5219d401286690d1a1fe43ff87f70faa1ec428886d11722243c4de89631bfa17ac561897f156e2acc36d82c907123694031490f83b2144243acbc517d63acc51746d1822a270443a86a9004a243c36849c19b1e25b61d08cd090eb07642f58ab510ea00461d08d61203a0042487c1d91262376c157905509f60584464d0f1186122e60128115121e2f2446488b8921f33441c48d77138122e601286a911721b42464cc7b118b1acc72f48c392c637f2460c675117f009447948b98bce3022439c6a91c1118264b689c70ade270a02cc0590a0a1444086818b030a42c437f81410c421822438c39d1e15182e1868c308c13009433a80590a221a2c002860b0c121aa472d8be309e637f2422c505099e315c70289d28d233dd45f4460b80b2141433a80250d1e1444304810d0316061485886ff028207645fc860b0c4317fc3c8460b8ff21ea49458a9f1c922dea304cbf1074f141408784cf030a315c85883a71c0a4422288c675004a1a3c3fc871f18110b4e33a88f280b3300c78680250cea341442286a90d16016416984ed124a4aa42888609000a2fda304c68b087a3c4c0028ac28a2319d435489250d1622e2169c845004a19d434687ff0db21a2c0028bef0bca18a473581d9156d016678680250cea3414422868d10021f143fb87610ffe1b640b2868b0d66144416980050a1e026c65f8657087a01644648bf70c122314310450f8d66009434688010f8a1ffc36c81650d523a1434886090c4218a450590cd0c160344143887110e6288a169c0250cea3414422868d0ffe1b6440087c51e1a144435a86b30ff21ea43d088c301f60b4c5e38bd7071e101427f8de885a71a3440087c50ffe1b643fc87a902ca1a2c685850f000a0b4c72488c1117e28b45ef8d0d118b18a430590cd01a2288a461c76f223e243a288c6b50d6605943458be5118a230c5e280050a222fba54bca9715753dd65ea8f3517893c4e04d8cbe9e1b0094682884518123bae33a8eba9a0b2f2436e8bcf821e149428490f1104e2a3245cc0051cb51b767738c088a4b0e8470845118c121b7431086290a4a144477542d3917222ec5e78bc31f2a34148ca8629032a0b4c775c60b214d3b9e33a8ee1804a3aea71ecdcb16e133ae7428b9e961f17a4520401f89f2007a50acceb15d504960928fe320222c3c1a94125942a29f45148289024933ae808832917452cde59b8c98946322dc675492d8bd6397a41bc92d236e20da511c4ed219a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ec3fc87cb0b321a4440d8c08845f349461a415b80c610fc009406380261aa40128063050a056c11784551c8e27745204455804a115425d8e33148213ac4524455804a22942758613148108be11783230642262425d8212845f254c25d854c82b70a1403180130cea00947429079088a056c34787f90ed608bc2ee840508aa2b622eecae708ce33aa117c6750d1e1fe43b584b7045e2b5422ac4670e71056e1428e85004a018c0099079088a19d40ad4445937e12dc1deca9706362e32142c06300261aa40128285077a1b744ee8a410bce17a422281d918d1111625b81d91af10ef61428063002619d401283bd06461a3c3fc87cb088a11544f489df1d1e07644f94455864612dc16981d913d5111601284a7022a076423883891aee31ea1dec675077a0b4c0ec8750877b129c08a8471071207646bb8c08850b004c031802520f20a140ec86750d1e1fe43e583bd088a0b242028c68888b4b2c64843bd896e181a142c1d9050a0c6c33a80250d1e1fe43e58013077a111422a92cb18d1115674785a91759111683c88bf19210ef603184b70cea004c83c88bf19390a16031801320f207644608750845f1aa42f4894a82b71aa434783bd0ff212dc79e844480c7004c3548675004a115403189630dba27746ee8db480c7115411780130d520094742907900c617743f88025045e1154742801320f2018c2ee87a1203e1fdc3b084770bd638cc71b8c7f154228341558679050a056c61489088f431aa42f48405148213bc5738f8d173d177633a868b06360c84553885f000a2b3a142d01f0ff21dac2f58aa10652313446c82851cd111560ec845500261aa433a80250bba1b744ee8db50bce239a36ec1151d85177622a822f004a0c8c77589fe88ab0764012801320f211542ee86751dc231e2303c6a91af21fc22eec6a90cea17a42028a4109de3aec6484455845e19d477084548ba7292c63a828f0c0d16a61578ebc88ab0c6c08685dd04362eea202c6a90bd213cc520422f8d5219d40128455156a08bc6c789631b6908be22a8ab500261aa433a802520f21a343fc822f1b6a11145ea84ef17cd08be012867508aa3a140099079156a1b7434687f90f421a2c35a89bf16f600145c28a9f0a1e0e3c55d8405045e333a22ac1d90db9111633487b5124a13cc5ec43bd8d522f9c5ea85e909de37f2199c10d233e061485888c685931aa42f38d7708aa37f2009c0130283050460e423992022c120a7c4a723cd05062538eb680b31414086919f088a0612009c059004a05041de82c9029e004c27a86750d1e1ffc36c8995202e281a009c3bd0282053c16480130cea0164012868f10061df43fc8753041327c45788cab0d621ad40de828902e608e20a7c2c9029e08243638332875719d4012868f0ff21dac5b7433389d60cca164c14f077a050410480130cea0164012868f0ff21ea43b582c90ba6140c2ff88330bd617941db8f1107562bdc4c8905909b60e2407d85a9155a0abc0ed86bf20aa21748588acb07ea30c2419c6a90cea37f486a83231329174e33a80250d5231fc41985d28593053c1de81410412004c02c89010cea009434787f70f621ffc3ea87f90f521aa42e988330bd617a43098ad720b20b241c48da515b920ce33a868f0ff21ea46fe90d50eda37841098e49130d174e0128e37112237f20a7c3bd028219d402c8025029e2c1441985d3183e216e40d85988ba7009400985d290671aa433a8dfd05a62a720a7c20908560504009814f0cea009475d896e829f0ef40a08209002619d402c89010d52009462e814e877b07640a080130cea00941de85d309ea3aec4ff45d38cea3aec64e43bd8282082401285d312020ef4304c5e70bca33721dec6750d1e1fe435483bc8ba705041048675004a1a3c3fc86a9003e0ee41decdfd0e3e31ea0a0c2090a0a04348cf818521620ef42e986ff0c4205022e9c10d077a4884012828d1dd62c221dec0590cea009434787f90ed608240868505030a0524626801310061df4354868b077a00140ec8c7f0ba620cc35a8a250c120a3c5448352906719d434787f90f522a946fe89bf18e2392454f45d384120ef4086919f03b2076c05080b7237615c679891bc877b016433a80250d1e1fe43b58209021a14140c28149189a004c14683bd1d7628fa1dec0590cea009434787f90ed608240868505030a0524626828d0ba6004c35483bd0ae237f22e9c5e70bd22e522b8c025198a221c6ad43bd8cea1aa46bc8d471bf90a36086928a8413016400988330412370442d802503b219d434787f90cd22bc44f88873192d082601280590026174c419885b03b219d435489631bfa4aa42f58af1051a08244c888c51be10a3633a868f10021f144c3835d15e5082633a86a91bfa17ac2a283f90d1e1fdc3d887ff0faa1d0c3fc87a9233a0e246d28995118a284457d853903ca0b24807857104120a341de9296918b19d44a7868e911305ac4c244638cea19a4231485b8cea009442d8ebb057d216e33a80251d76330433a868f10021f141ae89fe9067174c34588330bfe00146cf48338ba63bd47428ee71591174e02c80131066174c0ec89dd0cea009434787f90f521aa442d8ddd1bf9216e1918321112237844c38e491a55174e0098059004a1aa442d8e851112174c3f8cc6f1481174e33a80250d1e1fe433485eb0bd2) (ReplayFast.packedGroup 6 0x2e8c47e8bb684131f2c4f189fb13da17cc2d040e785920a5c0ec80e71276320a073c3230cea009434787f901ce31ac63984f122ad039e08a8675004a1a3c40087c50ff21f2c668838901ce3b0c10442c98cea009434787f90f96278c0ec89fb0be6155c1c889d4841306c46e88f94810b07640098bdd180a17cc1048085087e2fb41ca8675004a492a042c20900262f7460288cb0cea00945fa80850427140408a847321b6110c0eb83ac8413004c5ee8c050be619d40128bff0ca62fb41048bf5098a045423883892495082600980250cea2ffc2f984b10d1a1fe43e5855707222f3204ac10d244202520bcc4b7219902560098c8300c619d4012868f0ff21dac04a8013021a38940a48c4d0d1605e42f78209000a33b2104c5f302ba2eda0bcc1d90cea009434780950026208465387f90f9600942d08cd8820705745d1409583b2004c641809520f2004c33a80250d1e1fe43e58103197a324c2f9839501cd040e00981030be63362081c4ef012a41e40098675004a1a3c3fc87cb02f212dc64c8f1d1bfa040c6b7417989de02540098675004a05e483c8675004a1a3c3fc87cb1932040c5d18d6f24b9040e83c890b055e075c0e9921b02063a7c64f409583b2004c6418675004a1a3c3fc87a9012a004c1048caf114232f2104c675004a05e63298cd8812b076433a8025002602546498c61166e13bc086928b174635bc3558dfc81cf155c65e4095a2fa14240878013190624ec23983890cea009434787f90f96155c66c408597da12b444340639822004e33a80250d52004c03180950d1e1fe43ff86d9010a084c1648c5f01ce05e410485e50eda405c4ca42098026025404282130592018c62f80e702f219d4012868f0ff21aa45038b170ed905e633a80250d1e200c3be87f90ea61aa444883b704122902073c01300c6084c28580e7021a1012073c06300260b2462f8213010a19d404a80250d1e1fe43b584770d523a1416980e70bca05e42f28675088a14441de42d39d0a0eaa073ce8502ca19d4012868f0fee1d843fc83310bd637c455684b701cd0b2604a8213010a2c1401283730cea1a3c16982c886e7084c03180130a1604341b98405880a062a1b9c013012a19d4012868f0ff202141098e8520f22c143b586a90756418c0bcc92502f10cc633a80250d1e1fe43b586a9170a2d3c4928bb108ce2bfa109c1d904250b4e3fc885b05a5084e10980850cea0254012868f0ff20b2442d860905a71aa43b689fe8593018c0098675004a1a3c3fc87cb041e1772109cef500c5021633a8095004a1a3c401877d00c6004c23b808518be084c16482d3126210ac19883730c4a402c58086750d1e1fdc3b087f90d5212dc49281b101ce25f21b9c98515ce2a8c1aec1b114f10cc633a868f0ff21dac35485eb08ce26b452042d3810a1a2c00240e78ed60ca462688d9031e1dac33a82ab189a118c16880e721dd084e04280630cea025401280130d52084c164842b05a637044b18dfd0bd62c0401286750d5237f42f5868f10021f1425b835d13290b4e109842b18be19d401286a91122325c1698dfd0bd62bc2169c4f113e10b260ec8084857f1bfc6c1421383b23a12042c09500c6004c3548675004a021410982c9085624c410782bf1bfa179c2f585af0e9a0cc215fc6750d1e1fe43b587f70d520afc4d682ab0652313423384531112402a164c0850592004c031842b012a02141098675004a1a3c3fc876b0d520b4c22a8955124a0dca22ac6750d16206c0e64373975a119c57c42d38026018c83c8095010a0eac109c0251d0a10ac10982c98bce3b8a109c20f0d520b4c1098a9d057e2902109c6750d52206c1098a4105923a9c4b942d38cea1a3c3fc87cb0d52224452092cb057d0216031842b004a004c031809502b219d434788010f8a0dcc16986b10bce27fc0428cc085a70dcc33a80250d1e1fe4354876d05a624944fc42d385a631ea1b9c20f004a0dcc2f38c9c86e7083c354837306462e4c5204373841e27c20acc09b0a1617ec35f810d109902560318013041e056422a80950a922b0c49886a90cea00946fe8bf109ea272a04ac45500c602540ac8013041e00942a482af1bb619d434787f90ffe1f541b986830a76245433384491861152622a81590026018c0128675041e24045c886a912c637f42f58ac68a1f05848a4860a88ab0564009810d08aa05643458063012a001456180131d0a083c3548675004a282c34787f90ea61754287892515762dfc2a48c008a1f004c031820f02b21a2c04a8e85000a009435486751586282c34787f90ea61754222850f0779175655b8bef137e2df45d5428589ea348a0acc1d9012b004c03180950856302433a820f10b62fc204ac0250026018c60486750d16083c2ea8eba80c7004c03180950ba60a140ac8c7f0d5219d401288c28ba7043422ad19f080b21248c7428580c6004c0adc4c90d8e13e470c409583b219d40ad80250d1e1fe43e5801300c61aa421f8285077202540ac8a410646115463d8e8f13cd056621f899a812b0a140318013087e19d40ad80250d1e1fe43e5926d021a38948cf80950bba0564303840482b319d434787f90ed6052462687cb173a0abc0ac81d32596040c2d885d28c0f3a3c3998cc48bbb4b2c64e445586460b4c4f54285803e018a0adc1d900c6007c0ad8675004a)) (q (ReplayFast.packedGroup 6 0x1ac435a8b6280c719d402c802500c61a3c401877d012a1ad404280130d160434002928b0249029602c80a5012a004c33a802501ce1a3c3fc876b02060a5c5a5410389d60434164810725162e642798ba281cf2f7427b84f3138a44145f64059810a004c031805901ce36ac5898b170cea009434787ff0db21fec33487ef202e169202cc0590856029202cc67500c6009434788030efa1fe43a987fb010a004c33480591b56040c63f87ef0d562c4c6418bbf140a33b40438289046a39741a94103814a1b1c73f809480b319d403180250d1e1fe43d4876b014a025404280130d16141408685d3020e061402c8149094e31340028c7f02f20c8486a8ed7020619449458b9882f32b7c5758af51c922b32083d1e9074d029604a8013020e02942db8011029b309427684f513e902960428013020e36ac04a8675004a0294031868f0ff2200c3b5877d002205341048a4102f22ebc57e8329039a40520bcc675004a1a3c401877d02f207d425b8a050362438c46c8a2882f32aac1ae898e829b332415780110cea009434788030efa07d482a81791bb619d4012868f10061df450281b1037a438c0a68a7c82f319d4012868f10021f144c781b102f107d64f68aeb03ea2952008c2d7002108b626a8f6a80230454008414d89fa143a052c0850026041c6d58675004a029434787f910061dac3be814d041229046708e33065240541aa8353036208b44c742098cea009434788030efa1aac7c489b3175e06c48718a28829b02940a68208842b06c4866414d810a38cc15786750026009434788030efa20043e287f90e46041c82a8613029212ec10a85f7029a278a10ac98f03623982104c67500260094052868f10061df43fc8753010a041c6d58b13041227d45328c6b20220a0c0438b5684130abc33a80250d1e200c3be87f90e4641545028149029b06c40cc90e3149902960838013138a02145608bdd010e437c5ff8dab012a19d4012868f1bfa1fe43d480a517da12dc3288bcc814b04546c28cd1014a0e7c41a8cfc820f004c3458095010a19d40128e851372039c083814c82d743c4546414d97fe13b42778bed0a4a2f72073c08500263a144dc80950d1619d401280e7020f1a3c401877d000a0492073c08500263a144dc80950d1619d40128ac11e5a37f42f88005181d0256042801301ce041c6d5809513f605ac0a641cd845a0d4a0b5c4f5052e32620a6c16b004a22545204095810a004c08380e70cea018c012868f0ff21f2c04a814d041213ac11c821509ea0732104c013010a041c16940959b5619d4012868f10061df43fc87530f9605ac04a84eb041208e41559011050639da155c97509ea295211cc115099e226423a4209931e13d414b8aea82d708e462e410781ce19d403180250d1e200c3be87f90ed602140098505021a467c0c28149189a041c5818bb714de3594230410780c619d4012868f0ff21dac08680e70a0a06140a48c4d233e02043a9808500263a1410440e78cea018c012868f10061df4042801301ce041c4fd8b03197a06c48718a6e820f36ac33a80250d1e200c3be87f70ec21fe43b5810706620b4c1ac82ab0652313480a82cf06aa0b44841816b01ca263c0a890110e36355c39b4359936613c45d74331804a17d44078afd155606c46e442d39b56025633a8094820f36ac33a80250d1e1fe43e5814d020e1abc27582d3184a1db427689f485a741d42208c0a829b17d45894107804a455a073c67500c6009434788030efa1fe43b580850026043474287d101ce2edc3dc8b030652313480a8353029208b46fe84eb0309039e042801300c63a140868675004a1a3c3fc876b01ce142c083814d042a13b45d782c99c8a313210ac675004a1a3c401877d142a29520a6c013010a018c74287d10cea0254356814c812b009404a4107821a039c2858e071d0a19d4012868f0ff21dac3a987cb1ac2041c3b48649029a1ac42ab8389031611d404091c102923134104caab10c628a20a6c675004a1a3c3fc886d1625039e74287d10cea009434787f90f963174073814d1bfa39bc27984ed18d5053632786ab05922e62073cc5d021a19d4012868f0ff21f2c3458cd123ce0e24253887f0da102563248dfc810b07640098095010a039c03180f9029907360098a04829b28146538cd909ea0c8c4808675004a1a3c3fc87cb0ff633b42f689410726166207cc60301f20d6409cc07d00f23cda07cc115099e436c0e98b3e81cf021404a82290026018c0738c8f01f204e41048675004a1a3c401877d0fee1d843fc87a90ed607346498baf05560ca46269015059e0b441aa9083029a08540b3874b09b60e2a0e6c02503623f8c8054139991e19d4012868f0fee1d843fc876b0cd227ec4f689f5136612dc27686ab05560ca46269015059e151c168908301ca0854867811e81f319d4012868f0fee1d843fc876b0d16045410781cd1a2e281409c8d610a0e24ac5d78473020e0aac1948c4d07460b440a481d3023626dc07c4139836223645df40e780c6004c04a80e702722812104c4f509e2324a09cccc90cea06c4012868f10021f140bc8ca681cf075c6ed80850a0e045483a8d6103a626dc018846f02722b2a042c1d9010a004c64140859276004c6418085004a004c04a86750d1e1fe4073820906462d2c520864f0f96336447e8ca68593) (ReplayFast.packedGroup 6 0x33c42f284d510c2343c43386a9141205ac0ec8b19150e0c942dc8e2082d732b465d8cdf087a16ac69b415ba0c216420abc6c505f2053e4588366824b03ec0898ca509ea392c67f41079822018e0318cef094e044c17c86c520de422c93d8103012b02546198c2b095230ea081c2f909ae3a8204ac09511be12ac657409590fa324a031c06319dd024681a82eb21861b5a031c06309a209b2031c6c505f2018c82288ab0cbe0b1409e836704ce33b462a809103b2299a048c2f900c622b404885b90b29024636282f900c64114455865f058a0d9c13c80fb09a60242031d06f05f2018c17d85c90abe31547e5910d079e02166db83d71fa9018e62a80850d2e134c17c809523d60ab409a82e923f61b140314095810a134c2c9906f05f2025416282b31be6443407cc12f027d025626986c505f203ec1b3827919da02460a6809520de02446578c93197a17b4073c39313fa238a048d06f0d8a024483883b8812b41bc2f186bd012232bc6498cbd0726238c21887ad1dda1f3c94a8afc812318a43f387a901221dbc653409199163c1c65940858d2e1b142df808505f247ac15681d5026a04f472882e8810b16fc269906f0d8a0be40429081058a171c33286630566157c2ae8c310d7e10c41e78409070d0216362813d05f20d9c13381d91019018e6b4843080b3489c009c1011e49003e007801316e9003e009806300b2003c04240598026025403180590d52009400781d9020e2a64073400f801e024402c81d90ba5039e7ff8b5f09722d12052c517231e111c1174095801e056c048c09500c6004c0428090812b02442758059001e0ccc3108091014a13cc01284eb00b2003c19984a70d261ffc36c81d9012a018c0098a5f151e405c5a840a5804a02442758059001e0ccc25386930ffe1b640ec809500c6004c5958b5b202e2a4204ac09100c6016400780130d160014480835a8123024402c86a9002600940ec8107012a2a643e34095804a004c007805900c602440ec842b020e1aa458d809512ba2cb44d08b49167612e43ec40958d522cac5aa8b47133e2ce425986228123016400786a9002600943458505021a0ccc0c584a7000a076454c8fff03b6075431089d7014202dc110857080c70a5c00740598026003c02c829700c602142e984eb021a062c2648ef5003e02443998517231e111c0ab83431a4a0fdc7948c35005e07e430a823d048609da042cb5f09ea269a031c01316e2016401285370d622d94819405980b2004c0318b71002600943348b5f12b62d12031c0250026003c02c8063010a02540734085814a02145af40a5814a039e59a8323134d029659a831b0e662c92031c01300c62dc435480250bce1f1a031c0630026029459883230642269477a8a94814b018c02c800f00260094092890116ca216a04acef50129018e02c86a90026009403180a51ffe37f42a78b3d0ce62d241ca8b54814b004c0528b3106460c6c4d2828d16450296009802516ca14dc0319032810b38f45b8839516a5016600784cf0a02045423a8389087e1aa4009802500b203e441d8845020e153a02cc4cf0a02045423a8389087e1aa4031854f1042041c02c8ddb0425003e0528085001e004c012868b002226040ec8e85000a2da407387550ff62d0c34940e781ce13b45978a930f9a2c82073ca9116561f3458f40a5801e004c073802500261a4c3fc800f010a02940818b41125a23ea081c7530f963a149658b31143e2a541198b22814b0294073ca2b041e404a052c4eb0d2602943fc811510ea1f2c5a088231ef60e2423940a58d62397c5cb4085801e004c345808500222d0c0098025001e02140ec810300221aa434586931ffe20042f58a990f8a2a445458a93000a08544bd408582d6039c00986a9004a053c05285e70109053e07380130d5200940a7416b81ce003c00986a9004a083c809814f9ffe179c5b840e7801e004c012868b0206039c5a186930ff21f2c0a792cb16cd053e34987f90f96053c0b58b3506461c7c4d2416b821a3c4c32688f316620c6c8f18b22829f4b2c5ac412596b22d5433988f28207025408340e7801e083c359887501cd003e009800f020613ac52e8793104e043c0b54103824a040c0098a2a82070094009800f02061aa47ff81d916350496081800f00261aa4012811503b22c6c0a78ffe8207003c009810303b2041a081c01303b20252007c013004a003c52e879320f2043c5b0867323ce33442538389255a0ac202cc9971375003e354801300c600940078fff14560094009800f0d52018c7ff84a7022a1f1c23883891c79003e02c8013004a003c081810797e62662007c1070646268c4ce89a5001e267a083cb2f16522cc40078b2a820701640098063004a045407384c508e20e2459a899706460abc4d28d770cde3142073c013004a039c19189a1134626a44d240e79c0622e202cc059004a004c08680630d523ffc5158fff094e41e462b83890a9d01660098059012b3a144eb4059804a004c02c831b012a039c0eb81d30b52009407382af1bb62152073cb1f16422c8c0078b1c814b357c5ac4095821a45f42848473071241e4009802516ca35dc5b8405996520164598408594563ffa031c5e70bd22d3202ccb2f001e2cac83c8b2d1c0612c49568391164d004e009809500b202940318675004a1a3c3fc80110d5e))) (q (q (ReplayFast.packedGroup 6 0x8561918992841f17b42f98c8483a3074464d838f072631da0e8c3910726318a0e5c881041a22ca0adc4d108de1aec351414f864a0c844e441178bde17b463b41038cd6348204acd9509fa3bc40184063a21a018a048c1d303ae045a031c09501220be403184c90eb9025604882f91d0e025414d82150532024436582f900c60d8c2648e970289025604882f91d0e0244122809105f23a1c13b8ea10123018c83782f9012a1fd4048809503a6018c29089211fee0ab475688e8812b018c0488ff70122018c290823b012a39e408184111b49040e88888e4812b0244156852105f2018c04a892104410256156852100c644440ee85cf1aa6241c15b409185f2024436483670206024414d823b012a19041e6830d1795040e048829b042a0be477f8deb05fe024417c829b042a02540318eff1bd61a0c02682c10206077411981448123025411d82f9012247dc820814f08721ae435d80d708390246458892105f2056c81a809082b7018c04a83c905f201341608221029e1aec2518911188504f62af85ca812b02543648c950475040e1608efb020a04f204ac2f9012a40d44588090812b072c0ad85cd04760254082860a812b044c0e5815b03d2163c2e682f911620fbc08181d1041e384c3fc87cb012a4b2c53a420f897229420e8ca8314b229a45398b731271072e0588ddb03a24a7c418415b80c61a0c17c81cb0d92056c162804d04860a8c01581c704f21634317836682b7018c341814b0cc61b241b3862f02b5072e031868305f2072c162804d054607540e381c11a39072e17c86650cc60abc45880630d06083c0e5835e841f083c1af42a3858203bc0828ede853b0b048bf426d8c2a09b211dc23b086109e634181010b2108ee11d829d086508ee36482f906cd08e619280871fb908ce0e3869e81cf014407341cd9b9a20741ec81cc8423130c108422f8d3e1632110c1d50a76087e48a85b10061084e01683ae82071664522406382060be410982f90206018c0368e8680c7018c6fb810d05f2040c8f582c500da0acc1af87fd0285040e031821f0d8a040a10fc21f00c637dc3658102843f018c17c89f68207043408140638226018a10acddb03a1082632e8386810b0f7c04241a5834a15a42b58fda834b3d9c2b38f7082d7013c1d740b3847a0c62031c06301660be4364927a8167018c05986c902070be4104836281670b04082804d02060be403186c90fea48f41b19053053a0a640598145045e37ac0b581a521da204c10a88611d2e3ca400583e6834b0b7c4098fe10b2e07546eb416b85be0b6c31a87e50b1502ce03186c9247a02cc31d87908167135403186c9247a0be414c829d06c602cc0d2807b018502ce03186c9247a0be408182f505320d8c3fa9053058202cc8b484fd214505361e78233208d04f602690490cce1dcc29e81dc824b031c0668e0c820f157c073410380c60be436483670c82018e8868062812b299453e8a551e0e29ba048c21f06bd018e081806305f209e2031c10305f2018c11791eb020a0244083812500c6025417c82ab188a3f82092c06302060be408385cf0b9a08bc2ac81db03aa164c048809505f20ab43428e35087639cc82a8b8321ea0494110835e824b47ac07d814d19da049465283b70545049622d8cff0f5e17c46f188010bae2bd2083c091069a1a2c083410382060be40318125012207642e7814701f604f4365902b075205ac10acf5f19dd05ae11d8c54827b185462285cf029a02548068b73196a1a343fc87a918aa08ec1c4845f194d040e031812503b2074c09e8103116205aa09ec56505f2018c0488c450b9e051c160834d0d0a0e0c29187b3027a3d7c083413d9bce3d3c80290091dee3fea092c2f9208a0bec0ec85c881cf3afc1d7406385f2018c34584d51d0e3a841338a6705f208e4031c2f9094e02440738063140632dc65284d51bc62c4421e8ea1064a049410440e7812207640318a0318a632dc6528cd71096311427a80e680c7018c17c86c509a622ac32f907f027a08541b3406385f2018c34582a909a90a8e19b90f5170632e46da4243a0c2424c1b040638122018a11dc3cf1b99087e6f9909508710246886809082d70be474383c509aa135a048c091048608ec15182f9043e3a1c749816a843f0be410f42ab8862248430542a38476090c0ec82f901221a2c11782a305530884743422f89ae08bc1af42a384860754048868b0b9a0be40ed855f03b20e0c110836710ba10c213cce871d4209de1338a6684db07e47f2424385f2090c7438ea104ce299c17c8e87048b091427c91ae84870be411d8091244a087e012868b043d08ee04882f90d1613547438ea104ce299c17c82398d16135474382450f2108d611d8dfa846715ec8bf422f828a37ac48142218b9e076440682671d4222c210ac267086203746b482a284271b1493d420f84ea0d2a104c2c501e604fa0fcc2a918b107d606681b6839b207442941798cc2197432c416b81ba10d20abc831054502160428fca8123055c0b58c5b02d602440fc8cac81230be47438ea102d605e40e682791d2627946568a091976024407d81d903e9073665681cd03f312ac65d41f5887a116c3d687570bca321c58c832519a907366568a0909ea07346a08cde839b10f465d417999e205ae17c8e87204a134c036810282af0be40ab8c5b199a) (ReplayFast.packedGroup 6 0x25e06e8f5d04aa036c6c1805501ae387401980711e3e031404b8f67084e04247b583db104a1b843c187eb0df23d8c0ca818f03223db477e8ec1044f036c0a380f10162089c23b849b09260efc1b48772844f03c406d80b501620fac07982df0f7613748244109812e3d9c21380dd1eba095406d8d8300aa035c70e803300e23c7c0628109044e1bec377871d010701440198d930abe020c5e58229011a202c1fc8e7508d220f2113cf1f032a3db42948d44842b289c8cb41099e3e04240ca81911eda122c7604109812e3d9c21380dd1eba095430280db1b06015406b8e1d006601c406286fb0dde1c7406d8d8301ae387478f80dd1eba02c46c9855f00a2020c01682790996172a041c3ad01060fe414a8e74812f03747ae825501ae38740388f1f01620dd476e83cb08ee025c31b848f090a3db4760842903da037c8248462812f3b7406e8f5d04aa035c70e80711e3e025c8a58ec10212108c3cd8f68821311dc1ba80b103da037c2488462812f036c6c18f1f1ed611dc06e8f5d04aa015406b8e1d00e203147b6851f0852065404b402389da08540118bfb041a042418e8227050610241558a5688130c741638063001e1022155cc6f0bf647bc155421582120aac01182291d0a0c741638063001e31bc10a8e9d0ba50426155802304523a14084831d0c3e0aac01182291d0a0b1c031800f068613b41448329044e083421d82a10b8f0bf47d044ed80c628e21e2c6c11ccd0c7618e85c682132ed42768ba8804704241558c6f078a07640114109863a1754084800f18d9175615583c5013613ac51345d3974e13b45d9410982120f1218ec6d30555042618e81d917b604242e984ed14d5174e52d81098212174c2768caa8ba7332c084c2ab18de13ac778810904361ac435a85ad14720a3c2e982211d0643422e9c5ad0d621ad427682d521a21dd43e585510a6e2fea084c09b02121a0415682f103a61eec04883f51485171e5af84ed16d90c76360831d09d626ba18ec2ab22c20c722ddc68105e2172435045b783261be22d8c50124a916be2f8801d1cba40ba239c509023211ca266c66d0d6d0d7e684927e84970864125433782c2182a176c33724460bb411a835e8523101c4218431226e0ea48fe8291099916a6066911283a310ac0e845a5855e0d22133c2af04cd12fe23c83d31aaa1e243db84be8a7f0db41fd89451d52022a291c53f256112b6265852282b70454256815a8b431b0c81145998cfa37d22cac2fd1e8d12ce33e84b284e714ec2df867d1bde183c1399047124d163661b82f30b2e313c6248c5518b614d436d457188de17222b7c67d0acf170402944ad8cca41fa1c2c4ad180e28cc1438abc84a31a3c3388c4e80d73ef47b18fbf1b5e3e8401b825107ae07fc035420187760802101cdaf1ec6080c7e242058bf20e12100c567040a37641008d88840b08140ff8f868acf3ee46d382031ec103d6333904901ea3c9a1c2c3f70f360e122abc05b00ee107c37e454f864235f22a4c59d05610896742822489b7136c1ea83e31ae5151e3368d5c8a7b043c8cf4497821e4952248c49709224122292d2490492149a291c67f0d4914862bb83ce82af02d4060864102ae43ca288c0cb1bbd143e24c90b0801b1c2c3c1847f084a003419a42a7818202d415344db9e8a0f746b844d98d8640aa109c0170425099e18982670691130e2ff902889773d9c2128f6c8397072c4ab44b7a396439c12544b38b7e1a82256c4ad05064222256ca13051229c2254cbd108eb3084238c9d915a20a0c428446f880a423a233d2651ca20c4a096c6870259114e85e845283e307c4711445f87ea117a231c051006111861ce83a51e111156725845514fe296452285e70a6e0e4c1684445888a11546918a7e88bf113427e851b09c1115651a832312ed114e9338146888b29a42788976887732942768cc6881329a42768a58880b1a043608d430d4604d41f3c2ad1a3d04b615c812c87bf012442c43d9a2623b7420e4395990e0e54656431d863a15bc57342d785ae33a21e4cccd09de321a1e2cb0109da2bc2093c12702890be6060861c8047043417c802324424632081c5f502050ef67f5856d1ef10ee6606832314010ede031800e8757021c43140bd855e02f21d3c0550c7d05d619181748437376c10d41a184c206821c8c5bb1ea102f603d80bc8717063c48f42b18c920ac21c3c07b00fe13921b9c82708823c921b3c3651df10d8e8748dc286c30a944a483bb0da90d760d88bc286b71a0c48b41fd8d8e07f21acc2ef0eb90ac61588dfc833f067c49942fb85f6285a1aac2e9026a3dda1a5c53f1c4d0cce191881685f739c46098e7105f50cc6082811100610c7e1538d34863b13bc2768ad485ff34bc64042fb850e2b1217ac9b721b50ade15b8ae30bde2c52164c2c913920c7c5c342eb9096179c44542d7a1fa316a169ce2302aa2daa0e8c1d11d8d0b4633590a0859f2bbc631808713dd0b26191831b13690ade2fb85f119090ac63258102855737046ce4215976213b45d2414f829e2b140a782148553434c26c8e4e85472194632429ba3760d22121c24504850a667d8890284ef0e944384245863a0c845c34243955e0c6c562423b9fe23fb41ee8dc6846715a42b38f72841315041048586841f197432d8386822f045c1078cda84432ed4601832916d9)) (q (ReplayFast.packedGroup 6 0x7a47b74173822a05cc70b8f6a82e705cc137822682e73db40b9826fa4d61b04111c05d087105ce3458f6b017e3d9478f851f02e612fc83483cf1ecd05ce05f8f6500ba147c25f8f6722623da41b684212266360c01b83e1019a01a4370877f01b70fc41fc8432817f017402781731ece02fc1118f6b04de3db423c80da84df088c05f82278a3606ac6bf4223822a07e4208805d017e135474c8438817f05cc7b3811500ba11dc111813b1b06089c89f83a906ee3da42658431000a24dc70e80bf045b0f7441e8f6e844f088c23b81731ece045426582259b06105470e84071ed202fc1ee8f6f083e0dbc11283c70aca04f2112cd8307f2013c3c286ef0dea08a4083422388ee05cc7b38f6b03ea360c0fc8415080e38740628f6883f3017421941f5809e078e02e852a839707e430a8f7081b730dc1ed80da82e7013c08a901b02e203b4820853b122a3dfc33e8861045905c60b9804f02e2406a0b9c04f06ea406c03e800b079a3d4c8238f6f0b7e018c0ec8ddb11ca003c0e5417186ea30c2084c1311b0503c67b3836d01bb44c47b440db8a56360a062c3db017f441c6ac40b5845208ac1128f52815b366477e4097891a121461c408d82de42a48b340838322017e09b8ec080bb031406e80d701b63d7470e8f1f1b0601c40198055012e3dc402e80691b8602d40568d931f5218b40468f671236020c2af805f0dde173c7a98291049e3da420f86fa811b025c7b880dd1eba036c6c180d71c3a01746e18d930c5a02dc084405d812e3dc406d8d831e3e035c70e80dd1eba031405b80b10dc61b94377805d016a02b47b582791cea02fc04680f11eca0f8c7b7862d021315dc30b40f1a0820dd413e8edc811b360c02a80331ece246c25d83dd08d2013c2888f6f1ea620f42af83f9024608a404640bf9b0602b47b580330a5202fc7b3891b07ba013c7b7862d08620fe404682290456157c0918f52817f02b47b58637090e3d9429083e31edd02b61f083e507b63d947b780ad1ecd02d60ca8191017e3db47608f6b07c20f6c0848f6480bb1b8c37786e10f06036c6c180d71c3a00cc78f80dd1eba031402e80b5015606540c9818f03223db47b18efd1d8203c426f82ab1ed20fec7b282270213452c7b340b58dce1cc437186ef0dc21c5c06d8d831e3e035c70e80dd1eba031405b80b51cea05bc40581b311ea08a41a78f530446070c7b183010f8244a477e40b581ba3d7406b8e1d01b6360c04b8f7103ea1b9c3988f1f1a02340c08483ef016904261fc85930c5a316421885ef0a3a207c0b881731c1d02d606e8f5d01ae387406d8d83012e3dc437186ef016a07d4084805d0dca015478f80c503c63d4c6ef88f5097605a41d641e387f21e6c31c916b1eca078c300889683eb168c114822b04dd042602e80971ee2036c058837d226247dc1e5857f1efe051424a8772816b3da405a81091ecd02d602e8f6b0dc21e0c04b8f7101b6360c02a80d71c3a01c478f80dd1eba02d420f91b9242e1fac23b84790aca3d8c7b690f7085e146a084cf6900ba1b9c39886e30dde025c7b880db1b063c7c06b8e1d01ba3d7414081090a3a10bc0fa8c590512468c8c78edd1ec90a066c980ad0c5a3d9414e8c5882133dac04b8f7101b604247b58f1f028a28f424c851f1ed904261e78521186e160c3528a3d0962291202ec0971ee2036c6c18f1f01ae387406e8f5d017e09e473a810905023da402e831c850303747ae80d71c3a3c7c06d8d83012e3dc405f82791cea0424058837d226247dc13ec3cb090a461c076877280bb3c7c04b8f71017e031406e8f5d01ae387406d8d8304f239d437387310dc61bbc3708055016a20b4129824f1ec63d4c02e81b302ca05a477e80eb24a1017606e8f5d04a639d425380db1b063c7c06b8e1d1a02340c1a8827f04fa0a041b1805d234631641fe83ff102e3d944a6842f08d2309a13cc6e30dde05bc40588f5045209be1378f52817f06540c981911eda3d8c760848b017d04267b386e70e621b8438580db1b06015478f80d71c3a03747ae80c50212107c25d8f6904f211dc2458ec11a620eb626f8efc84f302fc26f8f631dfa0d3c8ba41098dc21e0c03887eb1ec6042423b80bf1eda07b600681351d8104261df915f23720da47b28f69080e0fda04bc0db1b06035c70e8033018a025c13c891b00d209e47b3842703da3db406e8f5d04aa036c6c1805501ae38740388f1f018a1b8408486f9031e3bf213cc2791ed607b418ecf6d0a52121c6a2429d850e468a0f6c0dd1eba095406d8d8300aa035c70e803300e23c7c0628429032a1bec37c86ef0e561c740f68e7502de202c14181b283db3c7c0ca80d71c3a01c406d8d83085203747ae825504f23dac04b8f6500aa1d3c37291a51ede0c7448d80b1009a04d476083ad08ee121424681ed2092037c14e8030875b411c1e7837f058215ca18ecd591b0509e604b8f6501ba3d7412a80db1b06015406b8e1d006601c478f80c507c2209437082791eda10a40ca86f884f3031406e80db01ae387478f80971eca360c01983e1104a1b8c3778f5d016e042477e816911ea02247a982292375042637186ef0dc2025c7b280dd1eba095406d8d8300aa035c70e803300e23c7c06282790fd61be47b181911d8203c415583fb02110aae046808b045605949298f5284f3108c084c4df1ed1) (ReplayFast.packedGroup 6 0x10608d80c51b0601040f140c5806603c2055c0371049013e00980bf00ba013c0558e1d1ba610ac0ec84d9044d02ae0198f6b008e3d941e983b5017e02ac760847d186e145c24f40ab809e02fc023842b00663dac7b283d3026202ac6c18f69018e107c48c85650395013e0198f6b008e3d941e9801300ba24dc70e804f1ed20fec0628ec10262360c6ac86e10efe362a062c04f1ed2017400989371c3a011c7b283fb00663dac1e9847d1ba9013e02e8013126e38741da80331ed602fc28e80ab1d8211f402784bb1e3e0eb46e28152815700cc7b580471eca0f4c0988d831ab21b843c18d551eda137c079404f80ba004c49b8e1d00663dac0238f6507a611f48af878d0dd635648868d82808f02fc27c80331ed6004c05f851d00ba011c7b3805b25223874038804f1ed2107c05580cf1b06356406380c50dc21b9c23b847908fa1cc47b68ec103563c7c14c81531dfa01ec90280c3183209342db8f62819f02ac0238f67009e00cc7b580bf02623b0423e918f186d02ae0238f6700663dac1ed80b4809f011c7b380331ed60d146c183db00660d146c18377080e01fc00992911c3a011c7b3804f1ed6356437086e70e161cc43db80ab08a20ec461880e901d63b0477e847d1a6102ae0198f6b017e147425e84791eda137c0558efc808f011c01980bf1dba1ba40b88465019e10ac2368226819f013c05f805d209a32c421a40478026011c040d2911c39011e1ba80e91d8203ac77e819701be02fc28e882b023e1c3c39780aa806702fc023808100663d94027846906ea05c480d913f01da140c2ff83d9079a14ec48a403380ba02fc09d8d830102387401980c700e201542948f1f1eda06540678f6908420db41fd80dd1dfa01ec08587970f3a1b9437b80e50e05042e1f88f6881cb1cec6e18da3049a09ec7b780c302ae3d7206ec1690a7d033e05f8047099244c2040c05d017e004c6e981e1126d011e7b380bf0276360c2948f6d008e3d9423481350992134c760847f186e08941164047817e3c7c2948f6d0276360c0668f6707ae00dc03481ed0dc1004e0408f650026387478f817b1dfa063c05f850502ca147402e80471b0600dc06681b50e5e1b9439d80691ede0f848a48f6b086a10643c84047802638740bd8efd008e059405f805d02763dac0988ec1019e02840108434819f039428e840d08323da42938f6d08f6108428940818026387478f817b1dfa063c0238165017e017420a80dd010202d61a28d828103147406681b50e620202045c7050f2102067d984150f3208f42928f5d1ea612ec067401381023bf478f80b51b06004c7b2804f017e022c7b584690f22104c084c5610751022e03d80c702ca147402e808b01ba3d9c1ed8d590dc61b9c3778731036a46a40c98f6d1ec634a47808f5311ea3d7206ecedd0dd241340028434811700cc06383f90826022c29386f31eda1cc48d44081810202fc2828d10816b004c0fa8f6480773dc412a8f5c8027004c0648f1e802702fc0098f6b01ba3b0409d803b02ca14746c18f1f0322257c417872f0e5a1b94377873b01163dbc1fc8819016a3d7206ec17d002703747608013021203ce77e80bf0a3a0f846ac86e70e6202ae0a98f1e8027037476081651e3e004c7b383d301560fec7b481311b06251c26f8f6c815700ec111810880273c7c03d80dd1d8203a401d8165017e147405583f901161bcc39881b5032a064c7b68f630932143c07982df02163a348bf84dd002502ae78f807b0076059405f851d00ba09f404586ed0de61dfc39881b5015606540c98f6d1ec6137c6948f031ed23cac1f940dd845611dc23e8f67017e00ec0b2851d01ba022c13786f281bb0fec06e422b817e129c67a803b02ca09e43c486f30456022c7b383f904fb0fec6928f6884f3059405f851d04df1cc44af8f1e84570dac1e9803b0a3a0f0c1df85650156109c7b88f1f105e08a46b18f5d0456443c7a942239ab2031c8b7417d826a3daa0b9c24d018503c6032814481ab106c06a40bf9e3e05cc09d8d8304de02fc7b2817d04f203c41f1891b04463dbc2e084cb079d09e605f8f6500ba0fe449b82791c3903c60b9817d00c604d4760826f099630dc0788c1b06ba2732078c0bf1eca11dc13e836b01e109f608a817308ee044409d8d83017e3d9401b80cd00d21b8c3c086e10efe05f4253802301f60e5c21e845b0f4e1ec413e8f6722623da41408efd017a25147b38477094e3db4240906509ba19bc8c38573139d0a063bf870b215e251433d848084fb05cc09d8d83017e3d9401b80cd00d21b843bf800d1eda13f46c58ef11ed2137c1fa8efd066201cc07281b9074d05f6137817300ba04ec6c180cd02fa09f40c084390eca0eca13ec17d017e3d940b9813b1b0600dc0b2826f00ba3874937827901161bc4372873b1ab23dbc48d82230b8210cc8fb850b083905f605f8f6502e604ec6c1803702ca05f40bd8e1d04f2022c37886e50e763dbc8a4822284f301741fc83fb2146395c7948f6884df05cc25380bf1eca045426a8477027604d478f8d831d82033401b826f00d21b843858d971a620b1c07d810d00c60edc5e88c3d10d22762137c22302e6045478f81351d8204ec6c180cd09aa11dc05f8f6500ba0f8c48d8f6f090e18b43208433012e3db47b88f5d085209548b18efd1ff2044405e42278b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x93c12a8f631ea63dc403e915a8083004c73a9167008e360c0208090808f413c373870f0e5e029c12680131cea00d47b28037032a0174033873b1ede00ec21c851d036e0d3413f90f31eb900ee320862d007500d60098035068a04fa01ac081068a360c01a8efd00f6068c02780471ed5013e02a80071ed200dc210819500ee017428f81730b51011e02383451b0602247b780351dfa033402a8081000e3da401b8421032a01dc0278f6701560eec05085a90df61c0428e87950f7a362c1fc84310c3e18b43088f7081570d1401a8efd0142001c7b483451b06033402a80370842065403b87030f7e1452050c1a300f601740b9408987ca0f747b58f67009f123c76e40359b0603340098e75006a015404080071ed200dc210819500ee01746ff8d510e221c5c37980af0e5609340d9834d04fe3d7469d80d50452022470e404781563dac05f8efd00f6011c0d1804f000e3da401b80131cea017402a8035019a01a437081731059011e01b80131cea3b040238d83006a033403486e10e16003405a404781563dac0038f69014238749488415008e30dc26284c909960ea40028430817f02ac7b58037002639d40718d991aa2360c38d870f026e3b0419a80b5a2ce3d9c23b8edc8157020401b8195002639d428f80b5006a2094865881e8103004c73a816502de0202054c3fb03d5023694986fa810701b47ae4037806e00e6009910d028d00de01c8f6d000e3da401b8f67083e016c03b80131cea0174294843308720fe40468f6512360f540418f6f0c8218b47ae8f7101a2095437d86ef052a024637f8e1c811b3db4294805d086610e401c80071ed200dc7b38411082a38740468137014102366c183dd22923dba01ccf6d002639d402e8039011a360c01a80cd00d21b8c377852908660fe420a80aa811b00e402e9192807300e402fc0c9019a0afc70e4039800e3da401b8f67083e0dbc7b2852900721cb438686e3002639d401e805b00ee01740348d8301061bec12681371d82038408e805f00f2030c0d681a71ec63bf419690c880bf004c73a8f65007a001c7b480371ece107c1b7852900721b8c0348d83008b04dc0508e1c80731e540038f6900ba036a01bc01300ba121c29484330872411c83284fd1a7e1354010c5c10789001e01b800700be49a47b64007808a387478f80131cea05bc01c8f65007a00dc01083f9000e360c48d822280bf3c7c0ca80451c3a004c73a80c9006e01748988477091e0364760870d011a1bbc28e80bf0865015e02b80551d82013e09b8d82808b103478f803700ba008449191308073031c01bc0371c3a103401b8e1d009201147b280371c3a017404f81651e3e004c73a8f6b00723bf407190fb0e12017a022c0370122387201cc0371c3a0174206803902ca033a01cc0371c3a137c7b6840d1ed63c7c1fb851f002639d41b4837706fa3d947b3845707a611e405440379e3e00e47b683ad1e3e004c73a816f01c6063c02f8709006e013a01cc0e5002639d401c8f6b00ba03240ca816f0a3e45640da83f9008a1cbc7b287871aaa3d9c1be843508664a840fe40ad802639d40d180ad1e3d0396009814681bf441c03440dd882210cc28083a881b3004c73a8477091e4a74760409180ba103c75c807f06ee024452440c78e2a101c0108f1e8143004c73a805d1d82010423b80a107f20a54376877f1b1603167328f6681433b040208191002639d40238f6507f6002428e81f8808f11dc76080131dba050c7b3909b231501060098e7501c205bc01c912b22cd001e1fc80131cea101c20680bf1eca387437886ef00e2032438780411dfa001c09b91311d8211dc8b34041802639d4071838a800f137c7b3805b002639d402e8f6d0976065401986fb000e093476081a31e5100867b3805d008203146c1909b086a10cc7b680471c3a00fc0508021037d03160098e7500ba033406286e70e62031c0b2816f1c3a033e33b809e818f0174219851d0a5206d40ca8f6c818b03340098e75006a01947b3806912360f741bb88351edd01060098e751dfa038c0b3818f006e01046c180cd002639d477e818f02ce017487c40419dfa004c02e909b08663db429680411c3a00fc0c2809e809f004c73a816701c63dac02790fb1b0601147b240bf802639d41fc840d01570a5470e405f802639d4071818f0e360542022c377008a091a027c0131cea013c06691a90e0e3db47b2914b1ece0f6c6cc404f8026129c0a140478a3a3c7c038842500b6004c73a805d032a03240b79113036a09343978f290e1e068c760847f000d01060098e750a3a038c0cd816d1e3e054c01bc72d0e320542019c47908fe017c7b540138026010476080471eca00cc7b581311b060f840558f1e8027013c7b380411d8203a400990470796125401b8f6f00161dca01bc0411d82013c7b39047092a0b0440340138dc61e04370804f1ece010476080471eca00cc7b5801300ba0da41c0837d06fe3da40988d8300c63c7c02a83e1019a03147b78037126e10d440c8e1d0c5a3d741fd82691ee209545e181af235500de0238f6500823b0405f80330262360c01b8f6b07c20fe421583990a8a0364113865f0b41031605f8033008e006c0208ec1005203a42c99051018a10ac2918226818b00cc05f859320a2011c7b2804f1ece0dfc906838100ba10d494c802503a1) (ReplayFast.packedGroup 6 0x173418640d785da055c4c6859d14f6280458680d70bea0ac427a8ca1087e32d475a8ce282af1b4c0ec859d05da334c1dc8a01171632841428ce282a70bb46064151855e072206bc3b70b3a0c942fa82290a8a0ac40118113064a17d41db859d0562008c6ab8bcb01ae1a3c3378bbc81af13c401185f50ff2200c3e5877d0aa214cc0a980d702a22ff206bc0d721c5054e0118a6302a336141b941438ad63f5209bc3b7200104ce7988d34825f29dc2e2826c825b18c4218411f88960ae42c2812c823b11842ad8e548217002c03c807d00f6235c765886e820f0cec18a40ff8abe23da079d149039903c6209843081db031420a853c81cb341c81d40c981922872071ca4718b20a1c72c404784be011a06fc06324b5036e7748fe102663aba06cd17d08e5035e19085f50ea609648ab40d58b3a1a3a067c4d10046018c2e184a714b628dc33680530cb6076494c8a19071246743d78d671501032650d81b112d5022e26d808a818f0ab41898483206a070c9328161009a2412061cf5b018502fe19080be8147035c05140c58a12125a025c04b23e1030e3428d3c817f17c48e140b580a2041a057c6c30dd2005e26990250a620a6481f8d7f002e06ac09740ad89963f02050c2fd116d00d62fc80a11b4a09cc1cf80348157426449f40a985e211ba053c3430b8d02862e0830d04e5027e42e84c280ab163c02a409d9b421a746d6409385fa056a048c1f10911023603f843481173d347a483d71af5022629b82d080ff17e40fe40698a02486202fc6d5054a2884100894880bb291476b8c2115a227645e88087050633dc23840499d5636ba001cfc51e2a3cfc7cc8fad00063902021c08900be017464a86c71d0a13f47788069008621741fa807f006230c431e86c900920abc04e80b70535012636086c700461b24007814f10ba0abc0e4842d0c62190c29581c700923d0c2cb808b19bd012616183ef08aa29ca021c0690112017464a86c71d0a13f477886c90d82023431e864302220124011800f029e0abc0e4804319be022c22a85b304222762045c4451a4608445014069992a1b1c27e8ef1011601a2046c0170c7a182a045c01900362cca034c05d192a13f43638ef11d0a017c42e807f07ea00c40348c471701022602f8083822a334202fc05f01061e6c6a7408380be325427e86c71de20e8c1cd82bb21a6229428d4069843a364202fc05100d2060c02e8c9500fe01a427e86c71de200c41b2836706f60abc27e8c9502be01743638e850d921b0428682d90a3642e4007814f160e017a03fc02b15d101a61c684fd192a1b1c77883a5073a0aec02e833720a901960d28d3280bf392c0118ccd1c2e204202ecd690d8e1b2403f806509fa3bc402f809302be01741958d91001e026403484dd1536058474c82af1eaa07648de81c91886491c781914919d2026c2cb8e1f0103305c66681b1141101fe03284fd0d8e3bc40af8219170101a678c866524fa388a032c06507ea017426f807f00cf0714182406580ba0fd426f802b002e0af46fc90d3063210b4782405d89fa0e1c02e84fd09c211341c3805f013234b47aa405f89fa057c2fd916904962e0202ec4fd1a5a0fd47ab405b84320ce418b405782920c9c89e405583ca001a027c68105ed011e1e0856d03de1e2a022c6c124d501064208266807746046de4039851e16b42f691570e7e1dd410391ed21a100de2c78006806b189c68c8051227100ce05d861c802749147e2400d86620b12004c3b718b5001e78f800908a200e400680071ed200d47b2836d002639d401e8037084206540228e1d00823d9c02f855700761e1c372879507e20e3c03491b90066360a020c0071ed210840098e7500ba010423b848f01b23b04386819f0f2a147406d404586da0fec38982948083411c00d8041008a105c01f4045808210cc21a8ef3013d010620c884723e100fe3c886bf08721b0426a403b801a001c7b480370842065403b805b00be1bea004c039006a3d9401b8195000e3da40098e75007614740048e1d008203340688d831eba00fc0454041807600e40208ec1026e0112004c3fb0011011601c852d001a004c73a80351eca00f40038f69006e10840ca850d00ee360c02a86fd0dca01a48c784e1123611348234041807200ec296852f0a3a00340098e75006a3d9401e80071ed200dc210819500ee017407080ff0152425c0b28e1d08ee11fc7b3904700361d1a01dc05d087200e400680131cea00d47b2803d000e3da401b8421032a01dc02080451c3a011c01d8d8300aa1bf4372870f00d21cec48d8f6f01b20f3c2e084d4808f033415f40458072003401a8f65000e3da401b8421032a01dc0098e7501920fec02b808c8083004c668403b8072001c7b486ff0089003602e804108ee00346c180c5006700cc01b400d80ca010423b80351eca00341f1891b1ede0f3c2bb857b1ee21f94130825b1ec6073c7a9400d806a01940208477049a004c7b2803700ba00347b390470052030c056813e801b004c73a803d014e01a4370824d000e3da421083b5123200342b28ec1008e3d748cc8f71034a18347b7803b18b1010605380131cea00d47b2803d000e3da40208ec1009e360c07280671ece246c06f4067849a01742479047079e30dc01483e322e63dbc7b1857704c23dc2027c0411d82020c023c05d04a6)) (q (ReplayFast.packedGroup 6 0xc00d910d010a04d4039879100c600b471c815500f2157404640798b9e07a400c4073816210bc0168091127900b68868003003600b42e68018807f172c03f85cc80333f3c70d8fd88007000c17780190236006c15680511c563ddc07d8115026a455434086850b96165c039400380320bbc1569115003204ac177811b00360ab4031803f00060e7c40a868105c2001c16280fb026a04f4039859d005a33a4430814280e73f646dd83db01b5000e0318002807f0ab43428815000500a62af80291861000e17781d91b7e157c03d807d00f2002c0aa90c5000500a60aa90c502150066156806305de1b4c01486870d021a1400c807302aa451c85a82c5171604f40829291011a0ea407380dd0826026c01f8126811b182c046843280e70bbc171801900521a1434086870da60ab41628b8b027a498c8868a530182481494882ef05c649940a2800309aa00b62ce80a319d10066014868505de0ab400c802d08ce0b8a016c0290d021a14177813d01ae1a1c32e801b05ba0194886833f067a0bbc83a801b055a185c4709189094a051200cc02f003100a617782ad00c61d7c1748155102a07045994019805600646ed82ef20ea30c41d7401b80e60e041bf801b005a00a401782ad1caa01641e7407385de01ca051c59f0b4e165c03f8a848137018c42384b6812f087c29d81dc80e70b341568063208e0f3408f807302aa025c8a390350ee601343308495122e07041744097812e0b341e6904700e6018c0aa8c19055a16043c7869f1afd025e16683cd208e01cc0318155023e0ab46a984950ee6018c6f24073855a478403982e4801b198c2a0800c812719fc22484a080830d0c798804080ef08d48de407581260454901403785fa00da02ac5f103624a8c02a4073892a1612038c23f024501be04b814c80ab1dd40de40258cda454a00bc95900de005c012805480df256400b80d3069a003c012807700e201cc3ed87df0ff61e9406a8693128619c4253814112a201d447f806f12c2100c052893480eb129c00b88a711de12e44894073802e034c1a6800f00ee01c403a809b0bca250c2ef864b01aa1fe43a980bf00e5026e04d8951014625844a1806f802e034c1a6800f0a7616f42c4806f002e009403b8075215a08147cf406f802e034c1a6800f00de0ad44978e348147258400b80d3069a003c04d895100de17ec0518533128616f4848830d125e3c92051c09b12a201dc03a85e10c0a250c2fd801701a60d34007806f0a7616f46d290911c160a4c08e8edc813701dc03a85390bbe250c2f5807383b2220a02ad2cb23ea46c200bc06311aa005c441886b02120a0c191807100ea08c43ac8727236e01cc4b3809b05fa028c4b0802100aa2542051c071111e226c03f921d004203cc449409b8506259c17e801700c6187c150809b00ee01c471880a31f4d01ce0848323002e259c04d806300de01cc03880750d02055c30f8289017e0a843ab877906a60c9c17882ad1e1e0b9c17280c7232d055e084832312ce026c038807502ae2a1414182310eb21c9c812883682af259c3408109064601c403a82f1055a482c6a1845d12a2164c0ab85f50a6a3a442a8415780e201d442b828304621d543ab87410ef2081c8f683528213026c41f40f392a2164c29a890c802f03cc00b893481e7026c41f806311aa0c8c4b3807700ea1b0c27c84d9251e23fc4a1895909ee213a00bc86b00c6235404d883f0646005c45a896709e246dc0d887290e4e1dec7ef89610d8217f402192a512b223fc48986a90bd2133200bc09b107e03cc4b389350d8613e426382fd002d03ce069831b12ce01cc038807509e246dc0d881770e4a1c8439387ab218e1dec185865701e6244c4518e8910d61b047ef896081e72e2c45140d380c6235205cc66b113d026e4b380630172421404d86d3116a220c46a89e100e6228c19483070ed61dd4808886a8137026c27f80d302ba061a069c0d303b201dc03a802311aa22d44a189590636213a069c4411d35026e04d85fd23dd026e069809b09fe473c9308e8081a7034c360893502ba026c47f80f3119a22bc04d807300ea1aac18d896111fe13bc40285ef0f3e1e8c86387f30c8e0c2a079c95900ee01c4201879f0fae431c2f7807300ea177c45a88d50caa3e12069c17f228502e636185050172450c0798d4b01a638b2079c23f1f05034e26f91788173018c7c1810d017210648cf40b989a63e0c2f18391017204240ab80d30a0a4a6c83480f3200e006c1e64157821a467a05cc07100ea3b5c45d8879148e237446d8321050602e42a3415387ce039609a908e81af035c67482f11ca6101406b8ce9210a035c674815701ca16ec35d86b90d020ab40e984371ca60134178846705d203a4018873d05ca06a4812815306223a020a9c1d31ca6013421b8e2305da4094156868105e2119c17480e900621cf4172833d035216ec35d8ff709c2117c6a2831e81cb055c06b8ce91ca6013434082f102a60bb415682a1222244d417482e5160a0c9c842898d204a110401181350d4a164c46980e5070a348c585415781ae33a4729804d0d020bc421b82ad03aa119c17480e90695035e369859d01ae1a3c7fb8cb481af055c0a987f90ea6035c53d8a01161a0a0c11c40d790061df406b815702a61a2c21b8cd314f628045868c7d21c606c46618dbf00fe) (ReplayFast.packedGroup 6 0xf3c821801704c6006c17e91bd00ca1b5200dc01b003207642e185f90d82352401a907b246a01b42e88026803700640ec85c30bf21b046a4803520860f3c03685d120f648d45238029003608ea014c5c30d82352400c85f903b200d4821801704c641ec91a91bd1441009e17e82028033170c2fc86c10c8a08dc6a4803500320abc43b401983b2170c36085f90c8a08dc6a480350066344c03f805305fa197c32d86a72426158c1a28edd00c60f7c02f83ef06860be43b8879b08660234208810501ee37b400c8970803729ec11983bc803301fc06740179a76191200ac0170341002e00b87c28003005c000400385de2b9400c800b0006077c00a8593148e018c00d85cb03b2316c12887ff0e86081c569828317a5006e34282ad0032000c0058593038223c42ba8667136e006c61b81df002a291c0318027222216f4071820718b61d143398e62804f002c00d80150b26000c0ec8c49186e316c60e86731e35006e00c801500160ab4031801b03b2172c0e981d70aea39540aa88ea8037423c00c8003055a006c475804d0382025c3b3401b948e018c03d807d1bb6055445488bd10f643141418026803323943698063055a002c00a8029007e1a146a985650036000c01690351716044409880b50032075403f87e507060a840718fa7013e36847d28fa307d2107c092891880330064005402d855a002c00a8029007e354c34282e50352006c031834704ea328c71a80198b9e10ac00c4029a11e1b4c00180630036153402680fb186e005400585931dae0ab4082811509aa02d443080231f9600a40ea82d31c6a0bcc2e6802d08a638fc0188401184500c66da8ea3059d00b602180948053164c6248d2318a9006e00a800b055a018c16281d9009a172c2e781d30d0a354c17280e902aa00c4080917f0c5a164200ac2ad0d020054162804d00360b94031815503a60ba407481d90016101448285c880371a0400a801b1bb6074c156800b08ce15d4162804d1c4d006e00a800b03a60ab4162804d03b21a04031801b0d721b0409c85c90aea389a00dc0150006076462482ad0d02002c52380630036030493180210aea3164333902700521af4301824924de0a7c5e98039015e2742014c003002a006c15682c50182498c340806300420a9c62c81d91892291c71486bf09d6060414f807280371a04156806300364384173401b8d0203943514015802a002c031864105410056001801b1892002c2c98a4700c60b1c00a8301206a013409181dd222246f40dc8007064e10142e480e30aca3e3c14582570e6a1d24872821725961f4c3be8ece802b000c031802d0006018c014868100160ab4163801505d23b343b382710af215942be8347224a3ebc7d2818d1f5611fc09040158036000c5e5891100c600a48a380150d02002c15682db035245cc00391cb04ea3e3c0dd804f008e42ec3f240479f5e0b1c7d28829008e1eec1b58fa2809f15c4005402d88de038a014c01b0d020ab45ae82e4804f3c3c7c783031f410056013801503b9006e00188f100161a0415681db03aa156471340198006312433585b500c615345238ed70032152425440199796000c4e8854b177a1304342858c8017006400d804f0da60bbc00182ad00c60b140828029001616740f481d90c160a841f4805c80530bbc15682c5020a01345c5802d0006006462c801b009e291c0318fe10052074c02c8fad051e22f45e881011caa3d6202cc265125100b600c801b009e0bbc00180631fee097401481d90b1900a615080e31f59006600180191fee006c02782ef171600a47f0805910c100a617782ad058a04145c5801b009e1b4c0018a471dae018c005859d0b2e2f4461681d90c1619b423a40198036013c36982ef0006291c76b82ad00c61a141628b8b009a041400c800b0b3a04045e88c2d0cda00a42388c210c1644445e588e51bdd00a617782ad058a0414026800b03a6241200ccb8b05de0ab416286850036013c8868fe1003207643d98fcf06b221840a081d08033006c1778fe1221a0ab41628105009a2e2c342804f0032376c03c810110c201fc8888bcb1bdd00663428003148e0ab403180192222316c2fc853b0282158c75880288037021422e82ef00c6006c04881c1005a0ab41628b8b009a041409a82e702aa00340308e551b4a135488885fd0f21021600d808501230bbc1568354810b0bbc01681f30382006c1568063058a0e0c0268105026a0b9c0aa8331127a01841bf8619041101ce01c8bd2805b006c17781528037006c17782ad058a1a14340868705de000c5238063027604541f784d5005a0a840ec812e805b1a1434086870006016200dc0030d0e1a1434086d305de0ab4031910d14a6499417082dd24c646f4060801b09aa0b14902802d00b301fc2c6402d948e316412e8fad11ae0a3c5bc401b822a04fa00cc3ef20ba0b92001c2ef1eee0064001801b221a02141568063009a0454082813500b200b4039815500f2135434082e907ce07044824079855a23947fb81c1001a3ac41ad4059826a041408a804d055a02ec05b88cf087201642028ff709a901ce09a8115009a018c0168155228e06b41a38df3080a129426a8489038203ba016c2e31c72498a00ccf770006006c88680850a5a40940268791005a01fc8a485fd0c560064888858b0b2d00b6812804d020a))) (q (q (ReplayFast.packedGroup 6 0x10e007801f0066142402990b71dca0e248e08149009e1f8c3e490c7016100ae00f86dd008604648be850903163df46a2808f088200ac85b913706ca353a02fc05b00a6005402980c70172038c00f805f171604da02fc053015e003c33580a72075016e029808480af015c0258057009e0284007853700a602fc071808d022e040a02cc05301d1015e0618053002a031c07180a5001d01560f48dca80a7044c00f40258182146a00fc063003e01ec042802500ba015c012805f00a6013c354866d01c602340748c4a80a7017c3368057009e1aa401280e3003e027c05f805b009500963698025006601ca012c08500c20094040802306360c0409b801f021a38940a48c4d0ed61dd41a9805909e6014c079805481030c041a18137003e13fc02b8081021a015c04481d905b1022618d8e4501d9020605482a106bd009677a801f0152012c76c804e803f009400a8073004a0764007805f0052009400f802300ae02440444025804a240402580a1010a0254011805700be023433687b50a9e1dd487180810066026a04ac0bf006602d2012c095017e023402b8079010a012c02f805d010e0fa4012807f0102438c3ba8cf31cd9009603c8087010a0a0c02f8057001e034c1d585550eb6193c0124095811a015c03c80850096017c27982830cda012c01980af016a028c81740678be601e202bc05700ce003a02bc04f0bd6025201ac3e919f100be07d80f714e9005604f801f005e02cc04b808500ba0764007804f0a6e179c050809f006a187c33580e30452019404087f30d6e1f3c3be872900ae01848de848301b602341058149065a0cbc3ee88d103320d5c21180cb234241f42cd801480af0214017805d03b2003c02785e7014219ac1878056813f00bc05981d9013e00bc07180a1001e19ac03d808d014e16b48f940b380ba0c8c0424089809e028404440a59a46013a04dc6d3026d02560ec804a81230c6c04240678bce013a02dce7d011900ce742802f82ba00bc2828187055e02ca017c02f02ba04ba017c127012a057427f802f088e139c1fb82af1d6100be27f802f0d9a1afc0ae805b09c64624019831680b7026c226844f00cd00be27f815d024e025404d8f81005e1994083402f89fe016c7c080911a72139c2718d250c320fdc01785411ad62212048c4470122138a04ac12b09fe057406b81d9001e0fe4097807b009e029404a87e907da1d8c069412f806a120a095c079024f05640934095801e035c29a807b014a29dc2ed40918a320caa02cc091012a0a3c02c412783ee018c84286cc823701e402e80870095001600280c3801e045c046400580c6023403f811b0742395c2fc8005068a164c04080c30c1e412c1b8411b80ea035c08d808c824b3cc421c400987ae0022090c3db0011047e1ee8008823b0f84004411b8b4e002208bc5b3001104461f18008821312bc0044101896a002207dc5b9001103de2d58008801b150c00640f386361f82018c3790061037e00b80de81df005c00240ed8d562022058c0730162083418480e9800604da02bc17500ae0cca072c1150b61038e072829701c5039602e84f500bd038e03284f100b9022e91b8d75086501f679d869d1e9500de0458008806b013c01b81d9001e179c33586a9003e0c9c03180350312036a01ac037171601f403185fd1bb600d4071403780c6376c01a801f064e076416c8063006e028406d40e384ce04ca03ec04f0d5201f400f832700c60764007866b0bce00d406dc065010a0ccc02e400f801e337a01bc00f006d0206007808081af003c67440d5801e0b5a069c00f0729033e00783c8818f003c16440bf801e053a05dc00f056d02e60078116816b003c12140b1801e0912057c00f1c0102a600782fa814f003c6d440a5801e2dca051c00f1fad02860078e4a813f003c175409b801e25a204bc00f12c902560078be08123003c642408d801e2a1a042c00f182d01ee0078cf080f3003c6434073801e2f02036c00f197501960078ccc80c3003c5bb405f801e32b202ec00f141101660078a4e80ab003c52c4053801e32a2027c00f19dd012e0078b18808f0c4468a4043818a14f4076804a807f12ac0044039822a074c17a403785d6010c17f403589fe057447c821b1f023062015c02b11d900ce1208186806311940b5402d9b0244d2014c393001100661f48cf6801300a400480190d860bf426986a30cfa313a013c4d70905006600180630031007615784cb21020bf49358111020a1aec621401b85fa12b200ccbd3005a002433e856700360074624866b004e291c5a2834d18b20a3c2f680192506086c5c74019948e00746248c59051e19ac013834d00123b5c56982a1064200642ca80230b5d0076013834d00123b5c00b80a103b231640118c2f15a6038c3368321003a16bc6204027987e0d3401680091dae276c0138c49002e076406f8c5915a6038c02a82fd1a0d009e0d8802709e2291c004867d1dae00c47ef877d0171006e00d80228063159c62c402d8052313a013c323004d00a62b28003148e2d140f28003006e0022013c06317a5006600480030031006e03a800880332524053400f80c6000c00740098006002200bc6c112f202a400c8017006a41a42438d188033170c360807f0bf210cc825909e802f018c054801903b241ec36085c30bf248d46a480350ba2) (ReplayFast.packedGroup 6 0x29b40024015800a1594536861a8027002c2b2891d0025003e007800180c600041a1400f800200140078075018202dc005800d002a3f04265802508720014005910d1b5e005c2b783cf1f7e00247de83a904260374203816309c90056002910d0182129c00a8145008a0faa007c005001600340078fc3004a26ac3608015816e003421c400f800a484c331865f0cca13fc05b800b001a143427084e301ea3ef4007800b021a3a2c01e850d02ca005485883d11da2038407e909d1f7e1c3419a4015800a484c32f8665099647dc24e400f804210e2005c0630006001419380011442003c886800b0cfa12cc06f81d90b7e14ec35c81d503b6042c1f785631a263c841ba858680170014007801724b600140068001044201d416a8a21221a0404005858f000a001c7d481ff09960d841e78fa48017003c0ec8005001e005c0008a21054218cc0058da0801f001403a800500022884367811705aa00a400a82a5001a08840848023233a1eb43e792950c6600647e78fcb0d3235a40028001001e1b54010800d08610066002800114421b3c08b82d500520054152800d04420424011919d0f5a1f3c94a863303ae003c36a867d221a067410983a920360ebc8aa83650c060de40a58019017a3c6200cc005021a40dc34c8146802b0014000800f0daa1b3c00682210dba0b5408080291356132c35d8fcb00a2067410983a920360ebc1b28449012630d4094911b082a0852007c0050aca003c2e486c11356001400086cf1442003403a82a50442042429a811700460b54014843d08b2154c3d6400f800a000451086cf022e01d425682d506c200a47ec8f2f1f9d0036002800f001a018c00086e9054a01d426985a105aa19f401f8361079e3f52007c00500c6003437484d30b4219f4000910d0686003a008c83914f5003e6d78fc1024204747df8f2f1f790036812800480170a1c60a4001a21a006400282fd001e002c0008015001a1a84205820f243a001400682af05fa40d402680011bb6018c0018f210946070c14d91bd016e09d40458124801b001400882fd206a003c146800d0002018c00181511bb61b043618a851be60494064915d020a3b6c305802e802b001400882fd206a0abc0078ddb00c6000c00a86c10d8637cc092915d237a04146bf81c30d2a1eea00cc00500220bf481a800f001600041578ddb00c6000c01b8015080e104436086c31be6393c28d80eb0c1600c427040118002004200ac41308221afa008c01b0009003e002800105fa487400282af05fa40d4026800100c6000c2188e57002e15bc1a4801900e202ac1d9400da21a001400182fd0002018c0a8801507dd002e00282fd000a00042568005055e1f9433e83ce80030014157801d0d2e132c3f28005001a007434e90351bb600040e2844d06610006002801d055e1a7481a8697002204ec006800300c604d40a88007094e164c26e8001001e009c8de86df1b72007c6a6809d1b6636bc23f80d1084a002a013c005003a134c03180031e6204941c684328003018c0018ed31b623ce47e68fc9032211fc06684250002002c7d180411f790036002801d0d3a40d409d81050996000c03182af026a1a5c0088151000e1a646ed866720921dcc00685591a4e41b439e80190b9208a430f846b0c5a1a6c154925f09d2011c03580271da636c479c888d1f45009e002869d000e129c2c9800f003e353404e803b05960d0200fc00700123b547d2826b0fd9007600282af0006007c17e801c803f001417e8d7e803b007c33f8045003a1724223914e803f40d409890b1004d00660318003002b010403b400f801e35b2008c46901fd003e002800900de01f2002c00503b20014029801f0dba003c008807f00960214036808d00ba0194141810903cd004600f80050022005405d8053054202a400780bf01c601e4025807b011a017407d8087003247ca00ac053054202a4007811b0069003e00f800500a614240778e11220a15848934005802a00ac057800500b200b4007866b00a6019c06d402b803e001401680030232016403980cf003e13ec02d802d001e19ac03c80610be60222002c00500661b1c034801e800b00b401986c7003e140400a805300060d0c235802b0dba01640028039088613748238f17022a0fa474a8e4302da017201cd141003d005600f802d00a6005476280828067007c0298033002a00b476280e4806700e4016801f0066017a01cc059015e00b405c805300b6003c335802b016a02a4071903a805b014c02180e3003e141c00786dd088200e400a80bf000605445e5802d1b02196c3448123237a169402782751a46164c70a4039801e19ac0218053015e00e402785e700b2036a01cc057085601543018053002a007c28386dd010204e41ec80990071015e0298055002a015a040c00500b207a42e78fea80ab010c02980bf01c6007c00781150b620e24027842b00a9010e00f80810882046451880430095020643a801e80af000c1a140338a12043c06284cf1c4a1ddc0d18f22800b02040258057003e0364047803300a601640018343012221d48fe8431012e001404a40978a12452204ac01f1a3603640e98875076a013c1518f27025a1762048c057003e45f40e9889d19c9023e00f86dd01a9020600f86dd01aa007c02b8119045228c428483b50006010c0bc91490b9d)) (q (ReplayFast.packedGroup 3 0x240888fc11f7e3f140378df305660b0407c4007800a003c008800b0002004c7de860f004219f4031800d125210c44908007002a16fc2cc853b04ee08ba00ac005001600340108431082a38ec1fc86dd221a36bc073822906c5001e000910d001e002c024860f000d004e00280010016443400a8dae80230014000800b221a36bc0088fbf079e004c7de8015823a02b2009c00b000200448208fbe8023003c0fd80070002002c8868daf00c6004408f8fc521e6012453d4011801e002c2b281fb000e000400883cf0026466a008c001221a018c007856503f6001c00580151f8e15a47e280170b92004492d8048802f) (q (ReplayFast.packedGroup 1 0x44000800b00123ef40028021001644346d7800d1dba10c40788fbf0822048408f8fc114763f12004c005000e00440108001001644346d7800d023a) (ReplayFast.packedGroup 0 0x1417e8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7821,(R u1 Z5 1)⟩,⟨Z977,(R (R Z5050 u63 63) u127 127),Z977,Z977⟩,⟨Z1943,Z5635,Z1943,Z1943⟩,⟨(R u126 Z2816 126),(R Z6922 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1191,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1191,Z1191⟩,⟨Z2210,(R Z5748 u117 117),Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z7114,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4552 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1447,(R (R Z5297 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R Z6409 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z7324,Z3388,Z3388⟩⟩,⟨⟨Z696,(R Z4925 u100 100),Z696,Z696⟩,⟨(R u65 Z1701 65),Z5515,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6807,Z2655,Z2655⟩,⟨Z3633,Z7610,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5661 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6963,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z296,Z4364,Z296,Z296⟩,⟨(R Z1230 u84 84),Z5224,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2239,(R (R Z5782 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z3119 u122 122),Z7152,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4614,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1515 62),Z5424,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6724,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3451,(R Z7415 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z4957,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨Z2673,(R Z6829 u28 28),Z2673,Z2673⟩,⟨Z3672,(R Z7688 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4120 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5133 u84 84) u100 100),Z1112,Z1112⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5693 u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u104 Z2923 104),(R Z6999 u28 28),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5243 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2269,(R (R Z5842 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u126 Z3301 126),(R Z7217 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4688,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1600,(R Z5451 u100 100),Z1600,Z1600⟩,⟨(R u121 Z2547 121),Z6746,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3510,(R Z7454 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4985,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1788,(R (R Z5586 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2697,Z6849,Z2697,Z2697⟩,⟨Z3759,(R Z7737 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R Z5713 u117 117),Z2164,Z2164⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4490 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5265,Z1387,Z1387⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5863 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3351,Z7269,Z3351,Z3351⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4727 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1654 u94 94),Z5474,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u82 Z2605 82),Z6770,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3572,Z7581,Z3572,Z3572⟩⟩,⟨⟨Z919,Z5006,Z919,Z919⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2745,Z6872,Z2745,Z2745⟩,⟨Z3823,(R Z7764 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,Z7838,(R u1 Z14 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z5056 u63 63) u127 127),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u104 Z1952 104),(R (R Z5642 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2828,(R Z6933 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z268,Z4328,Z268,Z268⟩,⟨Z1197,Z5208,Z1197,Z1197⟩,⟨Z2221,Z5754,Z2221,Z2221⟩,⟨(R Z3069 u127 127),Z7126,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z4570,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1471,(R (R Z5302 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u126 Z2393 126),Z6497,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z7331,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u94 94),Z4930,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5520 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2661,Z6811,Z2661,Z2661⟩,⟨Z3647,Z7621,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5111 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5666 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6971,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4376 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1234 u84 84),Z5229,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7157,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4654,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1554,Z5432,Z1554,Z1554⟩,⟨(R u104 Z2485 104),Z6729,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3458,(R Z7423 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),Z4966,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),(R (R Z5550 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩,⟨Z3708,(R Z7693 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4144 u84 84) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1121 82),(R Z5138 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2123 121),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2938 57),Z7009,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4435,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R Z5247 u100 100),Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3305 126),Z7227,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨(R Z1604 u127 127),Z5455,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2563,Z6751,Z2563,Z2563⟩,⟨Z3519,(R Z7466 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z4989,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5591 u100 100),Z1805,Z1805⟩,⟨(R (R Z2715 u84 84) u100 100),Z6856,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3775,(R Z7741 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z5732,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7073 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4504 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5868 u63 63) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3357,Z7288,Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z4732 u63 63) u127 127),Z654,Z654⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨Z2620,(R Z6781 u80 80),Z2620,Z2620⟩,⟨Z3589,(R Z7591 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z938,Z5014,Z938,Z938⟩,⟨(R Z1843 u40 40),Z5611,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u62 Z2780 62),Z6883,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3828,Z7778,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,(R Z5066 u84 84),Z1041,Z1041⟩,⟨(R u104 Z1961 104),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2850 u63 63),(R Z6939 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨Z1201,Z5212,Z1201,Z1201⟩,⟨Z2226,Z5768,Z2226,Z2226⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7133 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4584,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1487,(R Z5308 u117 117),Z1487,Z1487⟩,⟨Z2408,Z6713,Z2408,Z2408⟩,⟨Z3427,(R Z7353 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4934,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5532,Z1724,Z1724⟩,⟨Z2665,Z6816,Z2665,Z2665⟩,⟨Z3658,Z7634,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1097 u18 18),(R Z5120 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5673 u100 100),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u104 Z2912 104),(R Z6982 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z318 71),Z4412,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5234 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨(R u62 Z3191 62),Z7170,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4668,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1564,Z5437,Z1564,Z1564⟩,⟨(R Z2503 u80 80),Z6735,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3472,(R Z7436 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z774,Z4973,Z774,Z774⟩,⟨Z1763,Z5569,Z1763,Z1763⟩,⟨Z2681,(R Z6840 u28 28),Z2681,Z2681⟩,⟨Z3716,Z7706,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4156 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5150 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R (R Z5702 u100 100) u117 117),Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z7020,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z5256 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2284 76),Z5855,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4707 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1620,Z5461,Z1620,Z1620⟩,⟨(R Z2582 u18 18),Z6756,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3527,(R Z7488 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z856 65),(R Z4995 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u103 103),(R Z5596 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2722,Z6861,Z2722,Z2722⟩,⟨Z3782,(R Z7747 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4201,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5180 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z5738,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z7095,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R (R Z5276 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2364 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7298 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z666,(R Z4912 u84 84),Z666,Z666⟩,⟨(R u1 Z1674 1),(R (R Z5498 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2637,(R Z6785 u80 80),Z2637,Z2637⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z958,(R (R Z5020 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1893 u45 45),(R (R Z5616 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2787 62),Z6894,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3835,Z7796,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1051,Z1051⟩,⟨(R u104 Z1966 104),(R Z5653 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6959,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z292,(R Z4356 u117 117),Z292,Z292⟩,⟨Z1217,Z5219,Z1217,Z1217⟩,⟨Z2233,(R Z5775 u117 117),Z2233,Z2233⟩,⟨Z3114,Z7145,Z3114,Z3114⟩⟩,⟨⟨(R u90 Z485 90),Z4602,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5312 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2440 109),Z6718,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4953,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5538 u117 117),Z1735,Z1735⟩,⟨Z2669,Z6821,Z2669,Z2669⟩,⟨Z3666,(R Z7650 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u18 18),(R (R Z5127 u84 84) u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5687 u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z2917,Z6990,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z324 71),(R Z4421 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5238,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3201 126),Z7185,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4674,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1581,(R Z5444 u100 100),Z1581,Z1581⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R (R Z7445 u28 28) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z811,Z4980,Z811,Z811⟩,⟨Z1770,Z5574,Z1770,Z1770⟩,⟨Z2685,(R Z6845 u28 28),Z2685,Z2685⟩,⟨Z3752,Z7716,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,(R (R (R Z5706 u63 63) u100 100) u127 127),Z2157,Z2157⟩,⟨(R u57 Z2948 57),Z7046,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4470 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z5261,Z1379,Z1379⟩,⟨(R u109 Z2325 109),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z631,(R (R (R Z4719 u63 63) u117 117) u127 127),Z631,Z631⟩,⟨Z1637,Z5467,Z1637,Z1637⟩,⟨(R u82 Z2590 82),Z6761,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3533,Z7576,Z3533,Z3533⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5000 u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨Z2735,Z6867,Z2735,Z2735⟩,⟨Z3803,(R Z7752 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5185 u84 84),Z1182,Z1182⟩,⟨Z2194,(R (R Z5742 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7100,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4540 u117 117),Z436,Z436⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5292,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6059,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨Z677,(R (R (R Z4920 u63 63) u84 84) u127 127),Z677,Z677⟩,⟨(R u65 Z1694 65),(R Z5509 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z6790 u80 80),Z2646,Z2646⟩,⟨Z3617,Z7603,Z3617,Z3617⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5041 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R (R Z5624 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z6910,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,Z7802,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7827,(R u1 Z6 1)⟩,⟨Z980,(R Z5052 u117 117),Z980,Z980⟩,⟨(R Z1948 u40 40),(R (R Z5637 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z261,(R (R Z4251 u63 63) u127 127),Z261,Z261⟩,⟨Z1193,(R Z5190 u84 84),Z1193,Z1193⟩,⟨Z2213,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2213,Z2213⟩,⟨(R u121 Z3058 121),Z7116,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4554,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1461,(R Z5299 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z6411 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7325,Z3390,Z3390⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4926,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z6808 u28 28),Z2656,Z2656⟩,⟨Z3642,Z7611,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u117 117),(R Z5102 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2900 u64 64),Z6964,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z297,(R (R Z4367 u63 63) u127 127),Z297,Z297⟩,⟨(R Z1231 u84 84),Z5225,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2240,(R Z5783 u117 117),Z2240,Z2240⟩,⟨(R Z3120 u122 122),Z7154,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z519,(R (R Z4618 u63 63) u127 127),Z519,Z519⟩,⟨(R u62 Z1516 62),Z5425,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6725,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3452,(R Z7416 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5547 u117 117),Z1756,Z1756⟩,⟨Z2674,Z6830,Z2674,Z2674⟩,⟨Z3675,(R Z7689 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4124 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z5135 u84 84) u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2117 121),(R (R Z5694 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2924 104),Z7002,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4429,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5244,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2271,(R (R Z5846 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u126 Z3302 126),Z7218,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4691 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1601 u127 127),(R Z5452 u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2548 121),Z6747,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,(R Z7459 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4986,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1789,(R Z5587 u100 100),Z1789,Z1789⟩,⟨Z2703,Z6850,Z2703,Z2703⟩,⟨Z3760,(R Z7738 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5173 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,Z5715,Z2169,Z2169⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4494 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3352,Z7270,Z3352,Z3352⟩⟩,⟨⟨Z646,(R (R Z4728 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1655 u80 80) u94 94),Z5475,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2607 u122 122),Z6773,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3574,(R Z7588 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z922,(R Z5008 u117 117),Z922,Z922⟩,⟨Z1834,(R (R Z5607 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2772,Z6873,Z2772,Z2772⟩,⟨Z3824,(R Z7767 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,Z7849,(R u1 Z15 1)⟩,⟨Z1023,(R Z5060 u84 84),Z1023,Z1023⟩,⟨(R u104 Z1953 104),(R Z5643 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2829,(R Z6935 u80 80),Z2829,Z2829⟩⟩,⟨⟨Z269,Z4332,Z269,Z269⟩,⟨Z1198,Z5209,Z1198,Z1198⟩,⟨Z2222,(R Z5757 u117 117),Z2222,Z2222⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R Z4576 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1472,(R Z5303 u117 117),Z1472,Z1472⟩,⟨(R u126 Z2394 126),(R Z6537 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4931,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1713,(R Z5526 u100 100),Z1713,Z1713⟩,⟨Z2662,Z6812,Z2662,Z2662⟩,⟨Z3649,Z7628,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2070 104),(R (R Z5668 u100 100) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2907 104),(R Z6972 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z315 7),Z4400,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5231 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R (R Z5787 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7161,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4660 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1555,Z5433,Z1555,Z1555⟩,⟨(R u104 Z2488 104),Z6730,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3469,(R (R Z7424 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R Z4967 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R (R Z5558 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2678,Z6835,Z2678,Z2678⟩,⟨Z3710,(R Z7694 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5142 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5699 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z7014,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4456 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5252 u100 100),Z1358,Z1358⟩,⟨(R u76 Z2278 76),(R (R Z5851 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3306 126),(R Z7228 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z602,Z4702,Z602,Z602⟩,⟨(R Z1605 u127 127),Z5457,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2566,Z6752,Z2566,Z2566⟩,⟨Z3521,(R Z7470 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4990 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5592 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6857,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3776,(R Z7744 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4187 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨(R u71 Z1167 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5734 u117 117),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7075 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4508 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5273 u117 117),Z1392,Z1392⟩,⟨Z2348,(R Z5869 u117 117),Z2348,Z2348⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩,⟨⟨Z656,(R Z4906 u84 84),Z656,Z656⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6782 u80 80),Z2623,Z2623⟩,⟨Z3591,(R Z7593 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z940,Z5015,Z940,Z940⟩,⟨(R Z1844 u40 40),Z5612,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 Z2781 62),(R Z6891 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3829,Z7780,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,(R Z5067 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1962 104),Z5650,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2858,(R Z6942 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z289,Z4347,Z289,Z289⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨Z2228,(R Z5770 u117 117),Z2228,Z2228⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7135 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4587 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2423 u45 45),Z6714,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3428,(R Z7354 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z4935,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5535,Z1726,Z1726⟩,⟨Z2666,Z6817,Z2666,Z2666⟩,⟨Z3661,Z7637,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u18 18),(R Z5121 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5676 u100 100) u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z2913,Z6984,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z319 71),Z4416,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5235 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2250,(R Z5803 u117 117),Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z7172,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4670 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1565,Z5438,Z1565,Z1565⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3498,(R Z7437 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u12 12),(R Z4975 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1764 u100 100),Z5570,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2682,(R Z6841 u28 28),Z2682,Z2682⟩,⟨Z3725,Z7709,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,(R (R Z5703 u100 100) u117 117),Z2141,Z2141⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4464,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2287 76),(R (R Z5856 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4708 u63 63) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5463 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2584 u18 18),Z6757,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4996 u100 100),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1820,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1820,Z1820⟩,⟨Z2726,Z6863,Z2726,Z2726⟩,⟨Z3783,(R Z7748 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R Z5739 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),Z7096,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4514,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1426 76),Z5278,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2365 62),(R Z6043 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R Z7300 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z667,(R Z4914 u84 84),Z667,Z667⟩,⟨(R u1 Z1675 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R Z6786 u80 80),Z2642,Z2642⟩,⟨Z3614,Z7598,Z3614,Z3614⟩⟩,⟨⟨Z961,Z5036,Z961,Z961⟩,⟨Z1894,Z5618,Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6897,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,Z7797,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R Z5089 u84 84),Z1054,Z1054⟩,⟨Z1969,(R Z5656 u100 100),Z1969,Z1969⟩,⟨(R (R Z2876 u103 103) u127 127),Z6960,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z293,Z4359,Z293,Z293⟩,⟨Z1223,(R (R Z5221 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2234,Z5777,Z2234,Z2234⟩,⟨Z3116,Z7148,Z3116,Z3116⟩⟩,⟨⟨Z493,(R Z4608 u117 117),Z493,Z493⟩,⟨(R u62 Z1504 62),Z5418,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6720,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3445,Z7368,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4954 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5539,Z1743,Z1743⟩,⟨Z2670,Z6822,Z2670,Z2670⟩,⟨Z3668,Z7658,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),(R (R Z5128 u84 84) u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2083,(R (R Z5689 u100 100) u117 117),Z2083,Z2083⟩,⟨(R u104 Z2920 104),(R Z6992 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4423 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5240,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R (R Z5816 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3202 126),(R Z7194 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4676,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1582,(R Z5445 u100 100),Z1582,Z1582⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R (R Z7446 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R Z5576 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2686,(R Z6846 u28 28),Z2686,Z2686⟩,⟨Z3754,Z7728,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R (R (R Z5707 u63 63) u100 100) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2955 121),Z7049,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4471 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R u109 Z2330 109),Z5860,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1639,Z5470,Z1639,Z1639⟩,⟨(R u82 Z2596 82),Z6762,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3534,Z7577,Z3534,Z3534⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨Z2740,Z6868,Z2740,Z2740⟩,⟨Z3805,(R Z7753 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨Z2196,(R Z5743 u117 117),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7105,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4544,Z440,Z440⟩,⟨(R u90 Z1433 90),Z5293,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6075,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3384,Z7321,Z3384,Z3384⟩⟩,⟨⟨Z683,Z4922,Z683,Z683⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,(R Z6791 u80 80),Z2647,Z2647⟩,⟨Z3618,Z7604,Z3618,Z3618⟩⟩,⟨⟨(R Z968 u84 84),(R Z5043 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z6915,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3860,Z7813,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7828,(R u1 Z12 1)⟩,⟨Z989,(R (R (R Z5053 u63 63) u117 117) u127 127),Z989,Z989⟩,⟨(R Z1950 u40 40),(R Z5639 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨Z263,(R (R Z4252 u63 63) u127 127),Z263,Z263⟩,⟨Z1194,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1194,Z1194⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R u121 Z3059 121),Z7120,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4564,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1469,Z5300,Z1469,Z1469⟩,⟨(R u126 Z2390 126),(R Z6453 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7326,Z3412,Z3412⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4927,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5518,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6809,Z2659,Z2659⟩,⟨Z3644,Z7614,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),(R Z5104 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5663 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6965,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4368 u63 63) u127 127),Z298,Z298⟩,⟨Z1232,Z5226,Z1232,Z1232⟩,⟨Z2241,(R Z5784 u117 117),Z2241,Z2241⟩,⟨(R Z3121 u122 122),Z7155,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4620 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1520 62),(R (R Z5430 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6727,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3454,(R Z7417 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4960,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5548,Z1757,Z1757⟩,⟨Z2675,Z6831,Z2675,Z2675⟩,⟨Z3677,(R Z7690 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4136 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1115 82),(R (R Z5136 u84 84) u100 100),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2119 121),(R Z5695 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2926,Z7006,Z2926,Z2926⟩⟩,⟨⟨Z334,Z4431,Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),(R Z5847 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3303 126),Z7220,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4692 u63 63) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1602 u127 127),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2560,Z6748,Z2560,Z2560⟩,⟨Z3515,(R Z7461 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4987 u117 117),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1790,(R Z5588 u100 100),Z1790,Z1790⟩,⟨(R Z2713 u100 100),Z6853,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3762,(R Z7739 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4182 u84 84),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R (R Z5716 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z7064,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4496 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5267 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R u109 Z2345 109) u125 125),Z5866,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z4729 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5480 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,⟨Z3575,(R Z7589 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z926,Z5010,Z926,Z926⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨(R u62 Z2774 62),Z6878,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3825,(R Z7768 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7851,(R u1 Z16 1)⟩,⟨Z1032,(R Z5062 u84 84),Z1032,Z1032⟩,⟨(R u104 Z1954 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2832,(R (R Z6936 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1199,(R Z5210 u100 100),Z1199,Z1199⟩,⟨Z2223,Z5759,Z2223,Z2223⟩,⟨(R Z3092 u64 64),(R Z7129 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4580,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1484,(R (R Z5306 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2401,(R Z6539 u28 28),Z2401,Z2401⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨Z1714,(R Z5530 u100 100),Z1714,Z1714⟩,⟨Z2663,Z6814,Z2663,Z2663⟩,⟨Z3651,Z7630,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R Z5116 u84 84),Z1080,Z1080⟩,⟨(R u104 Z2072 104),(R Z5670 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2910 104),Z6976,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4408 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5232,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2245,(R (R Z5788 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u62 Z3181 62),Z7167,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z535,Z4663,Z535,Z535⟩,⟨Z1558,Z5434,Z1558,Z1558⟩,⟨(R u104 Z2491 104),Z6731,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3470,(R Z7427 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4969,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z5566,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2679,Z6837,Z2679,Z2679⟩,⟨Z3712,(R Z7695 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4152 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R (R Z5144 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5700 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2940 57),Z7016,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4459,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,(R (R Z5254 u100 100) u117 117),Z1361,Z1361⟩,⟨Z2280,(R (R Z5852 u63 63) u127 127),Z2280,Z2280⟩,⟨(R Z3315 u127 127),(R Z7238 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z605,Z4704,Z605,Z605⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨Z2572,(R Z6754 u28 28),Z2572,Z2572⟩,⟨Z3524,(R Z7472 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),(R Z4991 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5594 u100 100) u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6859,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3778,(R Z7745 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5178 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),Z5736,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1421 90),Z5274,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2360 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R Z7295 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z4908 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R (R Z6783 u28 28) u80 80),Z2632,Z2632⟩,⟨Z3596,(R Z7594 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z942,(R Z5017 u117 117),Z942,Z942⟩,⟨Z1871,(R Z5613 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z6892,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3830,Z7781,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5069 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u104 Z1963 104),(R (R Z5651 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6943 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z290,Z4348,Z290,Z290⟩,⟨Z1207,Z5216,Z1207,Z1207⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨Z3103,Z7138,Z3103,Z3103⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4588 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5310,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6715,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3430,(R Z7360 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5536,Z1729,Z1729⟩,⟨Z2667,Z6818,Z2667,Z2667⟩,⟨Z3663,(R Z7645 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,(R Z5125 u84 84),Z1100,Z1100⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5678 u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u104 Z2914 104),Z6985,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z5236,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R (R Z5810 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u62 Z3193 62),Z7175,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4671 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,(R (R Z5442 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7442 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u12 12),Z4977,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5571 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2683,(R Z6842 u28 28),Z2683,Z2683⟩,⟨Z3727,Z7710,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z2147,Z2147⟩,⟨(R u57 Z2946 57),Z7034,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4467 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5258,Z1372,Z1372⟩,⟨(R Z2289 u100 100),(R Z5857 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3324,(R Z7250 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z625 u45 45),(R Z4712 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5464,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2585 u18 18),Z6758,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3530,Z7569,Z3530,Z3530⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4998 u100 100) u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨Z2729,Z6865,Z2729,Z2729⟩,⟨Z3789,(R Z7750 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u122 122),Z5740,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R Z5281 u117 117),Z1427,Z1427⟩,⟨(R u62 Z2367 62),Z6049,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R Z7303 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z675,(R (R Z4917 u84 84) u117 117),Z675,Z675⟩,⟨(R u65 Z1689 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z6787 u80 80),Z2643,Z2643⟩,⟨Z3615,Z7599,Z3615,Z3615⟩⟩,⟨⟨(R Z964 u84 84),(R Z5038 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1902 109),(R Z5621 u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2790 62),Z6899,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z7799,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,(R Z5095 u84 84),Z1060,Z1060⟩,⟨Z1975,(R (R Z5659 u100 100) u117 117),Z1975,Z1975⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6961 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4360,Z294,Z294⟩,⟨Z1228,Z5222,Z1228,Z1228⟩,⟨Z2236,(R (R Z5778 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3117,Z7149,Z3117,Z3117⟩⟩,⟨⟨(R Z514 u12 12),Z4610,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1509 62),Z5420,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2454,(R Z6721 u28 28),Z2454,Z2454⟩,⟨Z3446,(R Z7412 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5541 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z3670,Z7672,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1108 82),(R (R Z5131 u84 84) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2086 57),(R Z5691 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2921 104),(R Z6994 u28 28),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4424 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),(R Z5839 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3207 126),(R Z7195 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4684,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1590,(R Z5447 u100 100),Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z6744,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R (R Z7450 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z825 1),Z4982,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R (R Z5580 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2693,(R Z6847 u28 28),Z2693,Z2693⟩,⟨Z3756,(R Z7733 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5158 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z5710,Z2161,Z2161⟩,⟨(R u121 Z2956 121),Z7051,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4475 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R u109 Z2334 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩,⟨⟨(R u109 Z635 109),Z4722,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1650,Z5471,Z1650,Z1650⟩,⟨(R u82 Z2599 82),(R Z6764 u80 80),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5002,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1828,(R Z5604 u117 117),Z1828,Z1828⟩,⟨Z2741,Z6870,Z2741,Z2741⟩,⟨Z3806,(R Z7757 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,(R (R Z5187 u84 84) u117 117),Z1184,Z1184⟩,⟨Z2198,(R (R Z5746 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7106,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4548,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5294 u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6095,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z685,Z4923,Z685,Z685⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6792 u80 80),Z2649,Z2649⟩,⟨Z3619,Z7605,Z3619,Z3619⟩⟩,⟨⟨Z969,Z5044,Z969,Z969⟩,⟨Z1933,Z5633,Z1933,Z1933⟩,⟨(R u126 Z2813 126),Z6919,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,Z7815,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7832,(R u1 Z13 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5055 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u104 Z1951 104),Z5640,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2826,Z6928,Z2826,Z2826⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1195,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1195,Z1195⟩,⟨Z2220,(R (R Z5752 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u121 Z3060 121),Z7121,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4566,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1470,Z5301,Z1470,Z1470⟩,⟨(R u126 Z2391 126),(R Z6493 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z7330,Z3413,Z3413⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4928,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1706,Z5519,Z1706,Z1706⟩,⟨Z2660,Z6810,Z2660,Z2660⟩,⟨Z3645,Z7616,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R Z5105 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5665 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2903 u40 40) u64 64),Z6969,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4372,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1233 u84 84),Z5228,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2242,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2242,Z2242⟩,⟨(R Z3123 u122 122),Z7156,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4650,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1553,(R Z5431 u100 100),Z1553,Z1553⟩,⟨(R u104 Z2482 104),Z6728,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3456,(R Z7421 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4965 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5549,Z1758,Z1758⟩,⟨Z2676,Z6832,Z2676,Z2676⟩,⟨Z3707,(R Z7691 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4140 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5696 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2937 57),Z7007,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4434,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5246 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2274,(R Z5848 u117 117),Z2274,Z2274⟩,⟨(R u126 Z3304 126),Z7225,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4696 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1603 u127 127),Z5454,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2561,(R Z6749 u80 80),Z2561,Z2561⟩,⟨Z3517,(R Z7465 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4988,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1791,(R Z5589 u100 100),Z1791,Z1791⟩,⟨(R Z2714 u84 84),Z6855,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3763,(R Z7740 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4184 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5175 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z5719,Z2173,Z2173⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7072 u28 28) u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4500 u100 100) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5867 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3355,Z7276,Z3355,Z3355⟩⟩,⟨⟨Z653,(R (R Z4731 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1658 u80 80) u94 94),Z5488,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2619,(R Z6780 u80 80),Z2619,Z2619⟩,⟨Z3579,(R Z7590 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z928,(R (R Z5011 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1839 u40 40),Z5610,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 Z2777 62),Z6879,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3827,Z7773,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,(R Z5064 u84 84),Z1038,Z1038⟩,⟨Z1957,(R Z5647 u117 117),Z1957,Z1957⟩,⟨Z2848,(R Z6937 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z284,Z4343,Z284,Z284⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨Z2224,(R (R Z5760 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7130 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1485,(R Z5307 u117 117),Z1485,Z1485⟩,⟨Z2406,(R Z6553 u28 28),Z2406,Z2406⟩,⟨Z3425,(R Z7343 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R Z4933 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1723,Z1723⟩,⟨Z2664,Z6815,Z2664,Z2664⟩,⟨Z3656,(R Z7633 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R Z5117 u84 84),Z1090,Z1090⟩,⟨(R u104 Z2076 104),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2911,Z6978,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z317 7),Z4411,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5233,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2247,(R Z5798 u117 117),Z2247,Z2247⟩,⟨(R u62 Z3182 62),Z7168,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z545,Z4666,Z545,Z545⟩,⟨Z1559,Z5436,Z1559,Z1559⟩,⟨(R u104 Z2497 104),(R Z6733 u80 80),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3471,(R Z7432 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z761,Z4972,Z761,Z761⟩,⟨(R Z1762 u100 100),(R Z5568 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,(R Z6839 u28 28),Z2680,Z2680⟩,⟨Z3713,(R Z7696 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2942 57),Z7018,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4460,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5255 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),Z5854,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,Z7241,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R Z4706 u63 63) u127 127),Z620,Z620⟩,⟨Z1614,Z5459,Z1614,Z1614⟩,⟨Z2581,Z6755,Z2581,Z2581⟩,⟨Z3525,(R Z7484 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z854 65),(R Z4992 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5595 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6860,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3780,(R Z7746 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z194,Z4200,Z194,Z194⟩,⟨(R u71 Z1171 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),(R (R Z5737 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,(R Z7080 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4511 u63 63) u100 100) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5275,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2362 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R (R Z7297 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R Z4909 u84 84) u100 100),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z6784 u80 80),Z2635,Z2635⟩,⟨Z3611,(R Z7595 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z943,Z5019,Z943,Z943⟩,⟨Z1874,Z5614,Z1874,Z1874⟩,⟨(R u62 Z2786 62),Z6893,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3833,Z7785,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R Z5071 u84 84),Z1049,Z1049⟩,⟨(R u104 Z1965 104),(R (R Z5652 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6944 u80 80),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z291,Z4352,Z291,Z291⟩,⟨Z1210,(R Z5218 u117 117),Z1210,Z1210⟩,⟨Z2232,(R (R Z5773 u63 63) u127 127),Z2232,Z2232⟩,⟨Z3105,Z7143,Z3105,Z3105⟩⟩,⟨⟨(R u90 Z483 90),Z4594,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5311 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2428 109),(R Z6716 u80 80),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3441,Z7363,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4952,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨Z2668,(R Z6819 u28 28),Z2668,Z2668⟩,⟨Z3665,(R Z7646 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u18 18),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u104 Z2916 104),Z6989,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4420 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z5812 u117 117),Z2254,Z2254⟩,⟨(R (R u62 Z3194 62) u64 64),Z7179,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4672 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1580,(R Z5443 u100 100),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R (R Z7444 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z783 u12 12),(R Z4979 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R Z5573 u117 117),Z1767,Z1767⟩,⟨Z2684,(R Z6844 u28 28),Z2684,Z2684⟩,⟨Z3729,Z7714,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5154 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5705 u100 100),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z7045,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4468 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1378,Z5259,Z1378,Z1378⟩,⟨(R u109 Z2322 109),(R Z5858 u117 117),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z7253 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u109 Z629 109),(R Z4716 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5466,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2586 u18 18),Z6760,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3531,Z7571,Z3531,Z3531⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4999 u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨Z2731,Z6866,Z2731,Z2731⟩,⟨Z3801,(R Z7751 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4206 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z5184 u84 84),Z1177,Z1177⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7099,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4530,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1430 76),Z5282,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2368 62),Z6057,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,(R Z7305 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4919 u84 84),Z676,Z676⟩,⟨(R u65 Z1692 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z6789 u80 80),Z2645,Z2645⟩,⟨Z3616,Z7601,Z3616,Z3616⟩⟩,⟨⟨(R Z966 u84 84),Z5040,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5622,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 Z2792 62),Z6909,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z5096 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5660 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6962,Z2878,Z2878⟩⟩,⟨⟨Z295,Z4362,Z295,Z295⟩,⟨(R Z1229 u84 84),(R Z5223 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,(R Z5779 u117 117),Z2237,Z2237⟩,⟨(R Z3118 u122 122),Z7150,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4612,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1510 62),Z5421,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,Z6723,Z2461,Z2461⟩,⟨Z3447,(R (R Z7413 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5544,Z1746,Z1746⟩,⟨Z2672,Z6826,Z2672,Z2672⟩,⟨Z3671,Z7676,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4119 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1109 82),(R (R Z5132 u84 84) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2112 121),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2922,(R Z6997 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z328 71),Z4425,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5242,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2267 u12 12),Z5840,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7200 u80 80),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4686,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1591,(R Z5448 u100 100),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,(R (R Z7451 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z827 1),Z4984,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1787,Z1787⟩,⟨Z2694,Z6848,Z2694,Z2694⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5161 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,Z5711,Z2162,Z2162⟩,⟨(R u121 Z2957 121),Z7056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4478 u100 100),Z387,Z387⟩,⟨Z1386,(R Z5264 u117 117),Z1386,Z1386⟩,⟨(R u109 Z2336 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3341,Z7265,Z3341,Z3341⟩⟩,⟨⟨(R u109 Z641 109),Z4724,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5472 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u82 Z2602 82),(R Z6769 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3550,Z7580,Z3550,Z3550⟩⟩,⟨⟨Z917,Z5005,Z917,Z917⟩,⟨Z1832,Z5605,Z1832,Z1832⟩,⟨Z2744,Z6871,Z2744,Z2744⟩,⟨Z3808,(R Z7763 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4244,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R Z5188 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2207,(R Z5747 u117 117),Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z7107,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4551 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),Z5295,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6245,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3386,Z7323,Z3386,Z3386⟩⟩,⟨⟨Z687,Z4924,Z687,Z687⟩,⟨(R u65 Z1700 65),Z5514,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6806,Z2651,Z2651⟩,⟨Z3620,Z7609,Z3620,Z3620⟩⟩,⟨⟨Z976,(R (R Z5046 u63 63) u127 127),Z976,Z976⟩,⟨Z1934,(R Z5634 u117 117),Z1934,Z1934⟩,⟨(R u126 Z2815 126),Z6920,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,Z7817,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)
