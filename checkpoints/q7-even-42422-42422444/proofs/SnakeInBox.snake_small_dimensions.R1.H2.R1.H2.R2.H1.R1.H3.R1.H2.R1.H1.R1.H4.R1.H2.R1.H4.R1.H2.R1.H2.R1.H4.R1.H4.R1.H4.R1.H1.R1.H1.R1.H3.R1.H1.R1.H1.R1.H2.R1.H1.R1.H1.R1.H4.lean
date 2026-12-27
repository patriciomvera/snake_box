import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25386 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301640203) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 981901273039814740) (lf 10805829789) (lf 10805829789)) (node (lf 106115691323553) (lf 891794095449096212) (lf 106115691323553) (lf 106115691323553)) (lf 131407143297191)) (node (node (lf 1155085) (lf 7822239236948668891180) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 126458870415456) (lf 11879620745) (lf 11879620745)) (node (lf 5436399625) (lf 7453232291282698944544) (lf 5436399625) (lf 5436399625)) (lf 16175194289)) (node (node (lf 14161191059) (lf 8043735278220454035508) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 720650712538939400) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 8781559997477323096102) (lf 62127843434573) (lf 62127843434573)) (lf 3293461)) (node (node (lf 32437673615379) (lf 116560715481146) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361651826838) (lf 828747003226963980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 118759604682840) (lf 122610245001371) (lf 122610245001371)) (lf 1116978478823964700))) (node (node (node (lf 1597575) (lf 8486276978811053899804) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 7453277321781414592534) (lf 13624729795) (lf 13624729795)) (lf 1925227)) (node (node (lf 7527046286980976582794) (lf 8265096202707324796972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 8855491124144743727206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 909815091028377632) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 7453250292487068925960) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 891806190077001770) (lf 6107586627) (lf 6107586627)) (lf 3326241)) (node (node (lf 1286173) (lf 112163071557696) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 7453250294686092181516) (lf 1581241) (lf 1581241)) (node (lf 1008928926708908190) (lf 972881980096708670) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 12080021511))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 14630469718) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 7010483408616565243930) (lf 125908377247941) (lf 125908377247941)) (lf 1974445)) (node (node (lf 1695883) (lf 9150593961442522431532) (lf 1695883) (lf 1695883)) (node (lf 26391299309580) (lf 630578719991365640) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679437) (lf 8191210142822503530532) (lf 1679437) (lf 1679437)) (lf 16712122552)) (node (node (lf 10256777031044682629126) (lf 8265060179407863906358) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 7305793433487435923464) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112082825364) (lf 8191264192615101841456) (lf 117112082825364) (lf 117112082825364)) (lf 3326251)) (node (node (lf 86321998758028) (lf 8265096220299510841420) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816283967642) (lf 7969903243938975268876) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101313184) (lf 999907975907491910) (lf 15101313184) (lf 15101313184)) (lf 1035940073810214988))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 16107044950) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630151012419) (lf 909828290133966874) (lf 56630151012419) (lf 56630151012419)) (lf 131407411994831)) (node (node (lf 5436088337) (lf 8264961099116549947444) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7453160220494521352200) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 909828290939273254) (lf 5436465223) (lf 5436465223)) (lf 3227913)) (node (node (lf 12416360585) (lf 8634085132875273601078) (lf 12416360585) (lf 12416360585)) (node (lf 65425170161687) (lf 8781559980984648679432) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510288981) (lf 107764488405060) (lf 6510288981) (lf 6510288981)) (lf 3260747)) (node (node (lf 14966595743) (lf 8855446073854818779212) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 7010483405318030360596) (lf 105015911309487) (lf 105015911309487)) (lf 15772442787) (lf 1138774)))) (node (node (node (node (lf 548875) (lf 1117019160754192486) (lf 548875) (lf 548875)) (node (lf 10805813393) (lf 1080980466318360660) (lf 10805813393) (lf 10805813393)) (node (lf 869299194036617376) (lf 8191264177221939052564) (lf 869299194036617376) (lf 869299194036617376)) (lf 1108012517094375590)) (node (node (lf 80999653353768227677749252) (lf 8633895976193365557292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 131956428636256) (lf 101166882275492) (lf 101166882275492)) (node (lf 5973352517) (lf 882806692772347936) (lf 5973352517) (lf 5973352517)) (lf 974899)) (node (node (lf 12013756563) (lf 9150539922645040398388) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 7231862342004387381256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223437) (lf 7453277332776530870314) (lf 6510223437) (lf 6510223437)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 9150593969139103825978) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 8781343810401557757964) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 882809985938522174) (lf 120410617757850) (lf 120410617757850)) (lf 918828887084204043))) (node (node (node (lf 1335443) (lf 8486313007608072929308) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 125358553464916) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 999900282413105174) (lf 15235375299) (lf 15235375299)) (lf 60480320978986)) (node (node (lf 385041) (lf 116559775957036) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291179273090748661770) (lf 8781559994178788212768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647)) (node (node (lf 12147990677) (lf 125356405981236) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 882806691161735176) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 909820590197129258) (lf 14698569923) (lf 14698569923)) (lf 3309861)) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 909828289194442764) (lf 1531963) (lf 1531963)) (node (lf 122610177917086) (lf 891820485338775620) (lf 122610177917086) (lf 122610177917086)) (lf 100064886964278))) (node (node (node (lf 10000375941) (lf 1116978477548617756) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1117015860944044118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 7453223280784909303834) (lf 954875284410613892) (lf 954875284410613892)) (lf 1080992568731861164)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 6124985639985762959368) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 909817290051633188) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 10805764245) (lf 8265096208204882935862) (lf 10805764245) (lf 10805764245)) (node (lf 29140413874196) (lf 8191237149027105013768) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106488855) (lf 96764003221552) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 999876089399083020) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 111057654382666) (lf 6913040483) (lf 6913040483)) (lf 1008922871206674443))) (node (node (node (lf 1188959098322862084) (lf 9150666010240467468316) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 125358956118106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 7231979445490303877146) (lf 127007486173379) (lf 127007486173379)) (lf 1080995317913600174)) (node (node (lf 11879456909) (lf 100067638165556) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 675614717875765256) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 101166210678822) (lf 6375989323) (lf 6375989323)) (lf 3195149)) (node (node (lf 14563942537) (lf 125356540198966) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091763) (lf 8191327221019652587528) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 999907981276201030) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 12819095703) (lf 8855464088253328293964) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327646) (lf 7453232284685629177876) (lf 864796144299327646) (lf 864796144299327646)) (lf 57181383442468) (lf 1026943867054456843)))) (node (node (node (node (lf 1106053) (lf 1080992560946429963) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 8486484175180238897236) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 5903651740395191353366) (lf 5033730115) (lf 5033730115)) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 8412580083304722071596) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882259080) (lf 9150621013826612281444) (lf 101166882259080) (lf 101166882259080)) (node (lf 5973254153) (lf 7231979448788838760480) (lf 5973254153) (lf 5973254153)) (lf 64877763379250)) (node (node (lf 46732801122323) (lf 1080962874132316212) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460911) (lf 828753600028393480) (lf 12953460911) (lf 12953460911)) (node (lf 6510223377) (lf 101166479114282) (lf 6510223377) (lf 6510223377)) (lf 3195163)) (node (node (lf 120407060603027) (lf 8855473085556978401338) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 7453205258689818394636) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 7453376422963449479230) (lf 53332690034767) (lf 53332690034767)) (lf 1053936877918584843))) (node (node (node (lf 872488965) (lf 819740899860201500) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 128657088397396) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 891795196571336726) (lf 55531042021443) (lf 55531042021443)) (lf 15772246187)) (node (node (lf 81605370723245044590002182) (lf 1080958476085805100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 136355146301546) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 765702101975515172) (lf 129206375243971) (lf 129206375243971)) (lf 16577781943)) (node (node (lf 14295670933) (lf 9150666023434607001652) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 999900281473581064) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 101166881570864) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 17594132365324) (lf 119859653066816) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293658) (lf 7453340366678639755276) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332689952801) (lf 8191327254005001420868) (lf 53332689952801) (lf 53332689952801)) (lf 1035927979182309430))) (node (node (node (lf 13221666949) (lf 9150593952646429409308) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1117018059967332438) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 7231889373497756303386) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129856929839)) (node (node (lf 1140957193) (lf 9150638997438796218412) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 8191020976244990836744) (lf 11611185293) (lf 11611185293)) (node (lf 43985633050636) (lf 90166933454884) (lf 43985633050636) (lf 43985633050636)) (lf 3227907)) (node (node (lf 10805764233) (lf 9150539923744552026166) (lf 10805764233) (lf 10805764233)) (node (lf 101167217918100) (lf 7969885227341442498568) (lf 101167217918100) (lf 101167217918100)) (node (lf 4353854988144777773126) (lf 909831590682116158) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3211591)) (node (node (lf 4228112411) (lf 1117004865827684428) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 7453160227091591118868) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181459523) (lf 999917870841004112) (lf 7181459523) (lf 7181459523)) (lf 14227767307))) (node (node (node (lf 106507) (lf 7527082324569524437036) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663250566) (lf 891797393983979546) (lf 126457663250566) (lf 126457663250566)) (lf 62129856913489)) (node (node (lf 792721505079361672) (lf 918833285802065972) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040468655) (lf 7010456377123196321800) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 7453367402570055188518) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 972865490509791368) (lf 128655075131446) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841239) (lf 6272559594774731063308) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 999910180299456586) (lf 136354476007636) (lf 136354476007636)) (lf 3342703)) (node (node (lf 35736342749213) (lf 9150621000632472748108) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 891813891221798932) (lf 1581121) (lf 1581121)) (lf 125909249589412) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 16107266160) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 119860995244116) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 7453223278585886048278) (lf 13356277955) (lf 13356277955)) (lf 66528037642341)) (node (node (lf 112711552966797) (lf 9150503889449974857772) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 128658162139236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047094281) (lf 8191237162221244547104) (lf 7047094281) (lf 7047094281)) (lf 1859795)) (node (node (lf 10182981046450943836164) (lf 9150566944242804670516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 7453232278088559411208) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 7969849217236121141290) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 136351925076026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184565) (lf 7453232280287582666764) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909938767) (lf 909831585313407038) (lf 52232909938767) (lf 52232909938767)) (lf 11543863340))) (node (node (node (lf 1409392645) (lf 8633995046589074866204) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1008926169741606998) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 82470352060438) (lf 55531042086981) (lf 55531042086981)) (lf 1925325)) (node (node (lf 1433745) (lf 9150566939844758159404) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 6272523563778688778248) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 101166076264484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121139304)) (node (node (lf 117110136283269) (lf 7822284278442500816950) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 7453340364479616499720) (lf 12282388627) (lf 12282388627)) (node (lf 48384216432660) (lf 7453376415266868084784) (lf 48384216432660) (lf 48384216432660)) (lf 3195179)) (node (node (lf 88521223348365) (lf 128655746220096) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 7453376395475658784780) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622835744) (lf 972886377069412422) (lf 53332622835744) (lf 53332622835744)) (lf 12483387450))) (node (node (node (lf 188423) (lf 9150611967044938924060) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 15435874390) (lf 15369412773) (lf 15369412773)) (node (lf 5839118407) (lf 828759098794573850) (lf 5839118407) (lf 5839118407)) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 6272568599774962565128) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 7453277330577507614758) (lf 13758931085) (lf 13758931085)) (lf 3318163)) (node (node (lf 14563860617) (lf 1053942375477067830) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 909801896888844296) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 909834889216999492) (lf 66526426882133) (lf 66526426882133)) (lf 3342663)) (node (node (lf 6375858207) (lf 119860458373196) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 7010456383720266088468) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772475619) (lf 999917871512141912) (lf 15772475619) (lf 15772475619)) (lf 123154631229526))) (node (node (node (lf 1155211) (lf 8633886968994110799916) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 8855464099248444571744) (lf 11208532105) (lf 11208532105)) (node (lf 7047012421) (lf 909811794104107034) (lf 7047012421) (lf 7047012421)) (lf 62129789796432)) (node (node (lf 5570256915) (lf 8633995059783214399540) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 8191047997842755108872) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 909818389563260966) (lf 14966972615) (lf 14966972615)) (lf 3293455)) (node (node (lf 972878685320413320) (lf 9150449853951027707962) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7010591510958326464662) (lf 5682272791614206427148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083914) (lf 122058139484240) (lf 51683154083914) (lf 51683154083914)) (lf 123154362793995)) (node (node (lf 53330676293649) (lf 128656551526476) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738289045536) (lf 7231979442191768993812) (lf 35738289045536) (lf 35738289045536)) (lf 57731273252903) (lf 1080989262411497483))))) (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 1008922871206690900) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115624272048) (lf 891794097059708948) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720846534)) (node (node (lf 42334217707533) (lf 819749695953223724) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416491657) (lf 9150639026026098540640) (lf 12416491657) (lf 12416491657)) (node (lf 7047159879) (lf 828755800662294560) (lf 7047159879) (lf 7047159879)) (lf 16175186096)) (node (node (lf 10403111059) (lf 8265096207105371308084) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 8191075019440519381000) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223439) (lf 999890383050244134) (lf 6510223439) (lf 6510223439)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 1008908577555529786) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 7010456379322219577356) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244874) (lf 122058139566174) (lf 122060489244874) (lf 122060489244874)) (lf 10470121500))) (node (node (node (lf 1204363) (lf 8633850931400998748188) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 8634103163766457532500) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 909828289865531414) (lf 14161600707) (lf 14161600707)) (lf 61030076604459)) (node (node (lf 7527046286980775231620) (lf 8412670155297269645356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 9150639029324633423974) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 7969903254934091546656) (lf 58829979639883) (lf 58829979639883)) (lf 8121147479)) (node (node (lf 117108525670547) (lf 8486529193584326639668) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8191120055436793167880) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 909820588586516522) (lf 14698586323) (lf 14698586323)) (lf 3178789)) (node (node (lf 18143888236565) (lf 8043735284817523802176) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 765688907835981836) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373598) (lf 1071961172301643838) (lf 123160269373598) (lf 123160269373598)) (lf 12080021515))) (node (node (node (lf 10000343173) (lf 1026906483659030556) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 1026943867054456918) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 7453205266386399789082) (lf 117111747289221) (lf 117111747289221)) (lf 1876173)) (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (node (lf 24741830492172) (lf 8190984947447971807240) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388921925) (lf 7453367401470543560740) (lf 44535388921925) (lf 44535388921925)) (lf 136905708208312)) (node (node (lf 12282159251) (lf 8412634131997808754742) (lf 12282159251) (lf 12282159251)) (node (lf 29140413874196) (lf 7453367386077380771848) (lf 29140413874196) (lf 29140413874196)) (node (lf 118761551593620) (lf 909823888732012592) (lf 118761551593620) (lf 118761551593620)) (lf 3178801)) (node (node (lf 87971467526284) (lf 8634031101774372962380) (lf 87971467526284) (lf 87971467526284)) (node (lf 855786745484361882) (lf 909804097522712588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958062240) (lf 1071965570348154950) (lf 123709958062240) (lf 123709958062240)) (lf 1053954470104891403))) (node (node (node (lf 1368199) (lf 8855491083462813499420) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 16643981398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 101165405175834) (lf 56630687883331) (lf 56630687883331)) (lf 131407411994799)) (node (node (lf 5436219409) (lf 8412535051706494795828) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 675614716265152520) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 101166210482214) (lf 6376005711) (lf 6376005711)) (lf 3260681)) (node (node (lf 14563844233) (lf 9150593966940080570422) (lf 14563844233) (lf 14563844233)) (node (lf 65424633159703) (lf 972852292208951304) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 909835988728627270) (lf 66526963769429) (lf 66526963769429)) (lf 3178833)) (node (node (lf 10671579287) (lf 9150593979034708475980) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 7453205263087864905748) (lf 105015911309471) (lf 105015911309471)) (lf 1876069) (lf 1008926172627337306)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 1117009263874195540) (lf 12953329821) (lf 12953329821)) (node (lf 106115221553312) (lf 909808495569223700) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720617126)) (node (node (lf 81000833945388945089052676) (lf 8855256905078282829868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 136354475212896) (lf 96768164659336) (lf 96768164659336)) (node (lf 7047094341) (lf 909828290536620064) (lf 7047094341) (lf 7047094341)) (lf 811091)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 7453223270889304653832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7583965261) (lf 909828291207708714) (lf 7583965261) (lf 7583965261)) (lf 3293463)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 6272613637970259607564) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 7969876249829001691198) (lf 999919527894007962) (lf 999919527894007962)) (lf 954857684640038923))) (node (node (node (lf 1597587) (lf 8633886960198017777692) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 9150621005030519259220) (lf 6644129827) (lf 6644129827)) (node (lf 8338874188302428700867) (lf 7305766419586253045782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 60480320782378)) (node (node (lf 253963) (lf 1008900880974135340) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 87967910199328) (lf 113813212455107) (lf 113813212455107)) (lf 7986667575)) (node (node (lf 14295474325) (lf 126455917625396) (lf 14295474325) (lf 14295474325)) (node (lf 3691405331) (lf 891813890416492552) (lf 3691405331) (lf 3691405331)) (node (lf 14698569875) (lf 8781559999676346351658) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 17594132414484) (lf 1008911876090413120) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576050203) (lf 101164465651724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 909834883848290372) (lf 1843297) (lf 1843297)) (lf 981884783653765174))) (node (node (node (lf 11074117765) (lf 10469687324) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 15033172054) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 828753601236353050) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999)) (node (node (lf 1695903) (lf 8855473077860397006892) (lf 1695903) (lf 1695903)) (node (lf 11611234445) (lf 7305577260705321746440) (lf 11611234445) (lf 11611234445)) (node (lf 43985633099844) (lf 8191264186018032074788) (lf 43985633099844) (lf 43985633099844)) (lf 3187075)) (node (node (lf 10134659209) (lf 8412670160794827784246) (lf 10134659209) (lf 10134659209)) (node (lf 3557064724) (lf 882780300735184904) (lf 3557064724) (lf 3557064724)) (node (lf 47834326425623) (lf 972874283515314224) (lf 47834326425623) (lf 47834326425623)) (lf 3211583)) (node (node (lf 4228128799) (lf 1008918473160179788) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 76972793921548) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 8191327257303536304202) (lf 7181475939) (lf 7181475939)) (lf 1008922874092453972))) (node (node (node (lf 1122437) (lf 131951865233436) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 8855473103149164445786) (lf 15503515811) (lf 15503515811)) (node (lf 113263053914246) (lf 7453340374375221149722) (lf 113263053914246) (lf 113263053914246)) (lf 1080995317645164718)) (node (node (lf 10805715081) (lf 7527136372163099492404) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 6125012661583527231496) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1071957877524906022) (lf 7449731147) (lf 7449731147)) (lf 3244301)) (node (node (lf 14564139169) (lf 8855473083357955145782) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091751) (lf 972852293282758664) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 108864000032838) (lf 15101272277) (lf 15101272277)) (lf 3211631)) (node (node (lf 14966579351) (lf 9150611993433217990732) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299262110) (lf 7453250299084138692628) (lf 864796144299262110) (lf 864796144299262110)) (lf 55531914428452) (lf 1026943869671735392)))) (node (node (node (node (lf 1138821) (lf 1117021359777448042) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 8634058127770183745620) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 828747003898052630) (lf 5033746499) (lf 5033746499)) (lf 7047274597)) (node (node (lf 112710479126669) (lf 9150449846254446313516) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 7046995977) (lf 7453340377673756033056) (lf 7046995977) (lf 7046995977)) (lf 2023651)) (node (node (lf 29139004465157) (lf 1116991671688151092) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686383) (lf 7010510420318724866056) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298487312) (lf 7231979454286396899370) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244315)) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 7453223273088327909388) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034719) (lf 891817185193279550) (lf 53332690034719) (lf 53332690034719)) (lf 1080958476085461003))) (node (node (node (lf 1409359877) (lf 8412535038512355262492) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 9150666041026793046100) (lf 15235063971) (lf 15235063971)) (node (lf 5704884293) (lf 909809593470238742) (lf 5704884293) (lf 5704884293)) (lf 1071985919098699946)) (node (node (lf 1187979) (lf 1116987273641639980) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 8191120070829955956772) (lf 120410416439491) (lf 120410416439491)) (lf 136356019617974)) (node (node (lf 99516339626117) (lf 131953475846196) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 101164197412872) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547396) (lf 1071957878195994672) (lf 48384216547396) (lf 48384216547396)) (lf 3309863)) (node (node (lf 88521223397525) (lf 123158187999296) (lf 88521223397525) (lf 88521223397525)) (node (lf 32438948806682) (lf 855760900383555596) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287299617) (lf 972885278631592004) (lf 53332287299617) (lf 53332287299617)) (lf 1080963975187660854))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 15301640278) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 7305676349792728727578) (lf 1630279) (lf 1630279)) (lf 62129856897103)) (node (node (lf 2214731789) (lf 128654404042796) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 666607518621007880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 828755801064947750) (lf 13758980293) (lf 13758980293)) (lf 3252619)) (node (node (lf 12416458903) (lf 116560447045686) (lf 12416458903) (lf 12416458903)) (node (lf 828761849185206420) (lf 8191246156226359771144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 104465953325118) (lf 1777753) (lf 1777753)) (lf 3227975)) (node (node (lf 6375596059) (lf 13690912844) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935505438) (lf 6125012668180596998164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 118754235842640) (lf 15504023779) (lf 15504023779)) (lf 14228217940))) (node (node (node (lf 221195) (lf 8043591158634331406380) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 131956025983066) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 909811792493494298) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856913457)) (node (node (lf 1543675923) (lf 8043699249423435006004) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 7231817306008113594376) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 882796791798988838) (lf 13893198023) (lf 13893198023)) (lf 3211535)) (node (node (lf 972878685320429716) (lf 9150666024534118629430) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642742935) (lf 828743704692031500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 111063023288394) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 53330676293663) (lf 126457528238156) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 909828289731313684) (lf 35738356162593) (lf 35738356162593)) (lf 1892455) (lf 15033491552)))) (node (node (node (node (lf 1138823) (lf 16643981319) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 8634085149367948017748) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 828753600967917590) (lf 13624713411) (lf 13624713411)) (lf 7584161893)) (node (node (lf 6346382602072256233604) (lf 112161729380396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 9150666049822886068324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047159817) (lf 7453376406470775062560) (lf 7047159817) (lf 7047159817)) (lf 1859763)) (node (node (lf 10537312403) (lf 119858847760436) (lf 10537312403) (lf 10537312403)) (node (lf 16174817457) (lf 747672310303211528) (lf 16174817457) (lf 16174817457)) (node (lf 5704933443) (lf 855777394668585002) (lf 5704933443) (lf 5704933443)) (lf 3211553)) (node (node (lf 8043618172539944263818) (lf 7822338327135587500096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515701) (lf 828755799320117260) (lf 1515701) (lf 1515701)) (node (lf 123710025195727) (lf 972881979022901310) (lf 123710025195727) (lf 123710025195727)) (lf 1026919680147488820))) (node (node (node (lf 2483134469) (lf 9150503880653881835548) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 1026940568519524438) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021381) (lf 6125039693076896153626) (lf 55531042021381) (lf 55531042021381)) (lf 1925293)) (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 828739306377019400) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 7231979450987862016036) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121139288)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 855758701360300040) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 891809488611885104) (lf 119311307415701) (lf 119311307415701)) (lf 3244331)) (node (node (lf 720662262378037388) (lf 9150666030031676768320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454634) (lf 891789697402585100) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332220182560) (lf 108858631127110) (lf 53332220182560) (lf 53332220182560)) (lf 1026926274868150283))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 1117021358502264918) (lf 15369281669) (lf 15369281669)) (node (lf 6912860231) (lf 7453277323980437848090) (lf 6912860231) (lf 6912860231)) (lf 132507192090855)) (node (node (lf 3288473609) (lf 7527091336166825705524) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 7010438362724686807048) (lf 4228259887) (lf 4228259887)) (node (lf 112713499443340) (lf 855785095410728998) (lf 112713499443340) (lf 112713499443340)) (lf 3350935)) (node (node (lf 10805747849) (lf 1080963973643943990) (lf 10805747849) (lf 10805747849)) (node (lf 34638307680279) (lf 7969903241739952013320) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288983) (lf 107764488208452) (lf 6510288983) (lf 6510288983)) (lf 3162443)) (node (node (lf 10805829787) (lf 8412724216084984234060) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 7453178241490100633620) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 1071975465952804952) (lf 15504007363) (lf 15504007363)) (lf 126452897726550))) (node (node (node (lf 1269899) (lf 9150395803058917769260) (lf 1269899) (lf 1269899)) (node (lf 11879637129) (lf 9150612004428334268512) (lf 11879637129) (lf 11879637129)) (node (lf 4765294601) (lf 6272631663363885400096) (lf 4765294601) (lf 4765294601)) (lf 62129789796400)) (node (node (lf 10134659219) (lf 9150503893848021368884) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7969903258232626429990) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 1269787) (lf 7822338323837052616762) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 7453160222693544607756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51683154083866) (lf 12348883024) (lf 51683154083866) (lf 51683154083866)) (lf 954848892238331932)) (node (node (lf 10625612834976808796176) (lf 9150666036628746534988) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362469408) (lf 7453340371076686266388) (lf 4362469408) (lf 4362469408)) (lf 61029808136231) (lf 1117018060974129252))))) (node (node (node (node (node (lf 286725) (lf 1053968765970890854) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 1026937269984608340) (lf 12953329823) (lf 12953329823)) (node (lf 106115624272032) (lf 909808493958610964) (lf 106115624272032) (lf 106115624272032)) (lf 1108016365720846502)) (node (node (lf 42333143932933) (lf 8043600165833586163756) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589961) (lf 128657893703776) (lf 12416589961) (lf 12416589961)) (node (lf 5973270537) (lf 7453250305681208459296) (lf 5973270537) (lf 5973270537)) (lf 974947)) (node (node (lf 12013723795) (lf 8634031088580233429044) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 720650714149552136) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965263) (lf 91266445082662) (lf 7583965263) (lf 7583965263)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 1026922976333447226) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 7305604284502109274124) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244826) (lf 130854232637544) (lf 122060489244826) (lf 122060489244826)) (lf 819749699509993516))) (node (node (node (lf 1335435) (lf 9150359765465805717532) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 8855464092651374805076) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 101165136740374) (lf 15235342531) (lf 15235342531)) (lf 58830516477995)) (node (node (lf 139275) (lf 8634031084182186917932) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 8191264183819008819232) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447)) (node (node (lf 117110136283283) (lf 8634103146174271488052) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 7305703361494888349704) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 7969903260431649685546) (lf 14295916739) (lf 14295916739)) (lf 3195173)) (node (node (lf 18143888236557) (lf 8412670166292385923136) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 7453277316283856453644) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 891820483728162884) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 954863185889493046))) (node (node (node (lf 11074084997) (lf 1053928081825906716) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1053965465221333078) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 6272631660065350516762) (lf 125908377182341) (lf 125908377182341)) (lf 1876141)) (node (node (lf 1433735) (lf 8634103141776224976940) (lf 1433735) (lf 1433735)) (node (lf 26391299260428) (lf 630578721601978376) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535388921869) (lf 7453376408669798318116) (lf 44535388921869) (lf 44535388921869)) (lf 136905708208312)) (node (node (lf 12282224791) (lf 9150503894947532996662) (lf 12282224791) (lf 12282224791)) (node (lf 3557179428) (lf 882780299124572168) (lf 3557179428) (lf 3557179428)) (node (lf 52232775721031) (lf 8781560002974881234992) (lf 52232775721031) (lf 52232775721031)) (lf 3211569)) (node (node (lf 1302559) (lf 8855392030659290234956) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8781559983183671934988) (lf 1564735) (lf 1564735)) (node (lf 15101264032) (lf 972888576092667978) (lf 15101264032) (lf 15101264032)) (lf 13690830859))) (node (node (node (lf 1630343) (lf 9150638988642703196188) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 123159932829786) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 972878684917268506) (lf 56630687948871) (lf 56630687948871)) (lf 1080995317913796814)) (node (node (lf 9731940489) (lf 8633895980591412068404) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 7969669054559328321544) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 972878685722574886) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 14564139157) (lf 123157516910646) (lf 14564139157) (lf 14564139157)) (node (lf 531458844581576726) (lf 999873890375827464) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8120901717) (lf 108863999836230) (lf 8120901717) (lf 8120901717)) (lf 3244369)) (node (node (lf 12819095707) (lf 123158993305676) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 7453223277486374420500) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 57731139018789) (lf 1117012563684425818)))) (node (node (node (node (lf 548899) (lf 15435874315) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 14227783764) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 8781559987581718446100) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694)) (node (node (lf 81000834017446539126980612) (lf 9150404810258172526636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 8634112179761805312100) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436383241) (lf 101165807829024) (lf 5436383241) (lf 5436383241)) (lf 811059)) (node (node (lf 1220629) (lf 981883680853770292) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 8191093033839028895752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 101166478917674) (lf 62128917192781) (lf 62128917192781)) (lf 3326231)) (node (node (lf 120407194837147) (lf 9150611983537613340730) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 828750301761896460) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 8191237178713918963774) (lf 1826911) (lf 1826911)) (lf 94567328825388))) (node (node (node (lf 1597603) (lf 9150395794262824747036) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7453340372176197894166) (lf 1613893) (lf 1613893)) (lf 58830449360938)) (node (node (lf 385055) (lf 1026915279752052780) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 9150666053121420951658) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 7453232293481722200100) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791)) (node (node (lf 12147925125) (lf 9150639001836842729524) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 909828288926007304) (lf 12282405043) (lf 12282405043)) (node (lf 981901281160872082) (lf 972870983906623530) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211559)) (node (node (lf 17594132414476) (lf 1026926274868330560) (lf 17594132414476) (lf 17594132414476)) (node (lf 32439015923739) (lf 972878683977744396) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 972885277557784644) (lf 53332690018385) (lf 53332690018385)) (lf 1008906381149601846))) (node (node (node (lf 13221601413) (lf 8412724189696705167388) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 1053967664244621398) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276495052932) (lf 7453232287984164061210) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856929895)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7453151213295266594824) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099788) (lf 909817291662245924) (lf 43985633099788) (lf 43985633099788)) (lf 3195139)) (node (node (lf 12416376981) (lf 8634031089679745056822) (lf 12416376981) (lf 12416376981)) (node (lf 99517816152213) (lf 7453376393276635529224) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8781623053369664536624) (lf 52232641372183) (lf 52232641372183)) (lf 3277119)) (node (node (lf 6375612447) (lf 1026932871938097228) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 972854492306014220) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 972888577166475338) (lf 7181492323) (lf 7181492323)) (lf 1026937269984591883))) (node (node (node (lf 1187977) (lf 136349911810076) (lf 1187977) (lf 1187977)) (node (lf 15503581351) (lf 126458467762266) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177349128326) (lf 8191210137324945391642) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1076488969238724782)) (node (node (lf 11879456905) (lf 9150449850652492824628) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 6272586614173472079880) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 7231979452087373643814) (lf 6375989319) (lf 6375989319)) (lf 3260685)) (node (node (lf 14564139145) (lf 126456051843126) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 999873891047030792) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 111063023091786) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 14966841503) (lf 125358016593996) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 7453277320681902964756) (lf 864796144030826654) (lf 864796144030826654)) (lf 57181383196708) (lf 1053965467436007520)))) (node (node (node (node (lf 1204357) (lf 15704612970) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8855419056655101018196) (lf 12953329809) (lf 12953329809)) (node (lf 6644392003) (lf 7453178242589612261398) (lf 6644392003) (lf 6644392003)) (lf 7584161895)) (node (node (lf 95118293049477) (lf 105564659515436) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 8855491123045232099428) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047159889) (lf 8191210140623480274976) (lf 7047159889) (lf 7047159889)) (lf 2023635)) (node (node (lf 46732801187861) (lf 12080300084) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 7231871349203642138632) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7453340383171314171946) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 120409073868947) (lf 9150639005135377612858) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 738667310071709708) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001999) (lf 891817186803892286) (lf 53332690001999) (lf 53332690001999)) (lf 1116987274916986924))) (node (node (node (lf 2483101701) (lf 9150404801462079504412) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 8191264178321450680342) (lf 6778626117) (lf 6778626117)) (lf 1974507)) (node (node (lf 1187975) (lf 11543429164) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 5534653800828964536328) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 7453277329477995986980) (lf 129206509461699) (lf 129206509461699)) (lf 2039929)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 7231979435594699227144) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547348) (lf 7305766433879904206896) (lf 48384216547348) (lf 48384216547348)) (lf 3326247)) (node (node (lf 88521223397517) (lf 125357211287616) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 8191210129628363997196) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332622901328) (lf 1071964470836527172) (lf 53332622901328) (lf 53332622901328)) (lf 12214951990))) (node (node (node (lf 1105927) (lf 8486529180390187106332) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 1053968763756265558) (lf 15369347237) (lf 15369347237)) (node (lf 5839052867) (lf 7453250302382673575962) (lf 5839052867) (lf 5839052867)) (lf 110620845065368920025317422)) (node (node (lf 3288473613) (lf 9150666019036560490540) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 5682272789415183171592) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7453250308979743342630) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 14563942551) (lf 1008906378532274230) (lf 14563942551) (lf 14563942551)) (node (lf 99517749035156) (lf 891787499989942280) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 104465953521726) (lf 53332287348821) (lf 53332287348821)) (lf 3260743)) (node (node (lf 4228112407) (lf 8634058123372137234508) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 6272586620770541846548) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 1071975465952673872) (lf 15369789635) (lf 15369789635)) (lf 119856096297046))) (node (node (node (lf 352267) (lf 8264952087519248678956) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 136354072559706) (lf 11879637157) (lf 11879637157)) (node (lf 5436399685) (lf 7969903251635556663322) (lf 5436399685) (lf 5436399685)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 8265060178308352278580) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 7305604282303086018568) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7453376409769309945894) (lf 14966972619) (lf 14966972619)) (lf 3244303)) (node (node (lf 972878684649324680) (lf 131953610063926) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 135802505322663) (lf 7010429357724455305228) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 1071967774337515594) (lf 52232909905947) (lf 52232909905947)) (lf 3187075)) (node (node (lf 35736342732817) (lf 8855491109851092566092) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362584112) (lf 101165002522644) (lf 4362584112) (lf 4362584112)) (lf 61029942616135) (lf 15033524320)))) (node (node (node (node (lf 1204359) (lf 16644137080) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 8855446078252865290324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 7453232285785140805654) (lf 14161584323) (lf 14161584323)) (lf 8121032805)) (node (node (lf 7526974222789667537028) (lf 954857684774584364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 131956697071716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 468422745127436356) (lf 891800692518862880) (lf 468422745127436356) (lf 468422745127436356)) (lf 1728691)) (node (node (lf 12147925139) (lf 8634085131775761973300) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 8781397851398063046664) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 8781505956480817807402) (lf 6107619411) (lf 6107619411)) (lf 3244321)) (node (node (lf 8043618171440365453450) (lf 8412634137495366893632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 7231889365801174908940) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 104460584615998) (lf 123710025195679) (lf 123710025195679)) (lf 1080962875676033076))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1053962166686400598) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 6272613645666841002010) (lf 117111747289283) (lf 117111747289283)) (lf 1974501)) (node (node (lf 1302667) (lf 8412724198492798189612) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 7305541231908302716936) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 7453340379872779288612) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121024600)) (node (node (lf 1237015) (lf 7822338321638029361206) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8191210127429340741640) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708356) (lf 909823887121399856) (lf 118761551708356) (lf 118761551708356)) (lf 3260715)) (node (node (lf 87971467575444) (lf 136352327729216) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454618) (lf 891789699013197836) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025179297) (lf 8191327255104513048646) (lf 123710025179297) (lf 123710025179297)) (lf 12886040640))) (node (node (node (lf 581639) (lf 8634112140179386712092) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 15704342614) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 882806692369694746) (lf 6912925767) (lf 6912925767)) (lf 132507192058063)) (node (node (lf 5435957257) (lf 7822239241346715402292) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 7231799291609604079624) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 882806693175001126) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 12416458901) (lf 12214517814) (lf 12416458901) (lf 12416458901)) (node (lf 30239992635415) (lf 8191264170624869285896) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 972885284000301124) (lf 66526963769431) (lf 66526963769431)) (lf 3195211)) (node (node (lf 10805829783) (lf 8486511192379956658252) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 6272613642368306118676) (lf 106115691372719) (lf 106115691372719)) (lf 15504007331) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 98967589650476) (lf 1400971) (lf 1400971)) (node (lf 12416508041) (lf 125359358771296) (lf 12416508041) (lf 12416508041)) (node (lf 5973352519) (lf 7453223284083444187168) (lf 5973352519) (lf 5973352519)) (lf 62129789599792)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 7305631303900850290696) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8191264187117543702566) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 32437673631771) (lf 8412670162993851039802) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 6125012663782550487052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033282596890) (lf 130854232637520) (lf 50033282596890) (lf 50033282596890)) (lf 85771235803164)) (node (node (lf 10625756950164884652048) (lf 131955086458956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389105) (lf 8191210134026410508308) (lf 106115691389105) (lf 106115691389105)) (lf 131407143526599) (lf 1117018061242564708))))) (node (node (node (node (node (lf 286731) (lf 1080990363466727526) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 1053958868151484500) (lf 15100813471) (lf 15100813471)) (node (lf 106115624206496) (lf 7969903248337021779988) (lf 106115624206496) (lf 106115624206496)) (lf 1071983720075411622)) (node (node (lf 42334217805837) (lf 8264961094718503436332) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 9150666047623862812768) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047012361) (lf 7453277327278972731424) (lf 7047012361) (lf 7047012361)) (lf 974931)) (node (node (lf 14161207443) (lf 8855392017465150701620) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 828752500516749320) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 7305703380186586021930) (lf 62128917192783) (lf 62128917192783)) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 12482953274) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416639157) (lf 7453178237092054122508) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 7305793463174249873470) (lf 122060489179290) (lf 122060489179290)) (lf 864785690750451723))) (node (node (node (lf 1597579) (lf 94568469331996) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 9150611997831264501844) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 972878684648833046) (lf 14161633475) (lf 14161633475)) (lf 60480320979018)) (node (node (lf 253969) (lf 9150539918246993887276) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 9150666050922397696102) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 909815092638990368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679)) (node (node (lf 10537312389) (lf 9150611980239078457396) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 7453277314084833198088) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 8191264189316566958122) (lf 14295916691) (lf 14295916691)) (lf 3227941)) (node (node (lf 15944730714125) (lf 8634031095177303195712) (lf 15944730714125) (lf 15944730714125)) (node (lf 2039993) (lf 882806691430170636) (lf 2039993) (lf 2039993)) (node (lf 123160269275294) (lf 7969885260326791331908) (lf 123160269275294) (lf 123160269275294)) (lf 100064618528822))) (node (node (node (lf 13221568645) (lf 1080949679992782876) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 1080987063388209238) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839618) (lf 828752501724708890) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1679533)) (node (node (lf 1695879) (lf 9150611975841031946284) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 5534689829625983565832) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 891802891542118436) (lf 42336231399437) (lf 42336231399437)) (lf 16711876792)) (node (node (lf 819742003734659206) (lf 112162400469046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179412) (lf 7969876220142187741192) (lf 3557179412) (lf 3557179412)) (node (lf 52232775720983) (lf 972874282441506864) (lf 52232775720983) (lf 52232775720983)) (lf 3244337)) (node (node (lf 2214846491) (lf 9150539935839179931724) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 972854491232206860) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 999910174259544138) (lf 1859683) (lf 1859683)) (lf 116557561380948))) (node (node (node (lf 1122313) (lf 128653330300956) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 8855464095949909688410) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 999900282681540634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913796782)) (node (node (lf 10805715085) (lf 8855256909476329340980) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8191029983444245594120) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 999900283486847014) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 12416458889) (lf 9150611981338590085174) (lf 12416458889) (lf 12416458889)) (node (lf 531454995955236886) (lf 74773770665992) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 8120967257) (lf 972886383511928902) (lf 8120967257) (lf 8120967257)) (lf 3342673)) (node (node (lf 14966579355) (lf 8634103159368411021388) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327662) (lf 828753600833699860) (lf 864796144299327662) (lf 864796144299327662)) (lf 57181383442500) (lf 14630871130)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436177510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8265123246295321624660) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 81370840432660) (lf 4765294659) (lf 4765294659)) (lf 62129454243941)) (node (node (lf 81000834017453136398098442) (lf 100067101294636) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275464) (lf 8855473108646722584676) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047159877) (lf 972878685319921696) (lf 7047159877) (lf 7047159877)) (lf 679987)) (node (node (lf 29139004465171) (lf 1008905279020646452) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 6272640657369000624136) (lf 11879702701) (lf 11879702701)) (node (lf 7584096337) (lf 972878685991010346) (lf 7584096337) (lf 7584096337)) (lf 3162395)) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515703) (lf 7010483400919983849484) (lf 1515703) (lf 1515703)) (node (lf 53332690034775) (lf 882809987549134910) (lf 53332690034775) (lf 53332690034775)) (lf 1035922481624170540))) (node (node (node (lf 7158066364012550996100) (lf 98966515908636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 9150639019429028773972) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 891795194960723990) (lf 46734412128323) (lf 46734412128323)) (lf 16040943787)) (node (node (lf 647215) (lf 1053936877918928940) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 131957099724906) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 7453250307880231714852) (lf 120410282221763) (lf 120410282221763)) (lf 16712130743)) (node (node (lf 14295408773) (lf 128654940913716) (lf 14295408773) (lf 14295408773)) (node (lf 12550840499) (lf 101164197216264) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 909828291610361904) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 15944663597068) (lf 12885606464) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293674) (lf 7231979437793722482700) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690018337) (lf 107759119499332) (lf 53332690018337) (lf 53332690018337)) (lf 1026920779927552054))) (node (node (node (lf 11074183301) (lf 8634085118581622439964) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1080989262411497558) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 828755800259641370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856929871)) (node (node (lf 7600842271574581133446) (lf 8855491092258906521644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686285) (lf 666607517010395144) (lf 11879686285) (lf 11879686285)) (node (lf 42336164282380) (lf 972867685371740196) (lf 42336164282380) (lf 42336164282380)) (lf 3219847)) (node (node (lf 14563860629) (lf 8855392018564662329398) (lf 14563860629) (lf 14563860629)) (node (lf 101167217918116) (lf 891787498379329544) (lf 101167217918116) (lf 101167217918116)) (node (lf 65426780905495) (lf 891817192172601406) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 2080595991) (lf 1080976068271849548) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 5682272796012252938260) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024067) (lf 8781623067663315697738) (lf 6913024067) (lf 6913024067)) (lf 14227767303))) (node (node (node (lf 1138699) (lf 7084360466799689891884) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 9150639022727563657306) (lf 15503646887) (lf 15503646887)) (node (lf 126457193447558) (lf 7453367395972985421850) (lf 126457193447558) (lf 126457193447558)) (lf 1974385)) (node (node (lf 11879587985) (lf 105565196386356) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 828747002958528520) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 7453340380972290916390) (lf 7449731143) (lf 7449731143)) (lf 3293453)) (node (node (lf 828750302433935496) (lf 9150639002936354357302) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 6124985642184786214924) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 972888582535184458) (lf 16711950553) (lf 16711950553)) (lf 3309935)) (node (node (lf 1318945) (lf 8855473095452583051340) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 882806691967041556) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369543845) (lf 1117015861950873696)))) (node (node (node (node (lf 1335429) (lf 1117024658043895920) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 9150566961834990714964) (lf 15100813457) (lf 15100813457)) (node (lf 3615931174303144902723) (lf 7453205264187376533526) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 8121032807)) (node (node (lf 112710479093893) (lf 8633995055385167888428) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 9150639028225121796196) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973352457) (lf 7969876233336327274528) (lf 5973352457) (lf 5973352457)) (lf 2023603)) (node (node (lf 10182836931262867980292) (lf 8265123228703135580212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 7305658325498614562824) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 855777393057972266) (lf 5839167571) (lf 5839167571)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 9150666026733141884986) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 828753600296828940) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 909831583702794302) (lf 53332690001951) (lf 53332690001951)) (lf 11543085067))) (node (node (node (lf 4630585349) (lf 9150422815860589019164) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 6778691653) (lf 909809595080851478) (lf 6778691653) (lf 6778691653)) (lf 1925349)) (node (node (lf 1302673) (lf 8265123224305089069100) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 6124949611188743929864) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 909828290805055524) (lf 129207314768067) (lf 129207314768067)) (lf 66528373178456)) (node (node (lf 117110136348821) (lf 9150422830154240180278) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 7305766411889671651336) (lf 12282388643) (lf 12282388643)) (node (lf 46734747664404) (lf 7453340386469849055280) (lf 46734747664404) (lf 46734747664404)) (lf 3162411)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7453367388276404027404) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901280) (lf 8781560015069509140550) (lf 53332622901280) (lf 53332622901280)) (lf 1026922978950807610))) (node (node (node (lf 73735) (lf 8634103132980131954716) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 1080990361923141718) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 765696604417376282) (lf 6912794691) (lf 6912794691)) (lf 13503521126143398363182)) (node (node (lf 5435957261) (lf 131952938975276) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 6124994647185017716744) (lf 3288719403) (lf 3288719403)) (node (lf 13758980237) (lf 828759099599880230) (lf 13758980237) (lf 13758980237)) (lf 3293443)) (node (node (lf 12416376969) (lf 1026920777310191670) (lf 12416376969) (lf 12416376969)) (node (lf 101167217803412) (lf 8781541966586139164680) (lf 101167217803412) (lf 101167217803412)) (node (lf 5973401685) (lf 1071961177267748926) (lf 5973401685) (lf 5973401685)) (lf 3293511)) (node (node (lf 6375596055) (lf 9150566957436944203852) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 828747003763834900) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 130849266532432) (lf 15369789603) (lf 15369789603)) (lf 123154362794070))) (node (node (node (lf 614411) (lf 8412526040109193527340) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 8634103170363527299168) (lf 12416508069) (lf 12416508069)) (node (lf 5973270597) (lf 8191264180520473935898) (lf 5973270597) (lf 5973270597)) (lf 62129454063665)) (node (node (lf 1812127763) (lf 8412634130898297126964) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 7453178234893030866952) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 891803991053746214) (lf 16040714443) (lf 16040714443)) (lf 3260687)) (node (node (lf 972878685320429704) (lf 136351656640566) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802505322647) (lf 7453151215494289850380) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 118759604551760) (lf 52232909840411) (lf 52232909840411)) (lf 3219847)) (node (node (lf 53330676293661) (lf 9150639015030982262860) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584096) (lf 101165002719252) (lf 4362584096) (lf 4362584096)) (lf 61029942616103) (lf 1053967664244621323)))) (node (node (node (node (lf 1335431) (lf 6641602571436743295004) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 7453250300183650320406) (lf 15235326147) (lf 15235326147)) (lf 8121098345)) (node (node (lf 7527046280383705464964) (lf 8043735273822407524396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532266470469812234) (lf 136354743648356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 891800694129475616) (lf 1663051) (lf 1663051)) (lf 135255098540210)) (node (node (lf 14295408787) (lf 9150593965840568942644) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 7305676339897124077576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 7453367404769078444074) (lf 5839151171) (lf 5839151171)) (lf 3277089)) (node (node (lf 8043618172539877081226) (lf 9150503900445091135552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 7305676342096147333132) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 8191327250706466537534) (lf 123160269373646) (lf 123160269373646)) (lf 1116991672963498036))) (node (node (node (lf 2483200005) (lf 8634031075386093895708) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1117012562409111638) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 828750302701420570) (lf 125908377182403) (lf 125908377182403)) (lf 1974477)) (node (node (lf 1433739) (lf 8634085127377715462188) (lf 1433739) (lf 1433739)) (node (lf 26391299309604) (lf 7453115184498247565320) (lf 26391299309604) (lf 26391299309604)) (node (lf 8634058124478159274122) (lf 855774094523088932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712122584)) (node (node (lf 10256632915856606773254) (lf 918834385313693750) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 855758702970912776) (lf 1482805) (lf 1482805)) (node (lf 118761551708308) (lf 7969903263730184568880) (lf 118761551708308) (lf 118761551708308)) (lf 3309867)) (node (node (lf 87971467575436) (lf 954875276960628812) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155389082) (lf 909804095912099852) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101313240) (lf 972886378143219782) (lf 15101313240) (lf 15101313240)) (lf 1008918476045942860))) (node (node (node (lf 1122439) (lf 9150620974244193681436) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1117024657037197398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990211) (lf 891813891624452122) (lf 47834057990211) (lf 47834057990211)) (lf 132507192058031)) (node (node (lf 3288604689) (lf 8043600170231632674868) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 7305586267904576503816) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 891813892429758502) (lf 5436465227) (lf 5436465227)) (lf 3211529)) (node (node (lf 14563942549) (lf 119858981978166) (lf 14563942549) (lf 14563942549)) (node (lf 34638307581975) (lf 909801898499457032) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 999906881764573252) (lf 8120901719) (lf 8120901719)) (lf 3244363)) (node (node (lf 12819112095) (lf 8634085144969901506636) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 828750302298767380) (lf 106115691372703) (lf 106115691372703)) (lf 15772442819) (lf 136348770959446))) (node (node (node (lf 1663115) (lf 7527091331768779194412) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 8855473106447699329120) (lf 12416589989) (lf 12416589989)) (node (lf 7047094343) (lf 828753601639006240) (lf 7047094343) (lf 7047094343)) (lf 62129386946608)) (node (node (lf 12013707411) (lf 954862082821095476) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7453205256490795139080) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 909818391173873702) (lf 53331750412365) (lf 53331750412365)) (lf 3227925)) (node (node (lf 50031738724379) (lf 9150539925943575281722) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 6272586616372495335436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 999917876880851032) (lf 122610245066907) (lf 122610245066907)) (lf 1026906486276390940)) (node (node (lf 10625756967207516225552) (lf 136353133035596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 882786896194338836) (lf 106115691389089) (lf 106115691389089)) (lf 135805726941383) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p25386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5023a4c0db00ae0eac03a82db0e261c543b9876d0dc21cf476d470383a2036c02b83ab05b63b1c38187750dba015c03a87490ed21cfc76dceed05413abe1728eaf1e120d7c60a8c2115c2307c03981d107560894150873b0e721dcc3bb86e10e963b6c60b83d387e60f4a76dc0db02ba3a3c5e84eaf85ca3abc57b8c5b182a036c0ea8e5e9d5f0b9402d80731e2e07441728edb1a113aae7878eaf1e123aac66c8cd5163231345cc82db00ea0eac06d803105720a7439f87690dde02240d281a719023c4e0ae8be89d570d7c7558c149d5f3c3c7578f0f00e607447898cd919aa2c6460e8b9905b60eac02b82b9053a1cec3b987071d8d3c4e0e8807300b60b947898b271a1230845d283ab044a03dc068803105421cec39c87730eee1b4439786f3001e09a40588d39881a11842f984dd1a7211ce03284729e270b9402d80731e263c5e1d582251e2b0a8439d87730e5e394a789c2e503a23b6e76d8c1e9e2316640584f0f99de34dc6358d15167230b45d8805b05b201cc11280db039e0ae414d87390eee1bcc3a280b1061614146cb4eaf989a316c5c38c5500b60b9403882b91d5d3c3675f82a09e1716f40f0c1e10b4d3b6e76d8b209d7f3afc38a4eab80e6016c172835f18422b8460f8b7b01b60eac112803105423aac39d4f0999c23c1e1af8c229e0b1dd438742658ee61ddc393872f0e8a092c1328f038c1e0c2a75bc00f1d6e1cca780c0f3027d3bfe07e802e83bb07740674e9b9d360a8277ec05b04c91bde37b80b09da3016c7684efb8a3a37f277cc22104c53bde18880ce86270c4c0674ef586be394a779c05700d1099e13380b09de30b7c729475d8eee1d72777c07d05d6033a25dc07f097539de0588e7702813bb600280689dd70d7c72f4ee98542002c0c14ee78d561a42772ce930e753b8e02b81409dc30f1c0fd4edf856e0c2276ec6f10161395672a82649db7036c72f4ed380ae3b4a76cc5ab0b3d3b5e2aa81fc9dab05942e24ed3806a01a273fc0d905b2397a727c0571c9d0c361f9830c9cbf015c3a487690e66098c00580051cbd1d2602b86e50e1639fa133c74904cd1d363b6874c9da303dc0e7807507560d7c0c18ec71d9f39e43894e67801e02c473386cc9d9b1da439f47598e9e1d62765c6f3016139a61d580b11cd2060a764ce9503f53b1e07b813e9d8b14742c7857a9d870bbc1f5429980ea0a62760ce790e393afe3b6873c9d7b1cfc3b486ee9d7701e407482cd1d193ae610c85c48db71b6c3b34eb78ed21b5a75ac3fd07cd3ace73c873a9d631be40584e0d864a0d1a39bc7371c1a0c22757c2250e5b1cb47294ead871e0dea755c7730dc201a2754c1e507dd3a9e1d084029c9b039c7264ea5864a0ec2751c5190d213a8607288209d3f0c941a24e9d85363a6e0588e670e713a663ba87369d2f1dcc3974e958e3a3a4e3b986e09d1f016c7474e9181960fba73dc7391cf60c2a747c03300d11ba63bb86e89ca339441854e8d8096026a745c07500b60894741872d85361cb4744c7770e711d263a4872e9d0f084c2054e8580b63a0a42ac4350bd920a60e381a50162022c37887750dcd208603c804101351bee4108829048a215236dc0b10db61bea37ac6f501611d4e3b987529d0708941324991852e2642740c4130a9a119a73fc069000604fa73ec08906121ba473dc7770e8939e63b987069cef1c1c3a4c7730de91b6636c87489c9b01e40dc8e4c9ceb1dd438146cb80b21b2a727c0690162393c36e4e738eda1c52738c35907cd39be0e7813e9cdb1dd43954e6b8eee1c42734c7111ccf1ddc3794e658e3207f2731c3f109ba1b4e0fd80b11c9e1c620cdc07b03351b3e1f782ef08151b2e07b80b10de21bcc37a86cb0d9e1b4c38c87110e0e07f40c2858f02813986384876d0e61397e09f80691cbb1c0c3ba86dc9cb71c6c37ec7770df9396636c87329caf172c3134e558e6602c436c86f8833f01ec0cf4e53844a098a0cfc103033d394605887431c9f1dd43784e4d8092026a725c0b701720fba724c2591c210fa603d819e87cf0fa406483e69c8f159c722c61f0d6d0d0e086823f0685390e35086170d6d390617f83f49c7f157435d4e3d8a2e14d271dc32d06a138e61c986c4846308c40174e37825238ca71ac0cd0b4d38ce1978e31873e0d42716c2091c5938be0f78e2d825606f2715c1f707ed38a61cd8e27865e04c41a84e2584261712711c3bd077e0cec1564e21812608440df4e1f841e024c0df4e1d85ea0aaa179c2f30559386e2ab8e198a2e14ca70bc0150056112270ac3bd0782384e03e822f05ea0ab225fc07f09e6108425f4e11872a0d3a707ce0f16c611fc5a84e0f9c122d9c2418b4e9c1b1dd43a14e0b89f207ac2d04e09892a11f45aa446b80ca11aa703c76d0e113816197834e84670304063802e846308c4119869e9c070194279846a9c0313f406745a38d5a1b122cfc5a30196167a6ffc25d04a200ba6fec4a10af118be31782f7055d0df634e869503c607941be4dfb894215f26fcc101021606f26fbc6951beb0e4c6f9c56f0d85287608581989413282450e8559148d28262ae8563141137c635286ba9bdf1494293802e9bdb1aec6f5c689068937a619483c7075d379e11a82f304e537962c78de38a3a15e24d5c55f0ace26aa6f0c55f0ace25526efc305057d3776285850f13c5) (q (ReplayFast.packedGroup 6 0x69c1c0477381aa00ec15e87728eef068404d438181ea1c221bcc3790d2e0e023bac15d19c11b2e0e986ca8de70b5c379477380e239f23b8c05b1ca9099e02d82668edf034c414470985c21c223b6c4e91d011da60e48f008ecf0724771475b839239fa3a7c2df1d151d2e24b8e08830701cc0c1426380b6098a046c07101190a7e03a829e853701d414d418580e606120c4c073031102260388088895301dc254446780ba119a0c3c073030d09a602d8268828301640a0413f80b204fa253c077094d022e038808a811f01c404747478a1a132a150c07505411b463b986d08e4f1dcc39346ff8ee61bfa39fc7751db91b263ba86c88e731dd43ad47378e9e1dc2399c74f0ecd1ca63b4876e8e4b1da4394471f8eda1c7a366c7770d991b5e3bb8724801f1b5c00746d58daa003a368c6d1001d1b36366800e8d931b24007406981b2015c034472f80b63bc2395c0f700b239ba14ec1c705390bce03e82f28e2f01f470e40a380f2028a04fc079013d12e603f84b8897b01fc25e427380c609ca159c07d05650aae03e82aa855b01f415642af80fa0aba158c07d056118be03e862e828f01840a3409d80f2027204dc0790135028603c80a08e1f01ec50e419980f606620cbc07b032d067603d819c88df0194237447180ca11c2378c6ad0d7d1b862108e028457018c6f340b1845602c46778d370dc2324c6358d150de22ce42368bfb029a3542379c737053511b606f81c7044a01cc16c805b01ea068c0198e8f0dba1dd4364870f0e56003c236829c8de3055c6a846e182a63542236c1851d06394c2e78521075a1aa434840699d9201a2186c73b0ee61b843884309959a069c55f40b1845602c462d8cd91a1201cc0e883ab05ca0894150873f0ed21c5c6978153190e0a740a68bec853b01cc07a81a3030502c614e822b0162315466a8b2103a20c2464283f3061a2fac0a68d0a87a7177c017430d81b6068c7648e8e8613054c68540b1853a08ac184830d07a62bdc62180b117b6053463043d3844a01d416d806103a20eac23682a10e721ddc3a586f1029a0f4c64546f18756074416d83d317c50c3616d8b19189a320406d81d107560fcc3998be9029a3382058c3f30396036c02d807505b63a3c36e86e10eea1dcc378871d0e8e02c40ff830d0a0e31ca236c2db00ea08941d582a10e721ddc379873b0ee61cbc36881d100b603d438481a315fe036c01980b11d06003c26e85f3081a115c2368c9a8e67068c28081fa861301d416d829d04560c24112815302921ccc3b9873b05420eac63047338dc22cb45f9871181b63a3a184c22b02a6338214ec22b053a055c697429d84560a7418481571a15099602d873b04ca1ce2184c2db00ea08940a887110e662e1c62182b905361ce43bb874506111cce11282db02ae2ea464580d50572069439947498e9206940d18b768e932e440d38be28e870a0c5c9473380ea0eac150873f0ed21bbc384800301110c2616d83088e231c440ab8c608e23089403a82db07560a84388870901ea055c396c14b17e51c4607281a110420ad40ab87108e2b322c0d18bf28e231ce43bb874505b6322c184c0df07e60c22384c07503a20eac7868182853b3354626815119020fcc06f83ab05b60a7467047078b6233f2280c0750e3e1c6c3b687770e7a1c44774429d80ea0a0c6568223056e1cdc150422b84560a746778d371a2a35446358501192601cc38480df0e0d1c2615b828319791c1e11282d905361ce43bb87450616366433b8d968df332f41418d508a03059c6a8429d853a316c66c8d09184201cc1d582e5044a0a8439d83618ee61c1c381429d85b60d8414e870918aa307c5d0807303a20d7c2808caf0506342a280c0d500b6088415e803b04c61ccc39587690eea1be437787430162023418585011a451c2616d8075044a1c2460a8b7b07560a8439d87390ee61ddc393872f0e8a308c15c80d5044a016c1418c1900763a0c185824b0c1e30da384c35f044a01d402d82db0e122e1c15c872c8e130d7c112807500b60b6c1d58f14853b0b6c66a8c4d183a2e6403a81d1075603dc15c829d0e7e1da438b8183034a069c640815b17d10d861b0871518aa307c1af87030e121db439882db1a16016c1418ef9195d1c5616d8715182a0d7c112807500b6394c39787730e760a6c15b8c490506318238ac22500ea016c16d83ab05421cec39c87730eee1cbc3a2871501be3bd46118167182d1c5602d82db1ca63c241af81670506305c60c83f31dbd1c0e0e8805b06be3b1a1b0cc4d06c2038c67c4575850633821b0cc1d01ee01640e88cd5075601d407282db06c20684746873b0e721cfc3b987770ed21c1c3798717028202c40c4851d0b3215e21b0cc1d01ee01640e883ab00ea0b6c0c187130e2a1dcc3b687070e7a3b1c1508f0904460d6e1418cac845708ac59c8d9709323662115ceab1d5e336466a8b19189a307416d80750756015c06d81d101ee1c0c1b0835b0e9206240c185731bc632041f9822b19fa15d439c87770e363b640ff457581b6015c03a82db0542001467c806919fe1b8433b87730e8e0c32115c0f700ea15d476d82a104561a426f1c1a100ae01d416d80e71d1a1cec3b987071dda378c0a04eed81b6015c16d8eda9d1b01d403c82a1053a088c15a8e8d19593b6e39d87390ee61ddc38386f31e22) (ReplayFast.packedGroup 6 0x3846e74b5b89c62d6c0f68d4096b7137427280cf05fa3512033c0e500be01e4058806719aa3154691805b05b201cc0718b5b02ce05840b68c8517d634940e38dcf834616cc5e8c73f1cc92d6e2718b5b03da349a5adc4dd09ca033c17e8d2a80cf019c6268c73044a038c1418c79189219dc5e8406780ce055a2bac0df0aea39ea3bbc00f06b608940f7804100b6371c06f81c705ae01d414d8e891d962fcc0d180df05ae0a6c73d873d0e3e35b428381fc82af0d6c0588157017202dc07286f307420fb20abc0b106b6003c0ab804901be071c112805b05ae05840b28b5b0eee2d626e5c2fd0cd51dde03c8075180e16cc758873f1d9a1c6414d81fd056a1dda603c4dd09c613842728b5d169a2d840f680651cfd2f4615b8e7a82af071c11282d702ae039456681a301ea301c5e8415781be07bc112805b05ae01d40ab8acd034603d47298b0b0096302414d8dc7856a06f404d4c0d8b2a16440a08ecf030930260e3873d1d1239cc38f8ecb030a07f426e85730b2216ac5ae81ed0b412d7e18681fa82af01e406f81ef044a0b5c5af815702da302414d82a1056e0ea41418c191ce23982604c05f01be071c02d82d700ea1cf47448e730e3e3b2c0e38c09034603d40fe81850ae6164460681ed1b8e16cc6e54c0d8b56137406782fd181a13942d98dce981b16846e34c0989ba301427184e5181230340f68e7e97a302dc05c83ef0de70d641b68e6115c10c361f883e6801f0d6c112807501620f1400780db061a2f443794e8b9de600c45d44e55844a39b474c8e4b84c60a841ac83a907c92f46186800f01b60d6c11282d717a205745d482b9006239525e8c30d001e0d6c5e880db044a016c16b807502a605ac20782b916ee2dec5e080f500661c440e786dd0e7e39d473686c909ba0504742840d0a92328e2f984731771103e11282d705361cec749840e97a3089416b8ba917e60ae43888ee505350c36186800f17a2322c0b28ca3092e3282603c3a917c7060c75f82a097a30c340078e8118fa012c1ad822505ae02c45f180f50e2200cc36e86df1cda3a6437e826305360a841ac82b50e8a0ea40d08e4b01350c36007835b061a02c2372c41908e50c36372830d02be35bc24b8d6c861b1b94186804b1d02039c11282d717e603d438880330dba1b7c74c86fd05360a8415a809b03421d12372c30d00960ffc0ae815302d62f4472c86e5081d2f4674080e703be036c112805b05ae01d41318359081e1b7436f8e990dfa0a6c15082b50752026c1f281a105fa2f4407a80330e892f465e88c0d039e1cfc2728c04881f1c44603849718090c367408cb71d02039c06d822500b60b5c03a815d02a6379c1868be51832068415a80f50e2200cc0e7809b0dba1b2439f8019009a39b426e8cc31d0a103c2f9847319893a0606d82d7056e39726f3c22505ae0c3415b8be501ea1c4401986dd0dbe3a6437e8b4385421d1674f8116861b036c11282d71cba0a6c1868be4801f003c0718ca101c61d145ac4a1d9ae617dc61b8d748e8b038c0b38d6c801f0d6c112807501620f143a2800f0de72e4415c8de6801f089402d82d700ea1bcc55f82b90e9e0a6c2f9873b1d9a39e43778a1d02922b840e780f702823ac423284dd169a11cc2068419001e00f45a14a1d957e0c247408acc8de70f14379828317520ae411280751bcd1bce1e2822507ee01d450e86f305722e4a740c03901111d163a28e8115fe3a0e0b08c8a9d03056c0ae8b2c8e8b0d6c3a28e8115fd39ee16b8e7b05353a065f180f51d063a840d08e531d0231f2741c04101ca3a0463e8e530c8e068404e4e818506322a729c22505ae0adc3a78e5305352d7e03a83f10de60ad40de8ea08e8b0d6c0588e810e8a2cb23b1c2fd07d51d1656680f501ce077c02d82d700ea1d1415a82b71616012c04d809f0982054c0b5820d15c22d6c0e78b5f16b21d8c26e84e30b4e2d723b1c73f0dee1d8c70385130ab605025afcb590cee2d7a3a2c3ff03be089402d82d700ea1d3c14d873b1d123b3474b874504c60c2c1ac815315c2073c7588653186e2d82729c22505ae1cec39386ff1d9a016c03a803f04ca394a740c16702d235cc6b784951ad939863978e610e5539fe17e80ce8aeb15d46b94e53807e003c12581190b9e10c42f345758cee35b21adc57519020d6c7298b189cdf39bc3754e539ca63382737ce931de5394e7298be902ca39bc67d4e7d88321132737c49b19fd397611180351cab0a6c7728ef29ca7015c06f81c705ae01d40d180f500663bcc36e86df0dc63c1439f86fd0e3e061408c81fd0a3238762c8857886b715d41ad4e098076088c701c0891d7a0a6a1adcc8119c2071c0ab816102da30745f48cfb01ee068c1ad80df05ae0adc111803f05361cec39e86ff1cf21c7c08c8ed70281287603a82b704461bca2bac0b1143a2e6406a82b9078a380c656877517d2069c01c80890dd63a4c2ba8ef31631380e06a82b903de01d41118de787ee1bca20fc41f083a1a7a168c04b05a2136404f4de39de639743954a1d943a338261bc2fd07d9287650e8b1901b630dc7898cad0096039c0a98c1d1bc60684168809a9bc700cc07a81cf1de61b7436f8e750dfa04fc08b8d3786460d1261bc0db05ae00d415b822305361cec74487270e8a092c185861b19fd28760b38ce090530924393873a9043))) (q (ReplayFast.packedGroup 6 0x3a5c60281eb050a35c4604c4e31ad9301639782851e0d077604481a100ce0b7c112807500b61ddc59c8abf0756074403c82a10e763a2473c8ecb0e061374570806103b91dde03382df044a003c3bb8bb107560a8439d8e790e062fb60a88b7a8eef0b7c1128ea1056a0a6c39d8e7902a20a146a8870318451dd60e881cf185902260d0808900cd1c1e59c8aff0756068c1508acd0e7639e43818ae1029a2cb214fc1d1038e324a14ac1a11d42026c57f804903462b32044c2df044a016c00782f100ea022414f870716720a545b04707861e3a82044c00f177e0b3c044429f80ea2ec45e28295875607442728e9a81132d647508bbe80cf313466a806716320a7c5cc87070eee32043ba81c701a200c477986dd0dbe1b8c78286e90e3e02240fe82950306061c07c8cf90b6215e23bac00f19aa019c14f8b99189a1dd458c4be981a2302a3bac70701a211b4656827f19c11c1e0d281a719021dd45f4429f801e03a403c80671632313466a87771902036414f8bc119de0bbc3838035006e32b41688cf08e0f03640e3805700e601a477983f10dba1b8c7498e751e0a1c7c0fe8707183a03dc3b3872b030606142c78359075233f40f683e48e0f01840f480cf09ba1bd41718d0102ae1c1c67c4be580ae387439f4bc1964e1b747798003000a1c22593c3ab05c23c1474c8b2700160a8214fc0d901d206840d18ebb17d232b40248223006a026c77982b50dba397473a8e9905aa0b8414f8cef07520c541f581e9183a39c43954b7783be1004177875a964f0eac0e881828eef019c3bb4a1d86b20fb23bbcb1919c233fc24d816b19f51d6e1f5874f87da0cd41e047459cd61c6c0fd406780ce3382377c3db019d194e0f6815680cf0a14007c067001e34ba2d7c0fb028d15d60fe808b0dd21c6a007c067001e342a28fc41f0899103e01881a500d10a0e27e8dca82af0bf470040d589f211c2058c6ff0dd5023e2ec8608801f019c6308157044a0b6405882b905363b34377873d0e3e035403a805b00ce003c0e381a503fa3ac404784ff1ad902c60338c6100ce2ea403380b105062cb21b1c72f1d0a0d6450e435b9d2a07f2141cd6d093235ca132c41909f211aa058c26506b6000c007815700ce02c40b18283038e037c03a82d900b635bc1b182b51d4206842d78d71081e1cfc37a86f70e3239e473981fd028237940c24363844a01d416c805b053639ec3a78e890cde17cc76584dd0ca6372c6ba426580ce0d6c141835b00ce055c00782d904ca071c11280f717c60eb405880df00ea016c730836302c635bc2d78d71081e1bd43b88e790da205042e7851f0d21103e0f680e500be01e426e80cf05fa35d42728d6c86b70394033877684cb003c0ab806703423a8415a82648507052c6114265844a15d2033c06704ca336462d8d09174a01cc2078c87038e034c1418b2700620d6c5f6814d180a3082393c0d30dc61c7c1fa81fa85072e9466c82df18b6321c0d280d308da0a0c65a446d85763822207cd0918b62e940b38b2706b605745f6435b834e03d401880d1044a0b7c77986dd0dbe3a6437e829b05420aec3a2426580ce02c40ab82d906b6037c2078c55170e089415c829b0e763a4c69c80df18aa089416c8b8705720a6c1418c490076099463c440f8e4e11b45d08031034a071c06f83c500d23bcc36e86df1e0a1bf42078beb029a307c07b875b1bd2060a207c0f5081d11b616c822508da00c469e446d88da2ddc0b28bc109362f0a3a1c22500b63bcc36e8e751cda1cfc36487671d0a1374206846519451c9e06f874317422c840d282830e4e00ec657472785b20a0c6948caf04420af404486eb0dde1c9c74b86d904963c0c77e474381be07bc5f28d3f0e862afc5708039029a2b325f2c22501be07bc16c805b1a7e30243a1c16105b21d246a0874300720a0c5f24c0981ee01cc06f8abf05720694604829a9a830adc704803f16ed34fe11280df05b234f455f8743044a0b6415b829b04ca2f0a69ec0df034a0ae4701435b82ae0b64033835b18aa2e1c62182250572035414d873b1d26059c69ccaf7181700c4779435b82ae019c058800f17420d6c6424b5b8c8611321adc1671642035416c835b02a6307a1adc0311de61b741ff81df00e6016c0e78de30e7e0d6469184e5186e34aa0abcc4d06b63352033c06702ae2c9c5ad8d3c980b03dc16f822500b63bcc36e8e6d0e7e1b2469c8e8496b712646a14b438282381c36a415780ce055c5908d23093234a2207c29d022e0c941d7415780ce055c57b8c73093231e20abc40f01ce30145ad81571a7e302c5a14d25883211aa63ac4190891302e24c8c0a980b003c621440f96b6019c05883c5081e2bdc6398d4117b6059424b8c74881f103c5ad8157180a01240258d24980b301469fc1651a7e126424b8dcc9a7f372424d8dc4980b071c06f81ef044a016c5a18dc71a7d2d0e2368c04881f2d6c11282d700ce003c57b8c431d0205740a9816b18922f6c60a840f009600cc38880f3056a1b7436f809b1d321bf40d08b429a83089416b87110dba39b474c826305420ca41d84d3f85ae01d414d8e7b1d1214147654d259d02379c0d18be4981711b460545af8b5e151c0fe8ec102812d6e1ad8c4c80cf039402f80790162019c66c8c5b1a1234f402d82df00e62d6c0b3816102da321c5f68d3f038e) (q (ReplayFast.packedGroup 6 0xa7e32a83fd05de0b7c0ef8e5507ca09fc36e83591da6398460c418196ee0b7c0c086dd044a3a6414d82b505420ea4371871f1cda1cbc1ac829f19160d942908bf286cb03a4024809b03422d7a168c06103d2033a14fc1810dba39b4397835905be089474c82a107523ad214ac1fd01ee30320c0ced31de600dc0be80e9196e06041688daa830312646b6417d84fe333424c8cc88113000c033800f011231ac0be8295053e060436e429f98162e1a14ac0030112003c033817d170e0b7c112845b05360aec624827f18c105f6635817d0396310c0c086dd1da63bcc62480331d7606e45ed418185be08947368e990e5e0f44150417d98d605f46218c6105be08940c082950dba1b8c7368e990e3e1cbc77082a0852b3b4c13f8c48830303a416f81a11d76312472e82b501360134637849318f105f66308c6b05be3bac0a98c14827b2e4c0d28c7c8113000c03382df044a01d402d800f052a04f41d681d1053e02245d880311de61b7436f8e6d1d321ba437e8e85054205f40c0814901161b245fd85cf0232146c21784170bf23662044c1d1053e0b7c11280891c9a2fec01983651de50eb6007806700060a5416f822500ea016c1d6845b05420eac5d880311de61b7436f86e31cda1cfc37486fd0e3e3a142068bfb0292324c0d2808b03fa13fc6cb440d9e0a103222dc2df00ea016c39d8e891d263a5c7658ef31d0a137401b803108b617cc5db86e517710eb6007806700060a542308d5108c204f422f82df044a3b4c1b2c6dd1cda3a643978e8505421aa41d683648a430b7c112807500b603d401981a31de61b743718f050d921c7c0c281fd0a422f92230c2df044a01d402d83ab17820a840d0873b1d123aec7498e971d963b4c7798e8509ba00dc22d85f319861b94662440d81ea069c3648185011604642e784610a4210bc20b429585be08942068c2d07562f0415081a10e763a4c7698ef3183200c414a440d85be1dd472f835f1aa203dc206845f84fe32f2206c2df1cbe0d7c112807500b600d476986dd1cea39b439f86c902823a1426e840d08be17cc2398d90852b3aec5bd4089856a0b3472e8cbc8007019c0078003011203e2077c4e318e5022616f8225011202dc07680e901de2afc57f81a5038e0a545708b2d029a195456683a901ea2f8a14ac1c705de0b7c11280f717c60ea41f583fd1659022616f822501120a54280cae1165a11b60a68655159a0ea4150873d1ce60a740a98afe852b2cb416f8295157e0c3457f81a508da09fc585430d89de0574184429587fa03dc0e782ef05be089403a850115fe0a545f183a90de60f940f68b5d0d96138c5ac429587fa140403c81cf05be089403a805b052a0ad414d8e89061a3b2a280c1cf05de077c2808079061b301c5ac408981120c3416f82850da60694645430d850a054418646d388da0a0465b430d85be059c23684ef0e59059e0d3815b17e502260b38089061919560f482ef07fa0db41f2408982ce308402f81e905de01e406784dd05be02240e381d3194a055c27c8ca91942326c2fd8e850e6a1cdc32a8671194d022602f81e905de01e416f822500b602240d086d31d0606f2186cc21050a01e437c805f05de0b7c112807500b61c243bb8c170da61d2437a8eb10dee3a5c766871f0e5e0a840fd835907520c323a4c1ed0e911dde14280790df2017c17787768da70b7c03a805b019e137436985008eef0b7c112807500b603dc7308be319160d641d4877703da35c460486ca8eef033c73183e48da70fc43694709850a1be417782df044a01d402d81a1052a022415a81ed05361cec7448e791d961c243a4cc0918691c2607b8141191635c42a381a31ade058c5f946f9838e073c60b416782a2059a280c2df044a01d402d86f51d623a5c7668e4a82cf059c0d08bed09df077c20082ef05be08940e780f717c60ea41f283591cc1059e0ef82ef02ce308c16f822500b6073c5d4808980be01d403c8ea1019e0ad426e8e9c8007019c16f822500ea016c007808901da03a40778af716722bfc55f829f16b20eac0d2850117c60a8459381fd00063a243738ecb09fe022a044c00f011203e607c8af6830f016c3b4870b1cb21cba07cc28518c1022603382df044a01d402d800f011213bc14f86f90e922ce457f83ab0e12140415080f903fa1cf47448e731d9638740c3474985be11b41408285196d1cb61408c188df3020416f8225034a1d2457f8c9307560a8439d8e790e06052c60b44ef844a1c1c2778b3910423b443bb44ef85be11b427786f88e0f020416f82250e0e2ce418483ab05421cec73c870302922b82383cc1d09df0b7c11283ab05421cec74b8151050a3c24397408980ce0b7c112807500b6003c0448707053e1cb459c8abf15fe0eac76880790a020a8457081fd0e7a3a2403085ab1ce63b2c0c384dd0ae616445ae81eb1c16033c5a682f109de2d82396c067001e307411287091da203d45f682850e592fb61428c228e0f022403382250e0e2ce43848ed101ea1dde570814915991c1e04480670e0e2ec47688bec8e0f0224033800f050a1ddc0dc81dd9aa2089438480f517e50226007806705be089404481dd0e0e3014610c2851751301614f81a105be089403a805b1d420ad414d8e891d96301460ec2851aa1301602f807909ba033c11282df03423a8415a829b0e76) (ReplayFast.packedGroup 6 0x18b25e7c5230b112de65e9835f179e30440d48b7897a701e403d8c3b17a606a45be4b7f80f201f403d8b7f187a06a45ea4b8f865230725c1c07900f62dd65c18b7517c2069c5c74b839706310260fc281081530760bf83b09833082c2024c1780f201ec60ac20d037d303601180bd028d302e2b18df09813158c5ecc5190a692eb603c807b18ca2eb40d28c8e97072f640d48b8296eb068c0d28b74980f013404f43af852e0eba602c23904761a7a364c05b04421b222d9c12d06ad16b660285ad0b663262602cdb10b62325a5fdc0e90592027a5f9c1e5076e065a5f6c1df019d2fae27d847097cb0bac163822f05552f8e28c857a97b7172c2f54bc196be033c03d83c096ef0c141fa47418062131404547378e6e1d025b0c1cf01ee060a5afc07d05ea033a5a6c6cd0dbd2c9e02c8e769617073c0c18ecf02812bfe772829895ef089414c4acd80a600ba50ec22305760a62410c5db0d621a7a3bbc0bb017219a23bac1e30206051a3abc08709a10b3e167874981d2027a3a1c3d7066a0eea39ec09903851cee2b786c68e6b145c2aa85348e5f17242f4472d862a102a393c3a30d8d1c561cf870982520d42383c253069d1c0e098839706a11be607e81968de70bd41f646e58a2e155c29a46d380e201d4365c2450585195634685ea88a301dc03884ce888f111c00c84508c57013426a85ff883611222fec5230a7d178619783c08b9f148c2a04521865a0d4a28dc2a70781140630c86b889ff084c20244ef83261612271c31b081511b629a84618d0e1aea22fc5d70baa00ba22dc5230b0510be35186ba8423084410180ce882f15ac2df440f8aa61aea206c13706a90ff62a983d3825614fa1e8c30505810eb608a81ae8703156435d436384b20d3a1b0c64b0c550d061d0840a861b0c941d94309845e0ab2150c07700ea077214fc39506ad0a6e18a8402852b07dc0d641dd8b9618b20dcc5190af9066e17a83b71d51061e02d87570ea63964003c6f5000e3bf20c0c04d013905f65e285fb1771059e020809c82a7078c0818196829b02ec05c8dcb01f3176433440ef82120cbc0cb40a983aa0d7c09f40a7832e066c0858582811f19ac0478668811317841e940678bfa17fc34f4035884a108c34f400f80ea0b847344003800600d40078b2101ba348a007c00f011200d6001803501ba31cc0018035001e019c06e80d916ee3282033c003006a037406c8ca1000600d406e80a900ce08946cb83ab05421cec73c87031866054c6b64035801e03e40018067001e00d405380ef02ce2afc0698aff165a05341868ae082cf0a140ad817c81df029c0778b2d02ba2bfc0708b5881df0a1405481dd037203ba053c2250152029c0b38309157e034c57f84ef0a01059e142816702fb2ea40698c8a82cf0a140a88ba902ce13bc61140a783022b345bb817d165a02a40538b7715fe03d41128be307520ff42368ae11ce2061a0c0c0a903020a140eecc8b01c235b20c0c0ef034213bc1428151184503be0ef82850802089475082b505361cec74b8362806b00d403380030152003c0c080ef165906061428d51044a02a41d582a10e763a5c397814b1e0d03be0a680ee806b019c0078003015200d40ee8067044a003c00180a9006a0a1459c8381159903be1128b3915c20eac3818eb3054100d6077871501de2cb40d0870702a2089401a8ba91d420ad414d873b1aa20d8461140ef81de0a140becacd03462bfa077c153050a00d659c8ae106be3982001c067001e000c077817d1a160ff417783c518aa0bfc0c08beb029a307c0e780f7006a2e840188ef31bc61b741ac8f05052a060c1d4872707ca077c6424295834a0574642403597d6053460f80f7039e0ff417780e904fe01246578221006a3b4c6f186dd0dbe1b8c1ac835d1cea3c1436b871f02820a540c1818507520f940f681df1a4e32142c781fc852b068404d82b5068e09220c0c0331de61b7c37e86dd1e0a315407a827f195e060408b8341052a307c0a98655190a0ea414e429580663bcc36e8f0501ea0f140e783af0305060601983fd05de0a540d18c1f190a378c0ef8a1c82fb000c685800300ce03bc0078c551a2a05f45d080311de61b7c37e86e903a2016c03982e50dba1cfc7368eeb183e09fc65782211dfa10340c0417d9a2a05f462a429582a632140d18181829a2faa0bec0e900f20b940e88eeb183e0184039805b04fe32bc69482211da61b74736873f1dfa13742fb8d2b05e2033c0f58d2709c6348a09ec32d069d03be001800f164202261428d0a8007019c0078003011204f463082ef05be0ff413f8c491da603bc36e81c51ca903be17782df00ea016c76986dd0e7e395407781ed18ed04f609e81c7038a0bbc16f8225030205f45c880311de61b747368e990e5e0a841ac83a907dd05f60c0817d027a071417782df08020a520c0c13d16ee03a403c81d3038e0bbc37c8ca505a213e46508481193505f609e81c505de0b7c1fe8e550dba3b4c0be413d83020a7c09e436589c61cfa09ec13d078a0bfc5d48c8b07ea103a14fc181027a0bbc16f840103be0a5672a86dd1d1504f611282df08b60a841d482ef07fa195414f827f044a0b7c22d829b075a01d402d83650dba1b8c39f8e550e3e07b463e813d18320a5466543ad85be01d401a82bb16f62e4407b874286cb3b4c77980311725)))) (q (q (ReplayFast.packedGroup 6 0x2b7c0e480f302821c2c36c8e0700c62c5c05a80550022026c15a8503163e0c2c164850f0a0a2c943bc82d90ded140e070805f00ca018456f81c901e6050473c871d0e0a3a240318b170186007403a82df044a2c9c14c8503075207f40cb81a315e90c2e05a801101360ad4031806500be2c5c1648b2505b2037c18547ad83521eb23d9c0390f5b034c045471380ca017c389816b16a11c4e032805f0e962d3a006c05f00ca2d3c006874b16a1151e01c81a70231061e37f8712801b00342b5856f00be019459587ad00c6019402f8b1700c22b7c061802100222d5466a84490a8e185c30f8807071e0e8430587b3186e061a3d6c63f0f59205e0d485748f5b0084008844919a9151e032805f16aa205c30d86430ff502c601c80d30161003602f8065169e2cac0308adf001a2d440b58afd16a616c4031806500be2c5c0308adf16560314061838f07420fb43d6818786be2cda006c5470ab6157c3ed87ee801317e416c80df030e119c004800d0ee13356032805f19b233545a04cd999322d2c23a8b6699ab2d3c2458b54993311fc64c435b86b63bca653cca71b4933360b581c28db71b6c2894ccb852e37a2657c3a70ae1320602f8ccb190232bc5974c81999612046404ccb80be0194664cb2b195332a46b24cc383ee16ea64dcc9b1b4e126c6d44c9b8922326a65bc47b090e12146d94ca380ca017c651874b196e32d45a74cb7890612145b34ca39946330c65a4ca380ca017c7078b6a8453328c1148cb6998b09141a54cc3890e12046e94cbd85be3a1265bccad196b01946014cad8902121c2428dd2994708a4032805f1c1e2d54032805f1c1e2dac032805f1c1e11f45b34c9796a22d1c23c8b6a845308a46568ca3192e017c0b28b32992f017c23f8c96994732b46518228995b08a40328165195a3594657c4871af532b60328481195312646b54ca7893236a2652c021002211343218448994332845a84ca380ca017c0b28b2a9943369c64dc48d1b7131f634483469807300c24b84991b7d300e6dc849b1b7508a6032805f04522b2c6008499180508a663e8481090e303a113c229044e1a4263ec05f18fa2b3a64cc4791689325e0b28b2e8edf01cc3b7460b8c161a4c3034c9380663bca058c1a90161323e34786890aa12d4e02f806518ee2d4a2d2c5810b49322e1108770990f14642994c83848a17b2058c08b01620462640c06500be2cac23f8b3298fb019402f8ad308fe2b2a574c06500c2017c574847f15bd2c16032805f160a11fc57e4c7986461aa23edc7db16db31dc5b64c298d5e0e343604b6d80ca017c5b68dc109322d4a5b6c48108fe2db2405c3a70d8d03e630480f90c151f6e1d3880b18ee018403280631afe35a46148ce70a921b1435687db0bf2360a63bc0c70186169a405c3a70fa6030c06385a70aa631dc405845d0b6a1f5a63bc0651ad131ce35786c098df064c0de4c6b8646145c7734c6781e62c9a630c5d30c111dc616c877098b7210c2ae884c85cf08841738efc830b03d40d381848aff15fc1f441898aee06221eac2e907a9316602c81d71d6109a616f8268842308442e04c4f87161012626c17f0af5312635086b6988f14942254c438d5e38e2620c437187b172c2f34c3b8d0e14d261ac3871c7530ce21a861d0bcd30b62f486850d712d7e0ef8b5e982706fc0de8049013d2f5e3098bad8b92179a5b9c64d0b9a189a3f6ccd319c2188c67547eb821a0d223f3c38100f201f418a825305a51e1612983568f0715b4361438187021ee21d9c56f0e4d0e063c283810f322f843c183a1076605fc2b786c30fb21f9c14b88148fcf01f403d8c4e8fc701fc03c802700262d6c26d43b387420eca3ecc0c1017e01fc03e86930d5a2f7a1d9c7e700fe01ec1d947d5848a0afa354c6a90b9a1a423c2c78507030e0440e47858fc21e141d080bf017a0fbc60c47d38d5a1b023c2c3a1018202f403d87850b421f4c63387e702fe1e0a3e9c7e70b1e1fd23e5c4131ccd1efe1d086c08f0b0e843c286c08f4b14342da4785818202f403f807b0d2a169c2c543b38b121a546f943818f6a1e1460683a10f561e0c194807900f60e040bf83b31702304c15c82bb07623164623835f04ea312a1c0c7a507021eac3c18bcf0fc608645e783a10ad62eb42af87d48ef7086420543818f0a1e941d087ab0ef61efc3e98297065201e403e83b307022e6c0d2821919050e0635283810fb11efe3c287a507421eac3bd8bd70fda1f2c31c87be8f971f2c3f686370fd601e401380130982021c5b94bd7874202fc05e83ef0efb0864202477b8ef61a941c0877c96e7113c21c8ba68f5310e429947a580f201ec3d487a50f051f1e2508de48f5701e403d87a9841606fa3d2cb730f8e1e945e787ab02fe3b143d447c796e62f5c6f8855d0f8d2f5e5e78bd7179e1f9c76287e097bf18cc31a866a97af05fc3f34b738ac637c42b186bb0d461ea23c6cbdf17ae06945b947858f1a1e125eac12b03811e3635286bb0abe1e325bcc10d17a92dc65b88b8307562de2611c6a50d71095612a82d298430c8c1a34be180f201ec5f04c1d821a0702608c4eb17bb195c3948eb09717091474f4b7980f201ec5bc8b8296ff172c2f44b7180fa2dfc5b881a5034e2f725b8cb7f00f201f45b881a317152f8610981be97ab158c2364bcf80fe01ec5e74bd38942) (q (ReplayFast.packedGroup 6 0x6dc2a085c70f46199c26080a30c7a097c22847058b02199c2608713180e028404f80170032012c38284b9019a0ab422885c68e73064c380c5850d3a0f02228c66700e601d431e84510e0231146598cb1036a170463d85b10fd210e43e447018e0210cc3e64701848a1c02389c7110b0301c403a85808e0b006402485cf097917ee05c80bb055a00b425c43618cca1e8c038807506c2160640887050c7a1b2c3fb43618f46199438985810bf601dc03a80711742199c38884c106c203a41678d23180e010468f848d16410d8603a807706c21a0a2fdc5810f4619943898711045217ec05c82ad055e08bc18e86078c7a01cc03b80710c0e2e1c5c983b701d7101c075828a8c0f039414545fb8f46199438882290b021c4c31e807700e217ec3038739045e097c5e1804500a62afc2498bb68c0f01cc0388077170e079c11480ad0d020bac5e18bc5055a17dc00f823b101a3bbc27c86068e7301c403b8073170e079c037828b00be1a0c37ec4fd05ee033a203c07700e22ec45d28b91080e0fcc37e87868bf708a433384c1013e005c020804b055a0bac14545818f4619943338711098201cc03a84f5097212ec0168019083610a421085810bf63144629847518ad1c962e6862c8bf701cc038822905620ab405c82f505ee027c1de8b89170a2df434b85fb0c1a2032389c6670e2213042e3c7930c9201dc03880750586133c316823f085a171c2f847118c8a1904386c2a10ff11c2e09585408e0b204432087908e0310e43c546fd848a1eea332c7a30cca199a369c2130b811b360c982608ccf199c32187c48ccf200436986cd0c76191c33346cd8f1218e436646f7866a0dea366c2a10f211b260f782ff0815199e15087c28ccb01dc038850b099916be1d386c08b4b1ab43df45a18d3618222bfc69d06fd09a62d78178844b0894134454f9ae636143118d108a0710e45ed44578c36185430f8a90873f12041ad435d8ba6180a16fc2df1c1d0b1e1e082c71c290bce16f8b670e962daa16fccad18050b26515843913e1042e085857e82af017c072815684ff0884172826282cf03940b342618a461612125c69f083e08d62ee802e845b0f041f74229846a0bca08bc4f50b4903461cf86c0818f08b413940af8cca033433340558592013404d40218d421ae2006c3230d21001e030805f000e00345748ae2801b003400380610902121c61c40118072205a003c0d11946008400682291902328c00380d1002201540b58b05045200346408ca3000e034400880550a061f5c2a6854f001a08a46408ca3000e0344008805508fe154c28187db0d6e1fba02ac16b01e6018c02f8b5916362c042738413039201540a0870d0eb2119c2fc8b6680ab017c2a68b6518ee00862b58ca48023015400880d10042112c06386370971015665180d1000e32040b5822901e60034031805f00aa130426a8261049609fc58d8b01039206a406987b30dd61ba473c8117028202bc22a813e84ff08a401c8007194632040b580d7160a072428188168497001c006805f0495098602f807104972b0423f8ac4822f1c147658459028103460038cd4815b01c403b8b98800f00341148033194632040b5826101a2036405680071de6120423d806319e600cc07980c701861b7436f8e750e721bf400e876705be340c22a8459098213542d08cf90ae6129a003c00701b2121c240847b006603cc02a8daf19a23bcc11086dd0dbe092c73a84d50ece372422a80770d99001e02a80070902121c13f8d48800f072406c80f30e220b6436e8e931cea39b43b3845d08b2001a056c481090e02b45e584870902018c682823f01b200cc08b40ad81b2121c240803301e6018c02a835d1a0a02b4668435d81b2120406380c3172a3b4c36e8e75003a169c5e441179de606a401980f300aa1b7436f8e750dfa1da408b835d068902b603880ac81a312042438caa815b08840568ed308aa2d32056c22100e2034476986dd1cea39b4364814108ae02b477e42618ad6121c240847b194a36ba09fc03900e203cc0e487ad01a61bac3738e790da21cfc130813e849702d401080110896027c16f85e3056a1c04392824a803b075c2a68140801b00340328ca9003a32d400642df816a0084008809d0892068416f401d82d6007236cc1d7027d141618283fa86b7329c24684931b750c2e2978448803b003400e8065193a019424c8c9e85bf14bc08c401d85be140c0068499003a08a406c803306160d6a281c5ab0a050d6e032806118610b7e00e800d045201946b2806100ca30bc0e480f301b200cc6518ef306b61b7c2d586fd023214bc657401d801a08a406c80c3016a01940318061003a00440d081a90346141467b8c2f177631c40e4809b032e0ad41d486d91d760b246638d211da6088416f8afe8db300740618197075201840328c2f00c633dc69d86d90e223bac36e8d931d322fcc57b8d208a0b08a40d0800d093206a40328bbd016a004428246d980ca007416c82e505be34d45f98d06861707241ad400d80ca017c1148b2b001a1c4c57e830b169e16ac02f806500c22b7c0e480f3028239e438e80b5002203840fe81a103522af4282c09d0c8e026a185c05f00ca018456f8229165600343898afd039203cc0a08e790e3a2d3c070850303fa06840d4830b1579140e2d88b6c8617038402f806500c2) (ReplayFast.packedGroup 6 0x18f424f8a29036209144e4808710b906c632088a88157242c042c63f0c7a190424f8bc9010a02ac42b882b10461bc441c40ab8c7e18f432080ab10f204546628115112d02ae4f38925118a021c08a81b1149a07bc39a85c114ed021624f887110522e5431e86410c7e2f2442d8829010a21c4320863f179202ac0008087022a2d4424f83ad02f613340d885850e02071c0708427052608a41b084b90e4a0b04161813b09ba322c5b748298c8218fc5e488290c7e20f2414c08510e218fc31e8115105121c6320863f1792209c4388bc516da02121c6c3350e860f5c357838d04520dea5e2c63f0c82226a438c63d0c82232240fc31b0d0502165e286410c7e2f24320849f075218f431f881f10ee02144384bc984721ce25e2c49f0c7e18f45e1c8fd172a24a25dfc55f0d752ef61fd8bbd0589189e1a2868d064218b431382930c960eec34183c51c812ef60d4834a97770c6c2014bb983ee0fea5bdc6b106fd20463588b7a8127024c408431d8c263102189c31d06252ede1c586f697631abc1c886c0974b187461e4ba3848a0d125d0c04b01452e7e043824510bb395c162864b0ff30bfc34146f1848a10e43fc88650bd61a2c2e4853310ba154c37847f98bd61a2c3fc8532973b091469b4b9b8a622f6a5ccc6970f7d2e5621c81dd099e0aec2814897912e231421c85370a2e22ba5c9c60b04ea1a0a414ccc513d90a8649488fd010b077421c8e5705c6133c2818087010a088c4148a1c84730a841b08071045201fc2288193037e033406584b3046616140e08e2304721a540a4815d04160dfc1f64b91866a0f5c1de4b898d621bda5c3c2450a052e1608685150a690a86014802b054121e643c892511f210e404384ce96fb18446244b7b84de18225b6c43916cb04543334b5982f60eb25a9c23f06892d4629581950b092d3624f81dc8ccf199c29b4b27885e210a592c5170f512c7e21084f309711d3e0cc874e96370c8c28e869096170cd41f183ba8f87127c3e1892091bf37c446f4b058d5a1832580c38f05112bfe35b8afd8d462bde352895c95d3032c1f64adf80fe14f429f841b1dfd1f5e3eb8a70958b15b429f4ac18ace157c5224abf8aba37c255cc4410ada14f2515c1e507d51f6e538849f0fb527c60868e0c908b2114496495982f606e2347c68f068921160ee8926902f08040674811841206fa406c17f0619201e08a8e0c814b0294316480183c6040c0cc47f98ab221123fbc6190d791fbe63e86b88fd3174c3e447db950a1f5e6f28a5c8f9b146400647c98d5a180a3e2cde514190bce2b08557121d0b7e16f82f28f87246c6f289148f7707dc2db426984d205da3d9c64d14591eb63518e3e8f2f1adc35189148f2710dc70d47918a1e2aba3c5c559085d1e2639a8c2112b11e1e08a8c208f072a7c53e8c0b12d11de634585328edb21a408a8a328ed310dc5ed47678c3631023acc1f70a1e16ea3a6c1f703551d2e287867e8e63156c503471383ee26ea388c1150a711c362a985388dc714d4333c68f068d0bde17b86688ccb37c4474462f8ac624d22e3c5170d5107ae0f58146801f074400740218c220082008c0d30021160621a8bd682af01e40ab454781ea151a203c48719310f5665b8c9a8313074c0c442e781ee2c2a157c05d0ed9045e0f3811680ab03a402a428b80721eb20edc3a50f0505f60f68c3682170cbc1dd40eb83ce042a056c129186902ae32086350c7e01c405580bb0142027c39c8019097902ae32086350c7e01c425d84b90e72006405140718bf60d8404f4001800218d433286370ff21e8c31d8793048a01c403a82c30f25000633287a30cce13042c080010b8e19143864001800201c403b828b00ea2e843d186410c7a02ac06682ad045e2e4c40082450f2d02ae000828b015601c4000807500ee0a2c5d08641045218f40398b870f4602e415682af045e0edc5c9831d01d502ae0388077177e05f45dc864100ea2e843d180ab172608bc15682f705d61a0a055c06500e201d403b8ba10c8208a40568073170e02ac0ed8bc517861a0c2fb82eb1dde0b9c15781e303ca1cc41d48b7b17621d341af83d482fb01c403a807717421904114863d0f4605f45c9822f04be01142408abe82fb114c056807700e2120455f805f03b605f4305880c83b718f4320807300e201dc5c38075174201bc340862f05ee0edc06781db080d0a2e3d186650b02199c26087130516171a303c4bb0972148c20d854088a312ec25c802d084e13bc158428b85160004038807517461e8c33384c108a213dc2798b9f09022ae45cd82850d0511460388075174612e420d8421173a11d45cf4361802e0064150c2ad019a12e2145c7a30cca1c4c11485810cce130415080cd05ee12e4210828a854308a433384c1055a00b425c84f709e60a2e03b80750c161c9440640018f4619941b085810cce130422887110b8e000407385c101d21604388807700ea18f41458d271a4632142d882a10fd10a2e05c8229055a0abc1178606814b1a2c2be40018b021c4433384c1013e010405081a1014a0004055807300ee01c403a828b1a4e315459081b5190a3bcc371871f03fa16c4266428b8982027c00b8229055a0bac260809f0082012c14547058326161a228c7a30cca0d842c0866709821c1405d84bb097200b400c841b084e161438885fb0146))) (q (q (ReplayFast.packedGroup 6 0x16140bd849f10be12fc438842d10c61d1c4fc486393ea233c25d886290e31f6c291865690bf148c220865690bb163c52e48578c3e187454a47d7893e1f5a20bc553105502161278dee8043021420b8020909f2e744b04021804213dc3ed482b8256150a3fcc56d0e4d13de04280210c7e1b3443385230b0a05ec3208523093e27e444b88d2897f277c4278897117d12ee284875680431fe404280210c7e12ec25e8019084e00b427b863d0c82097c0668429097e1f241a08273105612ec06684bd005a0ab421380cb07da0eec190885710ba172c125887090af29a45298a9310ae25a23fcc085004218fc31e856d0ff11f0e1c986f680431f0c49a8641004218fc042885f097a109c20d870a90df09ec305424b848a092a42fc63f0f8618f424f8a9f13fe23645cf886c8ed71dac0ee45dd8d62177434f48578a3a1aa2426c229077509c634c869504e106de0db854090730f041de82f505591f0e41c8021010a105c3e148459be225a241cc0210c7e20e4042483b8a1216d241cc4bd0836109c32b48358d462902417c6a10d462962138c2710c19207e2a986b68f370f141df46578a7a15042a9808d821a0232267c495091e120c6d242958abe290a125c34910f217aa0d6c42d187900860108085035a18f4366824b10b506b601080850a46161431f863d0c8205ec24f81ad0497127c72b864b103d06b64f688971191044e0868c20811b31f435d40218c7a021436686410a46161401081ad093e195c267808d104a091442b8e570c26192c42f8d37106a09bc370860a811b26f424f85230b0a105c260817b0752023446082450a46092a046ce5703ba0b8c14a874d021a044c29f85410aa610b46618bdb01ae091450e8ebd0119133e32b80850d9a19042918585004206b4267883b104a1bee122843517b5133e32b86410042127c37d899f099e224a37dc085082e195c3208021093e1bec46089e3099f021c21a84ce8df7148c2c2817b1071195e0108a9e835b05ec24f887b082e20b449388ed123e21140fb81ab035a043415d8541085a2f6a15cc38f0b21092e5ed88790695008632080850496195c15c80850d9a148c2c2849f000e20bc3cd81dd0042154c149853d085a110c5ed8adf047e1bec19d826b0bba08f2417cb270aa6159c2df884c85730ae44da88950e6f18741d642b98a46127c15c87370aa614f42168ba48e6f187435e42b9882e148c2c2817b0e6e043429f855305711cde0d7874d06960d1c45e868d057618b215cc6bb119229f434281f7052a18b415c83fa8caf021436686410496105c32b87370f36154c3fc479b9bda0914413473798b62c9a32bc6410496127c04285230b0a05ec20b86570e6e172c61989a08e6f267444b88908caf021424f86571cae192c39b87f90aa61e6a3fcc5230a7a17f420d805108951e6e6f6824511851cde0fb87f907f5195e291858502f6127c32b89db112e22f232bc5230b0a05ec0fb82950e9a0fec086853f0aa637b415e88c884970214366882f0c82021429185850752195c477824b082e2482125c5230b0a05ec5a8807f0e9a043429f85410aa610b42218df1174a1e6c4718e43066a092c491465782f619bc24f841710ea21bc14a874d10ee043472b81dd0a7e150430382e30aa610b426e8b7d17b6195c39b8a1c90df23ac44b886e90eb21d447a8897810e133c0d78879885a04342a0487791ee021c43b47eb86461faa41cc74d021a14fc2a98cc30a1227fa125c6b1049502ae2a9853e810b02ac0428a3090570e8c18d82888c4f28a41d688a886830cd4357869e810b18fc1a08085097613dc40f43418c7a02ac4d480ab068220ac24f8626905702ac51448298a3a282a313c6270c820914454474f886a179a1a0c0ab121504fe28c8517147d044602d813e81570214320863f097613dc25e80cd005a0ab408885c10056032c03f80ab0da6066471184010d0502ae015820d01550446042863f097612f431e842909ee12fc08887c9112e0214088863f0c8218f41a046f18416070a1a0c4bd085212ec27b84bf0f92032c066849f0e9e1bc440f83408f07251c63c89f28e9f1d3c53e4111810a18fc31e8879010a190431e863f0cde0442150c5cb001a221a088c49f105212ec06680cb097a00ac01682ad05420ea441587430f061bc44628111107123164618b9513c91bc645d8b9513b10a861d481a101560a843788838912f2a644fc85811549195632a8344908324bc4698ab110822a1243cca7115322ac454289f90a32158c3d44871919a160444d485d925223f42c0892a90af20941d6885886830d0414981b902f61d6c1df476b82f60a4c1e0459388661584643459184de2e22088c5630a32395c0ee82e316fa14d42bc81b9022216442c98657030639ac3b548418ac620fe1228dec905712ec06684bd005a0ab4065807f093e20ac0dc817b0eb6388a41cca9f11b22e544ff482b93b229a45ca88ba90532f0c43e48238ab2292a3a7ca6913da14646fe87258b1e294a378c1150de23084662896914d225645c846f19176302446143ad848a2dfa1b0cde514c50d060ee8725152506c634b869b0c0502ae0cc874f077d0216042863f0c7a19045e480ab0362270c41f88a5010e288c12282c3058a0a4c17f870102f606b40f785c114360a541a089a68363190431f8bc9010a210405580850c7e) (ReplayFast.packedGroup 6 0x21408985630b6e17460f78b790379044e4e485d10a1a16e44a981ef0225174650485d08dab01cc0c984bf17221b544b285651be112fe25f87f50fe11c063eb834680e3064c2dd85b503de16340df870100e2161a3fac64300e618f43fa836690c70fb471147f5810a28dc2c68ab313fe143417385b48fe312fc54547c589ea12e2350c4331c3517466f8894e897f01cc0c988f70c8602141b3863d0ba21a841e284bf115226a45bb8a348d43064c36683bf00fa38d471145d1832618f43fa89b311862a2418283f5078a0fec71181ef0172304a25fc563112611b4230c10d01ce0704026887886cf064c25f858683731424431407380e606e448c808512021e2c48641b9810a01cc0dc89090c8623ec48f8519125a25646fe43619be2239a0dcc073010a0d84485856303720cd433241b9810a190c03981b912150d86042822792061e2c48740738c8601cc1138a7485cf1554531422795622a2c1b089fe80e701cc11382e70ac611842b18533085a1aec34486a114da174c43c42e7810a2862113c085141e1e2c51c40738c861f140398563044e37c41738971094237944ae42e78ac637c44a342278ac6089c19a85190a6a043454a817b1d8a37ec52e4227866a158c28c8535021a2a540bd8ec513a501ce5428ab9128214646fd807303420ea44e5855905ce1fc44b283230d4a0d9c1a28347044e00fc2e849cb9be225924a0c941139637c255cc335150a14644f284a11bf605ec1e082930c5a1a3441c8017068e043407349cb8ab2272a3e2cab90daa021451884a10f892b7e7628a06957302144e446d5810a28822e8cdfd0d2237ec0e985d101ea1b52347c68f1bf5236e6f888da90c70c1443149db93b62a2a36ac1831ce61b520dcc519037214d40bd810d152b20e400b80e6837306e447e84a1125d2a0e47b8e151072005c01684490be1039e0de81c101ce027a52ac5191bf5287600b802d0891029625080a49417187c51a49f58d761a1c29949df8942132a4edca651386159464349c3886627924b1c56112c523de34d85d7107123ce2b289488d9b02f443844f792aa13da00dc07b003624920b8c6cd0ac2159c0b84277805214b413b42a986760eea11ec01f047a0aa406746cd91e6159436642ad855a23da479ca030abe287a3cbc07b004a20e2366c557149105c62ad8a0a811b1a94350896c810b1e5c71b808508821e5c31e86cd011a248449989270a1e04ac2b688f10b7207bc0e18c0701ca05c40bc83930ee91e5e0428445087e1e5c197813711da0d54128800711ed1e5e04287970d9b148c36681930b1213d420b4797810a110404689210f2e05ec478c12b1c5a301c0e04797934e249c41d88f311e214743cb49a78ace156c489499f8b9a193431449618d4a1ada4acc58f1225255627a85a692571824301826d0cd102164158084924f246c2c78914810b04ac04242ad818a0ab247cc839037a070400b820f013d1e5e47c879711e51e760ef81bc8f2f3b146fd88f0810b18f432185410d32149c29285430aa623b404685f1124e24d43cb861f04b61e74042492784ba389c6ff816b016a027c0e14925877a0efc03e833a924701ec03e83be91ef0cec017818f831e20e219ec0bb180d0cee19d833d005d23b603d8079038105c610481c301ca05c2471c6a30d4a2552467c1191cb607f2449c6890d750236046885d8a462f3c36681930b1213d443885a6882f110420d84b884ef0cec2eb869e811b224c046842d088209dc4ec8509148213442ad8081119e16ea13bc27710ba10b42ad841690bb156c52e4277885a09dc475841791ee11044e94277888227e4284885c811b02343218277105629d213bc4170c7a238c13b88eb13a612845318a6116e6169452c427791d6274c2508a63135e22d453083050a1a2dcc33e8a590c96174c35685f10c0a09dc36048eb8b1e3b142db817b1c5d238e55789f90a1a21721b0c4a106c10236471808d0c7a159c47688eb14e523b62b38441085a23b447bc4a10a12132a476c9fd11d7187c35e483582f61aec343857c811b238c31e8643082e0234266c8350d75023620b842f13a61284530850d0b7613340f78081011a070a471ca710c8627e431e8aaf0a1a159c42ec85d0b69233e0f7812b038523165c8874302f608a476286f70d622952378c12b0de122f6358826f0ba61812449ca8514ca224c216844113ca1284265850b0c7a2a2244bca4b112b1a8c5df4893950a2994525851d0c7a2a2432189e5094215f45b9817b1502174c2f8823f1c2a0c841a2489187ae2eda43ccb530be121de304860510eb13ec2354871819207b4711479b85261e6a3e1c6af066a0eec11487c2905715b4415485f83de0fe23edc30517790b0e1a482c3010230723ebc10d0f1307bc0de4021950a008442f842709de1f5a39cca99087227e2010ca85004228c43ed81930e7212b42c2869d077a20e417a801f01262d7c5e081bd07c604343c44867860a143c431c61f0cfd217e5e484bc8f23143404384cc8e8f0c1433e46578ba617c225fc7390c8608e2089c1130379008601084bf0e8e134c32444bf8cae00843ed86cd0a46161425f8747085a11044fc88d310ce1e443ab47478fb6148c32b853d0ada2ac225fc17b0a46127c5418ab9097d195e01087db0a461d1c32b842d10ae2a6464188d28e8f00843ed86cd0a46)) (q (ReplayFast.packedGroup 6 0xea40d083f114a629a454c892912d214742c783230d522a4c76286ad038e076c51441518326233434e83bd07b613dc31f870502a2169a14ec43b004218942a8829c8bf71694536429d871a0fc40d083a9053a18fc36885cb09d617ec48485190e02071c6fe89d28e03163c2bb88b5172a274a14ec3f103420a74368ca7114ba28c4762858f038d0a761f881a10b961b4427583a50416102c17f85fb17c605ec0e388b5048a239a0e3c5550e6a16dc2da829d038e03843a245fb941a17ec4a946fb86463b9a368c5cb09d6163c506876714c113ae520895f18d6286221dc021071a38dc48a88e90656246c762820b10f210c60bd81bc86572454355892f0b961e8c3d085730326233428a869d0a460f0441c890b0526087c2aa853303ba1a4421c843108760cac3fa86d109d61d7c25346258042233434a87be8aa3076c34a86d487f3163c2a84151841602ec6094021804201c40a883f914d227b454c87c714a50fe60a880211c6e189438083f90df624bc1228d37176225c237dc4a11bca1bec48a470191fa274c4fc889b048a3b1469b8bdb02f6251c21683350d5e20ac1ff46259c6e05440108a711176246c37d89d88af312845ca44a3821a08fc1aa43f991a61f1c45a43d18a1a16ea121c49f060a0b140408bdb085a136a0a8c24300e200840a8817b14a63b1453442c3885a17aa121c15102f618fc01083930586090a1c9c8b51d8a22ea161ce370586246c762891485870e4c76282c314b90e4e53882c38c360eb2121ca731d8a29820a8c151004201c471b863f098226d44948a9d153223243ff8a5314d20c142c7851d0af615e4251824312d20cd435787c307fe0f14095878907f1090e18286ab001a34dc5bb83fb0c4a090c1e6876f07a1054671b863f00421e6c0a883c50f860ef41df832105260e4c12282c28dab04ac5624393911e22d445d851d0d5600342e588d282a318fc36a83350d5e0e4c3e183c11c2a0ffc1f08229025638b418f837f037a054414346d58daa23bc191870107ed23be4ba888f060a09141fc81ef11cf0b1404081be8dab24ec4d889af0daa26e23cdc93311de21f448a830510f207040de808103de0f443cd83f890f3043409587351215008601088678326233434a869d10720f0400b822901ce08e436685a70b8e02ec1c9809f06fe05240df40218326219c34a869d078208a401086cd0b8e0e4c43c837f02aa053c0de40218326219c34e88390a4638dc04983bd07820a4c00f851500e2161c2568b5f037a043401088f711ce158451448f7832623d65a6858691cf14d45144021804224ba11cc1930472161a466c19309de1624366895490f31a7434a8e3910bd025e09380970381217e0c987970b8e0804438885e90cf064c2c484ef095a1b342d3485f8b0e135c0df47f58b9618a23f8c6130e5d1d1e21b8c868dab172c2fdc3230a3a3b9a1ffc839078200a4016852d18090d9e21c8c86844f10e461e4073865e0e6411340718c8617ec039819306ce1b3403886d50b8e1a744aa858880e30d9c03881930d9a169c06080cd017613d47118c130b120ffc34a86c08bf701cc0c9832f05e5164e0c983db07fe304c05d85fb0b4e1c12230c3c502150bce70a812906a90b9e12c839b1c090ab619781b987361c22089c3970e11021612c85f080e7044c039832f1c92190c04281b9144206e408989da844f38541a741b9810a044c03981b9146e159c6f880ad12a506e6089863d044e276453a89b1117606e453942278b2626844ff89fd10ce226a0b5c32f0f2e00bc15680c507da042a089c113010a190c71b816b11ea240c48b843305e6321a0b5c8fd02d6164c485416b920210cc70d890c8227021419f811302d6190c113819317322a0a113c461010a0cfc11387470c861fc40bd82e68fe3217c56f8a128e8f021432182e70c7a1d1a3c1c3a309c51d1e0bd8085067e044c0b5864308c21d1c2d287f48e8f29544734461810a0cfc089816b0c8627e432185a5185227244ec85190f050b9e47b8a83064211841a3427781ce01340e0416b80e209dc0c983670d9a190c36a85c70d2e0b9c360816b0d7d1b560c9807106ce190c19a86af1072005c17380e702ba1b0213bc07104ee16be35685ae84ef18f443c822700e2021432182770fea1d1c28c87f1155227cc46689b712da2954182817b0da91fc648f83230fe1247e35487f192ea1fc44a34277810a09dc0bd89090e8f27645398a6d117626c4286864d0e8d242676289d314aa2832473c4331c362902449c6970d8121e611380850c8621e23ebc5350fae16da43cca3113f2217e2c98a708feb272450c8a2d146a1fc62508b728de7171c05b81df1825171e1e086f30779089e0388085044e0e345108a8512ca0c8c3df86ad1496171c5404227844e01c404286431366230c31e8a89060a1b544b2833504ee0ef41b383c510be0b9a36ac3230e020fea13bc3350d5e20e401682768ba319345404227832605ec0428643150a089c4f28a5514c9089e50789c11bf614745014071810a190c039863d0226089c47d8909123e24c4286862f00e112fe46e8abf11fd089e113808500e6064c08983670b1a242c2e8890b0ac616da173c6cd182602ec2d34227810a089c089c643010a01cc31e8113151628dc55989ff0a1a0b9c038411380e612fc1b3858d0c8618f436a81931722) (ReplayFast.packedGroup 6 0x1d1c4df889d11fe091434742438a3a08ec0bd824306ce226c47e8b9d1762251a125c9d9117628645c3891a848737ec4e4423b80420ef441c83c10de608ec6fb8340803f007c31f8ab1146e1d9c559401f803e0084109823d8ade171200fc01f047a1d1c518423d803e1d1c31f8a35047a1ab44548097145908f62b983ff02f622a44d48a0d0a3a15f4121823f048a242c1ce834e803f18fc11e801f0f7e1ab4538824b056e0c7453542b79176025c2fd424b8496227a150c0bb0b51092e50a80970b4a284200fc193077a0f641ed801e847b18fc11e87c3078a0f841f1801f136222ec5bb8a72847b217c53885cb10be08f4275824b0a2e2902125c535021a38c448d423d8c7e08f43e183c507c20f8c00f8a15113e2ddc4d1401f8f2e00840c988391c42007c06784ad0b361c1211ec85f143101ce0398a3e801b172c00641db8a3220a204bc60f0c9a0ada038c23f16fd008604b8071004229f20e3c5cd0c510086010809700e21eb4529402180e2025c0108a9e812f092c0e3832f012e247445f8335109d025e0e3869d012e0ff4280823c812f164c2ae86250496071c19a8301012e228444388b70d4a1464150409783b6025a2c9c6250b96092c0e38335065e0c8447089030d4a0c0475189168abb1894280c24b038e0cd44e5424b838e1a742ae83fd038e092c2808593066a0c84308c345048a18ba2c9c50104960084468855d038e1a741c945018496071c19780210a0224b22aec24b038e0cd419786250aba158c482894d173a22922aec1c7066a189412586a88a030cd413844bf885a132a125c501097e08f42e581c7066a0c8434e824b0b26157445a4501847a071c19a832f0042269c33244bf897e08f40e3833506422e8c3088592897f08f40e38335065e00843138789097d0c0636881c6847b008411e85cb038e0cd4180888d11661aac3688b1b11710c0611e86250b96071c190869d049508f60e3832f0601071e0e3823d150910f634c852510ed08f637b843d10ba071c11e8a4b0d46140431f8a88846b176c11a46f78042071c545443d838e10f454246cb848a17a221ec1c7087a18945108551118517762ee802e82d714940b5443d838e06e449042f3887a15020e3c2f30ace071a317cdf11111071e0e382f3107e10bc45a457b88623b120e3c1c7037200844d341c78af606e40e388eb122905461c483d702a1189e2ae862f11fd18462ae8563113915ee0e3885d05e61eb45204393848a0b0e1a58345021a1a341618540865724d437b88d885e7008417981b9126a1894195817b00423b14531432b8782236414986cb01022f52180c02112690bce312802110ba29d20b5c24d04ae0e140b541dd849a095c01741c78c4a071c0ee856306020cac17983d7072629c45be838b11890e4e1798b9102f60e4c1798b9102f618441d6891b0a32249c2bd46118e8608a4308861911221ac4105874515510bce31385630b260bcc1d6896111d10bce2c986190f3609145ce850305e51e6e48d893306ce1dae31f88fc86570c040ee81c703262e441de83c11c2a0cac313c8d30a6325c45ce892e8657064c5c886250ac614c42c983ad065623a22c9cdf1111d14c60c98b910c4a1864298893312ea2e7446b4531845218fc18d859305110c0608981c683bb071c3128071115228c4089890b0c4e2e7430889530ed628b20e3c6250042071c0ee8563060221043cd853106ce23f431f87f712651e6e45d855112351e263328df10aa2223a180c1dd015a158c18086a99be225c2180c5630d7a18641c68df105e7251c31f897483f30fb40f9c2fd05f2182a0eec8a903ba242c1228ded03bf157450641dd94320bcc0bd8ec51419071e31281931c2a071c2b181df03ba234c354883f125d077631281c70ac6064c1e0829303ba127c2c487050a2a16343eb41df83260ef43cb85c710e2077c2778b850379071e0c983c105260ef41e28e1513521f4445487cf1462071c4a986a9121609146ef83ad03ba0fdc1fa861103f207cc1808c110fe9071e518819307820a4c3cb8359038e171a312c02100e2189454f476b87ae0e2c35881508e8b0e8427146258042189446c46f7973a25da312c0211562008431282ad0ded1c06281824512311bde49a82450ed11b4634e88cc8d530e147024625804228da2e8c42f12ad15461228cc5173637b2298c5631bda321c2f286bc89ef37c444244a3907e237a21dc6850bd10e3621c8503094614e215bcb7f0cf60adc3fa429d84ae0d52138cdf111c9076e1228bdb0a620d2a049c0930b1101ce59289d6804301cc010807114f901ce01080731509054619a884d0ded01ce0108073071a076a039c073004205441388335047b299452589e50a3a128411e42718042076e71b81da82a3008471b807302a1063e014818e82a3076c19a863f136629944618a4b02a2147411ec76b0af9076e4618965173a24820a8c921151209141214097973a2522049c193095e025c19d407383260084038809300e6054446686490d321a7470f8797077a0f0441c83db07b20a4c114801f019e12b438284fd09f22c1414e40938326008446688670d321a7431f8797077a0f0441c8e15052608a417a809303b6218c11e84ad0e0a13f427c8271053b1fd42e88a8883b7064c466869d07820a4c3cb81c790e223d2010c07100420e3414e8e370c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x226e40483a71655224634b834e862f09bc18b8b00911f094c228488d805614a441fc589107e160a445c88b054a0aa2445c02f032a2492256c4ad0b36160a04ec0e901390c9e193810f068d22260e68068910f08642b8468d8d1a0d12442c2a70e8521fe10c874490fb289c2b08a7a90f303fc0174773848a30b2317c2a507810fce0f3862e85b70fcc16d877290e315ac2a140e581e607244674041808203923fec4fd109d1e7e438879f0ff921ce1c2813c90e306a43fe48678576131c44d48638712217e13782888ad315a435f485d90ba33d42fa8d0090bb17e42fb8db68ffb2e340d18b808f3f069c61f47958ffa1e54122879e909f0bf4334484d804e112a420cc05055520fe0f3819689e7337c1af8d4e88e713cc2108472906b106c3e2465989e21962417c13106ad20ae1058744905319743024821873a096440bc893069d1ffe251802f023a0d423fbc26d07dd0ffe30c83fe8faf176430247d1840a0f7c20447cf896e160a3e6c31b1d4d0e0e1c18e3a8f870e0c09e405380a618923d6c06100be1eb23aac3c907e905063aa8e0702811eb6105812b02dd1e8e0bf8ec48f4311ec6d7479b874205da3cbc06300c21a6c349837e84ff088475b827e82af07b40ab47898d5e37d22fdc1c90bf508c602282308ed7128c38a475b80a211223a3c14706660d42151c2a3077d1ce62b5853e8e6f0324065866887ab0f5464b47059bb236f42438b688287050c1bf401b80f601f405e80bf0eb6006a380c6b104de21da072c0e5013d1bee0b481c28def298c2ab8a368de702f42d346ef82ca058c14745938d62182221dc593087515462a889bc8da30cb441046cd86420d42347c45d14c5199603d807d0781189603f86248c5f07b41de42ad83220ab2316c5a70b0d0bae17582aa8c4f0cbc1a842bf852e0afa186c2970619189620d802e8c23033415545fb81e605022c9c56711e515e634c8588854302dc150455d85fa19b2277c4ef11b115464cc83c712ed14c63e285888a0306342c244f78a7228da0f5c1eb02dd041e1bf81070d3d13be5588297133113ae23f849916550486090802e89470cc4199802e811b023435d4337866e128a25cc8c10ac2229a251c339005d08060e181c104020fa2228c12906ad10ee4b18950887306342c443fd8a1227f207fc0ff02021a7a1eccccd0a7d0e361048816868306fc0af81c0818b142406242ad8a5616120b5c82f0d71031621985611b59024e1ec86ee8097012c04f401f803e154c1a0863f003e05ac1c6801f0aa6024c0b580c5015a310c556861b125a04ac2a1842d190623420b5c01f018a0ab40b541138c362dfa062c01f022603141b3c2711561044e00f8093015a05ac08988a90ab222d20b5c01f012605ac46c8553188505ae04980c5015a24d41d6861b1565031600f85531886024e31f801f018a024c0b582ad0abe22ba156c61d0aa60d9a0b5c01f0aa60314049816b055a0e362af8a5c86cf04ac195c1ad0a850ab639b855f1229024e062801f055a0cac04988d30b9622a443e888f11761a943e640938aa6024a195c2ad018a007c29881138aca044c30c8a3484e315942af8a06847b15942af8a00818b0ab411e832a8127064c1b385c70d3a09c403f8863018a024a1b3c0210d9a080c2e1423d8042083411e43419c4a008215bc6bb0d4a25d2138c1930b11007e010801f041a171401042438cea1b6a11cc20d0b89007e010856b003d08a620c846e831f184c553416b865e04dc1aa8e1503160d440c7816b0a7d007e114801f0042084c3a2401f8452090c11c801e84870084109830084770e542714229803e08a4197833504760c8430882708477090c1148335065e007c15b863f04760d046f6824509ee321c6f8843910fd0d0646d84390682321c43943418af2128a11dc63f04750ade1148335065e007c15b883f1be21fdc44542b78fee0d82121c229066a0cbc00f843b1be220fc46e422987fa007c1148a31068218fc12182b714e108a61fe845104520e3445d83670c7e226a1c6c01f07fa11441c684b906ce15443b544b9803e0ff42288229071a20fc48d438d8c7e0e3435d86a313a511461fe801f08a222a400f883f121508a60c9863f0451114631f8243143218fc2e589c9094218b414988350781090e0c98e15077a090c1a7443b9be222021fec01f03720ff43fb801e87ff10ec35b43fd926620fc46b4341925e20fc469431d83ba0d3a125c6a314c108e635d86bd0d461a9430c895a803f007c11c824a81271a740c9809284970cd4197832a84770cd434e8021032613bc2c4859d00fe218c05c820d182508e601086970ade1afa089c3ad121501ce46a82451261007e00f823b00e6092c11c811303b7296c59289f68227008410985cb0226076c1b387011171076e4eb89d111f6076c37d894506030f5c62742398042007c11d80730426064c11c424b803e08ec0398a2f138e092c0bd8193142e076c6fd424b8042084c11cc839078223e40df801717f63b542054073946e08e4039836713fd08e60c982298782092c2e38021032620e400b80e7078208a40168239041a166c2e284b9029e05942c4869506fd092e01080cb0b3a11443824243870a1bca11dc0210c9208ec1098782847708ec0c98243049628c415bc739190d092e4ea8a3d164a284a121c23b032605ec71b824b0486) (q (ReplayFast.packedGroup 6 0x70c07e807b07ae03ac0a686b101e21a7c1b485a98632102a141c1bf0aba07b427e85a900ca018c0f682fd03260fbc1c5840b0f2e164c34082828eff16a40c983ee8abb0bf40f681bf09fa0fac0c985a8829b13f414186350ab903c611a814d00861a04078422d839207f20cbc22d0ca500f60cb819d03ce160a018c031007600f45844761806a11aa3afc02d16b6287210ec0510a3d01260df8049037901be03b806e816702cc05e821c83070e6c098853f0d3a149429381828bbb0cb436885dc8ea703f40cc44578ada2a2a0c7c457031e187430b8a8e831f115c0c78a9a8a031674280418f8bc6115c0c74751805a18e4158472b8736114222fc45f0be11c7e29287008887110c2a04353865a0e1c09683528e0b094c43946f38b1e2982376c64d0c2a19e2373c61d0bd91afe0f685a68d5f18e432380208cdb0bf45f642db83520b6a13fc0f306be09fa1b2c0e106c90d56197835483130ea40c4465b8ae616a2272c4e505d21bd2316cc05056512a60f481468823137c20884a884c7107c566400b8016098a314c12b0df117d62fa8b47090236b22fac47508f62d8a2e6c79f0f1916864db8993078e25b22c5c969136a0f1c4c74579818e0a42164c2c9152115a6028813a8a93196c3eb44ed878207941dd4207840e170a253c4350ead119e08481968757254c4c083c713510e764c3895d078e26ba0c1c1dd06a503de07b86eb0dce1bb473c8f050e3e1cac77081828723120423a8b4a8703122c6dc42858ade167a007c2850c7a003c30e880286e70c6c148436f826e23b200dc0270026006a1b6c26f051d0d8e09488ec86b70e1c29042af82c60a4214dc387065a0d8a142c8190c3e003a12ac38303a508b603d81be844b030405e807f00f618b2007c00f018207e6013846a83a717843f3415d8fb21b020a0c39d0fa5020e2e6864d052e18a2007c00f103a020c3de8083074e050405f80bd00fa01ec63983ed077d05061d38083017e02f41f58bb10f721ed41e384871a9d03e6243835a810702fc05e807d00f630a43df80830d2e08b2037c4e70f95003e1b6806f001e050440e400f80de03e40078645050a02fc059815d0c7a0c7a0aec07d00f60e041e08893103903e605f80bd00fa01ec07c815d045a1a5c3df881c82bb02fc05e83ec81f303e403741418c6e030405f87e90c7a19a207cc14102ba1ed40e980f90f31074e31b8ccb1029057649187b882831ef44918645070103e603c807d04a9020e1d0829a80df01bc1b68083103903d634b85a0810702fc05e807d004a01ec1d386c10d8e05a434b86ad02b2058c11683c304e6020c309880e810701e403d81bb0f5e1dfc5b887b680df0db4037800f8d5e03e40ae80bf004a09cc06080bd00fa01ec5878aeb001e19b40e7869b045a2c4c1e183ab0f71003e05f802504e601fc58c84e700f22adc03d8aeb00fa2c3c02e80bd02822c742fa8809100a18cc31d86390d361afc3c787c1045a03d40438083001e2c4a07ac07b15d603d407b8ac9029e2b5a07cc6930d2e02fc05e807d00f608b407c8815039f030405f807f00fa2f7a07ccc0d017e009413980c100fa188433680f9028205762fc880e82832c3c3118b1c81f302fc012827300fe2ce45708b1910ba0d7c3d8406f817e02f403e807b00de03e434b86b1045903e603780bf017a01f403d822501f20504301869b02b9050611280f9039e226c0a0806f0d5e030405f80bd00260094427863b03a60dbc0fc82af07dd074e05f80bd00fa074a07cc0c1017e03e2112c06f017e02f403e807b044a1a6c116836d97622072112c1cf1136050403786af017e02f400980250c1208941b781f907de1904157c5e10b4a1e5412f87df0a9a2c32112c07d0c1201bc05f80bd03a701ec0ae41cf80de02fc05e807f00fa01ec2c486950d321a74304815d84de08b20a0c6af004e004c0a0815d11362f3c23c844d15b9057603780c1017a01fc011807b028e16a41b985790b250506037807f00fa01ec0a08aed16422b645918577039d05060a0806f017a008c0ae814700fe0db4596415d80de073c05e802302ba12840a386b106da0dcc2c985d90d82204a0e7c0bd0046051c03f807b0d620db41b985930d32162c36087e482bb1abc20984e700de17cc05e802302ba073c253875f1d2e11e40a3835906e6089458a41cf80f611e457985771691057603780270026112c06080bf017a008c0a386b106e6182c31f808e828317cc357807f00f2009c009807b15aa2ad45738ae10aee13b40e984130282129c3af87610ea639cc23381850a8a11e45638ae515ba14ec226414180fe2b8403c8ab5098a2b8a037c6af103a0e44606814100de11fc571414191362f3c0138013055d01be1c887d3181a05040ea85f300ba01fc03c806f00fa01ec0e78b5d15862be459184e707560b842a487510ea639ac37a8b6101a6069c581815d15a1152603f8b5d0826139c013801308ce152423c8705169215b422641cf8a9a1f820a0c5f300fe01ec59c8af1039e2b6c0a08b3c839f1ab40138013039e15a4157c44d080d073e06086f28283073c07b854d02820aba1c8c6ad0722227244fc6b111390a6e491829b0701227613786090d360dea2f0c07d00f61782357c6af0b5e207244dc0c1017a16a2357c89b103a0e9c36080c1017e00943ec86af0cda09cc5ab85f7162d) (ReplayFast.packedGroup 6 0x7ae199820d0386190431f804103d6170204cc099037d1036206853e833f08340de819f02e51fa6223842a8cc7198433180ce8fcf2bf435d47e5980a0ac20c1c56b0305018609880608fbf04c41ad42cf8386013416744c7898e1f7c26284c3174d1f7e6ac84c91751131e5d58d6d098e356a3eec58f0b711f3e5ed87b68f2b0bc43ca471f8d321c7a3cec1e50f3908e62b582388da30c643e74007800e1b4203ec00700f90df6003837c8a57001c2954387800e0e1a206c0070819047e003811e8ddb001c3764313800e0c4a0c1c007030508460038210846b001c11a45dd800e1772131c00704c5014e00380528cdb001c33647d7800e222a3e7c0071ded0aa600382a88ed7001c3b547ad800e1ffa1c6c0070719189600386248127001c04944a3800e128a19bc007066d077600381dc8677001c19d47a7800e2d7a329c0070ca5033e00380ce805f001c017470f800e37ba381c32f07361c1a34fc6470c72007a2cbc1151c7914be196876089e70914141445f800e14ac3e7802e8113001c044431d823a0956003831c8463001c12681dd0bbe1a7a090c00708bd03be00381330241039e1cb877c81872bec59885b1165d02d60948626815304dc2a0869d06a101962798c2a80c7148c3874061874214bc381829f0fca095412b8e3b0f0a1a7434b869b066608fc2a9856b0ada039c0ee823100ca018403180b501861eb43f9816f013603bc0f787d70f4e1fec3ee85bb0b6e17b423a848d0b2e163c57a8acb01522af23d3c0630fae1adc35186a50f4d1f5e14786090636063a073c7e50ada0e8471d87df0fce1f5c3fb80e70977187c30e8a9c81cf1f9c1d087df1c761f942b6856b0e061a7417987d70fee0a7c12b878501ce12ec401861b13f610d43f448038c362a1a3fbc7e5074238ec713831b09c62eec10281690fee0a3a3f4c56d0a1223643ab886c89770e843c287e50ada0a7c12b87030d3a0bcc073856b09751f9e1d08785053e095c381869d05e6039c3f2856d0ad61f9c3f484bb94f627ac4638859097610b42a047e98fca15b414f87030d3a0bcc11f885513fd1f9e14f825707421e14381869d05e6039c3f2856b1c761f9c35186a511c6255c49f88831062142425347e7903e1f921b4c3a106d11f5e0c787d706361d140b4828e8f430e445b387a11b75095609882548fcb04c4381868d8d3a14fa17ac55f1155041617a8104873f0bf41f74391873e0e445aa40e782620e5c71d80e70416070c3ba868c8fbf0cc438147d98d2617c2311cda31b32188c68d47d784e60bec17686828fa335ac3e5cd7b09022cca3e0c6710cee35323dfc1670c8e3a823dcc61b132d1ede42b8a970c362ab23dac57102e236021c0c47907011d4e6d98dbf08ea374a37ecdbd1ba211fc6ec437d80f60df434f8752817b02f42f083ea8da337bc2a0438780fe1b441c3469f8d3e14ae2958529005d1b4621386d088cf0e5c20443b5817602dc2d3407d80fa1bf202fc1e5076a119a021c05f008621e21a0c17106811ebe0a689e88f0324542ac890a8e2737543398d468ddb0f9c19d85c681b300cc06c8ef28a4f35dc3d78d66881b1a74292852703ba1032373c6970d361812342c56b13e214fa22bc10d05a602040d7442f8a1e1bb21fcc61d0d09004e009884c87732e0c3c0413b8056006409d4341831e3602170c61d10b506ae0d58a36846f0b941708cd282132a1c3898868820b1a5c34e862c8183041425440a182120672032c69b0d2e11bc032823710ed0196370846b0176033406088750ada15ac2a9869b0d2e1a742298065023e1ed421786350c7618e43198637014221041dc854106820cbc19a842d08ae0fe454388c113c621446ee875687f31b9c28e86a907f11b9e52f88b313a2212425fc50f0ead115e22b8af71c8a293c72286e71162091448844578d461ee435b8e450887187453c442f8f6a15ac2b6806508d6030408f846b01821a742298065097e190c2a08443085a0cdc2178a630aa61aa43db84568d531aac4bb442f8aa61aa42178ba514a510be2a9842e897f154c22987bd0f7e1f043dc869d13a6150428484a1097d1f0622987b914b91efe531858f0f7e20ec4fb47bf8f8e27fa3dec89715151ee635187b78a3a0fe23dac06508d6030408f86e109f2116c2b6856b0f690286603870b01411ed65208a7514ca1a8c3da8e4714e51ed634e863514e215042168ba50c7a29a208fc11f025e00ba1c8c47f0721178e257888c803f178c00f4411898610422bcc39b111d078e1c587d0833f078c0cf423180be08c2083c339020d151e2b58eb887b304ac1ec41878832108c2a041858af20a3a054c185030e151a005ce791d2e002c05447b1809a106c26a844a8f5f11fc6c0457f8d2a15fa2fac1d917b912163d785f5090a11f423b8b448f5f32843d7849109122d3a3d7cda5092e2d02342c6b70d0a30ca107c319041e102a3cfc4371c311e662e98c610c060bec3cc43d38ad60f4a3ccc4fd0cd110c608684308f2f15bc405445f849e117a3cac2fb051d06ae08a81aa8f1f2aac559864d15610e1e1c387ff025a38ea162c087058901d603a8e9c8f1b0be413943ed83ca0fb23bfc34f0d2e1b0a346c04102dd1576286867e86d308542d442838d1a17a20cbc4370a7103c617e81ed037e13f4078877e829b10dc21a89c481e30a0c0cb81bf0aba))) (q (q (ReplayFast.packedGroup 6 0x3541b04617872e185c34b835102c605942fa84710bad185e1cb86c08beb033474845f19c7a28ba2e6c5cd0ac2155c52245cd8e62286a02fc62706ae017c75d85cc8baf0d843e845d18ba2186c30a8a8c8bab056c60f45d18e96291450d879314ed158e1b0837c8a9335ec59784931ab514f621b85318ef2179a227c12b089d0ffe29183ff0836162228fcc3b0d6d12e62b88ce4889f08340e180950e7a0f4c2b58c470a8510ee4d289ad0d4226721ffc5230a620982046c0bf01190bb6176827286e311bc211853c863b0cbc18e41b9815a06e2179c6a30d5103061b880c084ff149417941d180b609fa037c05d00dd03de0e880f687c7005c3af4365839a0d921b7c36f09710e2e49187d68553248c154437d9ac235ac23a8d7a86df15942b388a080c30e541c5806086a710cc3508c8714750a1e136830f050d0a6e21586950c11060e20f8051089d02fe05f870509e102fe10886b5017e174c12c80850c7a10b4321829b073620bc702889106ae04343ad841906ba3184325826d03061cdc1f780e708060bfc0b8836e83070d74325810d0c7a08440c187990b7e057c1a9436f8cf60df20c1c3e30a721adc1be86a50cf60dbc49c4149863e0a4205fc18309e21ac4196826f070a0dfc05f8383029208ea05fc0bf09e10f8e35a8c2308750d6e21b893c853b10dc21a897a84e3087414e851e830708441ad839b03061ac4196826f06fe0f8c1c18061029e36043e1823f04e10f8e05f818284e308441f18b7f04e10df635b86870d4a14d44a7435b83061ac4196826f070a0dec1e280bf0f861644030823f05ea0ffa05fc32d0d620e14137837b06fe07a405f8e0506b63b0c19cc14b050d02fe1c286b104de0cb41bd8339017b02fc05e4339870a38ec126832d0d6209bc1bd837f03d2050c2d480ad0672077411a837d084620e43b1860c83072bf410885490306018417a86b68a9338a42a482f58abe1594506418395fa1aec2af856505ea1f840c18a0c87ff08441ff86b70d121a8c4c288ad075e293217ac9ab1bc2157c2b38ac105ea332c4c1455989b2070a1b7c305110104ce1b78132824b04940ee835686ab0cbc28f821d04ae0d52236c39b094611b22a4c2110d6d13c61088afd0d7113ae3e08712897716343d2446d8f5a00a412a42cd859a1d22207c17707ba12a218ec39b063a189a134c39b0432039c13481e90f35103612b812d053d101e0ad85c487db0c543f943e3944a156452743dd82f203ec0bb41df83be158c41142d192fa252c51188a319962692063c31b05220a3c06382f90805017e02f81e50df20d42099c137081903be0998257049a03ba099c34f06ae04cc25140ef81de128c1a842b789e217d211ec32f1c0a08f41f68e14847b0cbc7028309077508e6321818e823f10b411f811e8423185c30f8211020a08e44b586a50d76157c52b42398c7a084430e82d0835f05ec0d742118c3a187c11e8211056e157c3228a4e84230f741088239047a187430f82b70abe293c3218495091e273c4588757108d0f7611e861f07ba0ade30f823d056d0f8612c872a856f041415b43dd8abe159c523438b84b220ba11ec641047903e607c84071682122c5a7436189d62cbc2438d64866f1c94534423d8c7a08f20f3c1e70b4d08f6108823d06c208e419b43618c3a08f424a855f091e22b431f861d139a1d5c421423d9be2187408285d084230f74505821106c2096411e872b06c108f61b0821104b20d841cd82110cae190c70b8a1d085a38141a783570d3a043402885390a6e189428c80fd04790d861c5810507ba187c2b28360871715941088ded047e0e2c32b43dd8c7a08421c5c42d13e90846108838a83d7157c2b28a0483730e6c0dc812903d50e2e08287e682cb057c0b28404862702ec18f424b8ba6318420c8876820b187c30b8313020a2aa208fc00f0be21a642ea85d7023e1502082c38b062604142e9871f04961c0421f840f0a790e2e30f8313146a0c4c3c58a6086f3096c127802e86a7195c31b85c104ca1e62189c63d02090b861c583df028a0de20efc1df1441097612e8352820b187408282d18c2e2a4a07ec83f01fa162209cc3e107c6033a092c1390249078e20c8874830f169c0f38588825f07bc2e2410585a212ec0f18549020a12ec0f181870aa604bc108c5650fed04be1c7826f0d62050c007812e820b12ec0f1818704de1ac4007838f06260f1408288030ad60564036837f0dce197432f86530fee11b408a821105c1078e1c4831b06da218c022826f0d62003c0a1831303c601b411a83dd1052033a168c2d10c3a24a23fbc61d1451061e0c385498c3a26d20c3c4bb030e0cde2b3861d0529061e18983c5071e1ad4358826f001e0414401857102c60564035837f01ea061c19b4313871e09bc358800f1d5a22741bc86e709f6051432f80cf062601b41b642d1871e09bc3588143001e1fda082c38f04de339435881430a920d6400783c5100601b403582350e02164c3028469006a197c1688335020a28ac6138d0f1cc23192401ce4106d91ffe0f680ce8fef0cb42d482350fed04be38f87390a7a04bc11a87010832164a3fdc2170cd90496092802e8bbb0f5c20243398d6209bc1c781430b5217720a1c33902851b4e2cd86d28b230f5c1c485908fef164c01a87008b53095c1a9421b843616a23f9c3a10ef5) (ReplayFast.packedGroup 6 0x279a073c8c70c362352068c7b913190306144896e80c330946a9835f19c5017e22380f8809f0b7c63a804f00be126c247849516890116030804508f612346c940619b122cd42408d86809f017c027849109122d9a027cb4b092e36ba001c04f07be0e54027800300c23a1c140845080c3000c0308129072a013c001838306ae0d441408333041610242548172809f013c001406180c215c2049c133088d017e10d805f091612345b5405f96c6124c6e9404f841604a40604045966e11d459d400380c2000a021c6e106e500f61348b108007013c1ca805f008a0d5c0ad874507be058c00186370b8a0d02001c05f072a01141ab834f0d36013c34b816307be1f0c0ad874503a60cc402180030dc2106c25a84b70c6e00f4204877b0d7e05c4049403d84f603d2001c05f01a23a841ca804506ae0d3c027816307be38140ad874506620ccc34e86210c6e18e4205883f007a111c13d82eb0b8a167c00181711b02039c062848b0b5a187c22140e7999e36b45e388671a59034631d804e81271bf416387530c36187c54f404580be094c7508045009d023603f84b108d9011614083950ef60f7c0b8857101a20964022818f179a18e42238dd31b66132423a8dbf17d613ac3d7404585020e543bd83df02e215c40368253049a096413c80450296074c2368639088e02343708270811b176414d84690806024c38b86330cda102a044c6950855017e02f83950522103402f87c303a6384425183310d360e54702829f009e0c6418a831105d618dc1b4828d040e09cc04484850dc21804319408982be15c4073817503da170202fc04f0c6a093412c840d072a013c02f877b051e02242b88171027a02340e98215040a11b420181758bbe0be43c680cf0cc611a425a86030c721a543f4413d872a0934044825906da04f2044cc290b4a19ea02fc259081a0e5413a835b011205e410c8205080205c40ba834d043a074c236831905be1a84114818f00bd087612c8687027b063c09e417981123ae41ca808902f20d3412c879b080a103c1bb821d049a10341ee844d06b605c41ea408984b20d6c13a8319049a10340278571110e18e407380c1088e04741a6814f06ea074c236808901f203542e0408981121a2434a80f90dc2019c234863301262f921bac31104ea0c64129824d081a0e542ee82e106fe15fc5bd87170d26073c23680cf096a10ac1b9cbeb0c650da631c844686b70e542d285490452175a138cd771ace11d46ae40c59bba27ec51980c5150d09a666f848119c508ee1ad8942843736cc6d68499168d081e1cc881680a718045f5404f80a60e5c027820701a30e5c14085d50816100c71d8627040a0e7c341404f872e014c1b9805301a204741cb804f069a392443f87cd04760c6c126815f051e1b1c0b8821b0cf60dd4226827107a9086e3e6839706360a3c17c823b040a0da408e836d03a6077406784690cba2e4a068c39706a21a5c06880c1040a08642b8817481830e5c0608404840f0d5c0ad84e282eb38ec0ba405387b6014c1cb83df04360d9c3bd828106ae04340b18d81040e1edc32183ef04d1086e1ed83df072e014c2e68571081a086c3e18e1106ae074c0ad846d080a102c177827b040e1a946c08aad0c2a2a8a10dc05307b60f7c12c821b152e119e52d8793145d0fbe517843313ed0f7e1cb86c70d82058c34b8e3087b70e5402983ef07b6039c10c80c1021a0d9c23387c31c220a3419883df0f19119e02983ef07b60d9c12c87b708ce1af451744678f6e0d9c35e8a5b0f262a5a1f7c39500a617341f784670f8638441ab8291051a0cc4086831104e60f7e05f83de88cf014c2e683ef0ae209643db813c87df0e5402986c10fa630a44108697069e093433d82ff0ba22aba1efc5f114b505d63a38174851321944ca8b8f14dd09a629c8a2e827b0e546c0405f9b662dac2468dd280a7017c1cb805304360d3c09e83570662056c05f820708ce1e341444207872e086c1ab813d1c0a058c10886b5062236040b880e7040e0fba10dc39704221ad4140877b0f6902361cb877b08ce15c4207405380be0e5c029813d043609a42a9808c84370e5c09e82110d6a05c457f405384b20e5c02f82110d6a014c10c87b480a7017c11f83970422014c6c08b7f03d5014e129824d04ae017c10883970d6a15c43bd80e71d760304709834d023a086c02985c10ffa153a10dc3970d6a15c407380c1023a1dec188821b017e0f7c359852f01f10f7e1cb86b50ae2039c1ef86490fc6136c3d684ab019d081e0f682068d4b1b9c07a84690cd11a8618880cf08d20b7a344c52f0c11052e1c1832d0d62052c1bf46878d623ab2297c03504661d82226c32d0a5e00d4119405380a6106c128844c81830d44060816e8cf70a3c3c6840281f303e43d0465f8c2a186c54945498a92197c24c848b1651197e599848d1ac113ae2758ddb1a9619d46e942c7858e2a22329c69b0855192e4c888ca82cb25f414b88a280bf05941ed86f707b6039c1cb877b043228dc436805f021a189629a851714c5185e14b88a687b70e5c3bd87890ade1dfc140826882cb0e5c0b28a8b156615c40b8850f1aed0d863b38a9e82cb0e5c3638bb10b4a0592163c6f314e505961cb86171c660cbc702811d02be058c0b2840b07b60b1c0cd81990d821a5405783610dc2175a1b0c54f0b06)) (q (ReplayFast.packedGroup 6 0x11431a80b3088e0282059c4f10aa20592050c00309e21544032802302260f9c15e8d8f001e11b401682b11a2613c42774045808a190c011873b0006011431c84f1004615440b2811309e21544050823f08ce2dfc3b4861b146902861ab834f021a0c8413f84370a6e1a2c2f387b70f720ebc07340458046044c00183e7008a208412c8357069e1a5c198863709e20ac42a882690cae1d6c20c8c6106ba1e641368777063e0abc2df404580461cec0228023022628a40508845153d02862ab856514a101160118113008a028405986c709e22ac451b818f044e27fa059c0450d8e008c08980a1031e02cc11f8174823b15442b283aa8167000c050818f0046044c223804500ca0f9c1ab834f021a02cc096829d1b1e12246bd40a1808a019405180230226000c05085a309e215441f38447057a2ebc08e823f0f9e17b208ec357069e32ec086869d06421a5c3f2827f1a2614dc15d868b01ce179a022c0230226000c2a9856f008a13c415e81a5187a186c3dc80e71376332c4b941138ad60492050c023008a04942d18065088e04fc12680a101660d4408e8113046611ac2e2815b090905d62f681d3047502ce34e833306e5028611f800300ca028c1f380c102ea02cc1a880a1034e159421b85ed175e2fe4634861b06d102ce11f829f0d16043405984370a6d02ce4a980b303a717b461182bc827f000c02285a3024a01941ab834f021a047434e8373025a069c2b28437027e14da0d3c953034e02ce30e80b2834f308c51b41758aa218742b28c2312a504b622383e7034e154415e8d8a824b04c41634045804615bc2b58553008a08fc060c125053e0af434585ed0a6602ce30d8a32808b008c2b7856b0aa601941ab834f021a047434e8373034e0af427b4023808a18fc06080230d8d019612b85b280470304410806501662a7402281410aa604b41268257004629f428785b502ea19e40cec205153102ce03280b301820504096823f0fe228b45528767155103f60b1833102b90116060880b0006030441080fd0d821a5c71881630d2a154c05980650b16111c1f3804503a503f60608553033a02cc36086ad0d2e38c4086823f03b5011602286e101f9076e3f8835b145a10dc2f541d385a20d4c4f6419d81820d3c34b86c5025b0d3c198835702c604b40aec29105da0a32096c1410181019631c806510160302032c0c101660194096824d04ae05743d6412d9042111c09640658182076c41080b3088e000c016802b0032177c05181d30282010c03284b70a5210aa032c23f07ce067410c804502c605a40ac827916ea0d04032883284330f9c02287f102c605a45ba886083a7000c0ed80190182208405986350056154c1ab834f021a1a741b982190876074c42d875914f908662cf800307ce2084223814104e2086410e8cc084e30d6c29e874f139108762cf85e504323632096c357069e04740968163066208cc23580f883b7030400188210166050414e41a583b628ba0b2c98d12ce2a5c19482de822700ac01384b70a5620fa060c1a504ae0964126823f000602cc2788551022605940608023843a178c01187ac8183030454f8769146d05960d2824d02260ac427880030aa202cc12c83e7088e0db40b88d8b02ca3462089c6350006069412c80b304ae093411f83e709e215441388ab305620dd41b08351023a08740608113153d0d862a8832106660d8413f4375888e37746c48d1702cb0fbc15e836f02c909c600184f10aa2069412c80b307ce18e4223836d018a366c6c482bd10f909a63c780af09de34720d2c1a5069e0cc41908357025a0474086800301660f9c134863d09e2154431a82b104fe09c410e80c105be05c40cb4271888e028c1b78cbb175e362c1388d1286df10cc21b89ea857b10d421b89c684d306941a7833106420d5c096811d0166000c1f384f10aa209a431b8ab30562190c15e4269800615441f3826915660ac413f82bd06c308741b080c0857b028c6ee8cbf1b362ecc68b827185760dba134c0030aa20f9c31c844701462a7c0628cbf1b362ecc6c485e506de0af433f814c834b0d3c1ab812d023a0434059855302be0cc4190869d00061f9c2a881a5043a18e4134827e834b000c2a883e7014609c40d283730c4a09fa0d2c1730b3e2ed464a81a510d90dce41f807f096e11b21b6c0b30ae10b7e4c683af118d09fe16f88a684e30ec44c488370e9a25e20d3c12503a6391461d8a28824b18741fc853d139102ce00183e7026220bc1a8824d0d3a0ccc2788ac50aa202cc092827f04e22e8405081730b3e31b45fe8bb5034e21b2138c27f04e220fc2598606816702cc1dc4369834e21a21adc68b0b9214d4516434d84f203d21a0c2eb1af60cde23a8d8e85d711fc23c8d8885bf28bc1d7897e853b162c2d082890b92179c2c08437053a24f41e3899a85a715443c78d56858f1a341a8429f8bd2186c0a685ea847710d411d42898b42184c2c54271805612dc41f41998332171a021c4710c22010a134c13f0a6908962f68a9e843b178c112802e84372acc5588a9f02f22dfa10cc175058d085655889ff146e140c54f42078bbe18ca102c64d1525074e5128bd914cd05e63078619155505d60ba81790c1e0cda0bcca6d0b1e29620baca810c1e29f20b9ca8b14ea163c531414b85a618ec316413d88ea36d2099ca230866) (ReplayFast.packedGroup 6 0x4e01180130372010c19787090045010e01180130086305c0774043809e010c009802300ca2084033852900da02143c283510c921a5c25786c30b06017c2de8558810b04a4011406d818203542c1406780ca004c01181290ade067a032c043009e02bc00184f107ce0b4a027c0230e12010c00980230d36073c07780190af204a4228820d0c72070c166809f008201b2021c023016a008c384800307ce004c0a0802307c215e40948451182e083407781c3037a1dd40b78279008203d431c8751083213c42a88d550f6e034407382971a26122c68b4013804602d40094027819a2ba2009c023009e009c3208023004e019c31e80130c6a13c4021842d0832021454f8bd71555010e01682b1000613c41f380a90c7a019c2a88a9f02e215c46c58d19086e02e2013c0130006008c01386390112190c021842d0126019407c80c50c36184c55440938b42162c30980928087004c01380230112010c06440f9833a2a72064c00307ce190c31c80c9153a06746ab40c9815218e4323875100060f9c06480fd086e363c68986130c36192c55040c9800601961f38d568087008c05480270c86022400184f10aa216842c583ab0b920e7435380650a2e38f40218690818b17b411f8450817328bc30b897e8127162c5d685a08113004c01386430046000c27883e7028215440428419015205c42b88ab3153e186c6d0408583621c22021c10d0d99009e0448027084a106404280230152000c060802d0026010c049857907ce0ac405c80c50cbe2a72062c61b0c2627bc0a68a7f0a12362205ccd8f1b46188c099843701f9024e001829c808702240138425005a010a044c0270832008c054800307ce13c40a081710ae20222021c63b008502262a880c51b3500ae2ed80890c05009e01183e10046009c0158447026e1e14324406d81720612015c02b00461c2402fc69d0ca500ae009842900561f244108023083602a400183e701f2162c1d585a1051210dc6d4845d073900ae011841b085201b2013c0190056009c01680130046017c103863b055602e406480cd013e024c2d3845e80cb154c03286c480bf004c2ef805f0f92008c20d80a90c6e000c1f3829d01f303e41758d870916364a07ccd95066e3672036c0a9010a15c403640138046004c027c36301dd004e009804f09f60504238404f8046004c20c80a90846030400183e709e215440278112818301fc21080ee8027004c31f80c10046004c31c80af01f2136438481290d3a1a5c34d83330402160c27e892a81f3008c38481290d3a1a6c476842b01dd0306009802300fe03bc257802b09ae024e094820080cf1b04032c6970e29013e2c1858909fa079a009c0131042019c01180650e1204a434e869b0daa111c21588ed0ed5004e033800307ce008c38483e10d3a1a6c27885510026024c06040138006008c033804f09e215441f387090d3615e419884f10d3a04a41f080c1088e004c47886810eea0274147816f05f609cc32e838c818302a421580b301de003c6c7404f80460f84027806d81260282027c00300461144094857907c21c24033804f088e004c47887750c9201b404ec0410df501b6036816f01ea09b4330838c809f1a6c34e842b009e03bc0e780ae809f02a4027408d8bb60a6a03ec2f1063d01b63ca866b06260612033c0230e121a5c360802300fe03bc02fc41b0142008c03f80ef083602a42b8404f869a017a011c00300ca008c2f08703063a013c033806d083218e411e80b90136136a036c067009e008c2f0831d00560cbc001809d0c7e02340cc81470a52160c25680c100da033c03e86390d8e03e207eca350f6628c207cc4f105ce178418e832f01f21acc0c7878f083e370c6ed84771b6903e6136860a80fb05f403e83ba80db01b410b81768183013c04e80670046000c31382e71c4e1c0c0328639047a02e404d84db06aa03f4136860b04da0bc4377408d8006008c027870301190276033804f0046178418e870300060274046c0c901190276015832f033214a42c185a7019a023631c823c80cf013c01185e1063a00ac381832f00ca000c04684af047a03240cc404f80460b9c71381090d8e013c31a84f101663814223823f1aba0d9c5ed8a510aae289a027c02305ce389c04e81090d8e0cbc2f0831d006a108c2238e05047e01943598067009e0a0427880b3018203e424a8d5a818313ac0608a9a8213008c31382e71c4e058c223854881fb15bc35940f9888e03e40598d6081f305d40f5409d80460b9c71384470c4e0274050c0f9099e02846d7847d1b5103e63a983811b5a11fc6d340a1891211dc6dd409d82c603e2022ca1f146614344e34023804619140118253008a1dfc01182530f0a1c1c022814101f9011601186470046190405080230f0a0434129882f00060f9c2238109008a13c4059809d031e1e3c0578db4813b1c1c19886970d3a1e141298065067e17cc08e809d19750476092811d029504961438163080d027615a830f013a0acc5d78d130076088c12487230dae39b436f8cbd17d233b413d8b34823b059c14840a18046191c05041138ae205c42cf81731b3d04262c583ab023a065a050c02304a620bc3c2800307ce13c43208551088e0284059c2bd06de289a050cd89018a37740af81091921011631d80238046011439d863d008a18fc00180230226)))) (q (q (ReplayFast.packedGroup 6 0x2e5c3708011035231fc0b4803c81af02ec26a8c070c8a1ec2045cce301163392028c00f17ce06a4008c051001e2f9c00880f31836338c058cce902b21254672408b88fa011e3708cde802304fc67180d7001e2f9c01c80111622011c6708e6f0e81011e00886e1007900462a98135085a338c06b800f17ce011c0b48c7f02b2306c09b8cdf09c202c4670841b0116072401c801101ca1304185408b80fe338c06b85ab0b62339c27a81171896142402c800f17ce00e405d808b0ede03dc16a87ff19b502c606b8039098a022c05886eb1cf217ec2a58532826f04d40b48c7f02b2306c0e48ce3001e2f9c1328ce70dc216c467084c5002104d66718133825a3372097c16918fd046e60d80f3003902d62a2854d016a339207fcce301fe10640288047089221d431f8ceb19d21cec1088671156503fe6718cdd01fe046c09a81c519ba16ac671800f17ce1b84670807709be130c0b48c7f02b203840088c1b172e01643df81a1045a2f4438d87210eba1ccc20885130c421944337873719d5046e07f8cdd19c6046c24681691621046e07f8cdd19c631fc09a86e1016a33746718ce10986137c03b80e10b56003c5f380bb00b207240088b9700f21efc0d0822d17a21c6c39082d50eba1ccc06784110a2613ec3288cea81ff3374671848919c9028624b8ce4801f003c028cb1119c61264674400f80a2003c0b1812e80a3056c63f400f80a2058c588800f01423372028cce5001e33742448ce2801f0144672800f0266337a028c163007a003e02881371cfa003c08d82290ba603fc35681710971046e0018568801f003c08d813700a210641f1802e827b04f46724137826e04fe6728ce3027b125467441378a7633746718163026b12345884133890633a2007c00f19d104b62458ce881e3055460d40eb99c619dc67440bb99c602ec0688ce90916349466e40d199c6337c23f8ce8816b056460d40a1892633a2034c38900d10276302860909f60bda049c3c50551023e1fb81ef016901962c785b703de15ea012c02502a1011618d83110742082c096813504f6024c3d5804509fa03c404786d109fe1a5421c859e808b0c6c1d0820b026a024c140831505fe21bc03286c71c4a0284216809d00821bc4223863700fa070c08681710f1e011204ec3a100ca04d4363831b012621bc11c83a100ca35ec1d080931ad611f41d080930a4d01961d0820b026a101418d83190416024c18a886f026604dc04e813f0c86058c0e1817b0b1a01946378285031e136431c86af0d3e15ac0688dc3027a375a068c0fd17c629a2032c0cb06320c441f480eb00ca17d45d880d10ae104fe0b1820b062a0e84049886f06360c6409b809d0386064426c8643050a063c1be4137841604dc0b181bc826f082c0508c1309b206fa099c3a1026504d609a809389f207e404941358742175a078c15701e104ce60c81ed0f561b42049c20b074213e404986d0825b082c03f84f50da20e84049c1ed080900961eb83890efa0e241eb840504160f5c1c484031852000c3a18293110a0bfc0128637025900960498389066a199409983f30da213e401282810bad04ce08283891b05024e2c8830101262e440f7858d0266000c0bd8c2902e6116c43681ab126904ce3188742825b24d454f87d511b1041e31b8106825304d43874125847e04866f586b881c70e9c071411d81e61b62089c5531c3104265968b310aee2bba083c22f0006097a07dc3a10e5903e617a86f681eb2ac427781c7155501a62e988bd04de164c27d8069062218dc334406984de174c45e859309f618dc4278402806f00dc03440ef90b624a408a8a2881db1454086873881cf1a3c55540e38ada168a01dc03b01a615d206dc6cf0809034626c81b68193038c06d8b2e818b0c5405ec3a1017902d670684311d4901b62e486ca804b009405a806c811b04ec237402589e21f0c03e80250a8e0232012c4f107da1f0c2a38105004a1e0435e40258ee61fbc4548115104d005e00b802480170d7c0054043874e010a060c2e9056d02fe01f81d0804b0094090400b85ca002a032cbe10da60192046c85b1252041451481eb011902e616e824280fb191427880b9017e0e3c31e885f04de22f414680ed00f902fe108816a817b082c20540b980da02d42a382f500d902d62b380b4813b058c04e40b58abe292a046c1150a3d02162b3855f121d01b610886bc80271c3c39c40038026000c2f0832f00da0e14358826f16f638ec43980fb049a098c12a8387006a0232022c5391466011433e40038026000c1cd806d065a1ac41378b7b0d0e16a40a18145017a0fac11a82fd0c09004e0098bb100d9004e009863f010a02d405f823f04b2086a05ac63900270e6c0098bb10172021405a80bf047e096410a40b98736004c63980850c6e02d405f823f0c6a02e205fc39b10e6004a05cc18f044a0b243978a9e816b04c41cd8e3b002502a62af8a408113041435c408580da0e6c04281311c750216042806d073602a400180bf04de1ac42ec8107065a0dec5bd81e90aa61ad42d480bd01120774118803502e21834330866305421fec2e14089865a0dec00185211c0a3b0c04440a980da024e082816a81130ce41bf408580da041435e406d8736004a033c0870581019628080ce80bf0334139404f8a7e1a5421e40438ada1b1a011cddd1565) (q (ReplayFast.packedGroup 6 0x4e421480cf0b8e0be434b8135026618340bc8165008d05f60ef807983c601e435781330f7a04bc0be819b008613d435f81e1077e0b2c0df417d8c8a004c28a80e1024a15543d440798c76064c0bd86af02661ef407f807902f9078e0c881e30d5e04ca0f1c6210f7a13040f1807980f204ba0f1c1250a3206946fe418b826a14343de410f821e35b204cc18b09da1e9c04c41df83260776106809883a705ec0e940a38146083c04f41db80b2066a0ebc437002506e607680f1048a06e20e9ca55032507462458bf4838f0ecc0e381c50006073e07681150235071e2a38124838b084c02285c0837303fc07882bf026106de2e585eb187a186c039410f9af215dc6314107821e1d5c08341b18eae04f2063c3a3018d06ae070853e834f05cc3098012834b1ef42c7812e8297051c279814a834715cc296419f8ae612f2021c585008506762c3804283371624021418d831a010a0ccc59b0085065e2ce8042832b065402141938326010a02cc5290085000602c8000832318ec07f41898c36061e3218012830b000c076411d864a0c8c08e4181828e09140a5417d824a2954099417797a604ca0bac191008501e607f87c700f2010a009c013153d01f6009807c80a3004c028405f8026017a00ec013003905ce0098aaa81cf004c07340f5802603d20b8c013057901ce009807282d7004c3b6416780261a3a011c013004502ce00980b282cb004c3c7415f802615420adc0131039055e009881a82a7004c52f4151802629220a6c0131225052e0098898828f004c47d41458026278a0a1c01310a105060098824827f004c46a413d8026230209bc013137904d60098ab28267004c4ff413180262662097c01314c504b60098976824b004c51b41218026265a08ec013126d046e009886c822f004c459410f802621ea083c0131059041600988488207004c519401f8026007c3218a9e81ff004c55840fb8d5607dc1918d371c560d1c1208247079e0f34086810f07f60c1c07d80430bfa154c3ac40fb8a3a1f746f286910a0e105405a40f78546033a078c01311b103b6009893481d7004c0118d7c81cb0ab402140e18a46010a06ec5cf0085035e2c1804281a3098402140c186061d5205ec21301f502266af8d590aee3172006cc2101da0032041c50f0ab616ea009c01309e1011e2e5804680f3064c291807880fb0c941a3830d1d3e04340bd823f01062aac32b864304ed01e61ff870a808b011405e407780ee0f42009c00301121a8c48a8079116a041435e863b002501e608280890d461dcc529807d047e01e2000c001168502fe00080c08177000405f40b98002393a05ac0011ccd02c600087708153000439f40a780021bd2050c00104cd026e0008e508127009c35f4043813629d40218a690c7a1e5c5398a650b5e29b4217863714e1010e04d8a750126010c50c879f1481026e26680938aa602a44058a748117041c1844085810a34cc33b8d7c810b19c43398d3080f3041409040018006000203bc6c90ab9017e3fa8ab080ab00bc19d862e80a30bcc531402d88de11c4016805e802713c417a8051042222543f0805500fa08fc090891502620974128801280ab0bd42a9821114ba294c61e8b7f085a08fc2a187df021a1fbc48a405183be0144086800304221fbc04240518aa608442b3805115820cac14a40518006159c4908211024a01f2026c003126500a675281a31c19005e0148016808f395c33c84c30bcd00f612287da80670c541eb8389080500764de8a8b03ee21b2008c6290a81003e6718133007a2c4467180a101a2106423588750452007463f808b02aa034427c8ce7007a2c4467180dd19d613742f9800f17ce00cc0088ce100ee306c0eb804d008e335c16e8e4e809b00f458880dd19d60044670807719a61fb41718c590e521962023c0d109f2339c60d81d7007a2c4406e8ceb0196033402b801d18fe00446708077001e2f9c02386dd1d2639d478284e5023a336c1ac840103360f940c48c4a808f00f458880dd001e324c5f3403d99c604f4097801d801e2f9c05d8047039a338c02880e10b622e5c0728cdd003a13040c081a103fa1c7473c803d19be035c08d403d80a22e5c0728cdd01760074260804d013e1064322844a803b338c00e805900ae306c0588b10803b011c67185b101c2004467084e9039a01dc0078be701720d9437a8ecb17a21b6c38c8e791d1206840d181ff1896007466f80d7007a306c05a8c66803b01445cb80e519ba01346718011008e163420c8079183600746758d250cea032c66b83f5014e01540494079817601445cb80e519ba013404d82b500f2040c4008153005e0e2c1d483b7043e0a6466940b981ca337405c8c1b01ae078c67582dd01d6335a06bcce319be00f423e80d6817301445cb80e519ba011c67185b101c2073405c8cd701d633ac00e8e790e3a07f40ff81a100aa08dc1fa401d801e2f9c07980e519ba007402340eb80a22e5c0728cdd009a0b8c66984d917f502e60078be701e6039466e804719c616c4070801119c213a40e68077017233ac07585130eca39e400ec01d03c6337a072c12d19c502d605a804681af0564672404799ce0344007826509f211ac21180470a8203fa023c4f908d6108c00881870b3d0046671801119ba11d4023408b801e2f9c07980f08023022c0078be701ae) (ReplayFast.packedGroup 6 0x1c0018025001a00440248067004604cc09a80ed023a01dc21680dd005e0d0c32b4033801a0384385842d0006009402480330882004c0db806880670034024802301c21c2c216813309a202043784025815601243238133086a04d430d801b987a0642003c02b0036012400680070d2a00cc01280ff025e1ef409a813301e2046c3c88087093e12840cd8063035d009631b802480ef01dc07884bf023500960098033004901de04481428067012400180ed026a03c40c48077030d001e0018049000e004c01980ed026a03c430d8077875a01a631c80fe8067001c009802580360092017c013004b012409980f10316129c08d4007804a093c12d823f000600442f7800d01da056c09687eb000d0096033800d0c86012432b8637004610b4222843f049603fc135813313be03840ad802e8023019c358801100660092008c077002218ec07f864700ce012403480130c3630f421a813280ef012409a401180ce012403480130006004449980731d3e0482008c0490006019c0348013071209bc30d82e100ee0534008892080ef186c03b801109e6045a03bc10f13150046006850f0ab601dc047858d034a010c06880e10266134c008408f8ab616d2024c63f0c6a012441580030c8218f40098171011e122c048814703021952048c5090f79023e0998435013a091408340498c6a03fc00186410c7a004c05b804916fd019e033864101e2023c31e8066811f000c009817301da069c036406780ce02440478165015e0e8407540918c86023c033816501fe05cc0018013034e191c5bf8073012e02f433c408f8a8e0032033c6370026000c31a863b01da063c02fc4f301e1012621a81808087038406b402f805e0654021400d830a003408d833f00ce0492006c049018a0032024c00d038a04943de80490036023c02f800d0ac21b8c086809104b6082c1d086430146070a048c20b0742195c32182cf0815017e04c866f00bd023e31b804880bf059407a4049828a026402f8012801b04f4024800d020601340b586e502a501f62b084370251003609b8049024a00340c2811b100e04c202cc30703ea0fea006c049023601640998003027a00343218013007b03b401e80f080cf04bc07680f90b2d0166092813d0092046c02c8131100e061202cc137001a03c4182808700ce0a4c02c812d0f0e2ddc23080ec80b30cd45bb83c502160f0c5ac80ec8093023c04c80f7026e0494099813f01e2016407f8b77078a01f40988335009101f609b813f01e203fc18283a9000603b40dc807d0025016604780910262016474f80ad01d9016607b8099024a04cc09f80f100b2061209fc63b01fe02ac30d822681ef18e407b401f8c8e004c09f8e9f003d03de32380ff0006007c04c80f1052e03b409b80f71bbd007e00f8130820318546b54099827a04d2047c08f003e006c0c2812502660404106810d0131023e09b815f0262023c0c2413d824a000c076863d002604f474f824502e31904078413d8c7a04f40988b65006a046a0a2c013027f0914078413d824a18f40eb413988ba185424e41298c3614c2087cb8b02790426216887080c704340314059848a0162031c063021a03840d585410aa610b401184d1099606a424f81430976035a031c50d07a21f74031401b8122006c01040fb821e04242408d6918be15dc6b140cf8f96121c23f8b2e8087066c3e28042805718ec01580ab8c8a004a031c0e1015500ae320813501fe172c30d85e7086a00aa028c641001b18ec03180510019018e19a8062801b033c09a80ff025a000c097801b02ae04dc08d8645002603b400680fb0f79018e322801b002604dc08d80cf026a03fc1ac800301da018c14987f5133e0594327865104de0ae41e283f507ee0c1c0f880a10251018e3228013003604dc08d8b0b07820eec031817b078a0fd41fb82ff003a0b0c39c823f08ad04a61c7800e819f000c3228013003603b409280cf086e199a080cc21025903de1228186819f073c09240bd827e143c09e40b7987a18d407f40b3886a2eb2052cacf181e121c600409d97b603fa04cc09101fe074c0de40959716004a048c637006902260d8814480ff09140c2407980fe066a01ac00301da004c01a8245003e04cc21a865480bf186c14140598c6e004a02ac0e107a5007e00d8639003d01261de83bb02f6064c14980a4808f10cc70c403581e2006e0c8801b032604bc28e817b1bf600ae3238132803701e43228013008e006c1df8293054e03fc2e581dd02ed006e32380790c8a02f400d863b03da011c009802b004e196a015c0ff0b960cd41e0829302ed006e03c801b07a601e40ee8079041a06f408686450026000c07681710cce049200dc04700f2190405e801b0c8a1a5434e83c10a360a4c1528089016e032c39b82030f3a02640248df90252016402a818300be00d401540898d3a146c1e082930d321a5402380790c8202f432285c70c8e0164048841d0a4a017c059808906d6027202fc01302ca017a048c0470d3a01e405e801b07820a94048809500aa08346fc4091838204a408081a280b3109c0cf404780f2305403c80bd0036025404880590332011c0cb80f6808f01e405e801b012a01640cc809103da011c09c81db0dd90166072804300b20152023c079017a006c322817d0c82004c31d81990f8a1ff40f680ff163e))) (q (q (ReplayFast.packedGroup 6 0x8a00cc021003a00640128a348047007451a4021803a00645068007002e143c00c801d007a1c9c2a981391459006600c801f8026212c01580068033001c01787270aa61c4200bc007003a00d439385530032288400b80210a7200f40098003003a10b4245848d004602345694017805200d400e8a210032009401e80130006005c018813b08de00cc219864313ba278430a801e8067001c01a801d1442006438687268053001c01a801d144200643938553005100c601e80a5181e2b3c114849317fd005e0038035003a288400c87270aa614e429a842d086e145c5218c1f002d00a63728539086e290a010c0290062001c00c850f0f060082018c00700521c9c0b1803d17ee074423f8bef04522fc2014c00700261cb4750872702b2058c2a983f117ea32346128bab01e607240d4803901a607ec38e871b0dfe39e437481190bf6011c1454021802600bc00e8a35022a21aa00cc1c7002600bc00e8a21022a214a00ac007003a1c9c2a985bb1441004e1058035000e102c014801305021014177801d0b4a0c5461486c1019e1a4c00a801918ea332200cc56301161b842388beb0c6600842fa401388160c5400380290e4e004c02081630385005e00387d90d81004e003801d0b4a004c614815d07c6005a009c007008a00a42d2840b0026068400e83f1088e158c23984c7006600645d38c891abe00c44444019891a0062019cb31160e2bec0618abb039a00ea00ccb2f1af200cc6464015800e0054202812702de30a42544013800e03a404f8c07003216940094029808a101401481e5037e00dc26b819c806f101401481e5037e135c0038727080a00a43ce816303ca16940658471008a03ea014c00707661abc01480da8067073401b4025800e0e94393831b004a05a4205402f805e000c00e8033121500be001801d005e10cc485402f800600bc47e403d8b4a001a017c02f0006190c49440358766001a019c0070e4e154c0018e19122900be31f8007000600741d98921005e01f4485402f800600744838437000e00740018907122200ae0898726804b001c5d88024805330a40034025800e1694063402387221264245847f1681007e6dd847b16cd00763fc80068037033c654401388de158a008c7d3000d003652c89d30166294a003c02b000e04dc00980110c7a003400d813301e2046c09a850b060a1d5c33f811f0589006e00886370036007c0c68013001a008c00e812b001a03740e1833d0049007600d800d000e0044070863d0046007c0c6801d036606d40d580dd02d20f641048025019a0522012c011001a105c2d380428047003400d8054803f006c009800d01c203440cd88350e150076006801b01c2004400e843f0e150076006801b01c2004c00e81ab003e05d4072819b09ea3c2c0dd804b0e720ed200fc00d0022006c070801f06f10076006801b01c2007400fc07b00f10076006812306f2004200dc01b002603c409a812f026614140f780110c6e03fc77d858d0b82069200dc63d0021004e32180118022004c00d861b026604d421a8003003a03b200dc00300360044009814b086a01342f6401b8022004c09984350035007632a8641009900460038137004a007c00e81050022050200ec025000603b4011801d034a004c01480f10023000c0768023003a06940088013048a13cc32a8345091e323a014c11702a213cc0fb87bb092a16e2012c01f025e046c0038051004600743de87a3026100760018007003a014401480ec803b06140038023003e04dc08d87bd1c5604bc01187bd0ab6007c003801d0262046c0ab813700520ad4012866f07960f242db8bb919861654288809a8053004c00680e1072603c2012c007003e008c09781350f7a00740414023830a009431f801f0046004c09a861b000e014402482b50052046c02c812f0a3a00bc6268130805f07640098283048214742cc8157026205fc40683c9006615f425280748053001c0288049023600a409840258046003400180ed000e0144070803d0261008e00180ed0c7203fc31f80f10026091400681b700460d2a00fc01f030900460178647005e190401a8025005e004c31d80ff025e04cc3de81350f8e186c0084035801a0094227802f804a00d409880f1012a0612012c003000e04dc08d802501da00bc027800700a23a7c014823f02be0c5c073404f804a001c0288130805f001c01280510092000c076811b0262004c0038453025e04d40608029078a057c1e5838f113e00ba014c02907ed01260038136807b1a140064025800e009409b80030236004c01e8134805f01740b9817908ca118c0174025804a004c099804d086a0122026c0f100fe004a024c0130c6a0272012c049004a004c02f818480930094009861b08f218fc001804d00e61952012c0250026186c31f813480670f241e58013026a00be1418241048e016419380b4804b114c003805102ce05cc01283c502be0e3c44f402588a6059c0b9800d004a3554019802f02da0584027403384fa00be59f84811b390096003805100260f9c0f9826f10220fac30585d90e6e03fc0388316804704340844011801a03840d6870a800f00342a3812f000e069402487bd026a143c0474007800e00440248003001a0094011863901fe03b408e802f085a11040db8012805f003406e810d0692190c0a240238066) (ReplayFast.packedGroup 5 0x5c51a850f0001002e0018007002e1cd408a810d003a1174008800b0d2a006c42d8019001e154c70c848b0001006600785531ad6019400c4003801e154c00189290012242c3cf8914803b0044007855315260024516879f14b1006e00785530f3d004e0098000800f001c00740198dc2035406b40138032005a003c56f000d003e363800680171b0400340098ada001a002c3a7000d00060038bb1000e16bc0038013003a006c0ac8c2502d232340e48d7b000234c4010800b003e003c2b7802308e235b46b284e70bf20024014800480030004140801b965e35ec00d84931ab60044114400b80261374698800b004e354a005c021003e003c16c805b003a009405480a70dba002c6128159029e05545978bf501b23232012c01d03aa072c61281551919008600e80c901be05a46464005803e003c16c801d01620284002806101720564597401f8026000413c8b2f00ae007c2f9826f04ea34c40648d7b0036124c0298d5b1afa02146928265004e35e405f8d52803f001c5d88279005a006a000c007003a1f4c5d8801f02b2058c0b48c2517ea32340e480f30002008413d8d308003001c009801d003e0564612816317ea03cc65c803f02d232340e48bb10fa615bc0078221004635b40128d65082602ec0008d53005315340498d78804b001c009800f003a007c0ac8d7b17621f4c5f584711afa009c2fb806112d9007e00f828c8047001c00e86e11aca15b46bd80cf004617e423c815902c605a40358bab14b2356c6128bf5191a17fc22c845509820442011c007003a15b431586e11ab611e46b24021800e037c65c803f1af600742b6822b005a34346b2822305ae11e40378d5b1ada0f8c315878d17560b6c6a9401f800e2cbc5d8801b0b5e00b200ec0070b4600746bb82291ab6123c6bd401d9aee35942418d7a8033143c1fe4017800e005c31e8a7d000624845d88965173a1904461401780062a2400b8a210032007432189c2803b288470d8a4a803328844908a8914fa10dc30d8c3d0bda2a14122863b1185005e003856d1496038c1d38a81002e1174080401784520dc200acbb1000d004e00383a3003a004c0128a35006a00740098a21002e07bc28780148027001c39380350aa6006400f80211c3210cc21b801314f9008601a8a4b00fa294a00fc00700321c9c0128553153a1e7c5304019800e1c9c0178553004610cc388801e802f006401084370866005c009c01d0026000c01180ef0e6a294a011c007002600bc39385530c8620f42cb89d28043005c3968025003a00f4010850f145a22a430a8023145218dc07e8678804700f400e8a2d0c2a01b40174021804a)) (q (ReplayFast.packedGroup 1 0x18f432180128003000c00e80110002294c309895d173a22d4323800c8003003c004800f0aa600044b4879f12a500060038003001628a45ce88a90c82) (ReplayFast.packedGroup 0 0x1400a8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25386 : (runProg 6 (evenMask 217) (s25386,get4 s25386 0) p25386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h76 h84 h104 h107 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25386 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4691 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R Z5753 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1640,(R Z7153 u104 104),Z1640,Z1640⟩,Z2658⟩,⟨⟨Z247,Z5212,Z247,Z247⟩,⟨(R u84 Z1008 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1825 36),Z7417,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u118 Z2908 118)⟩,⟨⟨(R u65 Z422 65),Z5374,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R Z6788 u104 104),Z1184,Z1184⟩,⟨Z2033,Z7622,Z2033,Z2033⟩,Z3418⟩,⟨⟨Z611,(R (R Z5550 u63 63) u127 127),Z611,Z611⟩,⟨Z1392,(R Z6922 u28 28),Z1392,Z1392⟩,⟨Z2336,(R (R Z7764 u28 28) u116 116),Z2336,Z2336⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4932,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5773 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z7242,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719⟩,⟨⟨Z297,Z5270,Z297,Z297⟩,⟨Z1049,Z5863,Z1049,Z1049⟩,⟨Z1879,(R Z7474 u104 104),Z1879,Z1879⟩,(R u57 Z3020 57)⟩,⟨⟨Z472,(R (R Z5402 u63 63) u127 127),Z472,Z472⟩,⟨Z1235,Z6823,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z7668 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3475⟩,⟨⟨Z652,(R (R Z5607 u63 63) u127 127),Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6976,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2449 u107 107),(R Z7792 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5020 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R (R (R Z5795 u63 63) u107 107) u127 127),Z873,Z873⟩,⟨Z1755,Z7298,Z1755,Z1755⟩,(R u126 (R u118 Z2813 118) 126)⟩,⟨⟨(R u71 Z326 71),Z5296,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6726 u104 104),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z7536,Z1924,Z1924⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z515 u12 12),Z5457,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1296,Z6856,Z1296,Z1296⟩,⟨(R (R Z2187 u110 110) u122 122),Z7720,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3525⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5710,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7023,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7830 u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R (R (R Z5815 u63 63) u107 107) u127 127),Z928,Z928⟩,⟨Z1777,(R Z7356 u28 28),Z1777,Z1777⟩,Z2863⟩,⟨⟨(R u7 Z343 7),Z5320,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z6758,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z7591 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353⟩,⟨⟨(R u76 Z586 76),Z5490,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1360,Z6873,Z1360,Z1360⟩,⟨(R u36 Z2253 36),(R (R Z7746 u28 28) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3666⟩,⟨⟨(R u71 Z740 71),Z5735,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,Z7073,Z1590,Z1590⟩,(R u121 Z2551 121),(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z795 76),(R Z5758 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1657 u128 128),Z7160,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2663 u116 116)⟩,⟨⟨Z268,Z5218,Z268,Z268⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5851 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u36 Z1829 36),(R Z7445 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z430 65),Z5380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),Z6798,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2041 36),Z7637,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3427⟩,⟨⟨Z625,Z5570,Z625,Z625⟩,⟨(R u84 Z1425 84),Z6931,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7771 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4947,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R (R Z5778 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z7254 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z305 7),(R (R Z5276 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5867 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1894,Z7478,Z1894,Z1894⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z478 76),(R (R Z5407 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R Z6840 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z7676 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3495⟩,⟨⟨Z663,(R (R Z5616 u63 63) u127 127),Z663,Z663⟩,⟨Z1447,(R Z6995 u28 28),Z1447,Z1447⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7801 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5027 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z5800 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z7314,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u118 Z2821 118)⟩,⟨⟨(R u71 Z330 71),(R (R Z5302 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z6735,Z1105,Z1105⟩,⟨Z1937,(R Z7552 u104 104),Z1937,Z1937⟩,Z3317⟩,⟨⟨(R u76 Z573 76),Z5466,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6860,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2198,(R (R Z7725 u104 104) u116 116),Z2198,Z2198⟩,Z3550⟩,⟨⟨(R u7 Z710 7),(R (R Z5716 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,(R Z7028 u104 104),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R (R Z7835 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4563⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5054,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z943,(R (R Z5827 u63 63) u127 127),Z943,Z943⟩,⟨Z1803,Z7362,Z1803,Z1803⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5326 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z6762 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373⟩,⟨⟨(R u76 Z590 76),(R (R Z5498 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1368,Z6878,Z1368,Z1368⟩,⟨Z2280,(R Z7751 u28 28),Z2280,Z2280⟩,Z3756⟩,⟨⟨(R u71 Z748 71),Z5740,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u127 127),Z7101,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4711,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z5763,Z799,Z799⟩,⟨(R u1 Z1666 1),Z7173,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2668⟩,⟨⟨Z287,Z5241,Z287,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z5855,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u36 Z1833 36),Z7453,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z450,(R Z5387 u107 107),Z450,Z450⟩,⟨(R u84 Z1213 84),(R Z6808 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u36 Z2048 36),(R (R Z7650 u28 28) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3443⟩,⟨⟨Z632,Z5578,Z632,Z632⟩,⟨(R u84 Z1429 84),Z6940,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,Z7776,Z2403,Z2403⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4957 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z5785 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,(R Z7276 u116 116),Z1720,Z1720⟩,(R u118 Z2755 118)⟩,⟨⟨(R u7 Z317 7),(R Z5282 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,(R (R Z5871 u63 63) u127 127),Z1074,Z1074⟩,⟨Z1903,(R Z7507 u104 104),Z1903,Z1903⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z482 76),Z5415,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),(R Z6845 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R (R Z7692 u28 28) u104 104),Z2151,Z2151⟩,Z3503⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5631 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7003,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2463,Z7812,Z2463,Z2463⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5040,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R Z5805 u107 107),Z899,Z899⟩,⟨(R Z1764 u100 100),Z7335,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2829⟩,⟨⟨(R u7 Z335 7),Z5308,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u118 Z1121 118),Z6745,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z7559 u104 104) u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3321⟩,⟨⟨(R u76 Z577 76),Z5471,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6865,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2210 u171 171),(R Z7735 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z5723 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,Z7047,Z1565,Z1565⟩,⟨(R u57 Z2524 57),(R Z7843 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5197,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R (R Z5834 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7378 u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2884⟩,⟨⟨(R Z386 u104 104),(R Z5364 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1165 71),Z6770,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z7606,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨(R u76 Z594 76),(R (R Z5505 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1379,Z6889,Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7756 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3825⟩,⟨⟨Z761,Z5745,Z761,Z761⟩,⟨Z1606,(R Z7130 u28 28),Z1606,Z1606⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4669 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4728 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R (R Z5767 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1689 65),Z7209,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2677⟩,⟨⟨Z293,Z5266,Z293,Z293⟩,⟨Z1044,(R (R Z5859 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u36 Z1837 36),Z7465,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z462 u12 12),Z5395,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1225 84),Z6812,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),Z7656,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨Z647,(R (R Z5586 u63 63) u127 127),Z647,Z647⟩,⟨Z1433,Z6965,Z1433,Z1433⟩,⟨Z2412,(R Z7785 u116 116),Z2412,Z2412⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5789 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R (R Z7285 u104 104) u116 116),Z1729,Z1729⟩,(R u126 (R u118 Z2806 118) 126)⟩,⟨⟨(R u71 Z321 71),Z5290,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z6719,Z1079,Z1079⟩,⟨Z1920,(R (R Z7526 u28 28) u104 104),Z1920,Z1920⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z486,Z5433,Z486,Z486⟩,⟨(R u121 Z1277 121),Z6850,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7712,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z689,(R (R Z5649 u63 63) u127 127),Z689,Z689⟩,⟨Z1490,Z7016,Z1490,Z1490⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7823 u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1770 36),(R Z7343 u28 28),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z339 7),(R (R Z5312 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z6752,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u118 Z1969 118),Z7582,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3326⟩,⟨⟨(R u76 Z581 76),(R Z5477 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,(R Z6869 u104 104),Z1341,Z1341⟩,⟨Z2245,(R Z7742 u28 28),Z2245,Z2245⟩,Z3651⟩,⟨⟨(R u7 Z725 7),(R (R Z5731 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,Z7059,Z1581,Z1581⟩,⟨(R u121 Z2544 121),(R Z7849 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5204,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z5840,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1821 36),(R Z7386 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z405 1),Z5369,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),Z6776,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z7618 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388⟩,⟨⟨(R u76 Z598 76),Z5519,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1388,Z6901,Z1388,Z1388⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7760 u28 28) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3947⟩,⟨⟨Z778,(R (R Z5749 u63 63) u127 127),Z778,Z778⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7137,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2623,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4692 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R Z5754 u107 107),Z788,Z788⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7156 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2660 u116 116)⟩,⟨⟨Z263,(R Z5213 u107 107),Z263,Z263⟩,⟨(R u84 Z1010 84),Z5848,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1826 36),(R Z7424 u28 28),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5375,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z6790,Z1191,Z1191⟩,⟨(R u36 Z2035 36),(R Z7624 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3422⟩,⟨⟨Z620,(R Z5552 u107 107),Z620,Z620⟩,⟨Z1421,Z6923,Z1421,Z1421⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7766 u28 28) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4933,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z5775,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z7251 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2735⟩,⟨⟨Z298,Z5271,Z298,Z298⟩,⟨Z1051,Z5864,Z1051,Z1051⟩,⟨Z1885,Z7475,Z1885,Z1885⟩,(R u57 Z3021 57)⟩,⟨⟨Z473,Z5403,Z473,Z473⟩,⟨(R u57 Z1239 57),Z6826,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z7673 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3488⟩,⟨⟨Z653,Z5609,Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z6977 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7796 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5023 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R Z5796 u107 107),Z881,Z881⟩,⟨Z1756,Z7301,Z1756,Z1756⟩,(R u126 (R u118 Z2815 118) 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z5297 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6728,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1925,Z7540,Z1925,Z1925⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u76 Z522 76),Z5458,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6857,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7721 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3545⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5713,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z7025 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7832 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4539⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5051,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R (R Z7357 u28 28) u104 104),Z1779,Z1779⟩,Z2864⟩,⟨⟨(R u7 Z344 7),Z5321,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z6759 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355⟩,⟨⟨(R u76 Z587 76),Z5492,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1361,(R Z6874 u104 104),Z1361,Z1361⟩,⟨Z2254,(R Z7748 u28 28),Z2254,Z2254⟩,Z3689⟩,⟨⟨(R u71 Z742 71),Z5736,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z7076,Z1591,Z1591⟩,Z2560,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4706 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),(R Z5759 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7161 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2664 u116 116)⟩,⟨⟨Z269,Z5219,Z269,Z269⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5852 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z1830 36),(R Z7447 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5381 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),Z6800,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2042 36),(R Z7646 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3428⟩,⟨⟨Z628,(R (R Z5571 u63 63) u127 127),Z628,Z628⟩,⟨(R u76 Z1426 76),Z6934,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2347 u125 125),Z7772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4948,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z5781,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1706,Z7258,Z1706,Z1706⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z308 7),(R Z5278 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,(R (R Z5868 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1898,(R (R Z7481 u104 104) u116 116),Z1898,Z1898⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z479 76),(R (R Z5411 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1251 57),(R Z6841 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2128 121),Z7677,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5618 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R (R Z6996 u28 28) u104 104),Z1461,Z1461⟩,⟨Z2454,(R Z7806 u116 116),Z2454,Z2454⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1761 u100 100),(R Z7322 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2825⟩,⟨⟨(R u71 Z331 71),Z5304,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u118 Z1112 118),Z6741,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7554,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u76 Z574 76),Z5467,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6861 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2204,(R Z7728 u116 116),Z2204,Z2204⟩,Z3608⟩,⟨⟨(R u7 Z713 7),(R Z5718 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R (R Z7029 u104 104) u116 116),Z1556,Z1556⟩,⟨(R u57 Z2512 57),Z7837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4564⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5055 u63 63) u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z947 84),Z5829,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7364,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z365 71),Z5341,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z6766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R Z7596 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375⟩,⟨⟨(R u76 Z591 76),Z5500,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1372,(R Z6879 u116 116),Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R (R Z7752 u28 28) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3820⟩,⟨⟨(R u71 Z749 71),Z5741,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1603 u127 127),Z7112,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z5764,Z800,Z800⟩,⟨(R u1 Z1672 1),(R Z7178 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u36 Z2669 36)⟩,⟨⟨Z288,Z5245,Z288,Z288⟩,⟨Z1023,(R (R Z5856 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u36 Z1834 36),Z7455,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2955 121)⟩,⟨⟨Z457,(R Z5388 u107 107),Z457,Z457⟩,⟨(R u84 Z1215 84),Z6809,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2054,Z7652,Z2054,Z2054⟩,Z3445⟩,⟨⟨Z635,(R (R Z5580 u63 63) u127 127),Z635,Z635⟩,⟨(R u76 Z1430 76),Z6953,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2405,(R Z7777 u104 104),Z2405,Z2405⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4960,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5786,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1723 36),(R Z7278 u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z5283 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,(R (R Z5872 u63 63) u127 127),Z1075,Z1075⟩,⟨Z1908,Z7509,Z1908,Z1908⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z483,(R (R Z5416 u63 63) u127 127),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R Z6846 u28 28) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7696 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨Z679,(R (R Z5637 u63 63) u127 127),Z679,Z679⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7004 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2472,(R Z7813 u116 116),Z2472,Z2472⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5041 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,Z7336,Z1765,Z1765⟩,Z2831⟩,⟨⟨(R u7 Z336 7),(R (R Z5309 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z6746 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u118 Z1956 118),(R Z7568 u28 28),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3322⟩,⟨⟨(R u76 Z578 76),(R (R Z5472 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1338 u122 122),Z6866,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2242,(R (R Z7736 u28 28) u104 104),Z2242,Z2242⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u63 63),Z7055,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),(R (R Z7844 u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5200,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R (R Z5836 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1817 u107 107),(R Z7383 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2885⟩,⟨⟨(R u1 Z389 1),Z5365,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z6771,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z7607 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384⟩,⟨⟨(R u76 Z595 76),Z5506,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1384,(R Z6891 u28 28),Z1384,Z1384⟩,⟨Z2295,(R (R Z7757 u28 28) u116 116),Z2295,Z2295⟩,Z3854⟩,⟨⟨Z768,(R (R Z5746 u63 63) u127 127),Z768,Z768⟩,⟨Z1614,(R Z7131 u28 28),Z1614,Z1614⟩,Z2613,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4729 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,Z5770,Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z7217 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u36 Z2678 36)⟩,⟨⟨Z294,(R (R Z5267 u63 63) u127 127),Z294,Z294⟩,⟨Z1046,Z5860,Z1046,Z1046⟩,⟨(R u36 Z1838 36),Z7468,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5396 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1226 84),(R Z6813 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2091 57),(R Z7658 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3470⟩,⟨⟨Z649,Z5598,Z649,Z649⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6972 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2429,(R Z7787 u104 104),Z2429,Z2429⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z5790 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1732,Z7294,Z1732,Z1732⟩,(R u126 (R u118 Z2807 118) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5291 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z6721 u28 28),Z1082,Z1082⟩,⟨Z1921,Z7531,Z1921,Z1921⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z491,(R (R Z5442 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1279 121),(R Z6851 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z7713 u104 104),Z2177,Z2177⟩,Z3521⟩,⟨⟨(R Z700 u110 110),Z5650,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7017 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7825 u104 104) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R Z5812 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1771 36),Z7347,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2852⟩,⟨⟨(R u7 Z340 7),Z5316,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z6755,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7588 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3328⟩,⟨⟨(R u76 Z583 76),(R Z5478 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1353,Z6870,Z1353,Z1353⟩,⟨(R u36 Z2247 36),(R (R Z7743 u28 28) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3661⟩,⟨⟨(R u71 Z733 71),Z5732,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z7062,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z7851 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5206,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),Z5841,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1822 36),Z7399,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z5371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z7619,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨Z599,Z5532,Z599,Z599⟩,⟨Z1389,Z6911,Z1389,Z1389⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4084⟩,⟨⟨(R Z779 u12 12),Z5750,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7139,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2632,Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),(R Z5755 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7158 u104 104),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2661 u116 116)⟩,⟨⟨Z265,Z5214,Z265,Z265⟩,⟨(R u84 Z1013 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1827 36),Z7428,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z427 65),Z5378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R Z6791 u116 116),Z1197,Z1197⟩,⟨(R u36 Z2036 36),(R (R Z7625 u104 104) u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3424⟩,⟨⟨Z621,(R Z5553 u107 107),Z621,Z621⟩,⟨(R u84 Z1422 84),Z6925,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7768 u28 28) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4935,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5776,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R (R Z7252 u28 28) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2738⟩,⟨⟨(R u7 Z302 7),Z5273,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,(R (R Z5865 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1888,Z7476,Z1888,Z1888⟩,(R u57 Z3022 57)⟩,⟨⟨Z476,Z5404,Z476,Z476⟩,⟨(R u57 Z1242 57),Z6832,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z7674,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489⟩,⟨⟨Z654,Z5611,Z654,Z654⟩,⟨(R u76 Z1439 76),Z6986,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u127 127),(R Z7798 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5025 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5798 u107 107),Z882,Z882⟩,⟨Z1758,Z7308,Z1758,Z1758⟩,(R u126 (R u118 Z2816 118) 126)⟩,⟨⟨(R u71 Z328 71),Z5299,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6729 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z7546,Z1928,Z1928⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u76 Z525 76),Z5462,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6858 u104 104),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2194,Z7722,Z2194,Z2194⟩,Z3546⟩,⟨⟨Z705,Z5714,Z705,Z705⟩,⟨Z1553,Z7026,Z1553,Z1553⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7833 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5822 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z7358 u28 28),Z1782,Z1782⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z361 71),Z5323,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z6760,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z7593 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨(R u76 Z588 76),(R (R Z5493 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6875 u104 104),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u36 Z2256 36),(R (R Z7749 u28 28) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R (R Z5737 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,Z7089,Z1600,Z1600⟩,Z2576,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4707 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1659,Z7162,Z1659,Z1659⟩,Z2665⟩,⟨⟨Z270,Z5220,Z270,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),Z5853,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u36 Z1831 36),(R (R Z7448 u28 28) u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,(R Z5382 u107 107),Z440,Z440⟩,⟨(R Z1207 u20 20),Z6803,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,(R (R Z7647 u28 28) u104 104),Z2044,Z2044⟩,Z3430⟩,⟨⟨Z629,Z5575,Z629,Z629⟩,⟨Z1427,(R Z6936 u28 28),Z1427,Z1427⟩,⟨Z2401,Z7773,Z2401,Z2401⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4950,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5782 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z7259,Z1712,Z1712⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z314 7),(R Z5279 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5869,Z1072,Z1072⟩,⟨Z1899,Z7495,Z1899,Z1899⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z480 76),Z5413,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1265 121),(R Z6842 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u107 107),(R Z7678 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3500⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5619 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z6997 u28 28),Z1464,Z1464⟩,⟨Z2459,(R Z7808 u104 104),Z2459,Z2459⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z5803 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u100 100),Z7326,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2826⟩,⟨⟨(R u71 Z332 71),(R (R Z5306 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z6742,Z1114,Z1114⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7555 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3319⟩,⟨⟨(R u76 Z575 76),Z5469,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1322,Z6863,Z1322,Z1322⟩,⟨Z2207,Z7729,Z2207,Z2207⟩,Z3610⟩,⟨⟨(R u7 Z714 7),(R Z5719 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R Z7032 u116 116),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z7838 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4567⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5056 u63 63) u127 127),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z950 84),(R (R Z5831 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1814 u100 100),Z7367,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z366 71),Z5350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z6767,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z7597,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3376⟩,⟨⟨(R u76 Z592 76),(R (R Z5502 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,(R Z6881 u116 116),Z1373,Z1373⟩,⟨(R u76 Z2284 76),(R (R Z7754 u28 28) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R (R Z5742 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),Z7122,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4720 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z5765,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1678 1),Z7182,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u36 Z2672 36)⟩,⟨⟨Z290,(R (R Z5246 u63 63) u127 127),Z290,Z290⟩,⟨Z1025,Z5857,Z1025,Z1025⟩,⟨(R u36 Z1835 36),Z7458,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z2956 121)⟩,⟨⟨Z459,(R (R (R Z5389 u63 63) u107 107) u127 127),Z459,Z459⟩,⟨(R u84 Z1219 84),Z6810,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z7654,Z2083,Z2083⟩,Z3446⟩,⟨⟨Z644,Z5582,Z644,Z644⟩,⟨(R u84 Z1431 84),(R Z6954 u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2406,(R Z7780 u116 116),Z2406,Z2406⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4964,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5787 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1724 36),Z7280,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 (R u118 Z2800 118) 126)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z6714,Z1076,Z1076⟩,⟨Z1909,Z7516,Z1909,Z1909⟩,Z3071⟩,⟨⟨Z484,(R (R Z5417 u63 63) u127 127),Z484,Z484⟩,⟨(R u121 Z1274 121),Z6848,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7698,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨Z680,(R (R Z5642 u63 63) u127 127),Z680,Z680⟩,⟨Z1485,Z7006,Z1485,Z1485⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7817 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z5042,Z88,Z88⟩,⟨(R u84 Z903 84),(R Z5807 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1767 36),Z7337,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2848⟩,⟨⟨(R u7 Z337 7),Z5310,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z6748,Z1129,Z1129⟩,⟨Z1957,Z7572,Z1957,Z1957⟩,Z3323⟩,⟨⟨(R u76 Z579 76),(R Z5474 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6867 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,(R (R Z7739 u28 28) u116 116),Z2243,Z2243⟩,Z3647⟩,⟨⟨(R u7 Z722 7),Z5728,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z7056,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R Z7845 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5201,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5837 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1819 36),Z7384,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2888⟩,⟨⟨(R u1 Z392 1),Z5366,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z6772,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z7612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3385⟩,⟨⟨(R u76 Z596 76),(R (R Z5507 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1385,Z6892,Z1385,Z1385⟩,⟨Z2308,(R Z7758 u28 28),Z2308,Z2308⟩,Z3866⟩,⟨⟨Z772,Z5747,Z772,Z772⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7132 u28 28) u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2619,(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4732 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,Z5771,Z808,Z808⟩,⟨(R u65 Z1694 65),Z7221,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u36 Z2680 36)⟩,⟨⟨Z295,(R Z5268 u107 107),Z295,Z295⟩,⟨Z1047,(R (R Z5861 u63 63) u127 127),Z1047,Z1047⟩,⟨(R (R u36 Z1839 36) u164 164),(R Z7469 u104 104),(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z469 76),Z5399,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1227 84),Z6817,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),Z7659,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471⟩,⟨⟨Z650,Z5602,Z650,Z650⟩,⟨(R u84 Z1435 84),Z6974,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,(R (R Z7789 u104 104) u116 116),Z2431,Z2431⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5011 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z5792 u107 107),Z859,Z859⟩,⟨Z1743,Z7295,Z1743,Z1743⟩,(R u126 (R u118 Z2809 118) 126)⟩,⟨⟨(R u71 Z324 71),Z5292,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z6724,Z1088,Z1088⟩,⟨Z1922,Z7533,Z1922,Z1922⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z493,Z5454,Z493,Z493⟩,⟨(R u121 Z1280 121),Z6853,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7718 u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5652 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7020 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2487,Z7827,Z2487,Z2487⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5047,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R (R (R Z5813 u63 63) u107 107) u127 127),Z910,Z910⟩,⟨(R u36 Z1773 36),(R Z7354 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2857⟩,⟨⟨(R u7 Z341 7),Z5317,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z6756,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z7589 u28 28),Z1977,Z1977⟩,Z3351⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1355,Z6871,Z1355,Z1355⟩,⟨Z2248,(R Z7744 u28 28),Z2248,Z2248⟩,Z3663⟩,⟨⟨(R u71 Z736 71),Z5733,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,Z7070,Z1584,Z1584⟩,(R u121 Z2548 121),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5207 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1823 36),Z7405,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),(R (R Z5372 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z6786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z7620,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨Z602,Z5545,Z602,Z602⟩,⟨Z1390,Z6919,Z1390,Z1390⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7762 u28 28) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z780 u12 12),(R (R Z5751 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1637,Z7142,Z1637,Z1637⟩,Z2651,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4698,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),(R Z5757 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7159,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2662 u116 116)⟩,⟨⟨Z267,Z5215,Z267,Z267⟩,⟨(R u84 Z1017 84),Z5850,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1828 36),Z7438,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z428 65),Z5379,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1202,(R Z6796 u28 28),Z1202,Z1202⟩,⟨Z2038,Z7636,Z2038,Z2038⟩,Z3425⟩,⟨⟨Z623,(R (R (R Z5558 u63 63) u107 107) u127 127),Z623,Z623⟩,⟨(R u76 Z1423 76),Z6926,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7769,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4936 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z5777,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z7253 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z304 7),Z5275,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5866,Z1058,Z1058⟩,⟨Z1893,(R Z7477 u116 116),Z1893,Z1893⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z477 76),Z5406,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),Z6833,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z7675,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3491⟩,⟨⟨Z657,Z5613,Z657,Z657⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6993 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7799,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5026 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z5799 u107 107),Z884,Z884⟩,⟨(R Z1759 u100 100),(R Z7310 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u118 Z2818 118) 126)⟩,⟨⟨(R u71 Z329 71),Z5301,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z6731,Z1103,Z1103⟩,⟨Z1931,(R Z7547 u104 104),Z1931,Z1931⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z545 u107 107),(R (R Z5463 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6859,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2196,(R Z7723 u104 104),Z2196,Z2196⟩,Z3547⟩,⟨⟨(R u7 Z707 7),Z5715,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R Z7027 u104 104),Z1554,Z1554⟩,⟨Z2507,(R Z7834 u104 104),Z2507,Z2507⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5053 u63 63) u127 127),Z141,Z141⟩,⟨(R Z942 u20 20),Z5825,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,(R Z7359 u28 28),Z1791,Z1791⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z362 71),Z5324,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z6761,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z7594 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨(R u76 Z589 76),Z5497,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6876 u104 104) u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u36 Z2259 36),(R Z7750 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z5739,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u127 127),(R Z7097 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4648 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4708 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z5761,Z798,Z798⟩,⟨(R u1 Z1663 1),(R (R Z7165 u104 104) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667⟩,⟨⟨Z271,(R (R Z5221 u63 63) u127 127),Z271,Z271⟩,⟨(R (R u84 Z1021 84) u116 116),Z5854,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z1832 36),(R Z7449 u28 28),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z2947 57)⟩,⟨⟨Z446,(R Z5383 u107 107),Z446,Z446⟩,⟨(R u84 Z1209 84),Z6806,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2047 36),(R Z7648 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3441⟩,⟨⟨Z631,(R (R Z5576 u63 63) u127 127),Z631,Z631⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6937,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2402,(R Z7774 u116 116),Z2402,Z2402⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4951 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5784,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,(R Z7273 u104 104),Z1717,Z1717⟩,(R u118 Z2749 118)⟩,⟨⟨(R u7 Z316 7),(R Z5281 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,(R (R Z5870 u63 63) u127 127),Z1073,Z1073⟩,⟨Z1902,Z7506,Z1902,Z1902⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z5414 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1268 121),(R (R Z6843 u28 28) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z7691 u28 28),Z2136,Z2136⟩,Z3501⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7001,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2461,(R (R Z7810 u104 104) u116 116),Z2461,Z2461⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5038,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z5804 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,(R Z7333 u28 28),Z1763,Z1763⟩,Z2828⟩,⟨⟨(R u71 Z333 71),Z5307,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u118 Z1118 118),(R Z6743 u104 104),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7557 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3320⟩,⟨⟨(R u76 Z576 76),Z5470,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6864 u104 104),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2209,(R Z7734 u28 28),Z2209,Z2209⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5722 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,Z7037,Z1559,Z1559⟩,⟨(R u57 Z2521 57),Z7839,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z5195,Z194,Z194⟩,⟨(R u84 Z952 84),Z5833,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7371,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2878⟩,⟨⟨(R u71 Z368 71),(R (R Z5351 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z6769 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z7599,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3378⟩,⟨⟨(R u76 Z593 76),Z5504,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1378,Z6888,Z1378,Z1378⟩,⟨(R u76 Z2287 76),(R Z7755 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3824⟩,⟨⟨Z758,Z5744,Z758,Z758⟩,⟨(R Z1605 u127 127),(R Z7129 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u118 Z2605 118),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z5766,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1680 u161 161),Z7196,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R u36 Z2674 36)⟩,⟨⟨Z291,Z5264,Z291,Z291⟩,⟨Z1032,Z5858,Z1032,Z1032⟩,⟨(R u36 Z1836 36),Z7464,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z461 u12 12),Z5390,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),Z6811,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),(R Z7655 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3447⟩,⟨⟨Z646,Z5584,Z646,Z646⟩,⟨(R u76 Z1432 76),(R Z6961 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2408,(R Z7782 u104 104),Z2408,Z2408⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4977,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5788 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1726 36),(R Z7281 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 (R u118 Z2803 118) 126)⟩,⟨⟨(R u71 Z320 71),Z5285,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z6718,Z1077,Z1077⟩,⟨Z1914,(R Z7525 u28 28),Z1914,Z1914⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z485,Z5429,Z485,Z485⟩,⟨(R u121 Z1276 121),Z6849,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7699,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨Z683,(R (R Z5646 u63 63) u127 127),Z683,Z683⟩,⟨Z1487,Z7010,Z1487,Z1487⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7822,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z5808 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1768 36),(R Z7338 u104 104),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z5311 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z6751,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u118 Z1960 118),(R Z7578 u28 28),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3325⟩,⟨⟨(R u76 Z580 76),(R Z5475 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6868,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u36 Z2244 36),(R Z7740 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3649⟩,⟨⟨(R u7 Z723 7),Z5730,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,(R Z7058 u28 28),Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R (R Z7848 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5202,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z5839,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1820 36),Z7385,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2897⟩,⟨⟨(R u1 Z398 1),Z5367,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z6773,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z7613 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386⟩,⟨⟨(R u76 Z597 76),(R (R Z5508 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1386,Z6895,Z1386,Z1386⟩,⟨Z2310,(R (R Z7759 u28 28) u104 104),Z2310,Z2310⟩,Z3868⟩,⟨⟨Z774,Z5748,Z774,Z774⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7135 u28 28) u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2620,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4921,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z5772,Z811,Z811⟩,⟨(R u65 Z1695 65),Z7232,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u36 Z2683 36)⟩,⟨⟨Z296,Z5269,Z296,Z296⟩,⟨Z1048,(R (R Z5862 u63 63) u127 127),Z1048,Z1048⟩,⟨Z1871,(R Z7472 u116 116),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z470 76),Z5401,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,Z6822,Z1232,Z1232⟩,⟨(R u57 Z2097 57),Z7661,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3472⟩,⟨⟨Z651,Z5606,Z651,Z651⟩,⟨(R u76 Z1436 76),Z6975,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7791,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5017,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5794 u107 107),Z864,Z864⟩,⟨Z1746,(R Z7297 u28 28),Z1746,Z1746⟩,(R u126 (R u118 Z2812 118) 126)⟩,⟨⟨(R u71 Z325 71),Z5294,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6725,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1923,(R Z7534 u104 104),Z1923,Z1923⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z514 u12 12),(R Z5455 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,(R Z6854 u116 116),Z1288,Z1288⟩,⟨(R (R Z2185 u110 110) u122 122),Z7719,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3524⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5708 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7022 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7828 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z5814 u107 107),Z915,Z915⟩,⟨Z1776,(R Z7355 u28 28),Z1776,Z1776⟩,Z2858⟩,⟨⟨(R u7 Z342 7),Z5319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z6757,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z7590 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352⟩,⟨⟨(R u76 Z585 76),(R (R Z5487 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1358,(R Z6872 u116 116),Z1358,Z1358⟩,⟨(R u36 Z2250 36),(R Z7745 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3665⟩,⟨⟨(R u71 Z739 71),Z5734,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z7072 u28 28),Z1585,Z1585⟩,(R u121 Z2550 121),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5211,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z5844,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1824 36),(R Z7413 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z421 65),(R Z5373 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z6787,Z1182,Z1182⟩,⟨Z2032,(R Z7621 u116 116),Z2032,Z2032⟩,Z3415⟩,⟨⟨Z609,Z5549,Z609,Z609⟩,⟨Z1391,Z6920,Z1391,Z1391⟩,⟨Z2334,(R Z7763 u28 28),Z2334,Z2334⟩,Z4100⟩,⟨⟨(R Z783 u12 12),(R (R Z5752 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1638,(R Z7147 u104 104),Z1638,Z1638⟩,Z2656,(R (R Z4689 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25386 ok25386)
