import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 114361960628286) (lf 90117)) (node (lf 53330676293661) (lf 8264916047727113371672) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 963870381587251254) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 5682263782215928414216) (lf 7449927719) (lf 7449927719))) (node (node (lf 352267) (lf 9060515868) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 83571340247064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 109959619084346) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 122055186694156) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 105557411708939) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 116554944118812) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1035933475868033088) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 981902375839809622) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 136350985551916) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 9150593983432754987092) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 96768029491236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3449251) (lf 122059750096976) (lf 1597575)) (node (lf 1008911880453079192) (lf 8486322012608304431128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 954875284611965060) (lf 9150449851752004452406) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500755017) (lf 91268592222216) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 954857688331354156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127555161325704) (lf 918833285130780700) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724033677) (lf 14362001466) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 82473304375316) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 918839882200645643) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369129474381430800) (lf 819228) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 119860189937736) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 1008905279020417076) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025162911) (lf 9150593984532266614870) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 1359910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 117656804573195) (lf 122058542137406) (lf 2483200005)) (node (lf 12013887651) (lf 864774698050256920) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 963870384271835190) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 8560172030501967134728) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 954862086109429812) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 105557411708956) (lf 1417261) (lf 1417261)) (node (lf 778319) (lf 16643981370) (lf 778319) (lf 778319)) (node (lf 140754200477928) (lf 91269397528596) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 954846693886673028) (lf 954873081225707592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170899) (lf 819749696892747820) (lf 12148170899) (lf 12148170899)) (node (lf 135254830145746) (lf 13422805064) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293467) (lf 8560145018799807512602) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 112162266251316) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 119855223963738) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 8781650069469870669862) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 127557308317776) (lf 1122313)) (node (lf 99517413499013) (lf 8265105198911463276568) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081278531) (lf 12214845494) (lf 50033081278531) (lf 50033081278531)) (node (lf 69826438291535) (lf 7010483400919983849484) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 864791193073483830) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 12885426204) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 918839885556187200) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248821441) (lf 111060607123476) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782161559) (lf 1035940073541779532) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366241058964) (lf 112161729380396) (lf 103366241058964) (lf 103366241058964)) (node (lf 122610245066907) (lf 112158642569292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 107762877497376) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 810731499300290584) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231053472) (lf 119858847760436) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442819) (lf 1117021358502264932) (lf 15772442819) (lf 15772442819)) (node (lf 3440987) (lf 127554758180906) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 130854635290686) (lf 548875)) (node (lf 87045020344130017658339344) (lf 810731499703140376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112713432342723) (lf 12214288438) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 8559955857719852957704) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 229387) (lf 1400971) (lf 1400971)) (node (lf 11879637129) (lf 136349643374616) (lf 11879637129) (lf 11879637129)) (node (lf 5436448843) (lf 1008918473160097850) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 104463000387596) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 117653516009483) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 14362001436) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1116998269160849472) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 104463671476246) (lf 3178765) (lf 3178765))) (node (node (lf 720660063086346376) (lf 1035945571099918422) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 7084369478396991160372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 116556689080404) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 122056797306916) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1900648) (lf 1335443)) (node (lf 1335331) (lf 864774695634288664) (lf 1335331) (lf 1335331)) (node (lf 6912925769) (lf 900819989488533558) (lf 6912925769) (lf 6912925769)) (node (lf 16712016103) (lf 104462731952136) (lf 16712016103) (lf 16712016103))) (node (node (lf 385055) (lf 1035922481624170540) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 98962757812252) (lf 58827831861283) (lf 58827831861283)) (node (lf 936861435992506508) (lf 14630469690) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130775) (lf 7010456383720266088468) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 981890280943468608) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 15704342556) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785989) (lf 123158724870216) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227927) (lf 90170288537626) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 15033491552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672799) (lf 7822284277342989189172) (lf 69823216672799) (lf 69823216672799)) (node (lf 8265145767599913156766) (lf 126458199326806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506497) (lf 7231979452087373643814) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 810731504870522904) (lf 8781650082664010203198) (lf 11074084997)) (node (lf 55528894275619) (lf 109961363914776) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035269) (lf 1008906378800791606) (lf 128107132035269) (lf 128107132035269)) (node (lf 129207784521898) (lf 81373255860236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 98965107015732) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 123151745237020) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 109964048269376) (lf 14966989007) (lf 14966989007)) (node (lf 17181909224) (lf 93468420816916) (lf 17181909224) (lf 17181909224))) (node (node (lf 954862087250813060) (lf 109960223293512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 819749698637578284) (lf 1482805) (lf 1482805)) (node (lf 135254830145686) (lf 116561923440716) (lf 135254830145686) (lf 135254830145686)) (node (lf 3490077) (lf 114359544709146) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 126452897923174) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8265096207105371308084) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564942032) (lf 14630764634) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342673) (lf 8560081977201117233194) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188989885118226436) (lf 98965106622492) (lf 130856782774366) (lf 1188989885118226436)) (node (lf 56628540203047) (lf 8265123213309972791320) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 954868679756480570) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994799) (lf 8560027917512914272268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123788) (lf 109957874253852) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085556937) (lf 117660629778496) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 130851816718356) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 963886877550231636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578646) (lf 8486466138791496826924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 136353133035596) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162411) (lf 122056528871456) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 918817891967795224) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1008905281033994292) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264549) (lf 136347898544228) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277151) (lf 114361021104176) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359091) (lf 122058944790596) (lf 9518817198302440800260)) (node (lf 123705863954585) (lf 8043591147639215128600) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394278) (lf 5903651732698609958920) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 9060728860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815461) (lf 954857684640038940) (lf 15637815461) (lf 15637815461)) (node (lf 44535388872717) (lf 1117004865827602490) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255098540210) (lf 7674755338759085572108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 1105978) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 14630469660) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 8265096218100487585864) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 127553416003606) (lf 3293453) (lf 3293453))) (node (node (lf 87971199090824) (lf 1117010364392734806) (lf 87971199090824) (lf 87971199090824)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 136353669906516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522871) (lf 104464611000356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3383707) (lf 130857453863016) (lf 1089541)) (node (lf 2886000675) (lf 83569595072536) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387799618) (lf 112162400469046) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 96218878664867) (lf 100059450884124) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 1117015860944044090) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 7010483405318030360596) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190675) (lf 1035933476472012864) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 1117002666804543560) (lf 120960574963860) (lf 120960574963860)) (node (lf 3408153) (lf 93468823470106) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 123154631475296) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 105565196386356) (lf 106115691372703) (lf 106115691372703)) (node (lf 1004422578034032798) (lf 136353804124246) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162439) (lf 8781505954281794551846) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 864774700399067160) (lf 122058944790596) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 112160387203096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557309112516) (lf 1035927976699265078) (lf 127557309112516) (lf 127557309112516)) (node (lf 876589) (lf 6272568601973985820684) (lf 876589) (lf 876589))) (node (node (lf 2214731789) (lf 12080734260) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 8456192028) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7896125303430559924288) (lf 16040845519) (lf 16040845519)) (node (lf 17181671612) (lf 104463537258516) (lf 17181671612) (lf 17181671612))) (node (node (lf 10256777031044749778962) (lf 13422911560) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1387137825643986964) (lf 11543199788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 119860458373196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 90170691190816) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 128652189614186) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 8043744285419708792884) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 123153758847072) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473749) (lf 1392682) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10268778629) (lf 105557411463179) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109418018) (lf 981868290106933272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129206375243971) (lf 1035933474257109050) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344681134) (lf 7674638245168773726220) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 11879587985) (lf 100064618643510) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 954875276826345500) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322191048) (lf 981890280339488832) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 84672461881366) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 116554944118795) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 8265105231896812109908) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 107762877497376) (lf 3326251) (lf 3326251))) (node (node (lf 35736342749213) (lf 1116976278524887064) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 128654940913716) (lf 13624713411) (lf 13624713411)) (node (lf 7047258149) (lf 1117019159881777254) (lf 7047258149) (lf 7047258149)) (node (lf 3408225) (lf 130853695766576) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1654858) (lf 1335429)) (node (lf 123708011454617) (lf 810731504266543128) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 864791190724673590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 87970057289736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 94567328596012) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342116) (lf 819754091852234780) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912724082829) (lf 14227767354) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 8781587004781436207116) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 136347495383051) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 1117015860944044060) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 117661166649416) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 122055857782806) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 1008926172627337306) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244527) (lf 864790088797077556) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195735) (lf 119861129461846) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506491) (lf 111061680865316) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 8560172060188781084734) (lf 4630585349)) (node (lf 15235063971) (lf 83571339903000) (lf 15235063971) (lf 15235063971)) (node (lf 4899512329) (lf 954863185017077814) (lf 4899512329) (lf 4899512329)) (node (lf 7181459499) (lf 104462731952136) (lf 7181459499) (lf 7181459499))) (node (node (lf 1302667) (lf 864790093561856052) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 100062269456412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 8456536122) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 6272631656766815633428) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235077) (lf 1116998269764829248) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187603) (lf 98967589650476) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 128656283091016) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 1261594) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635348) (lf 1138788) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935485086) (lf 9150485879449511854132) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556818464) (lf 123159932829786) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342663) (lf 8560226090190170095654) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 963853892201398296) (lf 8560226109981379395658) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 954846690597830680) (lf 99517413499043) (lf 99517413499043)) (node (lf 127557309112456) (lf 126456051843126) (lf 127557309112456) (lf 127557309112456)) (node (lf 1639368545190641708) (lf 7231817308207136849932) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 3288473609) (lf 98964502642699) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 963875879145439260) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 8486421113790339317824) (lf 53331750395921) (lf 53331750395921)) (node (lf 1720444884563509310) (lf 127553281785876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615582834835) (lf 963882479503720524) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241173668) (lf 105564659515436) (lf 103366241173668) (lf 103366241173668)) (node (lf 1558295504352788506) (lf 1008918475173527628) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 8191102054232423186464) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1106046) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 9150548929844295155764) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778806339) (lf 15033417824) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 104465013653546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490135177) (lf 116557561364508) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 1008889887871205400) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 105561572507706) (lf 129207314800843) (lf 129207314800843)) (node (lf 974931) (lf 107761535320076) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 12214951990) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1117004865827602460) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 1008911878103760960) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3514795) (lf 8560009908611962896406) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 116557293273172) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 1116987273641754668) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 119860995244116) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 130852622024736) (lf 3260721) (lf 3260721))) (node (node (lf 35736342732825) (lf 774702702684110872) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 864791188308705334) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 114361021104176) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 1556542) (lf 155653)) (node (lf 35736342700049) (lf 94568200896536) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 1008906378532044854) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 5903624711100845686792) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 9328951324) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 126454038577176) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478159274122) (lf 954875276826345530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 127552744914956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 109960223064122) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 14227767324) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 128655746220096) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 6494019608349008805910) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 1008923973604081750) (lf 88520954929289) (lf 88520954929289)) (node (lf 32439015923739) (lf 11543756844) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1008922873220038740) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3473785) (lf 127557308317776) (lf 1204363)) (node (lf 1008911880453079184) (lf 100065759117336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5839069251) (lf 864791192469504054) (lf 5839069251) (lf 5839069251)) (node (lf 66527500738633) (lf 7010555456314998652936) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401546) (lf 963864887586111532) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1400875) (lf 954862082686615580) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1117010363385823290) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 82473304375316) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 954868679756480523) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474381414416) (lf 136347495727132) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531270608053633044) (lf 9150566955237920948296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 119855828156506) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 12080070708) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 1035945568885309526) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375425) (lf 122056931524646) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 83571943637016) (lf 127556100358206) (lf 4630814725)) (node (lf 15235113123) (lf 105563317338136) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 119858981978166) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139978) (lf 114358336749576) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 954862086377865268) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 112155286781980) (lf 26941055131685) (lf 26941055131685)) (node (lf 909391) (lf 1032250) (lf 909391) (lf 909391)) (node (lf 140754200477928) (lf 7010510426915794632724) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 954862087250813074) (lf 963880280480464968) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388643) (lf 8486322023603420708908) (lf 12282388643) (lf 12282388643)) (node (lf 122060220809366) (lf 1117002667207360584) (lf 122060220809366) (lf 122060220809366)) (node (lf 3375389) (lf 107762474844186) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 15435874315) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 9150503893848021368884) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 126458467762266) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178833) (lf 8781695105466144456742) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 10201653272) (lf 130855843250256) (lf 40133852209157)) (node (lf 810742502000967812) (lf 963853889852588056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979639883) (lf 1116992771602710582) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291503) (lf 7231844329804901122060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 864791188308672523) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 1116998268757737500) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 954868680830386240) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303889002688) (lf 114359142055956) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 118209782145171) (lf 13691314252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8634112166567665778764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 111061412429856) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 83566776254488) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620096835744) (lf 981883683269722164) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15772442787) (lf 128651317035108) (lf 15772442787) (lf 15772442787)) (node (lf 3490139) (lf 8781695107665167712298) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 111063828348996) (lf 286739)) (node (lf 87046200935750735069642768) (lf 7084360455804573614104) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853827) (lf 1116992771199549494) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 82472499068936) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 1138716) (lf 1663115) (lf 1663115)) (node (lf 15637815463) (lf 10201579544) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921869) (lf 112156897542202) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 8560145011103226118156) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 119852807700491) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1117010363385823260) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 8486421118188385828936) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 114359276273686) (lf 3195149) (lf 3195149))) (node (node (lf 87971199107220) (lf 1053959969877868630) (lf 87971199107220) (lf 87971199107220)) (node (lf 1414162721943142426) (lf 7527091336166825705524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 126458065109076) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 127554355527716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1949806) (lf 1597587)) (node (lf 2617548835) (lf 918817891968040984) (lf 2617548835) (lf 2617548835)) (node (lf 1468220762757857346) (lf 7822338321638029361206) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 15638257865) (lf 114358336749576) (lf 15638257865) (lf 15638257865))) (node (node (lf 647215) (lf 1053936880133685292) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 12080021532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769868) (lf 1117012562409111610) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 7231817312605183361044) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 981890277923356683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 16643981340) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1008916276150272072) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 91269800181786) (lf 3277079) (lf 3277079))) (node (node (lf 119857371897994) (lf 15033171979) (lf 119857371897994) (lf 119857371897994)) (node (lf 96111964126363120197550110) (lf 8043645206227906461748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973726) (lf 9150621006130030886998) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522881) (lf 104464745218086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 810731505138958360) (lf 8781695118660283990078) (lf 13221568645)) (node (lf 55528894341157) (lf 9150485864056349065240) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 123157516910646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 7010429357724455305228) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 98965375451188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 6711361564) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 9150485886046581620800) (lf 16040730831) (lf 16040730831)) (node (lf 2105565) (lf 93468420816916) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 864785690750566444) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 9150539935839179931724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522845) (lf 122056126218266) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 15704342539) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 954862083760619572) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714698912) (lf 1117012562812010586) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375445) (lf 104465013653546) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1188989885655097348) (lf 98965375057948) (lf 130857453863016) (lf 1188989885655097348)) (node (lf 1324087980348203042) (lf 8634058094784834912280) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 120410416455883) (lf 963875879145439290) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 93467883945996) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805715081) (lf 963870384875814966) (lf 10805715081) (lf 10805715081)) (node (lf 846771849111306380) (lf 13422362652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724066449) (lf 963875881829974080) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 5903651740395191353366) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 963886877818667092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 117659287601196) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 13691240524) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195179) (lf 127554087092256) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 963853888912588824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 614467) (lf 12080414772) (lf 614467) (lf 614467)) (node (lf 6778806341) (lf 128658296356966) (lf 6778806341) (lf 6778806341)) (node (lf 3318163) (lf 1441840) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 127556503011396) (lf 1106053)) (node (lf 123708011454623) (lf 8264952076524132401176) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166999206) (lf 84671522357256) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 8455946251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637717129) (lf 1035922479140667420) (lf 15637717129) (lf 15637717129)) (node (lf 5436448781) (lf 112158642372666) (lf 5436448781) (lf 5436448781)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 475147) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 119855223881756) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 116561655005256) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 104463671476246) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 117656804900950) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 819754094939258932) (lf 105565801316524) (lf 105565801316524)) (node (lf 69825364451415) (lf 14228111444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 8191210142822503530532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3408255) (lf 7674728344649111994430) (lf 872488965)) (node (lf 11208532131) (lf 1053925882802421784) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 918834387998048310) (lf 1646665) (lf 1646665)) (node (lf 7449960547) (lf 130851011411976) (lf 7449960547) (lf 7449960547))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 864791188308672540) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 123153758814266) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 7231844334202947633172) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108257235091) (lf 1053947874981527616) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 126457259802696) (lf 117112082825364) (lf 117112082825364)) (node (lf 3424537) (lf 96767358402586) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 126452897726564) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 864790092957876276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 14362329174) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 107763280150566) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 900803497418096664) (lf 127556503011396) (lf 11074183301)) (node (lf 10773348927599370608644) (lf 9150503878454858579992) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 114362699776136) (lf 1053942375477182518) (lf 114362699776136) (lf 114362699776136)) (node (lf 827469) (lf 6493929530858903093260) (lf 827469) (lf 827469))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511147) (lf 900825483422728220) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 8043699256020504772672) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 114359142055956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777044238889312274) (lf 1117002667811340360) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 169328347742228) (lf 1116987273641410604) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275530) (lf 981896877409255500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 90170691190816) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 8265105214304626065460) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430625952) (lf 126458870415456) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490133) (lf 122057199960106) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 112159246352412) (lf 13490004101) (lf 13490004101)) (node (lf 12282290339) (lf 1008889886126374936) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 1053947873035026490) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407076245678) (lf 96766418878476) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027071633) (lf 100064887078966) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 112156897542172) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 1008911876358930496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326211) (lf 87970996813846) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 14228185172) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 117661971955796) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 111061412429856) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793629) (lf 83571339657240) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 136351522422836) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 136355146301546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 104465416306736) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 122059347443786) (lf 1597573)) (node (lf 123708011454609) (lf 819738698957897752) (lf 123708011454609) (lf 123708011454609)) (node (lf 918844288368394372) (lf 8486367065097252634678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 8191075019440519381000) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 900814492534374444) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 98959939239964) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713566560397) (lf 1117009263874179130) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 122055186694156) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 9060728890) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 123153758814236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8043744303020015894674) (lf 963880279876485192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260687) (lf 127553416003606) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 119853479051275) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 918833285130829876) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 9150566962934502342742) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 122056797306916) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 83571943604235) (lf 8781532989073698357310) (lf 1409392645)) (node (lf 11476983971) (lf 7527136356769936703512) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 963870382527004726) (lf 7047094345) (lf 7047094345)) (node (lf 61030076604459) (lf 8560145008904202862600) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 864790088797028363) (lf 1433739) (lf 1433739)) (node (lf 1053937981860438154) (lf 12214255644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 647243) (lf 15435874362) (lf 647243) (lf 647243)) (node (lf 25233924214) (lf 6493992585651732906004) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136316053) (lf 105562176995392) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 6376054867) (lf 9150639012831959007304) (lf 6376054867) (lf 6376054867)) (node (lf 3195163) (lf 122056126218266) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635340) (lf 136348502524004) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 900818889976905780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 9150593986731289870426) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457353) (lf 122056931524646) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 981868290710913048) (lf 127556905664586) (lf 1122439)) (node (lf 12148121765) (lf 116558433779736) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249731208) (lf 1035927978309894198) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 98965375664180) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 981890277923356700) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750363153) (lf 8633995066380284166208) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884026638398) (lf 130851816718356) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118207768879251) (lf 963882479772155980) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366241173652) (lf 864785694911365164) (lf 103366241173652) (lf 103366241173652)) (node (lf 12765570287405265141786) (lf 1035940071327170636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 93469226123296) (lf 3309861) (lf 3309861))) (node (node (lf 12819112095) (lf 1032203) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231151792) (lf 963869284760207412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772475619) (lf 1117015861346893920) (lf 15772475619) (lf 15772475619)) (node (lf 3490135) (lf 8781505956480817807402) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7379382255801213173892) (lf 117656804573212) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 1035911484024848408) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 981894675969933370) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 111060070252556) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 112158642372636) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229187940496) (lf 12885721152) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685140) (lf 116556688949259) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1107986125593821334) (lf 94566456524844) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008927827197329612) (lf 9150566961834990714964) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309873) (lf 93469494558756) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 7527046284777389129752) (lf 53328528777241) (lf 53328528777241)) (node (lf 1017928978064244931) (lf 900819985864540214) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449944167) (lf 5682227753418909384712) (lf 7449944167) (lf 7449944167)) (node (lf 3391845) (lf 127555160834096) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 122058542137406) (lf 286725)) (node (lf 53330676293657) (lf 9150359763266782461976) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 100062269489206) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 81372987424776) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 128652189450268) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 128653061865496) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 963882476215304250) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 130851279847436) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 112155286781963) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 116556688949276) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 136352327729216) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 93468555034646) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 117656804687958) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 1116987274044571692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034719) (lf 14227898452) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 104464611000356) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3506553) (lf 130855843250256) (lf 1335435)) (node (lf 8265006124671624741008) (lf 9150404799263056248856) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6912811075) (lf 109963377180726) (lf 6912811075) (lf 6912811075)) (node (lf 1621361843598311496) (lf 96766150443016) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918828891447050372) (lf 981879286095626284) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 58827831877675) (lf 981883680853491740) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 117656200593466) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 8559964871516177481748) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 963875882433953856) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 8456536092) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 981894678385999944) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 87971265249306) (lf 3162391) (lf 3162391))) (node (node (lf 120407194820755) (lf 119855223881739) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705567) (lf 98964502691892) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099679) (lf 14362116182) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 83572212072472) (lf 130854635290686) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 9150566945342316298294) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139946) (lf 122054918258696) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 963869285364187188) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 116553870163996) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 136347898544186) (lf 7449862223) (lf 7449862223)) (node (lf 17181909238) (lf 91269397528596) (lf 17181909238) (lf 17181909238))) (node (node (lf 7822230218758660702340) (lf 963880280748900424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 7896161338824648720460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391773) (lf 8191237158922709663770) (lf 3391773) (lf 3391773))) (node (node (lf 2214846487) (lf 15436177510) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 918833288486420532) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 128657491050586) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244369) (lf 96768432144426) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496839159812) (lf 83571944439832) (lf 8781695128555888640080) (lf 1188963496839159812)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 900825483422728250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 87970325725196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123812) (lf 105561572507676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 116561118134336) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 122055723565076) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 1117004866834595916) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 116559775957036) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 126457528238156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 114359947362336) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 864774695634042904) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1008905279289163828) (lf 1597507) (lf 1597507)) (node (lf 1053968771877191842) (lf 16643981412) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3539291) (lf 104465416306736) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 114362363281476) (lf 548883)) (node (lf 87046201075363972919787536) (lf 7527082313574408159256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 100064014319670) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 82472499068936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 136348502523932) (lf 1155085) (lf 1155085)) (node (lf 15637733513) (lf 810742494416699420) (lf 15637733513) (lf 15637733513)) (node (lf 42336231399437) (lf 1053954470104891450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7674728317161321299980) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 6711361547) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 1008926169741606940) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 112163608428616) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 1228822) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 14362402902) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 7822239241346715402292) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701903) (lf 1035944470984310868) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408183) (lf 130852890460196) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3416479) (lf 127558247841886) (lf 1597603)) (node (lf 2885984291) (lf 954846689523875864) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558850879554) (lf 8265060179407863906358) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 16712016073) (lf 1114120) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961593105864873607178) (lf 11543085067) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 90068884478223274941366282) (lf 1116991671687872540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 119855223881786) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 84672327663636) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1008911876090232843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1032220) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1035937872303915080) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 93468823470106) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 123154363039840) (lf 119857170497674) (lf 119857170497674)) (node (lf 96114251522628260181950494) (lf 8265006135112823734324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 1035945570495938646) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 8191210143922015158310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 819738704125280280) (lf 8560199085085080240196) (lf 10000375941)) (node (lf 55528894275589) (lf 7822338305145354944536) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595131529) (lf 9150593966940080570422) (lf 128106595131529) (lf 128106595131529)) (node (lf 876645) (lf 81373255860236) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 475164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 900825487046672448) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 96766955749396) (lf 2105533) (lf 2105533))) (node (node (lf 47832447000599) (lf 1053952273028038728) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 918828887084318764) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 954875279644983372) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 127553684439066) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 15704612970) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 116560312827956) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564941984) (lf 15033204832) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391829) (lf 111062083518506) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188989885655154697) (lf 100064618266652) (lf 8781695136252470034526) (lf 1188989885655154697)) (node (lf 1324114368627269666) (lf 119856968712216) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 129206509478091) (lf 1008911876090232890) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877742) (lf 8560054939110678544396) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11879456905) (lf 981884783385329718) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580074636) (lf 1117002666804314140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556881) (lf 981890278594658368) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 84672461881366) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900678) (lf 981901273039798283) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 1117004866230616140) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244331) (lf 104464342564896) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 83569594826776) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 98964503035956) (lf 680003) (lf 680003)) (node (lf 6778806309) (lf 136354877866086) (lf 6778806309) (lf 6778806309)) (node (lf 3342687) (lf 122057602613296) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 130855037943876) (lf 1138821)) (node (lf 106113677861009) (lf 810731502521712664) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 7896071254737473241142) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108013067185963174) (lf 84671522357256) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017446539126980612) (lf 9329164316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815433) (lf 11543085084) (lf 15637815433) (lf 15637815433)) (node (lf 5167947789) (lf 981901273039798330) (lf 5167947789) (lf 5167947789)) (node (lf 8523817079) (lf 8781559983183671934988) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1138746) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 123152013983772) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 8043744296414825070664) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 111060741341206) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 117656200593419) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1117009264277127252) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 8560145024297365651492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 107764890763326) (lf 1409359877)) (node (lf 11476967587) (lf 10201022488) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 954863183272247350) (lf 5436416069) (lf 5436416069)) (node (lf 7449960491) (lf 7231979435594699227144) (lf 7449960491) (lf 7449960491))) (node (node (lf 1433745) (lf 94567329153068) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 900819985864507420) (lf 129204227498147) (lf 129204227498147)) (node (lf 663631) (lf 819258) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 87970862596116) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 12886007872) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 8043591158634331406380) (lf 3959857203) (lf 3959857203)) (node (lf 990909030104334484) (lf 9150620998433449492552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490073) (lf 104463939911706) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 1106020) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 8043681235024925491252) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332689952801) (lf 1117010363788755030) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 8560172046994641551398) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 954846692946640920) (lf 8781695121958818873412) (lf 13221666949)) (node (lf 11611185315) (lf 918817895323631640) (lf 11611185315) (lf 11611185315)) (node (lf 1044949476249731208) (lf 12214632502) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 827437) (lf 84671790792716) (lf 827437) (lf 827437))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 918839882200645660) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 8265060184905422045248) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640414) (lf 1212436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044239291973655) (lf 109960223506504) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 99517816152213) (lf 94566456180780) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 1008918473428697164) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 91270202834976) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 16643981323) (lf 6375858207) (lf 6375858207)) (node (lf 106115557105825) (lf 963869283015376948) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 128657893703776) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 127554758180906) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268844169) (lf 112159514787868) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 123155503644696) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 12885426234) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 8560081960708442816524) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1035940071326973980) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 123158187999296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 14227767307) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 9150593961442522431532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 963886876946251860) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 114359947362336) (lf 3211569) (lf 3211569))) (node (node (lf 35736342749209) (lf 6641602569237720039448) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235326147) (lf 12080627764) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 15704506474) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 107763951239216) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 127556905664586) (lf 1204359)) (node (lf 864779649745617040) (lf 7084369463003828371480) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 954873085387358340) (lf 8633941017687197483062) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755045) (lf 8560009900915381501960) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 918828891312324652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 127554490237064) (lf 864790088797028380) (lf 127554490237064) (lf 127554490237064)) (node (lf 121509793849485) (lf 116556688949306) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 127552744914956) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190509587) (lf 9329164346) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 126450683117596) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 8265123239698251857992) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 130851950936086) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1053962168901124186) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 954862082686664756) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 1008923970986836054) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 104464745218086) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 9059926027) (lf 111063425695806) (lf 2483134469)) (node (lf 12013854883) (lf 7822284261949826400280) (lf 12013854883) (lf 12013854883)) (node (lf 5436416009) (lf 117659958689846) (lf 5436416009) (lf 5436416009)) (node (lf 131407411962027) (lf 8781505937789120135176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 900818890580885556) (lf 1695883) (lf 1695883)) (node (lf 1053936882281627786) (lf 1116992771199516700) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 126452293746746) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 90169885884436) (lf 25233924200) (lf 25233924200))) (node (node (lf 117110136283269) (lf 105561572507659) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 819749694074175532) (lf 12282405043) (lf 12282405043)) (node (lf 6376054807) (lf 1053952272424058952) (lf 6376054807) (lf 6376054807)) (node (lf 3244315) (lf 127553684439066) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 136348770959460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015575691422) (lf 8265060178308352278580) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556703776) (lf 14630551642) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195211) (lf 127554489745446) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 981868287690473483) (lf 130855440597066) (lf 1237127)) (node (lf 11611185285) (lf 954846692342661144) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 128655075131446) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 84671790792716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 100064618299446) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 105559827677212) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 112163071557696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17249018081) (lf 104463537258516) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985504407) (lf 981896874993221643) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517749035156) (lf 109962706092076) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610379350171) (lf 13691027532) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 93469226123296) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 136348502573176) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231151776) (lf 8265123228703135580212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15504007363) (lf 15435874404) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 111062083518506) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 117657073008668) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 10201366552) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 13422362682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 114358605185036) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 100064618856502) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 981901273039798300) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 105561572802624) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 6493992586751244533782) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527668744) (lf 981902375571374166) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1107989974220062870) (lf 126455380754476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 981901275455766612) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 93469494558756) (lf 3326257) (lf 3326257))) (node (node (lf 35736342732817) (lf 7822194189957278826520) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 918834384642457654) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 5903588682303826657288) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 8781695110963702595632) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 127556100358206) (lf 548869)) (node (lf 53330676293649) (lf 774702707247513624) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 1035927976698921014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 81372987424776) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 1105948) (lf 1269899) (lf 1269899)) (node (lf 15637733541) (lf 9150638986443679940632) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921925) (lf 981896874993221690) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 7231979437793722482700) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 117656804573242) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 117654455762972) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 12885934144) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 96767089967126) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 117654455762955) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814629402) (lf 819754092120686644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001999) (lf 1117009263874310228) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 1343524) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1818718) (lf 1597579)) (node (lf 1008911880453030032) (lf 819738703521300504) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5839118409) (lf 9150485880549023481910) (lf 5839118409) (lf 5839118409)) (node (lf 136904835915977) (lf 8781442887394336833544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253969) (lf 94567328940076) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 1008905279020367900) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 119853479051322) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 84672327663636) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509573) (lf 963875879145439243) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460911) (lf 15435874332) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 1008916274405441608) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211543) (lf 90170288537626) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 119856096591962) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216672815) (lf 7527136372163099492404) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973774) (lf 117656200708182) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440961) (lf 130853024677926) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 774702707851493400) (lf 8560289153779092930622) (lf 10000343173)) (node (lf 1351717) (lf 864774699795087384) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077006856) (lf 981884782781349942) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 130857655943338) (lf 127552476479496) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 981883680853491723) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 119852807700508) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 8043681241621995257920) (lf 14027448523) (lf 14027448523)) (node (lf 16712122600) (lf 6494019607249497178132) (lf 16712122600) (lf 16712122600))) (node (node (lf 954862087049461892) (lf 981894678989979720) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 819754100241744018) (lf 9150404810258172526636) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135254360342678) (lf 8486457149184428113996) (lf 135254360342678) (lf 135254360342678)) (node (lf 3440925) (lf 111061009776666) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 8043735278220454035508) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345375905) (lf 136354072559706) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293521) (lf 96768432144426) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143287027277828) (lf 94567328481308) (lf 127558247841886) (lf 9740205143287027277828)) (node (lf 30239724199971) (lf 963853891597418520) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291179273090748661770) (lf 918839882200645690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 90169349013516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 918834388602028086) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 1008916274136809500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 954868682575216704) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 1117004867103031372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 128656551526476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 1310752) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 900803493189877784) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 7047258211) (lf 1032292) (lf 7047258211) (lf 7047258211)) (node (lf 3244383) (lf 111062486171696) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 1605700) (lf 548899)) (node (lf 106113677910169) (lf 7822230218754297856024) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 7379562420672666271798) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996386) (lf 8559964864919107715080) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 42334217805837) (lf 136348770959388) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 819749693805658140) (lf 11879620745) (lf 11879620745)) (node (lf 5167996941) (lf 13690830906) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 107761535320076) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 9328951354) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 119853479051292) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9150503904843137646664) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 122055857782806) (lf 3260685) (lf 3260685))) (node (node (lf 87971199107208) (lf 14362001419) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559213) (lf 8043600170231632674868) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 128657088397396) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424567) (lf 7231979450987862016036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 130856782774366) (lf 7158066364012550996100)) (node (lf 6644080675) (lf 981868287690752024) (lf 6644080675) (lf 6644080675)) (node (lf 1468229559387799624) (lf 918834386253217846) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 136355080093896) (lf 122054918258696) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 11543863340) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 98964502642716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989720716) (lf 15033172026) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 87970862596116) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237074) (lf 105559827677195) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544912) (lf 136347898544156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574963908) (lf 13422592072) (lf 120960574963908) (lf 120960574963908)) (node (lf 3326231) (lf 7453250302382673575962) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 123153758814219) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 864790091213045812) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926440472734) (lf 128657222615126) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 8560145025396877279270) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 83571943882776) (lf 114362363281476) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 918817893578801176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 1008906380545622070) (lf 128107132035209) (lf 128107132035209)) (node (lf 876621) (lf 6051207673089068548108) (lf 876621) (lf 876621))) (node (node (lf 1140957193) (lf 12080021515) (lf 1140957193) (lf 1140957193)) (node (lf 3288703013) (lf 136347495383068) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 7822338327135587500096) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 96766955749396) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856673923090) (lf 13422878792) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 169328347856916) (lf 954857684640153644) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909905947) (lf 117661435084876) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 130852219371546) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 1117021359777448042) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 954862085505450036) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 1117015860944076896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424597) (lf 114360618450986) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907717) (lf 105562176487452) (lf 9731907717) (lf 9731907717)) (node (lf 1324114369164197927) (lf 9150566928849641881624) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 120410282221763) (lf 105559827677242) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 96766418878476) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940553) (lf 981884783653765174) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 109959619084316) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 119859653066816) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 116557293060180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 119858310889516) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 8043744303011894837332) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 8560145022098342395936) (lf 3309867) (lf 3309867))) (node (node (lf 18144022470681) (lf 10200776728) (lf 18144022470681) (lf 18144022470681)) (node (lf 811075) (lf 126455917625396) (lf 811075) (lf 811075)) (node (lf 7047258181) (lf 15436071014) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 127555160834096) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 114362765934666) (lf 1204357)) (node (lf 123705863905425) (lf 98966247473176) (lf 123705863905425) (lf 123705863905425)) (node (lf 954875284611965122) (lf 8265006136212335362102) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1108016365787996326) (lf 87970057289736) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 95117487743109) (lf 819749699509993516) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 1116987273641295900) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 116554944118842) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 136348502523962) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 15033171996) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 8265105225299742343240) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 114359276273686) (lf 3211535) (lf 3211535))) (node (node (lf 50029859676187) (lf 117657073336406) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 819754096684089396) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 981902373222563926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 8781505953182282924068) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 8191237178713918963774) (lf 2483101701)) (node (lf 12013838499) (lf 1116976278525132824) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 116560447045686) (lf 7047028805) (lf 7047028805)) (node (lf 7181459531) (lf 7674701293364533772296) (lf 7181459531) (lf 7181459531))) (node (node (lf 1695889) (lf 819754097288069172) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 918834384642424860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 136347495727162) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 8560009907512451268628) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99516071190661) (lf 12885426187) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 810742497637990444) (lf 3557187619) (lf 3557187619)) (node (lf 120960574849172) (lf 1035937873914544200) (lf 120960574849172) (lf 120960574849172)) (node (lf 3522841) (lf 114359544709146) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 819211) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 109963242962996) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556818512) (lf 1008926170010091610) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293511) (lf 114360350015526) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 954846693215076376) (lf 114362765934666) (lf 13221798021)) (node (lf 12148056227) (lf 8043735262827291246616) (lf 12148056227) (lf 12148056227)) (node (lf 127556839309448) (lf 100064014663734) (lf 127556839309448) (lf 127556839309448)) (node (lf 630829) (lf 7010456379322219577356) (lf 630829) (lf 630829))) (node (node (lf 2214731785) (lf 98965107228724) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 954868679756480540) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 918839883811356736) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640382) (lf 122055723565076) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044239291965458) (lf 954875276826345483) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 103915996881045) (lf 7527136367765052981292) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224209946) (lf 9150593979034708475980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 91270202834976) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 16644137080) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 117659824472116) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 136354475212896) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7231979454286396899370) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490069641) (lf 116557292929052) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 9150593950447406153752) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 1116998268757737530) (lf 129206509461699) (lf 129206509461699)) (node (lf 974947) (lf 104463000387596) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 12214255627) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 13690830876) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 9150593972437638709312) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 87970996813846) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1117009264881107028) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161190) (lf 11543543852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 8265123246295321624660) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8560226086891635212320) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 6715389545532692463640) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 1116991672091082804) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 16644030584) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 111062486171696) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1704016) (lf 1335431)) (node (lf 1008894837821472912) (lf 819738701776470040) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 954875284410613892) (lf 105565330604086) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498697) (lf 91268592222216) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918813498284261508) (lf 954857688062918700) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127555161342088) (lf 900818886352863260) (lf 127555161342088) (lf 127555161342088)) (node (lf 121510062301381) (lf 1053959967663112250) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 8781695091172493295628) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122323) (lf 918839886160166976) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 128649974808604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647172) (lf 981894676641169480) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326223) (lf 87971265249306) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 14630469643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 981883680853540916) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162959) (lf 123159664394326) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 114360350015526) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 105562176487435) (lf 114361960628286) (lf 4630618117)) (node (lf 15235080355) (lf 7896071238244798824472) (lf 15235080355) (lf 15235080355)) (node (lf 7047028745) (lf 9150548930943806783542) (lf 7047028745) (lf 7047028745)) (node (lf 131407411765419) (lf 107761266884616) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 918833289090400308) (lf 1302663) (lf 1302663)) (node (lf 1053937981793255562) (lf 100064014286876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 15704342586) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 90169885884436) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 810731505810817156) (lf 918844284206678088) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 7084369473998944649260) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 136352864600136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277083) (lf 104463939911706) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305586188) (lf 9329164388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 918833286741590068) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1117012562409193562) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260747) (lf 8560289140584953397286) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 83571944226840) (lf 122059750096976) (lf 1368199)) (node (lf 12148056197) (lf 8043744270026546003992) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 136351656640566) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 87970325725196) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436088337) (lf 100059450884107) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 1053947873035026460) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 9150503900445091135552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249018049) (lf 107762072190996) (lf 17249018049) (lf 17249018049))) (node (node (lf 118208171548823) (lf 112159246549068) (lf 118208171548823) (lf 118208171548823)) (node (lf 846776247694688404) (lf 9150485875051465343020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610245066955) (lf 1117004865827799116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 104464342564896) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 774702701744455704) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 981883681524891700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 15704342628) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 122057199960106) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 119852807454731) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 1116976278525476888) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 1117002666804314170) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 1146892) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 105562176487482) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1008922871206674460) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 126456722931776) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 90170020102166) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 981902372551442443) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 128654404042796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 123159530176596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777233) (lf 8043555118842196099096) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 954863182198292534) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (node (lf 3539301) (lf 111063425695806) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p34751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48360198094a41746cc3b6520989660fac903c43d08591f0e3e184dca40b133c3385203862219c2900c0ad0e2a20a437f8068a3ff05dc0a851fd8e2a02b28fdc2c1063d45868b0826ca3ef47dc05651f9818a19c2409c82d10261a0a8c6d1b30eed459e01b80648e0b05dc06b82f30e0a1fac3b2826b001600148b347058e0a1cb48c651f78e361e76404879c8e7b1ca439e4717802202b438b86e88edf1fac3b751f583ca0dda8f8c1cd00fe47c28f9c23505d11ee63d087b8a3e30eac0cf879f0fd61d023dbc7b7015945be056916f033d426605684e121321c528f7d1db079146d68da8208a3db31641d18deea3d7033c048806723d346cc38642ab87020aaa8f3c5030afe15528f2c57f1ba1478e18483b8a3c3020415551df873a0f0a8eec8330f2b20b43ca516b8ede1fac38842df810a039c16f916aa3b7207c3d346f18de21f22377c7eb0ddd476628091508df31be43e951d789f616e28eac6950d71474e41987df905a1f7a40fc821103d1c7638e80ac8fb71f6c3fb88368f9b20b43e650cb866a0d3a3b4c76921960c6a8ddc0e5043944968dd83b88f270f0c8928792a3a30a0c1bb51cfa2760d328e6c69f0b121b628e5c335069947268e283e2a38f0cec1d18386a38b03948bd51c3899619c2417c831105e44fa8e0c4d10ce146fe26580caa37b13442d6471f81c61c7a8acc0b3017245628ddc0c70ce146be19a91aea3730ab48dbc0ad0e2e1daa3b0c8190ec146d63a891b390321c0a8d8c0ad2306055a8d7c34d047e0e1a8d6c8310f2546ae06383bca3530d348d3d13b0d7146963b59187063d430e02390c2a34700d403251a1a27a1ae28cfc0dd231d1c2e415870aa33b02041189191055a466e3af919990561daa8bfc08501d202723dbc71510521c223aec0d3059a0c7a38fc085008a027237ac7b90de302b437a871e8dcf1d743b286e70de21bfc3db917ea32f1c64056517fa2fe01a28cac7650fd61eda8c9c77b063d4646118826ca31f02b438a86e70ee60c7a8c6c0650006053a8c5c09106364626385918790561dd28c2c08b098e032a8c0d18101591ca640c8728a3071ca440c8718a3031c6c860814e8ef71bc43bd517f800e10b28bec4a107f545ee04291588e4b20a4392515b80ca02b48ad86fe8e7f202439f5179a19a0c6a8bbc1cb029d45d6189837aa2e720a43ae473b90561cea8b8c2e905da02241878235057d1ec641487b0a2df1cec38bc82b0e2d45b60ed8309079e0ee23dfc73f10121efa3a6c74d041545ae027809ca2d3040c0b3472b8e5620243b15167829e01948b2c72510521bfa390c82b0e4142e604590b8a2c71bc43b251618eca02b4378871c8357021c0d541af810e06ba8afc23104d506be08581aea2bb0c6c056877322b720a438a5159809a02728abc0b322ab02d41de5153a0fe1ada841c087035d0ede34a9082876b0edc06283b4a223103c3c8c5790a5d1bee37d8790847f44443c9423d847a08fc34851518a42453e3e986bb0df31be4412514da23e1bf637e882ea29707ec2dc5149870e1a042aa45bb892616ea8a3c16106f545160cd81b8a2871f4c19a86f90f0e0d3a8a0c117031144fe34a86d8a1f743ec3c9513d869e44ee40e8781905a1e0289cc81d0d751bde40f86f70f4e0f0a37ec6fd10361aea89bc33d06b544d60f483b9226703242d75131822e0d3a897c6f90fea16e2896c6ab220d44ae340834ea2531a5435d5127a17600ba892c6fd0f45448e3e78520a24314042aa511f8d421b6288ec2050789446e3d1878b90621e2a88cc7cd105a1fc288bc201078944560a581888f071e0c1e286f70f4d444e417911190621dfa887c333069d443603c8458a21705341b451098d52441e36f86c4902b205434151058e8e1f3e41087ce8fbb1f744188742a20703cc1f147358df21cd2880c7e30fee1e6287fc7cb21fb20c43ee50fb9062206a87cc7cb0faf20c43eb50f7a1e21a4287ac74721e720843c150f1805200ac2f250ef861e0ada876c57308e6129a875c6b721d316dc27dc81f10421fca278c4f1016e13ea873c6a1073e0d9a872c4ff0a3d438e11a82d7056d438636586cf0aea088410f81db07b5437e1aa8107027d43761c68358a1b705fc86cc103027d435e6ae90d59ad218746b250d38876390a868c6dd0d91433e18f90cd8eba432e4148772a19302cc05b85aca18f0e3c36850c5816e031c10f50c380b603ac0c2807aa183202439550bf83ba16b285ec0bd018600ba85dc23704721a4285cc4cd090542de35485a6a16b03ac0ec8183043942ce26880ca8a37042428d50b18aee12aa857c6850d161512856c6df0d9142ae35386c6a15303ac0ec8183043d429e0818140a14b15dc2574227816202fc1114221844e02cc11050a38b86428626484f8a13f0314111509d87aa426e078832ea13320a43e150978262096401745c7861619ca2a4c5490d0e150a2e2c5c70b8a1b4284ac5c10b7e1b42846c4c909f202cc2d645ab81160fc484645a78b56031c2d3509383ba170c848c4c90b59423e02d80ef089601ea846c497098e11f2845c3110575422611d82b68ff720b43fd50878aee1b42842c4e709de032a841c6b921031b5c83fc81b20fb20c4417507b8d321aea0d4c113035141e634d86baa0ef1434287802ea0eb0cec1cb8384a0e708ec1868280a0e315fc837c5030aa5) (ReplayFast.packedGroup 6 0x108297cc05109360fc420c52f78b0616e297ac5710a1614c2979c47325154bc640e91288ab7164c2ad52ef8a1614d2976c39d07114bae358854aa5d31ac41bc52e78a1214ca972c5890b714b8e37085c8a5c301e40c852df86660e7c1b452dd8a1214c296dc38d0da14b6619e835ca5af0e341ad52d58f2e43cc86552d38d6205841bc52d18afa159a967c57308e61592966c7f10b6d4b2e35881610a894b262c1855688b701e422d52c78a02448e89187e0a58b0c3c1dc52c38fe21fcc3e6881f0a4219e435d52c1869e19ec35d52bf8a16159295ec6990d764aee8ed83c4a57304a40de52b7a35a1d0a95ac33507154ace19483daa56301fc03e92af840206ea956d1e70fc24aae40f86baa55314042ac52a7810a039406552a58d9e129a951c5730ad54a86028809ea53f120424183f1214948e607992389ce3036c06780d91ce14a661f5843f243710b4713d21b00d1388e94c8e230606389a94ec7250e114a6e2ed8642a5330bdc17a8e3ca52f486c0335295808a027a949c5a30a221592948c1df0216069a2b0c561035117462fd86648b97174436585ca8e9f02443a7820aa51f04440d3528da15a434411151ff81b20be411891fea51714442b785990ac94a26082928783ae069a942c1a70356044c2b25283858646928d1c5e323454a062f28690a4ff031410e527d881e129a157c08105f60e04157527b849e1d6c39643d787ae0f54368516386ca458a93cc5090a5d48ce3ce9232a4ef0cf41ac4e9589723a5293ac05d03ca032a939c1e702cd49c6185832e8e9b1c943a65163901e1cb48b19214a3f301748fc526f819e00cc032526d819213ca935c0f10b8a13ca934c5790da1499e1c081cd033d499618481e9244542ce0f490b2a4c705040a4810706b14986339867124bf176c324525d8a12444292dc3e708554966081816ea45f079402e922e8e9f1c2c3a75257a33a10728dac033036646d292ac4d1247942ce18b90b28e471c8c38652538bb61852928c3350709493e2bc8530a49b02d405983b8894703a4251809ea49707b40c45249805a106a3e1c7ad0f85491e0148262a48b054439e81a0a48719242f18262a3ff0b1401991fea48342ec131523f8de61dfa91ec3170ce548ee1f3842ca473170c111523783ca48d60818166a4570424888520d809e0394171809ca41700a4086835b04c5481e0e181b1006a46d28ffc2ad241601928fec081058608b43b451eb81e6087a8d2c2f1045a4694156519d87ea0fcc348517780ca45948bb518b83b6087284bc3670f161dfa418c7f50b6d20b617980d3007a0b3440b437d86fa05a2415c76d0ec24852414c17722ed0df6358837686eb0dd4344837c90430b0424280a09033465421643ad83aa0eb23b4c2f10ed1205e03e918a8f6f01f43db46f589761bd240ac137212d0aae04082aa902301f48f5480f838a48aa406c1c523fd1c160e28704901712d4903480980fa4832402c2f92339067e03f819e812b01f404a42ad81020ab20d0c07f0341068e03f81a2812301f404844678106119a232c08308c9024e03e80928fef208440a47d990421f623c7c8210f1d1cce41087328e8b20b43a246eb90321baa3acc8190eb11c8e40c87228f5b20a48fe46e590521b923d5c7ad0f551e6e3d6879a8f131eb43c4474b8f5a1d2a39bc7ad0e6d1fd63fb87f48fc71fdc3f147d38fee1f4a3a4c7f70e91200640788008f77203c3dd47fd901e1ff2379c8310de51e863d0880c90071e8440147ed8f421fb23e4c7a10f911ebe3d087ae8fd71fac405475b8fd61d6a3f4c8090fd11d4e40487528dd320ac374475790561d5a341c8170d051bce40886828cb3201432c40118de60042376c6ed00211bae37580108dd31ba400846e58dca00428dac0d7236948ce1c081cd05f60eaa8bbc0ff22ed47de0e191f6a4631aa436250ef811243ba86fc05321bd438e04490e2a14703cc851447d811611f2052c0850149028604280a088ff022c23f428180be0a0215fc089057d0ade04482b68573022415c42bb81120aea844c08921110af604482bc82cf01740b3416d80ba05b20b7c05d02dd01ee02d807a813f021404f409d810a0272051c085014505ae02e816a82d301740b441a9810e06a20d3c087034d06b604381aca0e7017c839522f862e46fa3b4c769055946d68da8064a2d3076402e817f22d147de03f80fb0362067a8d1c5e1005d1c0e38188190eee0c828c3c0d923451e7e1c882e48d831aa4360476ba30e1daa2c8c0d304560b34867826a875b16448d881570b2a1cb43cf83ac8b23164c2c891f7075948b62d685af22f314442b5515f81e613d23cfc7eb0f3d0f8636586cf07b50f661f086cd07b11f063d087c08e7320a439c4765a2be0a948bc46ef80221bbc3b2522b81f205cc0a752298056107a913c08703c6488a912c105005d47e60ec80caa36f056408a42afa36e0aba845c0892115423e025908ea3db47b465d471b818e47e2056c71b0159488e07a92218992032a3dbc7b70129487e558839f1581487619380caa4371ec437f46f581061bd49045219843a173290bc40908a9485617c915e8f7b20ac3de518381120c140654481811612023dac0f1043d1c66056918302a11c5605687150e3220a440c86ff0f6a019c003842aa4270db41de44838116120a908c05f060e032a907c4c90b61)) (q (ReplayFast.packedGroup 6 0xc4c9094e9589361d061f8847c833f00f417e822d05921bac3b682ac81230e041628091033e000c0058e9481231d0439f876f0e1e0aac0028090834715440d14e9585e23a520abc1cb01fe055a9d8c0e501394ebe28993ab87f21a429cac0b1015e0fc402a802e82ff05fc0b4427185f209c2949c57308d64a4a922c1cb01fe06c40b99244a4bf4aec35e52298b9245ac8424bcb9aca195c5be4a5981e617323eec7dd0f31285650a8a5913da04945804a59824204a452c4a15942a2aa40918bca9183210c42a8129109121a64608869024a21da460c12302422302510c05d02d2008c0654a1f9442187450f47dd8fc615520ddc7dd037546d634b86b6a02b14247e5c6b10d213a3637090c69cd719e433d93949c67142c2e1856725124bd24e8c1db265d267623984ac93331ac42a04997868204d41af498b805e41dc29881330439260e2c1855292d701e40c64945802e48a2479c39f078923be045808924bd22d680a84391c6522ae35388a98dbe1b0a44ac4f3010a0224194888584b60b9a33ac25b06c118de7ea8e83058a3fba279c91511e613cc3708637110a1b144c088ab0c6202f405d80b90d4e22a433a83bd116a19741d19008910b1b8405d80b9011223bc4c18885054a0ef444a83a31f9523be3709231017a02e404388ef0a9a066c36289810b623cec4a282a51316164c4e849458112021c79648ef8dc223bc4a282a512d6260e362898181160224342864892d7022c043899d0ade25aa477c6e111de15bc045808712d715ac4adc6870d89251605d80b901120ef47e548a382464c6231bc63713ad13ce31b84f313ad21f61668e6a89e7222c27989990dbe21f491880bd0172021c4c085a9276921f636f9109275d13ce4cc80bd015e022c0428027002a021c2be8997109644249d585691146260c43e896b0ae64eb420c84f312b6251404783ff09ae3a324d8d3b30951265e36f89990d8a1aa44c089830b06265a4d3c1c32369266629c88f3017a02ec05c8087276216a41de89991e7640141d188ef033622524ccc9b1133216244d349b18afe164c4d853b787d61c5a9dac19b1e754ece05e80af09f14ec629c86df275f4eac362537d817a02bc045808526f94eb636f862d0d854eae05e80b90116021c34385af0ad94e8610c818aa70f206c83d4e559caa0b247934fcd84320f8a753c4e90ba5229e03c818e914b022c0428027002a4e82341c6830fa6147a450c7d30d0518de9c38636913b196c36b489780f2219e31584568c6f225c43388a106761a6c31b46399d5e3a9c0d98e488c6f022c04486bb103a229c44e88a51026175432488ab0c6e18e47e648a58116021c27e850125462292433c84b114a021c43393a983363ce29d3c81d0f02432a9d2c34f0f12209c83c53a3824a4e7a9d0c4ad095613a420e539f869e4e763c488270d754e6e96185b8914f194c4535399871e4e3a9cbc33302420d3a9c6c6ad0a8d230e2ba92dc90f30e8c1db486b903a1e048e548578a021482425c08b010e15c49c64845908a21ac425812910ad21ae091812111852116422886b024a21e2885c6a5221543e6352814d024614fc87c8520a72b14849c9c34f27231e243ea538f810a0224174538d8a1615aa9c5c08501120baa302c6050d214e260cd8f349cc30e4473053878caa26e2477c9a7074623ba94cc4bb25314e1604480850d9e4e0a479c8f3112d4e0e19482e89d631b3c365916907b927364dc864d1399398612d82ea9caf02140438e4b9cae392c75881b51cc1395e72b8f208df71bec1b453818d360da435d86fb8df6209a9bfc28f07c54dde05c80bb077a4dda479c65511e54df627c84aaa6f7160c2aa536fa6de3cfa9bbd37712294de6019806723d220229bbc089010e3ce47e8838120054c461c79310a6eb1b3c1f14ea99cfe06cc7b34e579d5206dc72b4e4b836206cc7255373836a39929b8cf351cee06d4768536f9cee06cc7af536d9daa3ce40da8e7ea6d745940a7536982c24d9e2848546848309041218690a6cb15fc9b1c7df0fe216e29b0c08105e21c729afc5af016613da9aec0f509ed4d6e25f83eb0c0210c29acc0ff0e314d5e115824ea6ab04dc1b0535381ce0b54050535183c2069a9a7c69d0dad4d36078934b83b6032a9a4c0f1268f07740655345a01e110480f42d1860a0b449a1c235056d0e0e1c18812a68300ac992907702814cfe741803b1db14cf6024807aa677188c69953398c42187469753379bca4a5e32a8b80905f20bc40d516b80ba152274cd2bb20f13a4694b842a8f83474c2aa40118f8200423d0c7a11d3212fc7484e95858a45aa3d0c4b31d291dc63d08770a2d702448b591e0a66b1b743685333839603fc0cf5331a3d20242997c089061e032a996c30907754cae3d283c4a6530b1411891e0a64f015c01753258bba1abc3485323816e02d4338476b85e20c6c3b591e0a6431aac362531fa1e61e9a8a6c3a322994c7618483bca63713442e34421843215d4210531989fe1482989c4ff26254c5e2c491cd262b16e43fa8836a627473429087cf10694c4619483e2a61f096c1ac530d82760d6a985c6df0da14c262ba86d0a60f15d429753058d2a4762981c5110acd052608281a68287052400b8142a603142c88852ff8a1614ba97ec4d10ce54bee07484f68843174c2e683e324ca0f7220bc4170036) (q (ReplayFast.packedGroup 6 0x98aa19c48108fe142ca18c3f10a691b9e30086e6a85f01fc04092b4a85b134418880caa85700b41404e918c5a42b238ac99922d1000638a800100123a42a14c103002e00ac20e93f30835509e3468614a84b036437354238d1e0dea90dc16d24b20642373d21b0dcd09c61188270a6e7014c0a350d3a03a40c431d8fd49acf434c6ef86531acd434e327864d1ab93c2e78593731e4937c62ba85308d471a8c34c869f1be117062e090d2a62717047234d3182524c4a696cd31267234b2414c033105150863958154a83f08ac17f826aa52b038c94a541d808e040c0c08140a837142c2b3541983c60522a0bc0d509721edaa0ac5df005d454e34a91530da94cc6077844f00f520a6067933100c91d360e581770e9a20a29e8c5e108e2190a336c233050119ae33580c90cd9426617a80e121314ee6028809ca6c3012c226807aa037087c746821c8eb318049dc470d8e1a1d641284f9f8af214d27b2c5010a3d1bf637e86d48b5315342d44719838a037438c476fa3c21dbc9b04f0b836e06c472e45bf80ba152406180bf25ea16b2213c6870d1e0dfa20cc0bf01620872133c5bf00b6099c20c81751c59106602e8f0c84cf016c7168267019e10e421980c301624f4427a8e7f0942403a133c5bf006a01949e88e0b04ce017420c8f0c884740bc80d863b1fa5106602d85bf022e10cc02e818d278a170c8b590270a7a2162133c6ff0e4a1c042df8035022e10cc02f805d00b6061c41d84231ece3c347d08419101e071407c901909760fac133442380b616fc08b805d030e20ec37f87250e0210f401a805f1eca3c2c7cf880f038a03e40a88423084e099e13386e8a827074c29e815084cf099c3d644198042004c24b85ab25ea1062049c1b701a2024aa07c6b106fd501e8b58990a80702fc00e81a6825b00ec068812ca7eb15e42848534a77f017c3568614a73b0d9438247ed859a0252397c5970fda1cba378c6f109bd4d66115826a8df31be435e509d8faa1e241a945bfa7a216fc219805b1daa38b49ce8e0b8872403a483c2010b7916fe2df93d0908313040e9853d10821c2606c82f30f5a1c6437f800300c916fe21980c3016213e49df89070b7e15f48b5843300be017402d802100263b547868fa11fd6130421c93f503a614f417980d9201e1b3442085cd0f5a0a5c384920d2826106c73f82c1090a2022483ced50b7e500c9e886cd0afa10cc06180c1017e02c448384f90b9a0f5c84e821d05a60b840b8928900be01742608f0d1f4239fc7e88f3903a614f403e80cf26b1241e366857d22d610cc06180c10162017402d801d0026382c29e84f90b9a427443d8391028e38cc944890712fa066c70954038b7e016c71693d10866030c05884f927eb4f442be916b00ba016c786853d0b8a063c9fa8858a7a34efc726c43d203d380621c843f20a5170621e843f20c116fe70093d1277e10f4726901f086610f421c85bf0b820304058805d00b6007400986d12806063c828832f071a04fa828c01d00260e4409f45bfa80e41442df904e9c9b4efc21e901f277e10e4726900ea81b08c48b04e4d9fd64f4472694038b86409a726d3bf1c9a500c25082c12819500e9df94032822503aa09c013003e0d5c13154118caa26d2a07c433018602c427a940d890a39fc06c805d0066025438691b327ea01928c8c2f923214da63589368a817030405f83b2a2ef00cc8bb45c1887a409c2e0901ea81320bc8ea54078042004c2968577083139362198e4ca80b0b348c754038162004c04e54018d364ffe8d3910ea6b30be49ac53fd803a004c0a3539d8042004c24f852d08313b969ce90ca9c0b20743c0910e9c0338142198e01278a10f47714e018866381421c843d1c023b9406180bf1dbe4fc497a85b09c9b030c05884f49c033b9446185991dc6016c02e80210026170c76f8ea31d6a062420c8177094238047268ead0366210a702c05b1c094fee379881aa497016c02e924aa7f31be435b53f78d161a142a346178f020d4a309c6170d0a184a9f9c57925b94f469e88433018602c49f953f59e1a05dc7b353f389f2407a9f8c02100261072096c1b702594fbe0bb8ea2a7db1a5436a53eb88e6190a9e8c43d277f016c71653a784564efa708c39d227d11961f584649c07072c9ac4e01817e00748414dfd8f020d326fdd3a70d7937e66fd8e031bf206cc7004dfb9bf637f40da8e109bf706dc0d88dfa8e4702fc0588171044a4f42096c0930e4604b29f4c62d129d4f9e3c190caa437003c002921aa7cb15cc96d53d180ba016c9e853e38d5622a29f0c14d1e3148fe91f834ca7bf463418f53dd818602fc02e85af27a616b29edc39506fd4f6602e9366a7ab4f5481353d78c5a1b1a9eac0c3017e01742d785ad0d524f4e2888546a7a34f449e98e0500ba016c0b98e0aa7a701749e8805b1c2d4f469e8817702f23a829e8ceaf02ea3bca836c1771ed13f0605f80b1043d3efe8368fbf0bf63f02836c5ff0c0241b2418c6d9106220da9e7c0c1017e017c02e83750d5622a41dc53cd873e447c9e5c3c327931eac41c48c18f020d3a434c8691181204601c843910214f1e02f805d067a0dea9e2c0c3016213e29e1c12526314f0631f86410c1d4efe17991608dcf1b9c13653bd8d161a3c12253bb84564ee6180826ca76b0114071807aa767199c2ed860ea427) (ReplayFast.packedGroup 6 0x4f6aad2c40d0a691f6e3ed853e905f1a5441752aba39a4aac41a55a384ae097c01755a18d5e09ecacfc5dd0c2956763158614ab371ac48a355998a261774a8f55978a264c928e9c58326f6474c88f559580f2115aac9c6550c9a2dfa3b7c2f10edd564607082f7231d44e634d9138aadb55b43bf558f880a100c686558d815a1fa42cb523f866648faac5c69f0a06164c3e086d8ab13189c3605315a62a1b62ac3d36320e154d6a9a86510c9a2ddaac2c5830b123662ac1cdc923ce36ca889d43b22260d3252fc5830b12297aac0d11d2aff4c7c1a747318f021cc23ecc14d0d4a140c2bf91e70fb214faa57c4e3295d55f631686c0aaf715fc2dc5579816e16ba840d0810d754ab634c92acaaef03cc1129575818e13daab9c267129d55c628983faaadf144c348556da1fa1552ab5d2311a314f0e09293c29003133423f460390462004301556989a615f42db556784ea1852ab2c28508ad558e1998368aac31abc30a514f87fe453c7b2555f8e7e1bb2874d0e90d75503e0b0940ea6f714049bd555d84ca556e199869b06cd55668b48542aaaf132423584a6aaab13342d7555384ce214aaa8c05b031d2f6e30a860f04f219c25e8cbd117c615fc5ed4bd18b12160c5e8554f89ee11522dacf6d207e16d482054d1a9a212b2aa6c3f108fd552e34a939ea59b15fc9669070a25744ac2aa55499b8a19445b755479be619445c0554583da0f62a7fc6af29fd4f2e9e586d6aa87164c9f65541822e4e7a361c6290d8522ae31488aaaa7f18a4855553da9f637caa9dc2cf06994bfe2b892feaa7316248a5548f8a12523a3ecc7d90fc154de6ef86231a7154d66ef865516fd44ee89d8352aa6708042dc553183f606e2a65c583299554be09081f90f0554b635785df0d2154ae2c985831b4154a6102952685730c3c15c5485840252126cec5931b39549e8eb86baaa4b15c4285852f25ea548e1f8952180aa106aa8fc6ad0d214e9e06e93a6aa3b014c29a46f78dee1ae2a8dd0e923a952b6a568540aa33100c28f551780ae1072a8ac65d0d3a1b5289cc333102644e2a89c125292d54461008782aa1f1aa4348550d824628629c9d3930a4d542e2c486d4aa131abc1bd55078a222662a78c6af29e1541607c8718a39f473c83c5503811a06fa9e1d393278554063ea873702f553fe13d8376a9cf1a5ca7354fd843217321a6c33306994eae1fb93aaa9f704a4a4b54f9809e027aa7bc4c5231d53d618c82e4a9e7131c2e454f184f61852a4bce6b292d1e0e1cf8782a9df193c3268d5ea9db0fe42f254eb825239aca4554e985424a5417654e78c3a1ae2a72d12b0a49538e20290e4a9c311440258458a39f0ccc8e749cb939619344db54df8af2125c263852f0a1a142c24147158e2a1522a6ec6a70c31536e865834f06663012a6cc20103f229caa6bc6ad0c3151ee1c7947a95d3066c574548ba9161aea89dd13b0d7953563118bb6a9a7188c57554d18906131c2575431811600bc09f9430a8d351a456e54cf818e0eeaa66c5b909f713ec35b5225811614bc29883f12449532e2c48d96a9931e5c955c6952555531e1c7930aa98b041409f54c3a5121732a60d4771be552fe10094bd872e3a624a9c26712a552ee1cf8e9893b327644d48589131952e66a08def0c3e379aa5bc19b256952d60f083b8a59b1f7c96654b38c9a379aa58c33306a152be27580caa95b1a2c30754ab8a2600ba8f7d1ef0d7552a6350839f0dad529e3568540a94b04a4a4f5449a8924942a51c23f24a152861ce91d521f64942a4fd0cb22764752a4ec515005d526e34586850a81526688986d6835f077c0d754978d76511640e87810f9a5112a4ac6810a41524e07984f8a923473c35e47838f06443aa47c6a90a8134ce32e8d329adf160c2c48d6ea91b04a409289f2a917185c40e53138a2a1a422e0c5c1262552262c19408a90f193456e54858792476c35c547989fe51e29a2d3451c591fbe87e87eea3b3048c8ec515189fe454290dd21b031d520e00f80c1057d520627d86bc905f20bc35d547f873a3282a3ec40321c951ee19482eca8f304a48a854778c9a37928a8c69922a138167029078a8eb0ccc09493a4a8e73b4476d86d31dad51c659581291b2151be0eb80caa8db17fc8a9546b873a46ba45ec267117951a60fd8a40a13b04a484e4a7f94fe1934543509da13a149aa33c201037151963158612a8c701e40c45461a89a2ca2a2fd4551a05517611d830d057d516e3268da4a8b302d405982bf0052069aa2bc2011a0951563268cfaa8a7075c111545184ba0bb2a27c32b05d951363268b20a89719346e65449a3ba1b5aa23c64d1b090f7e0f6839507bd51168958520a8871a5434d8b96a8832faca1fc64d17e1024617a8090833f01f40cf514d8d4245323a7c0d10e9d0abe0e682aea417040c905481781a6205a3b4c0810ed11d3606b874ca87b0384190535f89924d7a2e8c4c30ba11bd606d86f48fdb00f43f641a3839e068a4cec573133938ce2ba8e32a6af00dc9ab533b8c3a4cea9a6c309269943e627f90f88ab7140c2ad520782f2481a155c2fb055516fe46185be812700ec04948a58aee22920bfc1d902fd484e0f29212a61b0e34986543b873e447aa1cc0e9013d48e60ee92389013033c40454378dba48c22b0c1e30ac1128e02684a2a1130c348445435809e)))) (q (q (ReplayFast.packedGroup 6 0x26a4464869310a21aec41287f52a66210aa94c6b113252066261822b1031276646489a90d2624eca948864935b117432148c98186232405f85af13b2409a4c4c05f1f7644f44c486af11d620bc02f805d135a3eeab41c79528d959fe0cd91e6acfb04a488755ab84ce250c4acd11112b151b619a838692b32564329898493b323244ec513d8c0251b24d6c3651e1d25f6269845292cb1a4c36c86d506ca180447d86af138d25864d489ad0b12160c4be495f90ca162442c494b928616244aa491793ba16244c848f191d6162447e48c9922e2324354895324ba259432989ba9193245c35682671192252c92e89610ca626ca464c9171192099c4a786b124ba16fc08b88e7066623c44af913d29cd23c632989b491cf239c32988f0919322f445fd25d117e194c46449178d521a4c4d4805d00b60074009916b0afa245c469967d2b562122b3ec69300ba016c00e80132d05245e4d489172cfe59f2b41d52703da051c0c4567da2d615f429c83bf0d26017402d801d00265a0c0c7814510aa549c1338ed51c5a3c34094967cad0745ac2be869303da549ab40c147031959fe4d4891722d615f4349805d00b6007400981712b57051435d95ab27dd245e354897727fa1aa435886ad138e22340948916acfb035c0e282090ea246cc394806700060542761c1290a4d245e47d89dd018202fc02f8917077a432c1d1877f1d8641f4300934eacf715f48b556798d624f1a70ec57d281105d60ba81731c3959de02f805d2ceb1a34342837aace70cd4379563784820afaa0fc391226d1bbe11586ef283d50f617b943c84db05cc13655a18c5656823f6c0d30fd94d6e2b7963682ff040c0bf53418dba1b123b2c02d268110863708420854f0a9c3b251958c024d6c8ca826e9033180440c875884db0714b11400580ca00141364e0380fe380ab38c5750ba559be0fc9104acdb011c03d530f87224c3ab35c129219559a61c886d0accf05bcb32c34106b5598e03a80caacc34514b2fd0f521954aee95d86b8acbb0cd4b2dc121273d441628081230a4244148a2557faafe583ab2cc07902c20632a77d4ef1be5595e76a8e2d02ea3c32b2ac583223d594e32290890c3120b67f58f871cfe20b47d05651810a022c2564e3f810e022c2b54e019c0238fc21b8e46ac9f058c9fb564d82c6151ab25c16306f5592625e855108c95816aff9604ac8f05641bd564582c24b2c34792e88143038c050409181a60242b21c68d0d0a0de2b20c27304891cee39d87009b571a546d5563f8c1a1a42292c5010a4958f62be85cc94370e7450d563b83d20ee2b08c50b0a1e420aab7c055028935bea958d6f1b753426b088d089b5b1ac4ab746a38d4636b2b1cc33d264952661ce9499239558de2cc9302ac6b3e2c74182c91fa94c4e16192509ef71ab4989487d9f8a21f47bd56219fa23fac1628e7e9efb022cb104e679cce3f1c73982c91f01399e73382c310f9399e73382c51ef958ce1cf839d167958c61ce83869f9757fc7e5562f899216bab16c397172d58ae34386149f9714447e55629a45a15a2182c305056d589e7c38e7f059a3faa0efc1df02d13f967f28e77059a3e12b12c1df0216059ab10c3f1005d4fbeb108eb527de381ab11c0f902a15886b108e0d02f23bdab10c17302ea3862b0fc30f057d58761fb847cac370dec1bb81e502d156be05995aeac33196c32256178f2a204c2a783869b571a8c6d551f185f647c2b0ad5550ad547c61c091f0a5bf1a8496f56138a7a380ab08ccc5072e318ab07c39d0789583619e8fca86fb0df41ba560ba04e1b4c8155505810612fca8247059e1a38b47f58fa10e0a3d9a37dc6950df644a2afdc6af2bfe1a42af6d5ed2bf52fee1ce8bfaac130decb03c10f0d2158163589312ac070cfc1a0802eabff0d0caff55db80be0304aed560183ce063aaffc345005d420634a9080abfb3f8482183811e991bf634a86fc9f473e8c7178fed1e1e1c147b455fb98ee0e8c6104d9b89ae16f26b7c5891b3529866b78a608deb407c80c8fa1200638b48158f39060218040e686f487130e7436c91dd0711307660e865d183526b64d689a30afe264aafcc6b10a2a0d1434855f78afa454aafac16106e957ce71688291cfd57c6347837698030e741cf8c00abdf400c7f583c11ecd35c61ce838494d30e5c51c4a619ae2164c6bb4a5f94be29a42c98a6094cf29c42bf8a66982731a41d18c12abdb0e7c1ce8c0aabd7059497555e98f1e20d2af3c10702121a42ad9c6952b65579605b80c70449578e1a28376abc307742d755df83b60ee2a51d1cb073a528aaeec86b23a9576e02e80bf07720dd26d6c6971b595766009802100b6107c22b50b982c2229a234d0b1253e11a485c55d78a8e49cc2a055d58d2a1a646d955d38d2a1a6c63055d18c3a2fba44dc2671135573e36e93209b571a746d555cd816a02cc1dd55cb848e0a5aae4c27306f5571e14f933d0531571630f8deca7b71a7c9ed55c38dc24b6aae0c14d1e1956fe2be943aab7b568c1ac55bb873e0f0aadccb8104962fcaadbc28706f556d6274845aab671a7c3508c3eab634f2436b47c18d3e164c28187c10da956be05b85b09163195445855ad89da139406555ab83da475a8f8c0fb23e156a63568691282b1774a0a55678bbe559aad3d52d005d4f6e3eb907d0a06164c29f86d90296) (ReplayFast.packedGroup 6 0x364b4fc2f101595a762859140ad3705842a356998b064fb2875c6990afe43aa3edc69f0fb61b62639c6cf05d1028602280a0855f0e0425f863b055e31cc1018a32ad2f14249655695918615d4af8c0550a5d51fe1d1833b0709433e16680d3219d4f2608281090acd494e2ff8f9c9a030bfc1374c718d0e57c260dcd0118e20e8c60d46e789861b9a791c0cf00d13ace18882be8f2741d41cb87929d5709ec14c4e638af214da72cd3c911e5296652c85c8937b33a4a3f8db2836f06dc0da81b11cc506de72c81b71e45235633892530ce51de675581b31d651d6e4de88b304962352386c03d059a1c343f647118eb61c423a9c7530ef15a4e71681771e195a4671281771e0d5a3e014813ead1b009c20d415181fe0542b45c241056d5a1eb4393eead1313343a05687918615d40f385310a1e05a2b42c54d21055a0e16282f1063559ee12090eeab9738540bb8ef0ab57131c27a4eef838e3bbaaa6c0b3018e13d2aa0c10f02dd54a6263954ca80f005ca03551586760e1aa79cb3921962d42a0dc1e3034d1dae11682c30ed5501e015841aa80700b4015834723394f7e04082f105864572190c2f106414bee26484f4a55f125c27a52998d564f5a925c6dd0ba542460f3909083bf0b7c16a82448217042c0ef50d9808e436256cc047028928fe51f8205040227aa51fca3f03f62b62910d22119f2291c0fd8ae4a443488458d81f914f14886102820113e5480e26284b90b6d45de9da8296a2df1ca437585052c45450623992a2a25f040c0b5507183ca05b27ddc59b29e615927d1c161031d386e09d836093b30ddc1bd829f075e0cb493a49c981b24f7c03449c78be2473a4c8c4ff227217a48e7498980ae098a4c2c6a90d8d25a6b01802f02620d6a4b2c1171be1258609d853287f31a2c2b3856b07f220024a5c45d0cb60a8c323493b8d1e1a242a249398af212ba499c6cf0a6124c6107892987620f62492c38d24ed247e28a8546922f038425b915c91ff015c7be48ed89324bea001c07f000645ba470c1d7034e007495346ed87d2010c376477da1a213e239dc0e1063e13743e4877c80cf00d407d81b101ae068439d806691bb03bc02d81e924410c36044830d019510ae25d83eb08550aee07d81c30341090e15d82b70486190a464c3d3079a1b4245cc63f2405223607484c70932027c00d847c910f5a0c3d248818ae2506a43dcfa106ca400a43bd0cb27224c62439c0d900d121be067929890db15f42dc485ba19644bc3c348518d323b92421c2470c360a7241ec0c3017e16bc4d4883d00ba016c0c6965712be409a202c405204d20fe0679176907b00740098147107a258406180bf0b5e409a41ec0c3017e16bc28585712806159a1d5d43b04134f24b074189907a23240c483ab018614e405f85af27aa27744d4820900be01747dd8f1912ca20dc3fa9533111920f6464818904120eac9ea80c3018202fc02f89910d621ab447d89c713ba0eec1cf8fab0c0219cc82243ab9192062410489a9018202fc2be83ab280e1aac35483bb11e2264c391c39f20050eae0c489a90a720eac48b440580ba14f478643ab9352162429c805f0d4e2724133894b0c5a40a42ff8fa0841326a449c93d50d520eaa0c4c8c9041206242be89a922d60eae4928589127508260c4857d13521a4c34382090d7620743c087cd07561014b3d87230afe20f41a695ab12d23d942fa89848e470eac0c489a904121c8c41f84050d26232402e805b11fe23b241fc85b0b062192391c6931352082435d88270f56232402f805b040a0f2418c8723022e572ca4544058d6225821d5c20903120eac2b885730d261aec40e87cd080a53ec4b944058afa017443b88730a9221ec872840511011e761cb946c87570eac4d482050402210c4d4818904121a4c1d582010f3a0ccc9cf811724951e764d4857d0f3a1624448479d8f3a20f602e854911d50eae1d581888f3b1ac443d43ab8d2626a435d88270f560f2441287f50b7a03841e282f503aa12dc343857d103a1d141d585670326099c3e1888709264aba26cc39d11b90eae958883c8413062446b857d135201742c48549118906264288171135223243498685018602fc35d881d103620943c087950fbe41f43fa886f0a7206241b186af0b5e21b445c883f126224eca8a882f0dfa24cc32d83030cc2191432182a308ba41c44948473123e16dc2dc84d9038e02b43a9879d04120eac86581b1256921b61b186930d76209c3d5805f00ba016c43683c5078607b418c8fa290db017c02e839506e9062634986bb103641f4470818911ae50ec45b418991c226a434986bb104a1fd4a9988511192017402d822710da0624199954091c32144464869300ba016c45c88e111ff0ccc1139141273d21be464886f1312238449d882f074623fa4c4c86f13521a4c35d88250fea206c83e953310da50ec448486f818602fc35895290b5e2622428c9a911921a4c06180bf0162017c02d822513b22144133886f2d0a1ac449285af1c355a1643789a913b22324428882f016202fc112805f284a1ab47b38205126244f47d05425924a0e7c475506d9e1e41b4717486f93b202fc42888c90162089434989a90d7620943fa914b04ce030c05f85390b5e017c02d8e1b10dd3d6632282a32569386e41786fd060608147ac8e1b23de130c89e942490a3)) (q (ReplayFast.packedGroup 6 0x499e03f822d2abe499a713c4c708f910ae21c8e2708551c5e0418716aef702bc05c8222aef309ccacd54ab821252aaa94d52906e95dde13b83af2be95dd62cf8548ae1315d409d85310d1e14342879708ab4f0cf4b1c95a69b3707ec6cd56b1ad6245e2a1cc04d2871420e0829082aee7039404fc04d013d1cc6090817b0e62443abb8d22104423d9a9b1d6030d21451e356827b228e05843478546982b300460a47ef8b721fbc2a945558b064d8c2aa4e958c920bac2678e94ab8b35bc6ed4d2d9a5a5714bb7c6230c423772ae2d5c51bc95db603c976b8c560a82bb4c02d056e0af418893d0aecf178cb934f9f882a3e7abb2c38d06c15d8e36584aeaec30e344928053226d5d7e19e813706b95d7619e92d2aeb707e492f546584f65192b64c6cd0d9e5b22bacc5dd0c1d5d5e029804903195d5619e959aaea71a546e457518722096c93b51d1871a0cf449291d107b55d3e1f88482ae9b085c2e5574b8056006c09f5587824604945535347a68e048c0928aaaa68f2c0c0908bcc9eff3dfc57e8121178d3dfe0918125154939d604584cd268d39b62bf95869cd33dfc73a8e69058639b2ba4c4e92149420e0eb90829aa335443298dbcae8f160c6cf57458afe36caba1cdb92b0a3722ba0c1d72d555cfe844973d8c8a54d2b9dd0c50b5d5ce6343868f06f15cde2ed862e9c9f0be47275735ad263d9ab99c3332cb55cc609491430a4d5cbe2078e62ae5b045c772572b87460cec0a686faae5307a42d7572788e61922130c261027a0d7ab92c6cb2e47129c8bf84acae4335bc36a534b8d1a1a141bb4fc9896e07543d64a69862e4d2a514c1052105286e50d8a69073e0e8c5144f8386ca1bba7bfcf7f1f920b247c14f7f859a0b147bf533b871a44da696cd2d267634fa8b3c66b0ce6133c324516588da4a6a0a7c14f22ca459a77ec43d1df948ee25a843524755c7e27a857709f146fe07a91be84d70d94135563f890611fc2b985668c17182cb1f571d89720c0c8cb51bf861646fa92dc43524b55bbe2ba8534ac6707940b7560781e247e2a94c28907b150360869606a66707a431f96ef0b614c9e02d80ed01954b560e382f50f5943368ce93269dfb036c0344e5381c2138218fc2c3063d1dc617e82ad0ee219922afc4cd0abd393e040940c9a1343341374cbd81c20c0421e86e698df125ca944c6d85862012410d2d528d91cf607084b909be208418f460782ae1cf499946058c0e181262dc359226e315e0298140980f2a045928d89197244146e049fb8caa194c4fd49f593ea195450a4b4b9696301c32a8c169837306c65e839718b5305e62b8cfd072e32e2603c655180b2d8c60c83a318dd2d8e1cf839d18092d6e60d839f073a301a5a5cb63167e2d2c1d18b5a96c758cc5a4839716a929a650d8a69148d19b633682a09437286c5134b33abda3422548cc17074631b2546ca8d05920b0c7294a8d9c9e0b1477e4a258ca62d8a50fca1f14492976a468a5c93fb57fc97449f593ea27f45488125151927f60908123166527d64fe89df025227d2860cf0b1d5d1bb686086ecae370374941571983b205a2b80c0812e015c5e393919905555c5602b841ea6f3033c9bc5713809a051ab88c055028d0bee17d87c2aa1b08442e54a1d842217322aec1e30aba06aa50dca1b14395236a46950d155d448e28091230aa5300e1ce839f18055c3e34e95b0ae1b16b4b1480ca99d703bcb3649e993da194c4f44bfb873e2fea673cc39193a0e5c6734ca5994a31041cb8ceaae1706cc3a75709ab460d72720c43d086a3902b83c019005a1072b75c2012289547e284951ea47f1a6c91f49c584f60a7a4dcc9cd13722714b7550fba0f243ec83a4e61810a022473046399e1618e24e2c61d1389396672c943aae0b022c04284aaac5302f405c808b010e58a2b81c08501121b34175570185f6460275dc2c9058a3aeab7fc40f095944068808558939b23bc4e656fd8d121a3430756fb871e13cab7cd2610c8d5bde7af96f582ee3c22abfc3352afd5bce35586c6a76f02ec05c83b88e2f12ec9db4199832a066438b56f1817602bc19756ebadd6275aa13c689284d5bbe2d7856f0ad55baeb75898113995bb635596eb8c361b1ab74c08b01121922b73c1b304155b9630d96e4a707021404484f3071e4e0a959c38f25655b9613d86150d1a0ddab71c38d132d520e17582ed2906460aa0dc02b0a2e4a8ca0d8564adc30bac073c0e7013d5b7e1c8825b05c956c61ce95b12c1d5b7619c811b069d221e1ce88872c1d5b6e1458618adb3133c91e51e9a3d2202253ccbf314f23642b6bc0eb26795b5613d862eada7186431756d18c3a2a0ab67d5d117d537f63fd8dfd0cfe17da1a6c69b234e0d32ad5c49901d256aa688cd1102522b9a533c45708b2299cb66c4a125415b2e03c8452ad9308442d085ccad8f07a42e656c58d364aea889c5f122255b0e2cf9228ad8300a414056bf82522c9ab5ec129161129e60928a8894cf03a4071845894bf297c5338a78ad77176c32256b98af24c2a7d2cfa51e220d9480354f5872e41d41e182a329e9157e1fb855f09055adeaf3802ead6b0ddc1bd81e52c1240540b456b3a5465ac6a0c8564a493006492456af8c560a72b56c04d01495aae075821ead53045c96e5605ac0a00bab53c4d1099a4a6ab52c5112c395a8e19b834ead43) (q (ReplayFast.packedGroup 6 0x216c34a8a2f29163b942f88ac32902322242dcd592442216c6494c338d9e54946194a0d977a4abc5064ce1949e335c6458d61255e3552619c5112d623c0ca038534971716ec1c8838f0d9e1b3430d92f52986045c66f923114762e2c6194cdfa5ea144435893690a8e040c0534c3399c22e9ca4f8c66971730cc5e28aa117162e6c5de839d04025b12619ca55192632245fe95111585295619a949f23421a6c6194a3b97862be46488cdf1aae56946b64a2f94762954517968314a55166a2c82e6ae1b0c94195970caeb3144471f92dd29864ca49ecc18927b15d3653a8a43040227baa2bcdd728ae2caa573c9e715a6081457356e798be34143918df6ad9b1a242a356a1a49a088ab4ac1b12c1d5a0e1ce882eac27471c5ca4ce395ba04a4671560996422fac6c294fb1bc95696100957e982f3624a7d8b24980b301460b45bb8d9a0e4432985bb2b3f2c845f58d8529f648c46f25591a8ce4adca9645bb8d9a1b3c97a94c32aae15f42dd55578d9e4c0e28893032522150aa61d35b0b32530a968c19325a154b61ce946c8b77194c1c8838f25ea045c2dd8dcd16424bd408b8391071e33eca968beaaa6f178c7e5552d840233f6abf8cb48b77194c67e8cb9164a37445f6820121961e1c3a487f50b7606faa85c6890d1e58daa69d5370c9a2fac9d28c54a87b534c590472baa2a0e14004872b2321506e34686890d1e0904a2e8eb30c214fee24593789e073c0c2b553bb822206b2620c69b0d2a3102352d5b30d4a318a9a9cd6f1b954ca60998139005d0fbe0e183eea57f15d4bdb4a6981e629a2957c2052fa50bfe179932880cf070c033426b85fe09aa92dc69f2a15390621d8e40a47711bca0d520b81a65a0a904c0812d4147ee10c81909f7715bc7dd51e18d1658aa048c1cd0121119625d8464a32b03d40aa51278dc25eca277c4ef2e9943662bb8e8c9e4712d492d4efd8d5a5d62130c39104c13a9e2bc95a49a3b060486c42398472262268ac0331e4523b6356959e9173131c476480b899e22e215dc1b105750c3602f830c8d471ad435148078ae24afa401c5092d291d9607496cc804f009c3b247c58aea14da3dcc4c12c251d9e1a29608897312e4ac8475f860246523acc01724151a8e34a86a28e7b15dc753466d8ae6555a312c3432a59162e68a8d250b123472270c66d053d10be07292a0885b014c89343ef81a25b9a0a8c3072691029e09f814300aa4bfa004c1cb02a1001e115875922e61bfc3b087770ece200c3dc875f0eae466430083010986091c132923b201e002473f805109c210cc216842f000e0fac1f783ed1dfa4064716849b089a162c050902926a60b043128fd1049e478434c907b066a4fea004c00904561d648b986ff0ece1ee43b086010602130c01e80d51dfa458471680a72052433c14a8fea89c308ac3ac87670f72180491d900f09c2174480c458b9fd60a5c07091fb0141138611587590ece1ee4300923b201e014400487610eee1f243af830109860fac90484e11c5a3fac07193b501c250f439e858b22c207dc7b3400984561d643b387b90c0201f404180091cfe406440c84332b56407c91d900f0ba301441f8849b0835162e86181831daa3c3402080f90dd1138630093bb0ece1ee440c880b087638b414a902889bb131c95740a7814e02a440387c50876174426e84e1085a10bc31884850916162c1f290191002409aa02c0d328095f5e1e583d10da1508e3439422afab15d436e85c8af431b7cbd0528da51a486aa40d48122955f4eb0791db225120c62c48830afa31e3c1b357cf8afa53328ebd1d720f55cee0ee973aaf9b196c8a957cb84023962be4c139082614cabe3d5cf02dd5f160b48103021e37c2be1d54124b214c2be0c40b0a5d52b635694acaf7f09ec1ba57bd8d5a14242a057bb8aea1722bdcc3972a2a06c474c4a69899629a2bdbd69711861424aac57b582464542bd9c57529f95ec60fc907b23b6583abd7c19b073a44fa313c62721555bde52c84f50b91504e09481b8a2b737240cd8b2c8f63372c0cd8b2e886337b432e8df284d35bdc7144155899613e2006c0cf0066019437f87250f6201f40e984c1282614f48ad800d02aa09a421857ad92d204dc89b57ab8392071ca0457a98bb6177c15f57a788e65acc28c814100aa01344ce51b98c92190c77dc3110ce5394604091b8951b3bec5468e5098df142c4618599251631bc38ac7150b955566aac85cc9e03151c08195d68e6305343984351866a0d4270fcf551e0205dc70f57a5852e5e8e1898280af430e34bce579f833607e41cb9145256e5452bcec3590d121b12bcdc57d11015e660cd9514af2f160c8a5511ba2360d9abcac2152f115e4e19d8812ad3b14449674a2f946628bcb4e8a2a913b175433b889d0c895e46b93978f8d164502bc6c695291521ae4359128af174d2c30851cd873a4732306c27b0c1a182c11e8346ab1f563c68984011a915e2619683e280cf05e403357878242049456b5785ae9617948788019027d5e0e28584732d6614d2ba7c6df071a0f728d4c61d0d2e46a289fd13f229320cc3ca87df22914e76266974e9d8b3b747678ea31c0e3ad49ce8ec49e07069c0d681e30ac93bee0468a8d1df60b347815781803200a40a0527f816a49fabbfc05524ad5df607280a2999b0e5c1d18cccaabf03741e083810ed5) (ReplayFast.packedGroup 6 0x311c1bfc6b126cd080e00180670a720e441c786cf040615f42d0859f03562ecc5f188db14322e9446c88d703f244140cd8bcf1e4a200c461927f0b86406c09f811721b64d241dc8f49019a03dcbcf91451de23ccc79f874305ea0e6c87e91b10966155a101c00300ce0e441c786cf0d9a2be42e681f503da07640ed893b215e2ecc5f18a19174a44140cd8bcf1e7e4054578400387220e3c0018aaf15362a7410194371559080e36786cd19c107d652c9218833b0ed4801400380ce0e443668d4d1ab215f40018395033a20bc9188ace833b35641c880671a9a15f40ce96830d9a48c4595419d8d9e1b346ac85a1071e019c001924d043a174c1dc8317258a27bc56b8509260e16ac323948715bd000e0338d590b4206ac2be86cd0d9e0e3c1c88d4d13de16cc0ce85d30006142498388031186423c08b9051027e008c081810703ea432c3bf87890f0241f48d688270f4a44a4101923115c5080e1ce943b2a5a583c71c874d1e2507d629c8ac103ea3db479286071ded07d60fa96f51c7107d61e0839f2d222ac491186b1060e0dfa001c5a1035615f429c81430db61c8c5638ac1158a28b40fa82030a02148476e8ead22461f541d0878909760d3cb51800306721c5a391cad7073a400a36dcf6d1d6a355c1ce9786833b019c6ac85a1035615f4367838f072235344f78539058207b42e1901b01e21c8c0a18d5715ae583c1ce88872afe1e8c81f8ff300fe3dfc83e819d09721b6a6abcac7158a28b46ab85010a42052ca80472383da1b3440188c3022e436c91893670d62358c55887231581358e19a957f2a962b8a6acc6cd0d9e29642e6901b15f707642a44ad795b62b5cbc38afa9aaf2b045168ea31dba3ab4303c39f0c0d35365898ad1066a353458288031186045c09f834f02061e2441393670d261aa435d8b2e8a8714242a14d4da91a2bea670d7d32d06320e0f6963c978b0f143d287a70f02207c9604bc397c659bc50c4afba286215a57cc6cf0d9a29642e681d720352bc6b168ba494bb2e648e38b889477045cb2c479d82422972387c39506f116ee96282e6812b4a7404a45a3872e545224cd4d517e50aee1ce8397157d0ac6100960e81273adc0ba8ef880cf1e7404992992aae16642be82b10b760e441c7849900ce28ec30d8d570b460aec6678c8315e208046ac45a399aa168c64442bb8c36355ca7d82ba8b472f0cb418d4c80cf126404984332aae168c2cc879d0d620ac42dd85110a9a0e441c786cf1ace1c3c91c84f726ba03a40778ae7252205848bc814308ae11ec20f805705ce4f0486b8f4d1db23dac0338e3095cf1ac42a3470f8562024c24c8d670d9e1c3c948917929c2114423d841e8e1f1e7435893d289331e7435882b10a220e44366849922824a442a340938f3a1ac4288969b01251266a20959f0c9a2ca4a9e8d8e81270e4415885bb0d9a024c9188ce085772b0c56a8aa115f62be419a8bc481271b3caab859907221e741c782b10d6216ec288854d0a8e4a448bc822102863d9c79c8ed5057606c439f8ae70e1e12640498e7e89334ed424c92f926892f1634a9683273e320c0948ac297872e6cb418bc494772be46a58bc3025228ea6acd7d31a9b2beca7d8d4c9aaf2e9c5cd8bc517860e74a044d55a99254b25d7cbe5155208045d74ce194a22f049a38d49292e35a266fc64d197d335eb2f9412991704a451e4ac9840a07e45644a2d945a2b1409289e2945b04a40908a2c97fb3264566812917451e7615885bb07220e3c36782c10f39216e64b967d15951e7642d8d071ad631843ce8bbfa96637d23cec51125e645046c98dd9165a330c5fa8193040204a43ce92b70371216e288885b18ea337460f945f0746450496781930afa471c8ee911e90b7216c2be930290b714e442d8833106a20e43c087950f1e1eac5df8bfd08e651046458c8d98aa193462e4c8b86660e7c96f93cd078a439c1a7826d01ba0bcc619d1930e592ff66188d4915ee59f45e04bbf8a2215ac9458193177e2e8c64c8c09159a32bc0949510977f54b4b09485ba87630c462a8c090c9a0e7462e86d90db611cc34e865b25363162158c6cd2462216c1584b8b950a193453e4801813604fa158c8010a221b3c15896b327e528be7688f5f02e63c22158c801056211cc94986cf24ba14441c8838f0d9a14bc97a94c3014e4c0c20a849b022e4144110802928521694b868b8b2e6a01ec05a82bf05ce091c1498a2e97170ed452aca1b200528bea209029145e0ccca698d051bee2caca978a88945f5dc4a20978d18bd0ac694986cf2476144471f83910d9a4b74bac852f29864c0c00f825509361694b8682e704760ac4b318296941b0a2ca2e82e690b70e4466f48018a221b3c61992f52d62045c36694c324f2104c2058b8b0d8216ec1c8838f10b65d6400f85bb0a221b3c71f8391071e28ec506880119262b0c6338c8b191254443268bfd2a6e3232400c5bb141a0e3c4008cd715e63584abf82011aa920068658789104e16ec288864d29ce28bc40094a71ac528be865877f20fa007c2dd85110d9e38fc1c785e3056a3f2c3228a550cb617c46b586950dae52641d18c10941b0e441c78bc5177e2a845d38b9b177a1a54326820117e256c42f182b52c31216e28892f52d62045c2a680a7279204142be8801147618c4670885b178a2e9c5068b9a90b7))))) (q (q (q (ReplayFast.packedGroup 6 0x3c348b4902726da15440558ac6836b0bd470184bd204d046e36680030d9e00ec2e6819302e2019c160809122d2060c80c85ab1c5a403c9b688108233095412e802e812300ec2a44045836a024201dc03b1cfe000c08d85c31ece070c2cf85a102e216cc0338391071e0b04042888d05b60b8c170876501d207bc02d804501960bbc08c9713031605841da95ef04063b3c7f98fc71f023fd407d804103620f9c933411985de070c0b88539005603dc0ad818b020e06641da95ef0232080e06e831b0ea608320f7c18f0322056cb89411980fe3f1c7c08ff71fea3c1c11686ed001102ae15d80ab15c900ee2e1811b000616cc0b88539007604620ccc6b122ea27f201dc39102e20b040ad8f670366070c3a780310076051c76a411b800605c436682c111864afc3a694190b861d9408d81811e723d9c73f81b32be5046e36692bf1186506479c874d0eca39fc36692bf0b8605c42d9853902333c3400487290ea20fbc7b340ab87462aca019c1b31051000e033853907220e3c36786cd0582046440188c30e9a04fc828974b0052008c07b8103020a000c77880330b56423c3b281991e8e385472e848f1e4900ce3a688030b92174c7a485a10b3e49fc4c592a707724d2406680eb1cba3cfc7998e1505ea074401986db1e8e1d0424283e8800704644618391100604fc081802300525d2c82882030006019c1c786cf0d9a046c93f81990b9215f42d0859f2692262c1dc80eb0156186c15781ef24624d9c32d86b122a657b480142af8a124e320f7c8c3100604fc081802926ce1ac4140901f1c5a40ac7d08cbd1fd502ae1c782c10722019c00181191186414408d927f0d9a1b3c1018803027e040c0cc85c90b3e168495383b9074200a4ba58023131603ac9a4807f020e1d3428485b30d8202ac0f782af253e1d04242925d097234b482190611ff63a74723906b05ea00cca0b44b9aa3e5ea4b5d41efa71a19ca055c0cd0a721174055932324c219cc31e951e815711741d0807f01563a5c6ff8e9d1ce63a243d08445213102ae0f780ab1c4612e424588090e261f2426f44b9a07e0bd47fc42af9fee417425c905683df0e8415784b303dd0e860e681cb1e2507be78b8e4320c6072c25f81ee855f01fc0f78e4309161bc20f7c07f0066465c36d87291e2e40fc7fc8157073e45720ccd0930a85046e36786cd0e9a174c3b28ea88233080c001806707221b3c36682c1028635642d0859f03560abc02e81191d5a01fc08d85d30c723ad444682db05c60b843b281c31dc23b2c75f8ecf1dbe12ec1f582f1045a010c06e81990edd046e0d58ead00ba0e3c36782c124fe170c80d90b5254e0ee477180cd01e2381c9b88e49096a3b3c01981cd05ea1b6c3db83a11dc104660d5839102860e3c08c81ed24fe4a9c39183b926e104661c8839b0c0e066c42281ab02860e3c36786cd0ba618e444682db05c60b8407480cb05de3c947a38f331e623ca406e8041045a046c0f781190e2d046e08d8a0b141e07c408e8716823704a408d8a3d03e21c5a303cf7f14ae04a450842af80ce35642d081ab0722050c0018539071e1b3c36682af076a49341dc92c506120d8c10e82ef062e174c31c888d0c8e1c2c1cd8607033606c47bf8a6b1eba3de431d8f728e173ad47568ea31d9e3ba4770807f038603fc06e84bf23610abe0338d590b4206ac2cf83910286080c001838f0d9e1b3416082af0ba607b480d80cd01d6039407893710e161c8e1cd839d0e46048464547239756282c8828ba887370e6c5168a088e173ab47678ee31c0e39240e682f500661b6c77083a107d312d43db43a1890a12443a08ede855f019c0d58391028614e41c790930c72021444682db05c60b843b280e90742032c17783e9062a191c3858eb51d5a3b747748ebf1dc23b2c11682ae8e17181c0d88f6d1ee63d747bc83810c760e6c51946079e4a3bc47a38f331e9e05cca8243e98c0e0fa47928ef11e7e3cc48b18f2a87d301fc0d880fb1dee3db47b98f531ee23d5c1f480411f05181e75a8ead1dba3afc765955f1d9d0e860a1805b00be21a4762439b8242048c5ce4203871e1b3c36682030b9a2bec0fa42038406000c033853907220e3c36786cd058216840d5839b0ba60e84303872314e2066c385874d02861e74756474d8a124c1a385c5ab211e1d947a38e150c72397402a813f01ee040c778848f901a1c9c385848f10111c8e0fc812119e2066c75681430a124c1c401908f027e040cae5460787363d9a1d0c6cf0d9a0e6c2e980670b4206ac101800307220e3c1608c79147232b40fc81211e4a3ad40cb81430a124c1c2d5908f0eca3dcc70c8e65019e00cc25d848f123a246c64987b705de56b21cdc0670b4206ac2be820300060e441c786cf0d9a0b040f6927f0b86406c1dc80cd01d60394078839b147232b409083a1032e181c4618ee31c0e4dc47248ecf193a00cc17a91230db7124c25987b68c0f000c03386cd0d9e0e3c1c882030b42406c072839b147204840a1880321b61b6c3c488270c0e41e49188cc48db7443c303c37f18190e860dc87470e8643cc87e912a8737168493f83b90b8607b40d5839b19e2291c0cd81212cbe06e21cdc1ed0736050c3ce8ee31c9259846be973109260ff48528d52873707b440188c3022e436c1cd8f3f03362f149188dca8737230c08b83972cc2) (ReplayFast.packedGroup 6 0x20945d7862323aa2aba089c55504da000c0338391034208341c78113024e0884396812f09763c940fd8201141504be1c8838f153a27849578aae824f181c09781ed024d04be2aa806702260e440d0838f041a045c0978f3926da066c16d8bab02a63f441c0925e822706b4089871882a72ed43118bde825f06841c8800300ce08341c78a9d154e1cbc552412780ce1554391816102e206841c8860704da04bc29c812702a62a8c54f8aa50a021be4554415385823c2c0d882db05c63bb47968f2701f2054c020822d24f5049e2aa8161022e061c033872302e20e4413681a1071e0834097853905823bcc78f80f902a61c9c39087570e520e543a8819b1e162eac5e38bb505c6497c093862304a63d423a8c1a107220e3c54e943d24bd1ca677980f91e3e045c7af837507020a147ad8f5105b60104860812a8e474eec0d581e125a5181e13681a100ce0e4439187510e52181c55247518722000c0d0826d0e461cb4106838f1752283c9578bce8e530e4400181a104da1c8c3968067041a0e3c3a88a0b13c21ca45e1475183420e44001826d0e461cb4106838f02462a74397c729155d1cb65e4958714251c8e51d85548e272f3c1ce8713007515560d0812f07222a641368b8d00ce2e3c1c7800317122e44100820d033614042aa8b968e3306ac0f195ea8c6757fc01785e320290e1600a968c83430684097811700ce0e3c1c2851d025204946718adb1566279428086f92cb22b4a1c2c26d0709165636792dc870b0e3c67281a18342045c09786cf25ba04a461b81a1022e1c6436792dd02520484b2c8a5a845f0e742cb41a1841a0cd40018067058206843918b1b073a1a54be99683225242042ca886b1aaa070c40e88270f2a585c3d58385045e18cc8ef82f101ba3942391c20d00ce000c0d087291659068619a887f161a2c4c1ce97d32d0644a42c68d5503ee081c40e882701f6068238cc20d066a019c38c87230252047c396839d2fa65a0c894858d1aaa1ca40fb8207103a209c03f81a183421e543d5873f070a5a7c8ef472d95de2c4c2808b250df3188c37c95188e471c64367811725ba0834033872315fa2c14394c5832d051c8e10687190d9e045c96e82012fa6364a38cc6cf022e4b74106800300ce1c643918d7703362bfa391c0030d9e045c96e8d1100ce083419a8129161a1c8c35e881d0f9a3d94a4885f516291c8e3118b148e33000c1068d550e3204a458d4719841a000c367811725ba35546c1420d822e1b3c96e820c8e2f0e445d1431fa5ee2e92097c6cf022e4b741c88bfd00ce0e3c0978391063e1c5c56d8a9d0a02473c89c85ed15b91c5e0948bb088c7160c01d431f871e04bc672826d8d9e5aa20b9cae117620484521412f86761a6c29c82c1072e1c5c83c8e992702207440d882702e603e413687950fbe1e2c3d587270e5a41d4a8a836707864664390877b010206c492282f90462037438c82ad08c6154c280831f239e04ba38bc53904170e5c19d90791d324e0440e882702e6072407c826d0f2a1eac39490752a2a0f0c3a8808105e206c492280dd0e32160410547139792160c5e3470b899e11f2004cc3300111bc63c1910f03da1dfc2e6907d2b7d1bb648d88fd12f222444d1839702351b6e2d095ea8d83021417345bb877259122cbc3c523b6475226fce57111d12fe1c791e30b7512ee0cd86068973200c461813f02060dfa247c023027d0fbe366923087d3323c3298cb48757004c00e805b2d010e86afc830da6d204fa177c12919ad0abe334929a82a3066cab690ca8237066c28087dd2a2900ee0cd913e80070e3c00196c90236054401d42abac3a151a0a8c1610d62017c060854707721a3ca07403b8556000cb6486cd0d9e00ec2e485d30b3e085c08d838f00ce06ac9b4815102c21ac40c682af0a8e0aeeb9c831328450abe10b83b9019657d404489b9051a57f2155c00302361b34367803b0ba6085c2e4859f2d920aac9b48150833302ecaff819882a30e3caed839102a245b41dc92c50626566c1a2971326e60b9a0a8c1610722590cafa95f9061a051cb899373002a054417342ab91863b54106c39117f9046e001803b00ce0e441c79437023507be5c38ab102522ffa08dc6cd2d920ed436785d303da17242be81ab023608345608bf9173231dc63c83330d3607bc417420d981239645d28cc515a20ccc74c869b273e045c155411b83da046c10683971d323cfc1d587b0841b046c1068c4727522afa155c1291186339a106d683073a2af49c48c448237046c6118c2115662e2434a882f066a07be9cf81170252230c609411b9e72400c05583a3033633c2048c0ab243d00ee03380032d9206ac79c811b1fd61b3400186cf00761734048818302c245a40c9817103dd080e696902883df0b8416081b5a6da57ca08dc00300760e3c08d854902c20ed208dc0030d9e1b3401d85cd02e216cc0338539071e0b0408d888d05b60b8c0da81cd03de080c157820d1fbe0aac78242af9f363bfc155c551097a1cbc004420d82e214e411682ab0eda1ca40048f0c84073f747cc8f15045a5c5c00441ef8a72060c80c82f5039a38b406c902700fe154425e958c836b410481e8fd9039e154425e85970fce1fa43949209001238e485a8f128237400c00186cd0d9e00ec2e6819302e2019c29c838f1cfe034cb22811b036a)) (q (ReplayFast.packedGroup 6 0x55a49674679a0f241fca54459b80b6011cb5b45458a2215122c2cd2d0c5e40a22c0c6850c891576ac78d5c875b11e41d642c5858a1da2230d34713de04a450b44318a1614640a043ef9d7639221d6c56f0b3615a21d0d28f277602fc2b9923b2c05019601a80d702f201921c3c0f509f1001e8158f87203e001c7d0433796c22f046b48d5d1aca092c8d4431f886237da171c5612832157429842538d121a3430841b989564ee42534197832e357c32b8b78832f195451241578caa194c5b04127848e472a089c2b50bc6590206dc075052d0256287813e80cf143c400406384e60a72004c345236d000e1f780091656000c004806707de16141d0806319621b3c04a8d8101b6045c08940959b76066c094966b0efe1e1c8d6874904a5018e03383ef0012371c1f7800900c6066c66040638742018c09485850402002403383ef28261d1c87987cf10ae59ac65540638b0a0804004806707de018c6bd8c9b033600241f785851936049c1d040638b0a002403383ef07421b3c03180950402055c0cd8c4525ba0e5c08b93e682af4b7408b9591047e318a04ac0630b0a002403383ef07421b3c9b4809514de5aa417140958402048433c831e80c7019c1f78009195616141d0853905820e1c51b80630d020ccc19b83390242080437c835302ae02543d441578242080437c8353123244741e482f50b021fc43f987450e6606e40df817b032e034c01e815723620eb439387ef08c21ba22c0c2010b01025639a87490fea025237cc7870fea160697b8cc480c70484100834f2b021e1c3c087350e921fd43d281b9037e0f240cb80d305ea1be463f8d9b2a6605f42c080630f6d1be692e8cb70ca632421c3c6cf25ba045c1f780090b0a0e849b483868cf7446c1e2467982420b8a303c1431d5d1616004838f07de34122aac22d1ca1124e9c88856891307ec88243a18d9a48c41d0444597562a740cd8b9887430e440048bf2870f302ca888cc4863f55fc6e542e3acbe5baa06dcdbb033608fc626936901b508fe887823f0b45094ea9694671bb5049e4438d9482274b746c040dba1961e1c3a4914503f229d2004c253024e002406d81131bf6188c1c78cfa84db469c865425380ce044c00480db04da0b8c865877f235a000c77297530336094a171d0cb0f12209c3c387492252456ca33426d8012044c06d90cb0f12209c0938433287a1af2093c00901b6044c001806707221b3c136812721961e1c3fa831f05c60e1c1d0927925ba49742848489092611144f4820510da2662249c8830ca621d2244cab70ca62ae2222d3d924ba102c20981330c66359a1d0d0cb0f021e9455a83a1223a4da44f343a1873a2bba1c3d0cb0f021e943c3874905625bac692925d1aa10b8e004811301b6049c86587870e9209b403383872dd60b8a1c3c1130012525c58142e3a92e432c3c087a515fa0ac46be412784da0024089838f292e332467280090226036c8658789104e019c1c783910d9e49e420992dd24ba0c7c171838715ba33b4093936914810e1e329864d29ce336c66c85db07410c7e19a93a485c730643298c1084db000c1c78cf50012044c06d90cb0efe46b40018067162e094c0cd8db884a754b46ec420d837e0bd43f691890eb9036e0018caf01b6094c0898009292e083456240db84a60024089838f292e31a204ac1fb02fa05ec0dc81bf0b7a036c01b815709260252129c38f18ea019c00180090226094c563826d1592278c171881d0f020d3c199936915610bee92e8d6685c744a4568426d84da4e7c34a8ad084db19ec35d88250fea4bdc56842538012044c106c201041a0f248f787a50cf62302106c20d04a6522c34a8cc284a708045e282f50be2094c35d867b069e1e1c3a487f5037206fc95895330b7a073425b940484a7207441287450f021fd40df96a30b7a124c386420d84022f1417a82c10d7a44ec40e88250e8a1fd40dc81bf2a6616f40e6803d01a612dc24987b6834328ac3298a3082a72fec640412f8ca6323a004c1130006019c1c8838f001204bc0a98ba117322e7c1068b9d0402094c1e28e990f522e1c3fa81a12d2d094e9b48b87073e2e92106c20125860c7a0a9c39100062f9c004806707220e3c0a98bab04025f4c5f14153825e0024001806707220e3c089819b02a6080410682531752215c87f912084a70e3c1c8811300060024097806702a60834100825326d22e241d18bb284a70e3c1c8800900762eca106c2010419054e8a287470e961d243e787f90f52215c0a985b9041b160c5d9415385620f141cb8153034315f4a9941538e265a5c5cb412f8012000c0338391071e044c0978a091422284c505819b28ce1d243d482b1143104be38b80090006019c1c8838f022604bc5d68bdd03f245143a487a92c1e2fa2097c00900ce0e441c78113024e2eac9578be2824f07ec0cd91450e8e1d0c3a5881f0e6643f48d687f90d761af40be914b0b7a19e433d844501b616142c08559070e0e2c041848905f500261c88003154e2a6c1c78a9d0a720b040938a99072e0cec83c8e99270220744138205040e1e543d590752a2a0f0c1788008824f049c1c88a9b071e2a74be98aae824f0e440018aa7071e2a740f6820513c2058409388a7153d049e1c88003154e0e3c54e820513c2049c9b48aa2824f0e44001838f00ce2a9408988570fa6) (q (ReplayFast.packedGroup 6 0x82c02f805b053e0a5c3158247136a24444e083352351082e2cb820b12a6099e2ba86ed00be016c13388bd052e2554481824710d51bb6ae180008417165c10586ed01863f0450846ed8416165c000805d00b60084009898b107a595c1c6835b10a61a3c9a285310af2106a105c9530dda099c08b805f00b60a7c14b861b048e1c244729079103a1e04a5888bd001a082a376c59704ce20f405f80b100ba016c09d821f2e6a214a2cbc9530dda045c2cb826700be016c4a08943053e1a6450593188b2f254c376811700be016c9fe859712820a7cb3c861b27e22524472869b0d6e194c326881d127e25343e690ed10ae251a2cbc05b0b2d1e0e34796cc8ddb017402d818d0dd91c2602f805d06ea28b41ca8e1d12a91bb602e805b2cae214c2cbd3f1268913660928ee48187030c2df41ff83fe460220cc589204d0036000805f00b60ca400644058002017402d83c78432063a1b2c68f1be1089e2b892ee844b463c32b87c28417252432a889a840f0ccc9e141f7a09617fc7d84189881e26d43298962828b062402e883d27ba1522061c13b27b1030644f865512dd003612d82968003106443180c11426017c02e8001001a030ca11936912b1030e0a28001001a030c02d805d1426063c4c581ed022e24d40fb88eb0f06264a0fbc05d00b649749b385490d2648e410384588187284c4c5813b117e2312006c001028a576c00640018002030c4bc8a312bb623a2061c0c3131604ec46b8a312bb622da061c1450d32016c02e8a13031e07b44c5811700be0d241d581f706ea101434c8539018602fc02d92390b62116498082078c36468419988e683ef24d402f805b072a210a0a2c00111e225dc02d805d031e262c478813b11a607b408b89352bb627743c188fa800323c400089d28183089c51540018832218c00089a90a3a262c08b95db22a2003602d805d031e003406085490289030649a80c1028b50944c940c18afa07b42cc86ed1cb21362006c1ed0832284c49a805f00ba016ca058f091f3a38a4060861b14ce116473b9239001a4012060c5972d8a23f2000c1450832000406081ed1456017402f8375072a59dca1188492c1a21649558864818316cc05f80b1018208947b340c180ba017c0008375072a16cc0a2893503ee03049e38693040e549a060d2bd118900062d98001018207dc4f48a3d040f106449a805f00ba016c1138ef31eaa385c42091ee83ef01742a4898b0afa045c9cd40c1800225f42d98935083202fc058805f00ba016c41d8225109a3bcc7aa8e170d3641e41b29527104e13040e987ab0e120f1a000c97d126a10640f6820703ee28ac426869b20f2207440d87cd20fa1e2c000884f041628ca000c419109a284c2198935018202fc02d85210d0221941dd943b295216341cf90e71c520c04000497d8832030405f805d00b641ec27f881d0f9a148408b897d03da061c4268f0d0766283a4bed07b103a1f3487283fd104a1fd4509805b12fa16f20a2c4191472051251ec9e92a4d28ce35d881b20fa28cc4324a39822e28e251dc0d701b247ba519c05f00ba20bca1d8395146528e64c5886294670dd442641458692147400e80131376051476a49bb80ba0eaa430d16b0afa01749fb83490a3a0eac02f801d002605144328ec1137644f44304a31926a030405f8363073e0eec801487b90f63c3220cc05d00b61064b9a4a2d80be0174a1192ea883305c420c4a1980ba016cb2b4a139432284a515c05d2aa12896347835a9433576c0f688f112a6099c49a88e504ce52ec4aa4843878a1e943d38781103e0d4c42186b89427017402d818f2e6a554a508c05d00b6061c9f79552941f400c02f83651f41282e30d93f891e323c49e7826727d123c6ab9862d126a030405f80b100be017402d83bb21a226144d493d511e2282c4af8225040a387c13483651de5282e4c280bf0162016c94646038bae180a504d3eb0d164b3a4fec53d1e391f763ee8f129377017c9df94d70c365f32458c8b1137527a634c869b11d5279e5bb86571ab927962e3864493470c7c82548c1827623044c5c05b00ba0632460c13b2eca4c3434785330a6215e41a088c111fe19d434686890d1e247648c8d6692370a1cb6949198c861924188968a91b70c3ca8548c1867e4c32453d5e70a5610b2448d45d05c9221e043946e8e532f443948bdc81ab035473e80e11cdd035606980d51fd121fe36685cc90eb414c21a906090db417c21d9066902301f40418e5a8f93190c3e4480d9ed23a040d98f3a8ff3066cac547f381f21e823f7c6b10a8e4fdc34787e68fdb1a6462047e9a0ee14d23f3cdad2c091ee603f87b88fbb14f482047cfa65214ca3d4c08b0f525eb23e4d45d05d1146634885178a32145a3d8d38d0a26527228bc517005d1ea61fb96388da71b4c91047a183a25c023cec5d303ba17223b7c2af2371146e295851a8ebb12949504753996a33ec7088de68ea337346d285891bcd1d1e5fa94fb1b250be61398296846308c417c82ac8e67178c15a8644839b07340e581c503a23c820e6c7330386073477a47339dde3baa33ac3910ce909ae0e88365284209aa397c08928591cb60f0928e8dcf342c6a384031ab5033e06786e6815702cc06384f8812302440558ad08e532fa42c98bd28e3336746e847178b0615fc68d47138bc2178c99446f9a1da) (ReplayFast.packedGroup 6 0x4da465a89532e5a4bd2508c58923ad283e75587670231282e5058a0f1b9a379c6c28b7713a644a499d8657103a209408b8d5d0f9a1fd429088570a4e13f46de83fd0df1282e6e68a0b1641283eba889d2941732d44f4ccfb1bce0804be949dd96420cdc92e840f2f06254a19bc6b5196a2fac5bb83350cae0cda4e9cb211b0a53ec5f54953996a36944a98dbc8ddb0e4419e941f0dda0d624e8c513117d270610d978893771e2caad49b5874659542c1819b229126ce0ed9155043d26a628485752ab2230a4c9c21907b115162cc85449323162c2c185931a2d26363268d3c8bd717ac69f498b874641f48d6911f0afa54540c9888092fb0e8c0cd89798be246ba4b7c5751d1917ae2f58c7d184a35044b78aea92ef3c04461496f874641e44b7914c92e74bcc637496f903a15f43ca95150326066c4408d208df70ca48bb947a8bd734fc6898c7d0bd635046978c2512de126499c86fa92df31f42f58d41184a0cec34a8aeb176e04a48d0472b8dc23f3237dc3a306761a5435d939f0df6207440d81250f2a1e2c4c8872b2ab525a69798bf08bd734fc4b48d130bd631f46a086951a5e309419d859709fa099c1f386770ae611ccb59867492d317ac63e8d411a5e475440e87950ca630948e3947f03260a8c68697910ced258e1d1833b0d2a19e483c94bd103a206c413914d03921e543c587ab098a51fc1b391df01ba393a4afc6e10b3253f22f5cd3f12be17ac30d8c7d1a82309468986950676258c69085010b2d258e1d18d1f12c6474c69386e107560f9a2f5cc250d3631f419d8d4123aa0e8c40e87952a2a258c68985eb1a4125962bb96688bd7502435b881d0f9a3d942f5961692bf257c63e8153076a0f9c12d930f1f0a4eec2f88f3512c72ba468f495f9a7e054c4af881d0f2a309463e8d212f322baa4afc6b923aa1a6c61449598cce19a4065415382a6303c0a98ccd18c9054e0a9839717f630a2136c12104d9255627e896492a7066c95641bb837615623ecc19b0fb1253e40a82e6929b142445f494988de14c24a3d3c9014d250e08a89419f3e00ba49fc3250656032a49ace2926f239da488c0b5213d123605b80c70439122e067864a890f1234488848b090e39e2488d00b092239ea246ce7d202e12348064903a806106a47ec62f053a23f414c48ff853a0a6402588fd81da01ea47dc27508de183247ac68b29e123c614c9327053923ae345861891d35b54150435faf020d7a431c32d10c5229e10d85d28003000445347e980021fa2397c0010e5d221e00088868fdf00043f745198002146228bc0010a2d1f9e00087e68f5300043d447cf80021f3a3d8c0010f611c4e00087128c670004319442d800210b208cc0010231239e0009328833300040cc48e5800229a246bc0012e11234e0008e74919b0004a5548c58002505245fc0012b5122f60009362916f0004ad348b18002461244fc0012199226e00088fe90d300048df4865800257ea431c00124392186000896890bf00047be48598002580a42ac0012b59214e00095fe909f0004a57484d8002568a424c0012449211e0009430908700044e848418002460a013c001004d20f6000934890770004997482b80024d32210c0010841205600092a68ff7000485947d1800249923e1c001244d1c2600092228ddb000440a40cb8002032a341c001210900be000802e88df000483b446b88d611bcb1f467d8aee099a33bc64d1a7116fe0fc812127cd15a694285688b2f179c2f786828a3f066c11f44fb8bb6594a203c2a30c89101619890dc87cf34bc1e3c65516b90eae1c6832904b619d415090c307c5099e68686531a5d062623997270c8e176c92a414f8d22033e00091a2817f0004ade40b18446486a02ec40d0f21016ebb9813f2456050a00fc0d9029d007641582fe8027040c0b4400da81a05a2000d573001a3a44000400d803e218c02e805b2e6a007c00e8013001a000450c8141017e02c40c4821e801b5044009801d003e04fc00680010652286442340c38602033a02fc3e7080d00861f38818803f1014010801f001a0004148805f04ce25cc09d883c80bf003400f8291080a00844e9861b00be20743e680010186045c133d7651079030e98c898c80bf475435b869913250086000805d00b60f1c4d489d3003e186c02e802100be28ac2a481ed2f9d017eb3c86950d3623f2010c0c31375007e006800100ba016c0108013003e23040c7805f083a38044a7405f8002016c22c84572bb2127c1eb401f801a000402f805b0026007c1948263053905161c680c18dc208641ee400d8e12274c00680c1003a004c1d58145027e16fc41e857504ce112429b4145801a10140a243ab801a0304009801d028e000402f805d00b6007c1d59657052e21a4424885504c60e3c430800109f620f2006c0c1001a00041c684fb8dc2147a006c00d018222c44d487090c36016c269805d278a1bb427d85b70b7a15f40f6969322d6063c4af451f8b8a0f8a105c5772b850626370857525b503062cb89d30416017c02d845308b20ff414b82470dda0624315800d0c3619dc060805d00b61adc40e87fb0f9a147c293867d022e17dcb2b885e8ddb1a4c9e386ec8cef186c02e805b031a045c4b985270fa21f4c3fe88250d6e46d433b85f713651c2602f805b053d1bb634d86970c5623d22cbc8cd13a6)))) (q (q (ReplayFast.packedGroup 6 0x34b4031861d066a37bc2c485b90fe2194c2f3881321ae13f4888463380f2186c0c88139026618cc4dc861b04e600bc4a9c40b08ad18ce14f83290c65165e27f85971975116e031861d02e6374c35a8d2d1b522c9c03c86990c46116a428d5d12ea218ce32a8b7c88b705c44e1895282e7018c31181731a5209ec68c8d410c3628f211cc12110a105ce11c86330d5e26e413d95a102e6367c53a869908b62864657965d17cd116e53a8cf520f607e441387ab078a0e544f4417380c608e4319817314ca116c4b5cbd72ea219545b5445b824217c4bc68db282e718ccad0827b00c608e435789b90c361a640b98a1908b607ec4b58bf50b124c5432a83951672578c1948a2a92d71a64b2e8a3d1985116e4dc86af04f6186c32a8b8b1406176c1948a0e82e718cc031823902e628c450b81fb23ae16245fa41738d32188c1a4845b02e621462f8948a88b71a64100907b23de475c41288270b0e1fd43d585bd222e0bd432a86530e750c265e697b5142d08e631986af1372186c13d95a100f2295c4e2829d0612213408c823921360cbc07a88510322116c295842c90a321446cf8be728f235fa11cd5a113721abc13d8a570c3601e414e8119109a271451d934b04720ec4a32886908a921464288d7329f62f5a428c06304f6186c51e81268b2f0cd42cb47db8bde4392319c61b04f62cb458b8a3d161117ce27f859689b335cc5eb8a6509b23282291c5f30a4515163268dae875b195454a41278caa2e0a031c6b51372049c03186b1075a34b45908de712d6282c2ba850924f24b74401840b10a618cc67d8851027e058c4cc854506f232d42be87da8c672c8408b8a7d03f218cc09a8cfd17d518ce09f86331471282e6ee869714151f6e3ed8dbc94172c846c28a7d23b209fc6de496b8c36058403c8fa3043208444b5827706ea478c14f496b9372186c54f43ad80c61ac44dc861b04f623b4590914714fa379c34a83ad19f607e4be98cb4875b09ec50c83ac90a304d451647db872a00ea37ecc5b2f02058c3f745198d6226e430d827b2b4253c4a3295670bb6593ca4d802f238201cc185845700ae0a6a13fc5992a0d018e0318de682a3140c0a840639b4a018c53e827f1bba1ad46968b21137229ac67d85191b7a4e1c2c9907d0bf64fb228cca7d0d322c84bda8d85154a0eb65f5965d1969018e590812704fe1ad46968aa319f636946f380630fb5085e20484a680c7049c13f86b51a5a01e44dc80630d0a14645f5975116ee19446ef86fd04ee0dcc4b5818f042e084494483ad01951bf635a8d2d00f2186c14f829d05a25c9c32b90d68a3332d45908da528f2361497a811710a1018e13f86b51a5a01e44dc861b00c61474b04833d08c65d4437e851916ee19446ef85e1019e282c098896a80c71ad413f8d2d00f226e430d8d850a164bd497f97c90266102c017842d00c509fe5568da504fe29f43578699164226e430d827b196a59745f58a7194e22862556c27f14fa33ec5908da51bce29aebd88cb48ea704d4017427f8ea6049c10c8cb50c3609fc3578da51642379c13d8a5711aa2a9c6de819b029629ac3e04aa78ade478478148d58c26133c46a475399f636945908de70ea61f6e6de85932f5e32d23a9cda504f6049c4dc861b0ade47843ed8beb20f6206c83e8752954b4cec09a92ff081628b2551c9b90c36086403c818f02ba2a7454fc68322192a761d7832713252a6e10d832d07b12a662b785d30b9a1674341427f875e09fc18483d894e34784b1c4a6b8cb6094a523c6af04f6295c10c89b90c36568451d80790d160a742168190916f291c53547db8d5e09ec52b8463116d052e2c9850306ee0dec1ca814b0fb529be20588e694d7568413d86af1372186c03c8a57138a0a7408c8309065e56bc27743098d5e0c221fcc56f26024bd405381052bce176c1fc4a6984f61abc19e837b13d207941dc831728c9291ead0827b0d5e26e430d8079138a0a745238a57109a04649b9819121360c26184830b2f15295e1a29646948f142c97a8133085929068e5931f23bd1d4e67d8de7196a1d4c9688d54947b1abc95584310cb60e54bc54a3b8c3653c24f4c6af2dc9254e10091ef0d7638b44128827147601b43fa87ab0dfe16f4a99911705ea3f2219bc8c52ac1049e19b8127289a2c7a093cdcd0d6a049c69683371472254a093c127196a27a46e6495393a6359c92e930112a528e6ba89534824f0cdc30d8cb51bce44a4a9a881d2ea20ca43c08beb024e3aaa505c9b90c3601e42318a0a946705640c64a31ab4209ec35789b90c360cf4ba8837706f6493494881e50446478c4e282990e3e2134081863894330cf499d8a2d1427040c1bd4a0b8dfa056401747678ece586a4eec1ed072a4c5237ec27304ae0a72231c25f2ebd0cde35a861b066e34b46e686af0bb609ec308865b1a5e379c37e857d0b0636f48f092cf09e2357426b901e8863162437e4337941628646e684631372379c59086950862284c19b857913b9284e6f389252ec24cec4608257026a29f423780cf2252583441287510fea452a218cb21196a176c2188a1317d510c63578b21067a5d8499d88c12a3e1a44218895288c732d467d8de716422ddc1ce84630cae36f49808d5c945b21344924a1994163734ba88a18945704647554a19996a379c5908beb0d2a284e19a965b14fa) (ReplayFast.packedGroup 6 0x4fc017840b0fd12c7e29897c111cd1c66a658718912341cc172429b91220a6a58dcb5b183508fe08b823e888b111452e4b138e5a0784586c14906b52c0e209840b10b12bfe78092dc95fb07a42a54afb8a26575a57cc68f0682575a578c1e903ca15221afc33f06bd05f601d86b502fa17aa51dca3b05c905f60be976e95d32c9c572c1292725197e07282e882fb05f401d84218d6a17aa1d5c8d725e905f6a9a817d15ca188c01d8ddf075633ec62a89b70582197c6f343ab80763154ae989b90c360e3c370842107562ba2210c42114f92bbe8ad8cc295cb188c6e6862302fa379c311803b18aa41e440d8ae519692ba65f5973316412b9683e83a32caa262c6de49a98b4226a256fc5090af2017456dc8e725b92b5e34a86d695a71c6c1de4ad182863922567cf6517c12b162b78f02834b145c0d292a28cbf0e7c33c865f105d094e2b7966882fb05f45628acf2a6a00ec62a825b20f2206c3c582528cbf197c56842538076315434a85f90c3632d419d83a321020d9c32d826504a643744b18cfa95a341e441387ab0cf21314a5d95bb0392467a55bc69b156d05f60be8de6959f2b144e94ac99b0a53ec5904ac580761ad431185ea958302d413c95c6957b2d043288c52956f0ccc9d14ab5850a0dea559c0b7065d2ac6195807505412abeaf38140955b02642554aa78a2a28f2552c46f0a5d2a8e32b8bc0953f362ca7d8b268fa30f742e687d10ba52a761d7837495170424ab74a719bd619445be4a6f816a032427b4a6da6ba440c27b4155a6460552535c3d70b9d1b6e28486da907f5cd452f8e9b1c8a3c6441f8f4a94d30ec40ae8374948f297c8134a3d8d62593251dd4f905d128c67168ed502f23d9a336c66d0b5d28b605b80c7044528ae89488270f5620743ca839d10d64c4c8ef4a19a1e257e2507d2f514de4bfa112c6bb104e1eac41287f5040a452c2de91ef078a12dc07081d505ea08924f7c8b7037127a612082e493b315bc36849c9811a0ba238cc7191b6d263644084cd11ad25ae0bf83748487090c3234955843259c246bc50b0ae2235678181050ad517ce2f9837a916f02ccabc48a7aac209f43a9485188260162424c337005d1f6e02385348ea711bc4324735861e5ea2319c00305d5009e00d80268be70cf40b4810306b517a619b88488a4704f43a945198af21264298852f081a239a24cc5790a1a11bc47384150a6d0fe62ef83f888b716bc0f1856a87f31a2c2ee88e70a610cdeaf8853084731a542c190e882fb188c4c64063a4ea063a01dc17d00c600ec35a8d2d0c3a1ad411c8d8b24ba27a211cc61d164e53ec428417d8d6a00ec031862302fa35045758695228e292411c845a82fb146401d41738c9a363a01dc0630c3a1ad40b995d5007634b40be8aa310a218745418b272cba32ea0bec0630c3a00ec42880630076187467f8da9066e2a0c83d88270f56209439a95d50c4605f4593433780c600ec30e8cff0d6a34b40b989b9066e362c46b95d1197618746d495d50d6a0fe46e185030bd220cc2cb8dee87f34c044f443378076018c30e86331b510c2627f907b0bd220720a5c683114e032a01dc063007625ac01d827b0d5e018c35a89b90c360c240a58a710931052e01d833700c626e418486af04f6568450c81732baa186c29183f917c2052c5fa452393721abc13d95a11432186c5e685f3066251041bb837b27660ebc93a807713b10c263ed83370076148c13d86af02e60c2446a88b71745235619e837706f60794be248b797625ec45fa4309866e00ec291827b0d5e0c2419e975106ee0dec0f2800d0bb654d23edc3370076018c50b975109b319545014337807605cc03186230d6a0cdc523845b89325d441e3433784f61abc52b89b90c3622dc24c8463066d00ee03181732baa188c1a4845b0076346452384d90aea19547468b6a8077148c03195d50c4600ec3ed8a492cba31f23edc52300c6575411c87da835b04140d647db8076018c51a8335069209ec35781732baa186c2f98a5b07f229b4545814b8d5e052c34695608077116c0b986e10a4609ec35780630c46186c52b8a9d148e350463e88d5154e34842c9803b078e0e54959445b8a4605cc031862308b6346445b8a652baa08e22cbc5931c21116e031862302e6148c2cb95d50fb6116c11c8a4288b7148c03181732baa188c83d881d1036209441387810e6a1eac22d8a3502fb04840fc817c8fb7188c2cb95d50fb651e483d8a5b104a209c09081f90e6a1eac0bed48b23de0f140be824d04960bd44e4459784f61abc4dc861b14ae22dca3c8d1311ea37c409c88c529e1148e13d86af1372165c5848523287a2aacad08a188a470d244aa86af00c605ccaea943d13de2b342918b0307f22c4428185e9103a44a45964a0b854a3f424aac59702e6018c3118a4715d5165e584817300c6165ca1e907b103a206c3c0895514d22aaa4aac9ef0d32148c581845b159917a63c08335239617a4409445b9dca255422d49c389fa37c23edca4319ca148e27f81250d3241ec40e87cd0a46522a319d07b103a1f343ed459782e622dca1e445ba39617a4b39417380c618740b98da90d32116c5418597047221422cbc0630c3a05cc593445b80c618740b98dd31b52116c67f885100c6187435a8d2d0d32165c6c58633138632ea4f4c65321a9270e0f686990d6a)) (q (ReplayFast.packedGroup 6 0xa3c5e24301860251da6bbc4d71ad10c06455866b0601355624f930a86030e3436f97a1220e1a241ad8d55026e0c048564d6d9a8234cc815430182e20e34bca825b05220a1c04e902b1c5a3fac7d08e7f06020364381926e9acb0e1ca4983e29ac7367c6ec85932e853576ac297452e85356e06491aa9ab307a4b9480c907790ae615c8bf09a9b03cc27b4d0386b20d6c02990a698af1ab457c854706b20d6c28a8c568bff3e9c2ff903099b70c7c66d42b99a060ae46a64d57924a0a3c7d142b99be60ae48564d55830a4dfa15cc38d220e1a241ad81372f421b7c0b89795261e0a44143829304ae02747f583db1f4238b473f91ff05723f426a9c3e313660f6a6a6cd031be62a1436f912d24622f2462e95c11b5d351e86294929a8b4f8c355833d124a1b7c1c691d107620a1c2f94443a04638ac221900c9837306c1b04d3d80a605040158293083a30ea693c38d124a4cec19e86ab18b64f8c08195b69a4b18b486846c38d4e1b0a68fd5af0b95346e3ce91ba9a2f01e4274845299af103c66b4d119642066c6de4d0ba64a23144324cfdaa5a5a548654635991a54d434d86351a160e4467e817d0d72209c3d5881d0f2a32fc12d94f49a1733f431a8bf1165205f434d86b9103a1e0488787952f7232fa67ecd030c6b1a6ca2a817d0d72206c83e881d0f2a19345df8cb520ea18d4a544b0da51e2c324b9c9730e9933c62848790937726ec40d4ce397ae2edc2148bee99c30e5c2d181b12d8914ee41287f50a7616da611c2a328fd30760fc8cc494b73074611446188c24d1c52d4cdb8cd640aa66cc68915f125de356850912ed0c1e183828099af13a498386cd254a157cbdd4ccd85ca0bb48399176998b2b841028b16997b3094658c429187927b64f694d928d233ca5fcc68f17f126a631594f08d4b1a6435246db8db626a2545c52b1515283e4258a0e92ab1b844aa451b87e6146a656c573247532ae36f92b2902301fc4084c9b8a1a3a9a080c10122dd324e17990ce99233a543224c8b8ae65e9a62dc33d18b531e62689332885700e42154c778d365cca637c5732f0531a606e92d495bb15ccb5949ed95ba27b41028b149877382c7164c1b80aa498a5e4d12f02d60d0496b49cb865219d412d8bc90c5630ec442926291b716c40fa4331aa6a306c198879fa61e19d412d83290f3e517446d8297030a0f62198d53504b64c3c19897510bf2574c1da817d0d6e206c413907d0f161eac4e58bbf28be32341cf94bb0cf250ecadd8f8506ce5eac06e82f7098a08ac8b04c658c5601e4204845698c709e4192829698a70264a274c458036026c02a94d0985758ac1fd4a4d880610046158a4d029a3512620ce3b087240e261dc04d008e283414b4885865219d409e8884983754d46b38c1b185130ce356868d0c3130a612d83910cea4c3c19f92630136263617682eb064a0afa442c25b0f3e5174987825b052e4ed403d8885016a542a23fc8d708fe031c0a4898c9843015420f4c1baa6a359c7308675261e04f4347805d10b1306635685092bad304e347850f0a1a21341ae4b8b97164c1a608c39d2eb5303e19e86af04f60dec0b1959710992ffe12f805506c12fee291884d06c12bee0158afa97f30cfc2918f9f10b12fa62658bda97a321645e84be3871a1a3c2878ba98a1a02fa5c5c4130816148c45cc46f1be1200635685091e024b9a14dc3290541089642b92f723ee4dea0bec03b191a2e2c11288b9100208940be8079174a2e2c5d4869b0c360a6c5da820123de0c64150825b2a690a6e400822502fa01e430d829a97a3218401480be85370e34a9a825b06520a6a5e3c6cd05c92e2e0be82250c36359c274910c844b51845e3817d0c362e2c1124bb599f6187467f4b8b9ace13a4207845088d705ac897850f1be1089601d8c8d0d3611ac5c5822528963752112c6bb103a1d140be843328be4ac4112446ba8c200ec64689b902fa20045e3846b176a1b841c68bd117c52ed61c688c310061d3409a840b17692f8e5e9803b17c60534786816d20e207641ee4be39b4a18746d44bdda5fe4c042858fbb0756102c23f446b90022f1c0be89b917a22ea45d08bd320f207ec41287f5229616f42be84d31ace54d45df8579081e497433a930f094e561409e868f074211aa5e9d6d114f92f4630d88012a6a2f261c6825b06524c3ca0d82e4978f2f1c400838d2a6a096c33a947b009a498a5e3c801007654d41c8825b1716517ca3081f9191a1a6c5e38123288e363a5e3c6bb23de207418c87452a060bb25e2c219028a2f0e90d81e5031d22e6400817d117201e44dc861b1ace54d41c8930f0cea0cfc09b921710c122e60be88b910012ed642c80be975f097c09b9764975b0ca412d976c917326e430d8d672a6a0e4412d930f0cea1a3c346833f0682506c09b802f05d6102445c83fa97571b8410c873c9753373430e8dd2974b2c9c30e8b20974300ec62a861d18b120064009534973f0e3c194872a953f2a7cae847b18d5a26e430d95952ace1024208802f02b61ec25c4c6990d3630ea400cd6702fa2e24207861b08ae01e44004b9d9932339c1ce8c12972f0644081818e9003103c2bc91112e5e4c04286850f100253425c8c9b90c361a1cab3846e971f0ccc6044b8d807630da5c4c03b0d6a5104b0485f10c9a473c62e4b87881e12ba5adc46f163e) (q (ReplayFast.packedGroup 6 0x1c7c1c6820f06c24374346804702f61a2455782b9124a430c5698895067e166c31885f90dce0fc4238847708f613d42f587b907b21cac87797290922399c1468e570e6e20147ef47b9852a0a24a1346e78aba083c86e868d02f61a2434789188abb0e341078361013a4374346804702f61a24557892521860d043478329173e51ec1ec9351252a45046ac82bd8e6e409a107c09d02f60e34024828f050a0a4c12b825b0e3e083c99e96d7215a2f1405a80b3016e03bc1ec83e30d9612bc15e8d2d0ce63ef474e906120a61b9c83542bd8bb60af41de44918e6e21b2107c09d04b61c7c0bd820f07cd0d7e045847117a1083e1c6828f0e560ae4149820f1a5a3a741af84f1082e418482984910ab90d7e14982b9041e34b41c6828f0e5601d412d82570092085443a841d07e200ac2f084ab07a243bc1f0421589f202f426593d117a1083e1c6828f0e56096c12b82850092360444a8bd1041e13c420b8e5a841f176c2388bc2813b083c04e838d042a34ac492835f05421ee43174d2b82f6097c12b825b178a30ec1f34c2789e2270427a40c39f4239fc061902a978b105c20e83f127a217847238648842b083c04e817b071a085486e836105420a5c34492630c120134a3d84fa842b05ec12f825704b62f1410a83e6978b176c20e83f11787192415782b6842b4d1412d809d02f6176c15e88ab042a082c20b8c3b16bd085604e817b0bb60af41078d471b760f62107c09d02f60e34193820f124a0d7c60d90dd0d121a3410a8281053a5e843174215912a0c9c19688ab0bd638049a2828b17863594105954c841f08542c28215041e22541488283064e0cb40bd8bc5184e084c4ac8612984f2f0c71f4bc585220a0c0bd809d042a083c193832d1b365cd45258bc5041634ac2e04bc5ae6a292c5e18bc4949710845254bc5852217025e1c0ab232a22c494d47a988860f9a10ac2912159083e1488283013a4f8c2f98202813b2ebc04e8925112a437442c833f02f60e343d482a1052e1ee46db8215041e2f0c31747b98dbe22ac69e47a982f62ebc04e90dd0d1a0d0419f8329060a0f44492889510b21ee42f58bc50f524d123dcc09d2f410f4642f8648813b2ebc0bd838d013a0f4414f87b91b6e225410a820f17a200ac5e184e120e60c547114bc392b209e494d847701951ee61c682570f72271410147b98dbe4f8c4558d5c87a302745d7817b071a0a0c3dc83d10432083c1e78deb06aa05fc6aa887b112a2f443d485c10842309a1e8c7b9050602740c8835517861b841e88d55243602ac71f4d559ada080a245c4f5099622c405e848a978706441aa818f071a0f745e183712efe027412d8e0107cd34ae27a84cb0c251ee612d83e702f635ec1c68baf013a4f8c44a8bd10b821ea6278919527a1027612d8257175e05ec1c6828705220274b9b862f0f721ea410a820f1bd60d540bf9509112a2f444ac93d1082e39723d4c38d07b236dc3d48d27a1de19223dcc38d05221cac04e862f04b6095c5d7817b09e202ac69588ef042a2f444ac93d0813b0e34148872b050e096c5d781710dbe355470f912d2f2a0f6c1078895013a2f440159633220e37ac72e841727ca42dc8418e4f1a4e390c21e8e151bfe38947068e4501a60bcc3dc4e439ff2390c78b8f4920be0bcc73887b89cbb4d141f34e5ba03e10d48074e579f6610d47db4e4d9c9a38b2687c80b08e25b825afc4211a1e195c5af4e51a2ce1912727c58b204d391e18882b69c83388c2e391670bc242f271fc5c10bd5388e32286470116033a710c4430bd5387e1c686df07c5387686183609c334d142f54e0b80aa2aba703c0550839380e2e291ea9bf7437419f8d3c9bd744dc6f546e7892218043734d279c4210f47db42b99a4e42b20bdc17b057242b46fd902885730efc1a4817b057137ee0be8df29bd7599c0c64d9d97860f7215ccd9d0571377e015801b0281372e93183609b5b02d46d64dbb9ab602ac8aa84f89b5b031410f417b82f636b40be90289b6f2f0c1ec4dad9b3a05ea002c0d905e60c6c3bb91b30ec200126cec6b5066218ba0bdc3bf02f5237646e85cc9b370e345e4833d1a0536562ee8613240a0fea6c0d33b067a1abc0c0837a9adb1abc1bb4d6590d218622f9c38d067a1abc1bb83b1067a1abc2f94d2b871a06440c7921b07c60f641aa83710f52495cb924ad3816a02cc07683bd07b10af61c682bc93230fc420e4717862e2b4a2c5c9910b161c5c6954d639aca4d126aec29f2f460f6a6aac6df071a35ec5d784f11aca1b1405e84c70d0e1a145e88d5507f534f6bd283da9a4f0a4cbd04cdb89921732221ce410885282e6d88dc70b2637da4e5d33d00f604f41b049c18dc2270231dd025202e18ec7e747d58af20e345f187910a62103409a87cb97f202fa39bcd5d1ac5177e34683fa880b1a342ee85df0603148c1ad417b860205ea15ed33b18b61abcaf3417b9a7a05ec66d8d9115122cac0918ed52f020e344e58b8119820af4505417b9a4e2f246b68d4114922bac6128d191a26228c091814d21f21f2c3ea8ea10afa164c3c587371a4205ec2b781ed27925d3c0a0839500a610148854d6da8b622ac32684291bb934f669e8dd715122cac6d88d911bee228c88c95389a7b0e3436f86c52f3a42b434486a706b619ac69e8d6c9a6734cc6a04d7b871a1cac37095cf2f3a) (ReplayFast.packedGroup 6 0x55407a84f30572014c1c6872b0dc20f8c1098a25004e50dc12b88cd271a18bc6ae40f581ea009c0aa838d06b60ae40a283cf05221b841e8820b08090f46a1b85eb1186110c20b85770b9e168498e41458d121a3c370838d028a0f741098a250a8d03d6279815507a20f3c07a86fd0416105a37ec2b909e60f441e78291071a05543708027286e1f442bb8e0116bd1016aa6931c87a30c9c1c6815513821b8401383dd22d2084cbba80ca8573055401383d106520ae21e8d0dd0d121a3c1c683610dc234cc1f142b9804e0c9c1e883cf080a063c0af82b8880b05541e884052a6903d637087d501e91016013838d16264d6c1e790dd0d1a1a2434783610dc2082c07a8aaf0036356c23e891881eb15d407a43d1871a0d8486e81550d121a3c37080271a660f720aac0272212055216fcc0d157e311c5139105187105560aa975107a2055401386b1067a5d8499d8925080a0e3412b88bf24ae0b7c50c8c5b02c21bf448dc085011626c237ec6b1119a151a16fc0270d620cf41c6976124ae249412b933b0dfa1b4416f899112361f9a4c8c08b015e02f4b8f84a892371a2c51e80ce8dfb1b2cb92937d06be1bf245fc155004e0cf4bb0933b080a15e480a81352a6a1c5e9be80ce87a305544928027139a303a13cc38d1bf5055644a8585004e1ab44eb8405071a17ac560825b04ae097c45f835b0d1e1a341a088592bae5da448d94272dfa0a0c13c83d102aa0d7c5b643d1888626441e887169237009c12d97690d5a0a4448d8d450c92055438bc71707c24c8c0dc4d4588e254d245fc6ad06aa233445f81311e012b0601385eb0d5a0e341b090dd0d1e1a341a0833f1a66575c09b8bd10a8232b48468d45064e0ca41828ac11c425bf41e891c095832b041e893449a8b0a5c1ec827903d20ef2560c3270516470456049d7880a22543ea4405804e442420289d70c5e1014ba884f10b820f9a4ebc38d124a0cf4013827b181e5d54a848d030be60cc44eb4405880a44240134405880a13c43178e3e95f3437414e833f050110166a2838d112a009c202951f0d5a230457c4d4589e2105c70c4d33a2d2151a695d0c51ab60f62613c6cb07c226cc1f14bffaf46166c14046fd867a1bf2560c6ad118a1862512d1692cca059a402c43d1d2d03d62e985cd01ea4bea2a5c8cd0206152a049c09302f205dc75240459ff63d347f090431dce011474e40a5900a10e40524805a06610f471a47a98bb63dec4e8802e8e831d048dc45f38bb6547a248c02b0839122eb6b8e1c857324941de417582ea383a14dccb51bce29f462a972b1b49029621a8e36813b11bc2994027813a23041c680a5139602bc19680eb17c60f8c3658531026a009c016833f017d009e04e88c1071a02944e580b3065a03ac05783d900de02d418083bd071a027446080a513960cb407583e30d9602bc5f18e1f0a620cf40138584814b201404e838d014a124414d87a917fe0ae4b71892521ba0a8444a833f10b217ac1828327065a103424542b98f52027412b85f3112a0e1499d820b057117ce052838d013a1ea412b891d0be60a7c5ff829b100a230418085e1144a2dc45608b6da6861922512c5e100560e3499d833d004e227c1b783d907b61b8486291b8923b2ffc04583f1060117ce248809d100a02943d48327065a17cc44a838d04ae2ffc180840d005617ac168848b8b82553424545f3864e0a0c12b838d0f522ffc40285f301391ea60528491100a02741c687a9124a43741b082a1053a2254347833f0bd604f4193832d06020a04512847708e213d422147a9814a201404e88c1071a097c12b891d053e1ea45b8933b067a2db409a808b019e2f8c348836f07c214ba5b8c29f1aba1384bd186e10b352db65b68085015e02f40bd84f5088625425b6d33b026a0e345f18301019e0fea3d4c0a5123a095c12f8805053602741c689c5112a2f8c1808a2508ee11c461387a8944b176c1fd491d900a24741c6809d04ae097c045830108ee0294238832d09ea110c4608491064e28940158604944b22142f5491d864e0a0c12b825f100a02741c685f3112a2f8c18085e107f517ce460933b0be604d4302c2d11c810a6e12d829a892342b4052c805013a0e340528bff09225cdc30296e3124a437444a868f0d120cfc3ea885f0c5e289448e4ad38b4e030c52f905e944b0ca494d886d8c120a5a302c09d100a02942489737071a2ffc460825b04ae21b444a830117c60fc4302835b0d122462302c38d014a2ffc04e880509222304436889504ae0c041f88be30c5e0d54302929a89230e34052809d0dbe1b14344835b0a5a4c2a061c49114e9029604e80a50186249486e88950d1e17ac3ea930709e24d12061c0a5013a230412d886d112a2f8c3ea930709e23972052d7a1013a0e34b5c88ab0dbe230412d825f04ae0a1c1488a2509e602942378e1f25fe4c1c3628dad218a42dc3398d630b16030c7174a2591823512442c27b0be50b7e16f91c890db18bc14385f28fb328145b88b4716a62dd45b687d9152d2016a9a809d118222122cdcdad07b115766998d3886032164180449189ae294215cc52d081a4df4291420f944a14ca0bdc579095902761c6817b013a083c49290dd06c2225434786890d1a0cfc861859b15a60ae42ae849112320fc4238847709ea17ac373cd2d0c5e21d2248c09d0aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfde2f08327065a0a0c14882d1083e19241f883f70fa2115207ac355008a2ebc1c6889517a200ac4e8825b008a2ebc1c6889517a21784016802700f223041af83f101ea114a20fc02b005a0c9c30242df804e011403c838d05be0ca45d68891052d0b7e44a90dd0d121a3c0228baf071a2f442f0802d004e01e448c835f07e2115c229862b01eb29bc3c1404581ea19d416f804487a311ec56240f5808a03d412d82de8237364462f8b2b1b8e046c66042df8416055a13cc1d31e750556341845881eb0114370838d004e437493b868f0d121a3419f938317162abc0398155065203d20aac38d24ee009cbb5827881eb0e3493b80452706009c86e868d0d1e0cfc5c58689155e01cc19383051c1602fc02280270c5611542748156808b0e3420f835b008a4cec6ad802701ea096c279825f10b2095c8778155247a0d0420241559ab61a34344862b2dfa2f6c4d88669119a0a141de8b6d01660fc4aa74045883e4cec4e68bc9004e0e341ad8689275a0d0407a825b09e6097c42c868d0d1e095c2cd82b702aa0a043ec89df07b20f840f692872e7614c42b3887b07a20b7cb2b871f05261ecc02249df85220a3cb2b887b143e40a23ecc59b1ca1055634686890c5605544d88bdb050634aa3d9c17d063e1ecc3ec49cd871a107c1ad933b19b126c634686892b39166e193859a82ab18ac30a93b305060a14844815507b223341f88d4d08a923b62d388ec92d70a4414388f192d60f62454c4510526114a442c5150ce35ba43f345dd935209ec31586130bba176c85e86708a2b178471190bd0ce5107e07a825b083e22a412b838d06aa340c62d8105021214544d890ef075e009c4c8888511e227341bd89d78d0a02fa4e6c0f5050e40a24d8c0271322221407a825b2c860dd41438283211209dc1ec83e12e7639448b385672052254e01d8952932318b49f148a9883e145407a8355004e22a420791110d0e1a2c3b382872ac9254e37e893b863e41a2466c4710c91145620f80f506aa0e344668d03071a316c28a8ae691e300ec99b48cd81ea096c013925d02ad192e2f0864a91831784321864906222db22d6d6150acd107e07a825f118205042d6841f071a23346958d530d964f24b9d972907b123b637e9026919b16b415ec5a7057923162ed82af16d9230620f889501ea095c013838d17c604d45fd840b184e14ba45fcd8510ae36f23eacd690ca637922d6c0f504be095c44a838d083e354c36587d5004e096c1aa8d0318ae16b44548c8b2a6922a607a883b84b6055a2d6c1410056354c3658d2b117e2dc403b85ad0e3e03149a181571076423c454483b837220ec24148bf82821b2c45f85ad8b5a152245fc02b018a02cc8ac934302ae22a422493f70a9206e4728939c9153534441dd3f71ca11f56013838d026a2fec205927882ef38c47b581771e21127e27b845882af055c4f3441f81ea22543ea884d04b60e343ac825704be0c041938291051e009c22b8459083e125c24f884f034a0f5c189d73506251f5607a8291051e097c013802b12a605023e8c02b118a184c6ca8c2b099611c427b46fd9ade57149a9857f1b6903d601390dd0dfa0e341b08925112a03d4039868f1aa6498c3658b030a5d1ecead98d6f2e4220dc32a87f50b72373a3c1c2b71ca11d7e1f8847709ee114237ed0dd01ea0ca4346833f0f720c9c15b80be81eb009c86e8925067e03d415082970c562ffa202ce232a690f462d38a46870b39b46e340f581ea009c1c683851836115a1c2c925064e2be486e833f06821a343478895004e0e345fd8b0308aa5bf41fd91c3099611c49ae431385fe27dc4ef89f9140227fc4da8a0685ff195453e41458caa2c846e68cb51b0a12246de40f58652437419f8327056e009c315868d017f3944a9a4027817e03d4013838d13820334460872b04320a3c1448295064e355c1b090dd283a225449d97750b4223c2066d33d00f6011c1b040bf81ea009c29c838d077e05141b1892526765d8419e86b1051e0a1486183d91c3e5d541bd93b500f60a4c67581632ea2095c05780b7019a02fc44f90ef0fce303c91e93af0bc234b418983851e4610d43d9855d1a7246647f18fc31ffa3a7c15382fe870b3ed4826875f20a90c4e8328fb90ebe41620a2c14501ea009c1c6825b065219d4861910907b20e14a7496df1ab6314c578883a828b03d41898285051e01242798027071a0a4c12b814506b61a3c344868d10b223b41e890ef1ab648f4b9e43d187b242a42a34145804e03d41898293028a0f44356820287a303d4189804909e6009c12b88cd07a203d4189804909e6009c12b88cd051e430c1ec92370a8d0c4e013910921ba03d41c683610d121a3c8618027070a101414c83d90626484c57e83bc880b437407a838d06c2011c344868f004e03b403d83d18302151a1c2d0dd01ea0e341b090c3004e0a3414a862f18660f6418b8af107790c2e01586ad2bad0ae6185866b2382529a0aad08916da0c5432541458d5222a207ac0f5004e1ac40aa814505720e343959367154e316a15cc38d004e1cac49286b1067a058c68185090e9a42ec44f820b0709051601380f50d6205543708145079e47420a2c0f502aa1b84013838d26123e8c358833d124a0e34681828306f503d615c825b02aa1b84013838d01ea1cac1f18213144a05143c1835a828b) (ReplayFast.packedGroup 6 0x1e7a3e8c0c5065e13823cfd73502d7340c3ac816a8ebf17c47c24355819a372c0378c1b00e601143af83b514360d547c885f520691d7e1b083590442219cb9a4355876a08841aa44f58d165ba4237435593da3d7a107c6fd20810336066825f04b6095c037820f06b64ddc291846f00ba055a107c35526ee2c0c10741678c6a551a066c06f008a0d644cb868f0d120cfc06681670aea2e2c05c80bd10965c0c27a81f482cf01bc1ac80cd02ce3984581416780de0d6434780cd008a1a341b08cd9225e059c8889295091601dc19f8e6129d20bac2918325057e1d7c1fd448b852a0bb20b3c221076a4ddcb9a8b0314364bfc3ec40f594ee080452240cd80de0d64347911102ad01be07a8167019a4ed4245806f01de172c3cf8dcb04ae096c3e88417178a107465684688fa342940ab479f81ea059c24580cd01de172c05b806f016602bc3cf8257060211bc02e883a8f3f0d841ac89970d1e1a2442c805d11ae13d6aeb85b0836715748044167a6ee01141da80f502ce1e7c987825b0cea0d049318c1b009a06cc8018a1b2e6a25ac2e290a483671f2c2f59263009a377c60d83b52c4a2474897923524e64d6c05980c70b965c7c27a82eb095a534431f900301223014b058ce708063d0c74781b31ee11e7e3cf835b008a0ed43e8965714a91f461a0816b99b205aa3cfc1671bbe03d4703879f01ea38642e28045076a059c4429735143617ac3e8903492ef29443298a7c92d730143298c311ad60e8c647491d83b228923cfc157085f15dc99a4167808a03d42ba8167261e096c33a868f0d120cfc291852f00ba3c0423587cb0bd61e7c246842f05da49ac2e0828b076a1ecc602887b112b194c61847cb8dba5e723cfc04501ea059c33a930f0d1e1a2409e85750a5e3c04235973504b60cfc291805d0682217c346879f0c6a29fa3cfc5eb14360ed432187b30eca553443482ec82cf03d40b3836586ca0d6a0b3c0f50aea011409a813d112a14bc0b3841b24920fd41f8879f24fe0adc32493350c6a0ed4b7347b3a07e10f471c479f81ea15d409a88950a5e04f40b3841b07e20fd492480450f6611acb9a933514360ed43e58bc30c6a1e7a44ac68f17511ece09a80f5008a0ed4a1b874d02ce25dc3d9973514361f2e696862f20851ece91a92732a9a172a0b3c40d0f9503d69bb87b302ce03d46148d6682cf1ecc987825b0d1e059c19f867501ea0114110813d0a46017446b88952a7e333419280e7057e0baa44ac68f00ba13c466c889491af549446b48c1ae9a3db2442cd0310cf336489747b381ea54d22c0cc33051a3bf2185c0c9156503d6022822101ea4c3c12d86750d1e1a241a081670616306c2c0973514920884b9a8a1b076a1a2434795d7268a1f6464584f08b033c04897430b81ea4c3c347833f0cea04f4180848904b61a240b3804506820884780816b1109059e06693b5028303b417640f58f66097c0ab80f506b6059c0a08109020a4504681830b04be0504084804504420ed4460858119d6219a460c6a91e010c2e0b380450f66095c12f815701ea0d6c6818141021204148a082210b0a0c2c460888481eb2164bb480f48b03097c12b8bc5008a0ed42c0815320051606a9f8257268a033414980b5016e1b1c15b86730b01230602280cd051e0a14ae6864a86170c2c42c87a88617144c18585848627401c21d900082cf1ecc12b825f0602059c1894895805605acb9a8a4b00ba2b4a189c02b02d6011411083b506260a3c142864a912317843c1464babde21ec60f43138626192a244c02b0ae211ec7814313805605ac1108489062522161da8867ae6a286c3ec4167808a1ecc12b825f02cd0cbe06280b3065d059e18081670c97326c0ab416786021784015846f04420d543d486910d5217ac696862f02ce219c0bb80cd01de02d405b82b70ce6192c48e887490cf0ed41108a1b2e9a3dba0b3c167016602ac4e585c08fa310e471c47b38f66306c1b09263008e01141da82210fa244bcb9a8a1b206a3db478989ed0fb2322c5268a488fa31ecc1b09263008e01141ac833f0d1a1a2434781070fa202cc43347d18fa2219e0b385468fa3031406382b7065e191415082970c1219ca3d9c35906c20cfc09e87b3016a0adc07a81568f6701141ac8361067e148c24483b50fa2286c3d987d98b4e297c80247d18f66272c1b08045044244bcb9a47b399b20d623cfca870c9e294a302ca6d115117769348156891311ec46b41458912051417f448994062a545a88b6516e612245b740f58d1a233442c404581ea01140138bab0b372e7c0ab441f995a15ccb14802e81eb011407a879f01ea54d21fbc68d0d1218ac1c68be908b10e3631596fc85bf47946e040f5808a0e3407a9137026249dc12b8027175e0b7c0178089017626e4814862b07ed0b7e16f838d01ea49dc12b91372ea2009c0228079083e166c84490ef12d60a7a2cdc0f50bc25d444668156883f1784ad0832705a239421fbc5152dd10b7e022838d01ea44dc098927704ae0cf4ba88baf004e5d74bbb90ef0bba221207ac0f5008a22541c683610cea2ebc5e888c106be055a07ac045175e0e3444a8bd10bc200b4013807905be096c07a83f707b643bc6ad88cd14da349c1f8845287ef01e41fb40f585be03d41aa825b008a2ebc1c6889517a2009c03c86df11820fc49d588670d65)) (q (ReplayFast.packedGroup 6 0x10dc21d904e804301bc0b3825b261e0cfc3448045076a0c1c01993d70f960084629841f00d6039c33586c7023606cc022930f0cea046c1da866b008a4114058818503020a54146887b2bde296a058c1eb016202ac3d941eb8d121a3c2a0854721221eca08dcc050c9a32346fa83a3197d039ea9f803280d701bc1838167004239845e8930f0066011434493d70d1a1a3c1da835f27a254fc8dc84d10a82010e801803782a62c6c21489bc8043059c12d930f0d1200cc3e593d71ace01bc183816704b6083c98786890d1a386c0198e6117a254fc8398045076a105c278896b0d8e00dc321847b08ee008494a848a80430a5c19593451082010c2d3858b1f2640dc82480211f59010e0af82aa806f1a34347863f07f500ce0b3825b008a0ed4037830700d600cc4b2970317a200dc31a8b3300860c7c33580e700f213a4204845281cf18bc696904a808701bc0b3825b1c3601ac987803312ca0c1cb818bd1195a00dc022863516660cfc346868918ca17ac073811b0b02010a08dcc63057e0b9408d88550b8a063c0af804282375b6c2e040e7995a18d4599868f1d660b9415c8042806f01bc183816704b601ac987803312ca5c0c5e8833f0d1a19d41af821527a200dc31791b902d6134427281850b9500de022806f02ce096c70d8675022e01ac987803312ca0c1cb818bd1042a17ac20093d10d1a23341af83a118a600dc4ac40a590da0a82021ca0b023500de02283b50cea4c3c4b28211038217ac183825b2e062f44346868f006e06040f5909521620b5418985f9076a18247c8903f207a3db47d58ff30966020c9d34037842205c40c781e72a1a45f416083b51d124dbc4148e388067059c12d82c1008a0ed403781710692010c2198079006618d4599803700f20fdc987403380de010c03c804502ce096c987833f0d1a1a3c16083071cc2083c5e8896b006605ac839829701ce10cc1da8171014a0fc42248e89207e40f49fd8e38814b41cc1f28433076a05c41fd880b014a3e3c7d48819207502961da8e77092a24d2019c04500de059c987825b0cea010c0358e61060e2f4419f836512d606b403c82c1076a05c42fc862b2eda0e3422c80e71a1e17140528032839b194c6b440a59cee38a47c28fff007a21ba019cf411ede38ec0198e8a8087059c33a811700de096c70d8045076a105c2f58401008618d41e880a50c5e34b418f866b20a90296987833f0cea096c1838171069217e40528f8f05820c9407382bf1d0e3f5c01e822d049e1d543ab91730e0246449378fa9051238d2021c04500de059c12d8e1b0cea045c2f58401082e01ac2d9930f067e0ed41838e6106ca06b402181ad06c1010e16081710c5e34b4558816b1f2a3d0481c809f030a06040218e8b1ede0734b854361822e17ac2008417076a0d84052c2ed252a50e405243618d1a1a241b0861905165bf21b0c0e70656045c2f58401082e16cc16083b502e225640e08211206a3a247c8936f1eda010c3a7420fadc20b92035c06f060e059c1b08e6117a24c3c19f868d0d1e096c1608045076a05c41a486e32cd2083c21980790812085431a849f16660e3418f8f97207638f4021806a842b1024346868f06be0fea107c167261e0d8402286e32cd201bc1838e6117a20cfc20f825b1c3619d408b83b50bd6100410a8635041e1274252898c893b0cfc346868f04b6127c24e84df8c5e34b44d1449d8d1a1a3c12d8efd18660fec24e8a0c841f169c107449f9d660bac24e83fa842b0114037816704b6386c33a8117060e0d842f58401261e1b8cb348e6117a20cfc20f8c530d1a1a2434783b506be4f4410a83fb094a0bb424f931b0c5e34b42a08737208d127e08b85eb08020ed43dc87b2880330145998b9d0c46100c29387d3104a574c35b4037863e19ac7cb8e3d006e01ae03587010eae093c9ab822d1f6241cc7ed436186c2359a1e8c4010bba361a1b0c06f060e059c7308bd104b6386c987868d0d1e011437196690af611ec321836107a246e406384d1161a15b21e8c0790c86199c3158ab1093d0d86987868d008a1b8cb34857b08f61a3c20b83fa82cf01bc0b381572a6a04de1b0830706be229409b8bd104ae17843ec436597a2145c01583d086c304ec1b2430784be4d520b3c1672a6905ae15083070539059e0b5806f02ce055c1a0c83b026f0d841ac81370d1e1a24346834082cf059c037804500f218b431389850d8e1a2434287d106b2486c12b89110f05059e022816702ae01bc26f825f04ae0d7c3ec868d0bc2176c1ad88610262145604480bb0a29107e20f8cad0046218241dc25f04ae0d7c3ec868d0d0a17841ad977f123621823ecc6491c8e190a2eec3ff0806357a200c4010806352a26fc3590d1a1a24347806f06c204dc26f81570682551a26fc0450c6a055c1a0c35f123105ae02283b500de04ec70d835b04ae1a3c344834102d6177459984df17f6326c0cb45dd8a62122636586c488eb326c2b884891e0611d4a1944dfaef6137a0b5c0450d6a1b8c2ee40cd8caa2d945b79305170501be037816b019a1f6412d8c1b0cea372c0269749008a0ed44b5900285ff0bfc50147d9808a0ed43cfcb4b2005192e0fd81f919ed0d565e98a8882d701140b58a1b076a0884460416b8f3e0d54142828f04b601141da8221019a05ac325479f808a0d5412d8221019a) (q (ReplayFast.packedGroup 6 0x1de46a448c186922854a4f8acb29f6325a45fc89528fe0fa2442c653178121d643a8b2090ff24945f548758d2a36146de91d914f921be5928bed00761de46c4486d8dc253f2433ccdb0ba5218632d89ac8f9f14243e74859a6d212e2426cc8f178233f457b447f8a0659ca12dcaef04b50fc61d592f525fe0fc423f4841a24e25541d5920e907f142496e8337147a04fa41dd45d052d20660b093f6901308640c5c161031520161ec818306e91f662d39027203e38b421e858a8fa7079c44040c38186407a3e8cdc91eca364a3e5cca91eca32623dccacf17991e7e5518b388ef304a473594450d6d1d5e5cb97108eab045c88a474f96ca59f454a41e98dc217341ec81e90b611cf68d093ff066a302239dd10f069e525461b4723822e4bd238bc19b17c11c469b6882c84a311cc9f58573237213440638568807b00f471682510e222022386d1e924dd1b0e36782ec8ceb06440c6867183b205ba32bc4cb0371192e3868fea8c4f362c6b984291a25182659c8a95168a4e5c501433ba56a0e2c19d8b948b0f1b844ec418983122d422a5cdb51616328c4da8c3e8a4702ccaba4521856a324227ad19d0429119642784ae88c71a44122846e86af48548cd82308683176c30c43179abe36fc22f8de0842b42ec940401187d6004423241898cae323a09ec6830ba504d62288457098e0852066c4e91c4d0086010953f019904c618b8618808b01444c64021808a28e40104045819a008435593d7026a182429080212ea20334355813d0312118c1a081310d9e0d5c38b844d0089062635585232de64c84143854a827b03342c39136826b008406692990a4215e430480cd00421aac19e937d031204d409e813b09e9062601085210af218249be81888c130084ae780cd80425d4406693368b2b02bc03d45878d9a4c822a5c6cd24ed148e010833d008a0dec1ab8d028a430084ba8815689eb033c27a433f8aea0cfcbdd44f5ad6a1a4413984f4889b09cc13b8782854b0a946f041b7836e1de472443ada49246742f2435d8d9e21fa066c0cd2ea20082198c54b005d0c96b9a89768187030c52442ff85fe56bc97d83a086270fbc75c42ffadee031c0fa41899826062212fc5a7107d011619e837b23ea01120f5c0cf03d600ba12bd4b52c76159a06dc0db01950626499913682cf11342974045867a0ddc02292d923c60deca0e8296819b008419e80cd02ce1abc13d83310bb61a44b5a813b11de304a0b3c045004203340c4825704be0d74a9a833d02ce0c9409a803b05fe0c4c80a432582ce00ec89b859505ff127417f85dd064a14846f34325875a049cbad97b11379059e27a833d027644dc367832502ce05648db81ab018a0784b21878286bb0d74a9a4521996a2c846088a7c86bb0334285818904ae008419e804502ae11cc8a092cf0fb24a44342837b06f209dcb1d4189831254d219fd5af0741062601080cd25b204d409e86b5071a5ba40ab92d9027604f419e81eb0a4609ccb5a88fd0d0e44420a2c50b08e62b7497a413792b21912066c021007604dc35e881d0f9a055ca9a85dd031205142bb833f04be4b6408b80cd117d062619e8c8b08e60d7412b87d90d161a148a092cf25220624b2143d189a246e21ccc4d321d90cfe0ab87cd0fbe0e646c28dbd1a220cfa1ccc7df0f9a19542bd8b6516de0cfe9548f6508ba0ff4b9142c7a2fe129a09bc021067a011409b86af04f635b4a84833103ca176c34893b7249a25644754137808a008401d86bd103a206c41387cd20fa1eac163953502ae12742ee8485067e148409b86cd073236f46d285971bcd0cfe231833d2eaa1c8c139867106261a2c09891b6858f008401d80450d7a209c3d5881d0f9a1e542c3833f2a6a055c24e85dd026e1b341cc8d85164236945bb8de72632583c8ef81b1058e4bb21ccc1570caa049c5b28b6b2c1e51f40f6873d07cd0cfe01085870076011435e8463067a055c2428cad0ae658a4a9a849d0bba11cc1cc83d106ba095c4268517067d161e022975d2eaa144413b963b259515ee1d6865503362dba290c81d0fbe0e646e68dbd164259fc6d24189acf606221e8c81d0f9a045c46a84fd0a4236121ccc8270f5620943fa881d0f9a0f442bd83ad0caa54cc92f85bd07922d945b58587073251f439d45df8caa2d122eeccb50caa2d4228ac5a30a2a41d22c0c9ed093a15ee1d6820107a106ce0d98c031521145615181932f21144ea9283aa8967192c2598205163113de329865516ad12ce522864b15c5127e2078938893b2d6432a8cfa892b0e741cf8c08891715f432d8a0888f701540269748887f18bc700429b859a2e020bac623053503d607a89f08127024c0ba8e08886f1b8c934441f900a37fa200cc41086e10fc71a43f7809601ea1f2cdcd07a319545b9416791360e340b343a18f3a08742e9438d8bc60c4a1b2c85f21610d86b00921a86bf1a1436242a5996e0a945bc433f88e64b3c0d2962f13dd0c9627a8534863f28b4a494021808a00841da83910f3d0c4e28a80ce860f385c21c8f6085ab1b7436142b98192533a155c5132a1d096eac18dd8849f1a3c2ef421581de13da0f5d769119906ce6598cf9072e313a0b3d1b901921e0a08dd1c308a9039e05a80b70ce501be0378ca481631a8436b97d1106901be60a83a3180231aa035cd831aea4b346be403390ea) (ReplayFast.packedGroup 6 0xca46d78589255653341ca954490c3082c5f8880723aa20743c08b9f128521361058b28900f082cac94779813610444ce473bad3221844c1420b8042082a336c4730a16497420788072282078c336420b909a117c3bc85790e76082c8ea881d0f2a1e0434a8865071e21bc1a68333221e091c2f6811710260ca417282a328fe32a428192dd194121be5558be117ce26d45d14865a3aa207432a845f0af21e0434a8b3916de0d34199910f0bda045c40992dd0a062daa426c7790e76082c22f85df0af2475440d907d103a1f7c62188f91576312cb4c85832902196c51193d10e662b6c61e967f18111de639d820b23aa20943fa881d0fbe1f343ca87810ef221341c78809069a443c123832905ca308c5fe480995562f845e6880917cd1cee22f91d5103641f440e87950d2a1ad4239873b0a16201c8a085970afa064c2ed86d922a60e5432d864718de4a441519073081e18bc19d8fa518111cee3bc845f23aa20743e6878110ca1a2c2038ba317fa1cea432d1d5103a1e548a08193238e2b345d194fb19311de655d8b950ef230da426d1d5103a1e0432a874f1671202642b937b03624bda105c45f0aee3a341054597a7d64b3c32d95f6880f475440e879510f251fc32d84068417117c105865523aa20743c0881b0d2a2d1459c874f10122d4222fc02108bd139e2018f6488bf066432981a1048e473c61843e980a6491c09f42b1866a2e3a0d0c0210342117c1f482b10076066459084e70d321ae440e87810fbe274c65a90cb022e3734b3f92f51aa1139e0d08da4856306841f482b1196a117c6b3803b0342139c5908bed1b4e0cd434c91a10d72045c40e92f51be21e543ef8dc109fa1a2c0cd855907161174151864885631a541f4803b0d72117c15881a109ce165c4268775033121360d08cb48b2f206c83e881d0f2a2aa45838acb2a5a165c70881932f362c3a1f4c02109ce0ac422f81a11bce06845b18c5503320fa46d2884d1a22562c6de484da5ea262c08b877f29b51dd640e88270f021e543d58cfc88bf008422f44f7907252a222fc2b109ce06640d084f708be379c01d81a111ad117e0d0845f1b9a3154a5f8cb489ef139c46181170342066427b803b1bce527c65a44f79186045c0d08e0518a9139e0d089d288bf068459042b1829633ec0d0c02111d61954326884d09ee194c273803b029647543ba881d104a209c3c087950fea1eac22f82b1034215c44328cfd19b921966338c89190e080497b41a18076475441387ab103a1f7c3ca878110ca068467e949f19aa334c08b967f25ba3342432c03b03421c8ca4f41a18076475440e87450d2a319c6448201290a0c640d08a111909068600182ed011a4da40df812103410ac61588ba6909b213447548099012432a426c65309ee139c01d91d5104e1eac40e87950f02052c42691d5103a1e0440d8695174e319ca4f8809a396045c2f689c32ce513de01084f685632ef41588b9a89ef359c3298d6b0c6213da3dec12906a617d4a7244f789ce00ec8ea88270f5620743ca87810caa194c0a58775109a333c5d394a518cd117e32a84f708be2cc23bad1d5104e1eac40e878115aa2b0c55091df2c1e52848e580dd23491d5e2ed88648d47176c4d444ef854635c2273c0210ca6139c3518bc089cf194c01088950d361ae440e88270f021e543d588eb0296213466e445f99fa2d32198c33117c9023e047845f1d250cc65398b15272e31220a5c4e709de379c27783310042052c46b81988b371ef43ba44ef89de00ec329859b0d47271c618459b80422f02277c8eb23aa20743ca86950b360cc40a5865302ae2bdc1c7832905ca0fa4151965d256a494427789770326066c1ca89311aa20f8428593690b59166e010888486630cc4273c61b06bb055c1c7832929d109fe13d827e86630cc446a8ac8866300840cc427f80f25aba136d2952542114a0ccc88517d5052e2cd819906ba00ec49286e10d6a055c1c7832925661d5c4e083e3072a0ebc1d88897117e139c0a586a304fe5eec2be940904da2fb213fc35d033200ec492886f118221fa0a5c14b04fe21d44374199928e20220a5c5750dc21ac43a686db10064b74205813f0052008c08183310332167c0a5480986ba24944048884912f18ac755480992ee194ca898d488eaf0ca43ab88e9052d1d5e94a947a8e5708644048fa3154e01c40a3426d964a2a041368cb886bb00844a3859b06ba2fac53e8d85156e31521aec72b0c4610844a5821906ba01e49708757112d252e395814308c217c475e472b8e56251e4b7815692872a14594939718b918263c086550c111cae2cd872a917f210c4a7472baba6008435c881d0f021f343958a7d16422fac9cb8c548e572214230873a89df22fc475435d8042086403c91fb172e063c0a39711003200541ae81e708a61a0c19397a513250d7610c8079031e47ec37085cb09de17341ae84e71d621cac1939274927314c419b852f280e04fa0d2c01703491a9629c86a4919b1784466405d8a1a017247dc02111f524d63708a6a9267326c4a1460d80421832184c699061124760109240834b02e40d2405b809a016a48dc287141920c634f8830922315c44a392f491fb075c44048eb8ca635aa46bd1d5103641f440e87df0f2a1e046b38dcd07d2432c08b92f51aa23444b4c92b512964b2246ac65315ee)))) (q (q (ReplayFast.packedGroup 6 0x2dc236865704852506728844d26860a5a494c00d21e205a244bd74b1935218635784f704f615e402e871708de00bc395887e870b21841d880c7252e0ca449481ed03b2590c8dc845d1bae0e146d848618762031c2bc80210d5e09ecbdf8c712bc6059443086c1082a3e7c0268897070e12ba49dcb75140a07ec54b4925924a20dc3fa8dd7151237dc6d895391655249637e89251bed1d061d880c7018a0084339893b06520f8449481d92e72590c321874108fa5d2c29a493b818e0314448c673048611f4016889088ef1b3c23b49259b561b6223bc6cb08ee0f8247ed73b11f911de1ee90c510c5044e1a1811287f711dc20583fa91f3256430c44b9804212e2474c66b127506e605b846d09ca06e2473c68b089a235246bc5db0c11235635588c18d161a3c3b347d382161f4c40348bf8c5a26120f1c50b03c64b3c8a0868d021644d41bc48978c5609ec357801700e6104cb0d829d0d1e547243fd24f083614ca395c34502061f9a38bc017066e1a3cb0d461180421caa08dc07900421abc13d8717107609fc3158a69065a0c9c308956728ca262408d48799a322edc6a08d3115d521d6b0f95f490df039c93848078ae2201a308c5db0c2121966eb8d771a7d1cbe120820e8227095408942c78af20b1c0bd41e3a59e4facb939141116e078c397483b8c562712403c50b0b591f9e13d95088fa306c48f347cb80a6098a308c6af04f618ac4ac86108f6311b4121474faa12040cb0d44eb86865de2180c4eb08a5096612c83910bde0c023a3c09b0fd11cf612a82988e2f1abc13d8a572b42046413f462380e2188a37cc2131251104620884528daf5aec32486672c391b0613d86af07b25efcaf197188cf3342418d466d8a1632b431288e71281188e04d8139082a0162304c40d08e20fea127c46f005e053c2068471049d17be2bc88cd081a11c416c84ac8b470ee4b9c457b86520e3c4e086e10aee13a495983e30b921e741d7859f11a6205485845218196167c4cc949b0d1e1f9a28ac0890d8113de014834304e6586a24cc83b05c9025688880952e5d019e010840f22225cbcba48d1700cd122e025841c88bf178c290444984c608d492143d187a2190a210c471005d101e73f93791c590da63868e7e867738c43868e8284f3144437c41cf846a0a5a0e5c1cb04f23bb20e5c1cb039e3c3a184c0e101b238aa118c4490a5d082e0cd937a834b0edc24594088203008408041958c023eba093c57909322c7a080c19504161a6c08086230842049c31a845f06120cec2ed8369034a101c1cb823122b625e2203ccc3195254bc51a87b10bce17c46508503247d06962ed93eb2e4e196c151840720ea06943cb930121e659f46c944078cf2330a1b4cc751a0e25f41d18cef27d65c9c32d82a328910cee0938309032a082c080861d0c6a117c5da8cbb067614542398797075643ccb3e8d8a841704041058b9486130654080820b024e2cb45668ae1046318744b141a58a2a06949f5420b8c46108430d812708be2aec5d08c1f18c230241ce85bf14461ec461e830925562e34625840f2b69065622f81270202186c5ca869b155618d410595d117622e8c0ca8bf517c20e5c3cd97af0336562c41c857d17ae1b5c32d94ac841711ccae88bb1032a2fd494d81a58f36196c27b419597622e8c28a87170b4504060938635034a0b04105857b0d360ccca0086b9103a206c413879520fa1e2c3d585ef0202338466195bb295223cca1d90e701ba0bcc26281f11226463a080c69b0d72207440d878b28020d34124824d18ea341c3ca942f0f024e5c199869b0c620e8c203947f238e556c1b485d50462065440981010ed917be093869b0d72209c3d5881d0f2a0d3431a863101222b841e283c301ba2b3494190748af7082c2bd8abb181231843ba91d48af7049c60f420b824e18d422f94430d7220743ca8b95041617bc5d185a30e2e2aaa105c63517662e6452e820b080e064cbc741a5824e18d422f81a50d72207441387810f2a1eac2bd86550c1250045ac866d152a59f46708b4f10ca2d52336c5150bb918265a48a8f167e33f459e457b824e069435c881d0f2a18d422f8b950c12082c5d1857b0b4518263ca849d0bdf14545d1455fa1da12ac254c09b08391116a54848b2875082e2228bb2834b1a5434d8806824f0084ae9845f0416188c0be8127084243640d2866d24ba169c39b86230842103c2f7901086771874ae88def18b2370c65d897d164d069622f820b0c4605f409389b908420cec0d286bb103a17bc2f887cd0fa21ee443587ca834b176c2b9877908e632b4157929b2e4e0ad401781a512b2213c556433b8c3a2a7a093c1270416117c311817d06761084336925d0b4e1cdc207972f035a17bc2ee857b1e890cee19d874716590cee894881d0caa1e0459c874f1689049e093845f0416188c2108bab0c124bc2105c0210415096e2748577081e5eec98387c50ba6157c8e284a88417082c5df820b10de0e3c43a845f0af225bc5fa95d318c2330c39e86b9069a045c40e82470bda1e543ef979325ba0ca427e825b05ca45041518193067521d643a820b1b26574c59681290e7921d61058bf490df082c0934861827e493a426c6551671201e32a8b4884171934010880708be082c8ea881d0f022fc44268861191a59f488781171b1e15e434a8dd525ba) (ReplayFast.packedGroup 6 0x3b541b8803509ee21cc8c68270815300144c8806b053e186c01f83b101fe052440380a881ff186c97a80a881b31a1c46040a9872a06ac49285a70e6e3ceca048aee80d700fc0028433077e484c035814300db38b47f580d901fe595c054870300d901ae03581d703aa00fc002921306de0dac13983b1075e26441df8149100e045415087cb071e08c416c830900763dac7188f3d02ee269c74143098b4e1bf48368a888463299c17441158292201c1df8287046204541c7947b05ca013423786910c82034417ac84f24f90456844811484635e1418b86910296146c4278452822b18c4728868b022a4444b5641d78d964dd208ac2310b4e2e1c08a41d5807e01ac90983b1077e4bd4087c1ab134501ae01f836f06d609cc1d8800513220f4c1e6806b03ae49a4bb9810f03a9075e9448807077e42243e5821f01e60bd40eb97850d210bd628d845283af169c3189269022b0c240d086fc80d700fc1b7836b04e60ec41d7800513220efc862973b043e2054079806b08b2043e143947a80d7422403582a113121152035d213050e4bd491e8851035611bc08a89330902068437e8422807f0f641f0803f18e20dd408581d90b5a0af201fc00500d600fc8018feb1e1a07440a180ff9e1a38b41b196571daa461c07c936a807f001403596432e7209dc1f083d9132203fc08780c703ae077447e86730a625d2c1f182a1007e0b64728963f12a607068168f112bfa434c29e8c9e807f01ac063899107b20f8413b9739058223f4298974b0ce607740e0838f2c8609cc17487c9057e11f41378485081e00ec80990071fde38c48168e83007e036417a84c10f6d0f8e1ec8287070b016ca3d426f870a3792087c00501fe0e3c13b83d9021e07567018458821f0a1ca3d90c5102903fe03596432e7209dc13983e107b226441df89630a62471407f80c703ae077447e86732e961134844963f08461bf4b7f814a81ff0f641f0806b2e7209cc4b182a104ee431440a821f01e62e1c4c8828701a306843ea406b87c20f64219810b02fe07640b4810f0b5a169c068902720063fac7168f391daa075452f872901b20bd403f8035024a480453084bd096e01aa068c3e107b207640b4810f02fe14c2027c363200e3f5476c91f11e79001607f83b10c6e09ec0278005065a0a5403d801702d259d4a784005809e03fc06886e1000a0ebc1f186cf11ba174a027c63701a21b84002931104f603fc1d886af225a013c19688f92a69013e37093110d5e13dc13d8297048e098ca1a801700a605a40d393ef0c7227c44f189f310d62782002c63704f603fc06883bf04360f3c00293b52dae430c03d8017250e1c42002c0ff07620ebc068821b01960f3c31b86af09ee09ec2fc83bf052e013c160826f2a12437cb2b8e2d1fd600147d0426f87621b84085817f02d2043c7dd8df11e723b5413784bb0735013e0278263002e014c943936d04dd0c6e0d0819681ff0344370912d06c64acc33c83d907ba0c9c36785d30b9a1c243e181e72f7e0dd4a9497350c5e34b48448f6b1c623cf418d90071e223f5406b80ff0f4119e606882130c6e1abc13d97bf2bc605a231bd12d0b0915b6014801704c50c6e2588673098640c2182c75902d10b261b98928856f18bc69690071fde571c150902d204638c417a80d92112013c0ea84b71faa18dc040915c838b07140e18f0d02163ce2137cfa1075e0efc1b183cf1fd60bcc13787610eee09c49da96d7105909c67d08feb05e638b414b80d906360b049a194352c41034689683bf06c615b49da8e7f060a0ebc1d896ab1ece03442c285f90d5e09ec27b8fa104e20b041948feb05e619e2138c3bf06c60adc7e882710ec21ddc9058feb051e0a547c39029059200ec49d4305860a16122b6d12d0ada1612360c03b076d15b61b186af04f613dc18283af07621b047e890ef0e6a0afc1948767001a0d04347872d0e0a18fc63c88e50ada1f62360c305076209ec7d08e2d077e0d8c90a876122e61ddc37f86c11ece019476a872b0026052409f80a7009a097a360c7b5043e03947f5920b1cfd0c1613d8fa10d5e13dc2fc83bf06c6400cbdf86c11a02042c19483050ec63ce49198fd0822b04540a7455d8b4e19ac2ae858b205d1f6e03d93610fb5108e7178fed01b2108a184cfed061223a24d1c5a727de297c7178f691e76481c76b4423884623a67f68fd323fa3e2218bc5a711d10a965918cb71b7e0c5c152819b1e5d197e1c783cf0cbd23a637e88e88cbf197c51d4997a602283c285801921761cba4c6c573298d168e4c692f685770aec2d1498da232215a4c1c11905cd250e358894292fb13342e7425b89d215dcbdd825b0f3a06e42d84979ac2228a46f846698cd213ea4bbd6c3019504f62ba813c8f07113454e878292d715cc2398f02809f013c9d8420b82524b1c10548e7a11209dc35586c50d964a6427b8e5111ce590c49c83370a62040c0f5496384c62624a8e47f7964a2fb40948d888e9f1abc3a747c1866a1a7c0cd85030f8259fc32d87e10fca1fdc3cd85d51eb106fe87a81be92b34d948f345bbab9e02f405d80b90116021c91886cb245a16ea1f7ce4907de0b3476348f98bb623e24a7ca97024228124a5c19b28d9251e4a38351048e0bb4172808d054606fc95b9250928f1dfc3c391ad0e9249440df82a31391250e1a2964a8caf)) (q (ReplayFast.packedGroup 6 0x111468642d9860a34a416f8d2f06920b6468988792212332410082c526550b661828d291a820c1c612912d26423324365820105b231f2183c3051a5235041838cc92a22080408b8e5925ea160c69043079a5e1b7c1e38653071e49a46864305860a33241838b9f07cd0c1e57583051992009c5db95cf184a0ccc16f8a49272e1dfc3c5910b22123462182c6dd060a4c84612430595d60c145248d412a5e0b22182c6dd2ad619f463e86dd1a5e3504182857d0b26172452c8a1d1a4215a426384dd2b565bdc4ce8676860b2bac6a0943b107209c416442df87ce35041828c25073e0b7a182cc7d1a820e748968cc885fb1a841b395e9223d0bd66a0839d0b7e2baa16fc3951956332216cd57f0412045c96e8d18841308248e642c980422eda162c7cd0f021ef215dc12103f65982117c39d0c3a08bca508655076e502437b80dd03920bf4a7b42a78a7a3c6a152c0150b2909c63d587890f3633f2137cbbb23963202127c6b923aa093a12fcccb1a46350c5dc8aed18fe066ca35424f8d2e34da11ac3a3106108c607294f883c734d46a1865d1a75075617993588397151c2a485112191070666281fb183a33d2022c057008905e671785511c2505de37e810101ff03fc38c8da682cf08d40108262825719fc277889c8217000c1c382ec820b207440d87df20fa1cea07fc71905bd030e36e89648153005c2484065abca524a01ac0b524d9007e3178d2d1c623b647b581791511004e00f86af00d200ec0098fa100ca036400282212ee200d4395974b028610b443081a0803f007c0344065a0520d8c9da8295052639fc7f58f8705e6164201aced51ece00ec1b18e2d146200d403286ff0e021c9439c91730e42203c90a8f0d02163ce407d9207036247dca50812a80db0bb40ab406980d254fc476806d0e56029a036d53f00d901a600980690b0a004c0a186ab0d8a1b2c38b974b027e214c509406980d201b64768ed525ea29e2034c6ab11aa1b14365853100d9016614a829305d900e62bc8156803f1ad42c24013815209ec2c296f300260014145828d09e2088400f974b2a424d1452480392e96548497f8142807313c49a285a70b1638bc7b49011204241b47f681ad01ae00e403484b506da3cec37f900500fe31a200fc22109e228c4061401384f61614b79827b0b0a1aac13b8273000a0a34145828700b2050cba58579003e03fc055962f00260414026885307720de2082c01304420b0417682e7095a12fc0a4880b2e7216b4082826920da162c11083070da622d2082ca5f1c5e3a04406882881ff0014139827b051a0a2c1438059003e050c2bc84af009a2a9200fc143044216143558415151604fc07f81e3003d01660368287051a09cc2bc81050e8e0162082c273082a11bc92740a984f61614b7980a9028627d476a40a9820a02a20a5c6730c890416002815704e611bc285841504f61a2c145828d04ee25042ae934501560b2415d401f8b4e0d8c20a824f01ee040c08297350396297c7178fed1f12007c787413d8d9a1b1208ac4cb0ce502a6054815681ff0d1487b40cd9fca21f41c08e54815315e4139827b0c5e1aac002889701521794348833710a502a613d82210c5e1aac146827706c6078c473924f249a52d4909917b04bd016602c87e8807f00ec814401d9d9a3b4c0708ec1075e0efc1b1871f1c9201ac14c803f268608a4764801d054e0b12035c2f306c60a4c2c88ebc800b001407f403f9d9a3b4c0708e530f8e1dec1918321058243bc7644005807e1b84002857500d602a406c8337027e00a40818375075e0ec409e83cf022a059c0668298822b0a5c066c96f0f9502a600280a900e60a34142809506b902fe7f78f8b23fa3f52054c03f000a09dc2ba86e101520ec4464813c815309ec13b827300d65d2c37092b30f9602a414584570826103c09f814b0206041484484590d06084cb9a8a99132203343a089fb054902a603586e1256609ec13b86f90026422405f406b8aea37c43e286870a1e104c27b8b5a807f00fc0a1806d007f001401f807700e6264403595a104f6214c3a78177022901ae002803f00ee26440bb811500d60a2468e97d706e901ae0358005007e264403b817701b2059c08a88f107620e540a488070b4e249401d8737205901ae002803f132201dc0bb811500e609cc13b828d050a11bc035836b06de1a4403b83b1019626440bb978501520e3c17294e90c820bd2054c657063501ae1ec817f00e609cc2378285051a264403b81772e965cec86296ab2e82159c1c2827704e6264484496430f0619cc054806a82ef15e40878329051e0c6a08ac073129209cc06c8530821f43840eb403f800a00fc357827b107618ac27b8329053a098c00b89b12c3500fe01f80ff828601b62308ed4807f03fc01f8327065a0ca4002899101b201b408783b122f60fa40688579081e1192087c37500261f4c081899100d604fc0299111029501b61948991077e01b41d883cb079e0454182810f100e15c40d3802912c50456298857901a101b64c883750fa604540ec806b00da0a4429885790295045623b853081ff00fc194800513220a2c14190291f0e00ecadc8de4817f590c05f40a98076120c0e0406d8b4e01ac01d8f6b1c6240b476c817914bd01ae18b826f0e8100fe0028433007e01ac05481431c5a3fac1d783bf00da) (q (ReplayFast.packedGroup 6 0x20743ef87cd17ea09f45e6827907fa149c3dc8511228206944b58111072a4b4c230427984fa16cc13c8808820b2fac080803b0ca61af45e0838707fa510441287f504fa2f342ed8bf5020a09e45f041058a0204121c3c27d17d6040401d86bd103a1f343298bc10f72510428885db0b2e2fd213ecbeb110a51041c383b100ba09f21c3c3af17ce2fac08088592baa2f5c1c38be10076105435b881d0fbe0f2c04d884c879705ec1e3c45d20de164c5fa427d97d604041d78be710b22f5c13e8bef078e10a45db43c78af213a4b97845300f20c1a13ec8d117d6040442983af17ce2164aea838717c2176c3a9827d0d5e2f5c01d86b717ea4f6c40d43b197d6040401d83af17ce234442c95d50d6e206c83e838717c22f5c207840d082a338c2ed87530d5e09f41a08bf50cb6550a1d7cbeb02020e1c5f0803b15561af440e88250fbe1fd41cd8bd717ea4da4bcb8a1687372aacb3f8ba2870f0514a204385809a53121c0c12915710df6016801b04c50dc6b678bf286df0e74360436d83b65aaa1b5c39f27950d9e2bb81a086b337b4599835886bb3e8430085fe86b3494c803432d88b6169a193c63f21150c862a684828637135c09143178a9a16aa189c68926810c2624d809e860f050c09f81090a5d0b7e3d782de860b008409f42f58042050a16fc7071a290b668b883da85a300eca0442cd8056501c113847c859343947618bd683830704ba640118106004215bce4d02450aaea388bf284db15e43f442678b1a1dc2130c0e70b8e28ea0dfc121272e07ec0df424b892e16ac26e9249082e501c9ca92f4848728540808a7883d72ccc0808c0482d319ac18a90731ca1055634b860329cd036e1f7831281ab0064b4740c18076040205fcc5f014b040462a406b8a9a169a027c86301b5007e01788532b910076010804f075e0ec403580a5000a50dc00e832d22da218c2cf801f0972050c23080a30d06172a00ec02100d6029400284b9028650dc02783b1075e1b8400e8113071e4c444e0801f08c2028c2e2857b0a4209b4a28401f8d6202fa00ec02100d6029400286b1009e0ec400f80bf0dc2013c1d783b100d6029401080050972007c06080cb096250dc0a185b308c2028c219868301aa422400e829681ab167ca4d8e508183032c2cf802102861ac4a1b80bf08c2028c3419229115215dc4cc83f32e2902fe13d88f8803f008403580a5000a12e40a1804f07620ebc37089c104361b3c2e980b70d6250dc01088550d0603bc05f81a1052e09ec00f40bfa1c602fc92196a5123902fe00b801b034e4d6c4488e2711890296035804f00420054011813f017e4e6402783af014902fe042808722da18e4445406b809e0ebc5cf806b014b02f4045808924c2090a035c219173e013c1d883af0dc201ac05f81d7048603042e784d10ff601d4930867326860292060c2430996032c03a80e7118a029205fc06b173e013c1d883af017e21a412140bf809e0ec4431806b04322e7c1d7824309a2172a035c2190dc201ac0eb85d3009e0ec45cf83af10aa055a035c219009e0ec41d7832d10c622c426685ca809f1b8454d92b3009e01ac060821913261b3c19380bf02aa057443180d5048622c44be40d590d213442e740bf8042021c0128089002a021404589b90c92098c9a5828b2bfa58d444c406b804200140448023011602e40b496430c91013e358804f2e72151a027c26104261b8495980d5017e013c01084b902861ac4a1b8a9b00d60f6c193886311a611b426784fb03d6068453c94731d7a2fdc5c2824b1bd107ae14182d126963942051c62f04cd01ae948935b04c2084c37080d5017e013c54d86cf055609dc638806b21262662035c16301aa098410986e115364acc25c80bf009e1b3c1ea82ab04ee0df41a1929126b650dc2e482b701465a240358450814707ac039841080d700840a19689014622a422981a114f23924760806b1d990ade37092b30d6219a413b80d51536571ca1b862e8557234c45885c884cf34b476c42618dc24acc06a80bf009e2a6c1ee83d90d9e0c9c0aa81651162032c266893482ab0dd4b2197bf089903560b082192a52063a05fc021004a1b84959801504c6008ca1b84b9108a04fc4528ebd03421d6a027c04f26d21842027c6b10dc24acc027868f0d1a2462027c0210972050c37092b325161ac4a1b8a9b0c620efc9748377035e059413d82772112032c2cf804f07b20f84121865712ee0454bbe82b70c5e34b406a933d017d013e13b827b286e0084145828902aa34b476c95fd0736013a12ccf8d1fe20b34742412395d60b241338d2f024634fc0808d410076475440e82c51a2619545ae869512a219dc63e83352cb62924089851882470aac52482d91992048c5db82f518f9048e57582d91992048c1338d2f12a20c1c612867707ce0cf41c8826104b20d6216cc267024615e4a6383e68247099c1558a491a820c146948d1315d607ec09185a31a420b644c683e685b32bac68982ab14920c1469482df1a5e332416c8bb7223a0b143d242d999920aac52483051a522bac0fd8d131a82048c2d18d2104ce34bc1838c250cee0f9c645941e85572bac1828d2905be34bc6a0895105b22edc0138cc904020c1c612833d0cee0f9c98b86ed1a3217841554307860a34a41008d2f1a825f2c47985830f4619dc3298d2120fa) (ReplayFast.packedGroup 6 0x229a0bac307013605ea0a9c38f0006048c0ba815302ff18bcbdf849082eb00ec0ba4153a086419c78d853d1379029e1c7927f2bbe027c021848d000617e48dc97371a5a048c21489bd2085027e1c7927f2bbe12440bf81ad03ea010c23980a7013e022c1c7927f091a054c0d182a082a70e3caef96072c86054a0fad0c301d63e7c03d41a38d9a0e3c93f848d0346000c3679669112e577c110825d10a60de40ec88da8347010c1c7927f091a000c34286b302a6044c0d182d71ca106b636686cf2cd224e20d1c68905320a841b990c301d6221c499417f814e027c045838f091a142cb0e868b071e010c93f82211ca20ad423784150f8a430c700812282a70b4c4f240a7813e022c1c7804324fe123411085db2bbe029c405817f01e220f416e88871102054c343850f11ea1b5c30a88fb051217ac0f584150801054e0a9829d11fe430cb77417f8086027c053880b071e176c045822102fe09d40a9850b0a1a143c23786d70136260a0bfc2992dae0a7a0a9c60b0c1a041c6f840a78086176c1c782210c8a183c16b82d30d0e0a8486180eb00f6012cb77409f871e49fc053809f02a618bc13d95df0921054e021863f02a60b4c14b41538d9e03ac3ed828d0d0e0d0431740a7813e029c9da829505cd029e053809f01160e3c0a982e70d9a039436783a10441054e1c7927f091a581c415828b06ea39342f540a7813e022c366838f24fe123411086cf0b8603cc719888d0b5607d48fc82e7260e076c14584270921027e045838f00861b3493f848d04421b3cb34800305ae5b5c12a825d08de211c04f8e330b560c1a04fc287048e186c7268d190bd6577caf1934b06ea1abc322817f0cb60b3423981528087027c366838f04421b3c0218df10a1a143c05383a1015e0462053c38f04421b3436785c303ea02e408c4043814e027c366838f091a0884367800302fe095c2e181f503b6120436686cf2cd25d2c24181ad0d9a1b3cb348053027e0c1ca03838f03ea0b5c001871b03460b5499080428347068c14383750921068e2428053027e03dc0d1861304f6124212bc6cd0d9e59a404f838f091a029cba58483241a08848588d66814f027c12386cd071e49fc11086cf2cd2000c0f68bdd1c664bd4b6b811702fe029c0be913b0181029e36686cf17ba142c1c78257014d078e2e08122814f000c1c780a72b9e0b5402140a7871e1244726837504f6078c6f6409f8d9a0e3c93f848d04421b3cb348477013e212c440859d107a205417392f5057e00a4053409f813e1b341c7848d04421b3c23e85c301e607d40ec81db090212dc240838f06ea12441c782d50006010a25cc61f0245068e69695fd034512de1c7891b0efa1244249c27b0b0912460f590028903335c6b3447d871e1b341108003067d027e1c7822108fa039404f447d8d9a0e3c93f848d102a0774110809b08fa1d94bdd447d8d9a1b3cb348306813f027c95087c488ef221c47080f128b10fc68938955241e2104a6f83f080cf103c033411d80420f3a033c7c500ce047223ad0cb195d0d561aa802106e204845d28b2a88cb18f4337445b9962316222cc5091e01115602b891c888b30b43298c488863472c657442d968204045a344238052008c28c80a888235b2c31741a39e9a416c83381a30f7e59221ffc333212e443a1fdd295009a050c04a93b480d31ad494c806887df1f44abd4307860e14da17fc6dd0a260bfa1f3c473065a4b3a1f1d2dd07bb1b2c9184205840a08221edc493221d0f5634d956284df1b7413743d38a1a0fea0dcc577037100ae285802a879f03045f943cb8cce45921e3c66b09bd0e362ed838c805700ac23a43b1824254c21d7c50111421492095c39d02550e6e01d91d48733066c88092ec870f5f4c65743858a12235c3ab42c984f61bea13cd10f17d90476207925d09d24c1c08e97630a1645ec8e28d1e84df1b7c0d9425f9bee0e746824125940a2cec0928b66829b2d4c5468ca3146e0534605425b933a142c11383852281093e1ff909c811f26e4459888f139e259c04789a083c7078c6a18ccb2e1e31fa0ffc69d2795054e12f824f103a206c3c0907d04de2b5caa18153198e0dbc63d41d180ba21220d4c6ad123e30620d2ca7915a10476980825a820b158c0d440c1823a04145d88beb01822f5c13e8bcd20f620743e694e3178220943fa8aab05920ff40d28be728820e6448341a597d603045eb827d179a41ec40e87cd28fa048c55582c907fa0474a718bc109d243b4a20411d97d603045eb827d179a41ec40e87cd29c62f043ef8be10f72139c1fe812307362f9c2bb84e9078e129a082cbeb01822f5c13e8bcd20f620743e6810517ce4c640808363104a1fd440d87d70d3213fc4678aab268e04745fa858908624aac972853f0606130c0e881fe820b2fac0608bd704fa2f3483d881d0f9a0414a3e8bb6820b03045eb827d179a2fac83d881d0f9a538c5e08bab142e228c55540c197d604145f380c104f2048c0d28bef29ce2fac0828be7018209e4091827d179a20743298bc10aee2fd427488270f561f7c3e6838717c21ee428083fd094e11742a9857d0b964b8c0f68bb12c1e2e8a1c3d2f3287d09e613e8bcd08061af440e87cd0ca619343dc8969178106965f5943f0d460402060c0c117d50416082944117d657443298bc102022fbca7388250fea))))) (q (q (q (ReplayFast.packedGroup 6 0x28446190150bc2178c2f986b100061424973924f25ba1b2c1bf816301b64e2c0d0802f08260884278932100da5cdc69680d281b7227c4dc938f052240a204bc8192029014635885092d3640542f0800300a22a9c04b4051954e014204bc329271e0462028c0a10d62000c284938b029e0ca4a3d809700a2043c29a40d390ca3dda050d015154e0e34284805500a61e44068808f87ba49e2036c4b301e9016e010800f828614b441f400b80b60084005800f1cc60422007c021014e002c02d804b001e03ac03d972f0486016c76a400fa11e003c13a800b00b60a2401080a703ae5c140a6806c80170a1400781a10512008402d800b051a09d4a7480a1014e034c06d806d25ea053404588ef011d036e1f0836d03ad034e142800f04ea0a34005805b0512008405389c101b6043c06940db85120a1406d89b90eb63e2a06dc14d01a7090c0d28ecd05363af2066c6ad15f5003e0058289050a41cc172805b00420a1400781a1014e0424731840f0b09003e146907300b60a240108285014e0efc00780cd2e5e034c7668ec91d7a0b0c5c040d386aa04947c58fef05863f52066d3b51a5a0334051400f851a41cc02d828900420a1405383bf0142003c1aa80cd9cd23a0c7f78fd5267e281459d82f10242205a007c0db1701002e02d8021014e0efc36796fb071e422406681e90502053400580730486028a005c315016a0a34144828500f61c7c0d18243001e002c7248ecd1d923b6c75e819f01a60aa43b541e9819a0a341c7908900b60a240108285014e0efc00c82290406068e38f81a31c92036c7668ec91db2034c3b4863102fa2e020d1c71f048602540d083551cd2253c59d40cd84ea03320a6c53700962522084c0a700d90336367805b0042029c066853700d90336b7d86cf00b60084053804b129201b61218ed480b70a2402d83d900420a14036838f01aa0fec8778e6703d101b61448021050a01b41fd82ec80db099414282890042016c1ec839500da0fecb13406d822e029c0368b4716762e1435083fe80db029c080842d16f62cdc4dd912880b7011c010805b021204fa02dc28d05120084861805b22d20a14053806d071e0f3406a81a303424a248448207271a05340668b80840f42240d08281062a2e040d08ded1cd217ec12c406d808e0a14931828505120084861805b222201b20fad5b30d4a36d20f4c0a7170204045bb41dd8a6e011c18341b98ac20cdca628530835b142c90741a38286011c04a417f8ca631520bac4590285029e0ba80a70dbe48c40108bd6814f1b7c91886c5014e05fc0d181ad02ea1b2431681231ae6369420185d706661a4c1d786551b32194c5b5898d1a9d05d60ba817e835b1b7c45586c9246244b4316845b0245068e0d186df0d8a1a1c918930725fe0af20d1c1a302fe1b7c36492310c5a048c2148da4834744b40d185df0dbe068c896817f0bae0ff405386c90c3606b412385f70ffe1e241a88c08835b06b4a6384a528f506b619486df26220e3c364862d0d8a1a1c455912d082e492469e90c301d614c43ae82ec83470ccc0bf85d707fa029c36f86c90c361b143498685115648c48968655069e1e143bf87fd0bee091c379862d03460e3c19494c7199a51ecbca875c8347055ca9a8b6b04a2140c5b7418f8846501a0bfc8ab1bde1b7c91888ab0d8a1a4c0bf818f1ba636a45be858926222774959418f8caa37720bfc17f0aea063c74681a2831f06b42ba86df0d8a1a1c98386c9246208644aa818f0c5a219c1258295075607a20d1c6df034622ac918912d037207b40ee8da318a22c743988a7a83bb19545b48b4315261cc426c41b98dbe1b14343817f1be24c1c02a81ad0aea1b2445585d326625cd4541417f9156362c0d180a70dbe22ac918912d037243646d48c5914e2081c0bf8a8283732f2c1c7858718b20f6c6e1417f82fe1b7c918912d04320d84362868511561b2486c857704a206e414a81e8835b1b7c36286871be248c4896846b24b2079c0bf41a3804222ac5f7417f84321b7c3649231225a173436781d7052a3672053c17f0dbe1b14344811725ae22ac5f7817f11565afc455817f1b1605fc4558b2702fe22ac6f781170dbe1b14343817f115637c497a80a71ba6370c4da8cba82ff1b7c91881751d2234640bf86c5022e1b243438d731be2493c2788e4d05264a54a3d815682ff1b7c3628689022e4b5c0ba817f0dbe48c45eb417f82ea1b7c91896bc82eb1b7c364862d02a710a409140a7a25a054c05381291575029e053912d186d029e36f86c50d0e045c89692f5249e37c40a980a72462111461e8abb1862310c3278c5d0f8230220a9d12d0dbe1b14344811725ae2e52053d12d18c1027e1c08b9280870e3c110848d013e054c053804324fe1b343679669000605d402a813f071e0eac19f96f902fe0d7c321417f822a18f435395e682eb0e3c36680030d9e59a40ba82fe82a71b343679669071e088404f815303ba1e7448885ab12b64c1a0a9c38f0d9a088436780030086406c079833f028a144a053c09f071e1b341108df10d161f1497a804324fe000c19f85ab0c8654fc08a409f80860e3c246927f013e5be405382d705b6088485880d0814f029c1c786cd24fe577c04f8043091a088436796690006170c719915f11b6225c05c81d902ea10540bf84910346054c6f641a38bb6) (ReplayFast.packedGroup 6 0x20608489ab13aa1b7444480f5013201fc03e8081018624ac4cd80a10d9e0e4400188c7121625fc1ce92ed0d3e16fc3cc838910ba1d242be95cf257228741da896d12f23cd2050c0f513aa10bc05040c393aa1b7444481090106020406180d10206194c4c380030da215d44b8850107322432081c099020503464ea8099020601fc041855b0fc620dc2c9850301020e64a1d95cf11bd030e4ea809900fe020c0688921085e000c06189270f321f8c2ad40d193aa026403f8081021a1f943f1879b106e4bb4087810b0b26562cae7943b01a1043e4ea842f1209043603f80832552156c0868003131d04364ea86dd0da210bc2ba89568217000c48441099112026407a89d500fe020c03e8109134a24f495882010e8606ec87e85010a06155c4bd89950afa523a084c07f01060424958874321fa4b2407a899e8213026449b40f593b6026407a89368207194c49740f580fe020407a888925621d0c8d692ed122503d64ea809900fe01f407a8871125a1b742b79669120222eca1787990e924ae4081892281eb03d448941038e4606f207ac07f01024bb43cc874913aa03d408188cf04a626aa081c9d500fe01f444489ab257225d4ae792f5047e23da061c9d501322404490892d285e030c45d40f58dba26aa06dc5752ce21f146f887650b5617342b0881081af3ffc7b183c11fcd0346471839d11bd0286329895c8133029c4ea408f802a123a02dc47517cd014ea90847315b90116044808b017602f4b7c403580a225cc461874d0046142402285d1092e00d42348714806b0114045805100ba25cc461874d0056000c28480530d5a176c2f980352bce2fe41a34053804600ac3178d2d076a07ac803404580a2230c0158053010a026402d859f0b42032c022876f0d0a1c4c0108174808b00ac01180511186014c02d85a100ba02141da85eb0b3e02643a684a10aea18d459983c7008a0fe4b3687b2808b1ab440188c30a12579c45e893f0089016e028874d0942230c284871480a700ac02888030e9a008c00185090aea12ac84a854300b650a4029863480b715d402888030e9a008c01585090a8650a4029937700a2008c015850903a20ed459983c70d5a42ec06d4053871a4ddc32482b503a1014601587d50202023a022c02b00061424356951f068e08dc4f44035a176117a011c02b24ba00d4022841300a230640d48029004604343d48d6680a3014401580530202016a029c02100a200d492e802b1bca0684123819900a6473c0bf409da3e60bb2047cc050339016e92e87d480a7435c6178a4f280204845794051806a00ac28486a92afa1b2c57f404580424b9c01a804500a604fc081805b005649e4365957d0e9a0884028880124ba023c2518c7320e60c94110844f076a0d6408089ed180a3d7a047c8a90089016e3a6803500a249e401581d713660f82028c32925ce00d4022828f00a61d3492e8221004204fc0818324808b49e4365957d24ba034201ac2fb008a4bfc92e8051005a00d2028c04524f2016c9c287cf008a4b9c001927900b64e1438983d30d961d3492e860500a1016e03c80450e9a497493c86cb246200ac229852314de0ecc3ea8101180a400a028c04524f21b2c91892e7026614244b0874d2f92497401580032716083c38982b3056a1f3c1a395992ae241cc09a841100f20a5c19585231161011628497c924ba00ac20582fb008a01442ba85710a5a00d402d854928c628b485f405b82b64ddc01740358bc600d2022c051008a0bec92e802b0d964c440ed865f05660ef2022c04500a30bec20585092f92497496e8133071a0144507802f01120282028c2fb0816497400182b50e6619240508479132e1ab413040458d964aca01ac2b5014100ae01a801b811e4da400d804500a200ac358850900b6405485d821509ea53b43a6822100425e1444b8535044e0274147933d276a0a4c55a8285016a02dc0778c73035e121c232863906ba2bd204ec5390c5e08846968f6b1c62407406b901280b7023c01393690036014401586b10a12405427a9785003600ac00185090a6a4fd4365805a811f006c12e8051013a008c047409d813a15e40289369129a4df418288c280b74c44194823105b1006e9b4801b006b00ac17d401b80360b2402d88c3008a00d42bc8221034201b427888651ee900d6284805b0a61006e022862f0036142402d924e8037000c028805b118600ac35885090246405407a8109003600d4b1b820e8213014401586b1202a0eb4028901500561ac400185090886025c00d80f481af035c215405b80b60dfa047c509154e342a02dc05b011d036e1208632811f011401592ff011e036c2bc8c44811f058c1824045a6d2011496e8509066e0084553813e808b023c028802b0d62000c28486cb0af214b480a919d01ea1894ac4804510fd03d62f2821500321cba06dc1a129dd02760158d6680a30cf442c8343068a00ac6b3850924ba15e49be81d08057008402883450056027418640d38116108204ec02b00aa014c0268803013a49742bc817b095e11b4085409d80560154047802b00a60342015c02b04ba0272050c6450e16192204ec02b0a123e7c0d083e30fa9025e9da814100f500ae028868d2dd201441a1809d00a20d0c1a2802f11861a3401580970d62142442f86430a8e05948de40978a122662028c09700a2)) (q (ReplayFast.packedGroup 6 0x6c404f869b02021aec40e87811b0a59f4590409f804e040404f81b0815b009c08081b102fa02b404fcc35013e525a056c123020206c40be81bd182e1a5408780890b0608e435d914d105e135426d881d104a0e9c1d487cd0fbe1fd4056873f044a36120dec17d004e03740ce81b10aee21b42be810103de1fdc04f914d0bb905f60d881bd0dc20864b38912702fa483c0f8811703dd07c689381e7274105f60ce81bd04321b84b38857901ba06c435a874d0db64b742d5811709e6215405f940102fa0abc69641ef8d6a07ba0dec19d0af206c435a81bd25ba045c0f7ce05017d06f606e81b102021fb404480a51c0a1aec1f2881d104a1f7c3fa8b2107de36920cec15701bb009c06e81a1048e04040ce40dd804e06c406e83290d6a04041c780bf239e381460b9129048e207417287810f2a0a8ca3f81bc821f04046248b1528ea35fa06ec10103de37342bc84850362048c06e81f1021e02220f8c0dd0d6a040405f91291036262c65a410fa25220943fa881b20fa20743ef87810d2a0b0408086b50b064bdc11c96990db2037c26a8303038e2c8405f910f021e045c1f7865925ba516a0f7c6e1071e06c4080812312de1b442c3857706ce022412381ef0d2a07c4580914f15e507c6370838f0da20d9c123896f03620404a758d8483df2c946c4824f1ac106c6080802717d50346153902c81870cd408540a1873e1dfc3c0907d0f4a50ec64183c4811302840688dc70186573c04483b5188632a41cb90028207100c09140d19952040c068810102c620743c091cb066a19340448dc919de042e41387ab103a1e54b0791df2e3635c2068c02117c22c440858163104e02246768ca704e23722061cdb900422f84654808919de2c441008dc9041255fc6cc8117025235e49f98d50814333bc044c0a11b7207bc00e954903e2029c6e380c321b206841238dc90d2a07bc01d896f0111030e6dc80a1814218c40618dbc814303442d9873703de029c6e3803b1b92454c168830301420b040b188250fea20743ca869500422f846548b11066a527caee83a52a36533490181b101be15541c540a1804202845b780d103de029c6e38163104a1fd440e87951b9200ec32a8ca7161e365c19a949f2bba4b940d882cb071502860508b3481a303445b786551b7903460f881ef005603420f8c0a70332371a068c0a71b8e034458841ef814e371c085c1011b79040e0108be081630d8c08080b119f503760808de681630d8c0808de706c618d4318869b073e040c05886b9076e502495d8827098a07243d583c305ee03740858664816300841b181010161040e2fc839f0d361ad4010810306d656ec3d3881f0f1e47542fe955b06e1040e010839f0d3607bc0918621076e502495d86630cc2072406e86b5079e040c167834c83df00841cf836302021a6c35a8b21079e54bc0f786b92576207440d81ed0f021e2c0f941ef86660e7c34d81f70bfa198c330955b0cf61e340fe81f10f0207ba0fbc62102460e7c9a78833106a20e43c0878f0f560f140f681f9004207ce35a83cf14fa443c1ea80790ea907bea9d81028163301435a83cf196a0ac405886b519f60f3c5158cb482171fac08540b198aa33ec31a81f3016207fc1e185fd03dd02c634a861b063207dc1788203016219ec17e84c501ba072408142038c3609942fe8299048e52620fbd25129461e5c123878f2aba0a620f9c6950c6237742ed81f321f618c415186450cb6526463680b083e71a549e58a410f264f34262822d0ee107be3d3878f2ab5027e04f8c3483d303c411141d78042001203ec69502c6206c83e881d0f0200ec8e58e1129420dbc03e824904cd07160b1881d0f0203048e585dc837b216c0f741bb9afe139c6dc4165848e05920ccc021018104be0cc91cb025d06a60d082470f0206648e58cb4834b040435a80c1017e2c8463b8a7c8347218c0f38378833f0684123819d8332473c0bfc17f185d05960b2879e82eb1f746d4817503ed065605c80bd0b5d06262188be6807b3e1c7d0822b007905ee0fd819b12b105d62fd819482cb472c0c4416380761af20add0bb08aa1f2c299407d80fa08ba0a7c07d274d052e03e971c828301f4377413580fa1ba2092c07d0dc902b603e80ac821f01f43d6410d80fa465a085c07d0e39042603e86ea820701f48c740f581ce19ac08a84cb09ba1dba06dc56f12bd0346a7d8d78818719346e240898d7220743c091cb158e022464a40a18caa2f7a044c12906a65d4c8d3400b871e0ca41ec938f0112011c061807f0016008c8ab807a8017022419483d926220e3c9c780c300fe011c050846f0dc21b2c16083bf0a5e002c8478fa11fd60bcc03e8f67038a407c06e915d122e12c4b94902681870bd4044c0891da9028612a829904762f1a044c38f06524c449c786cb014e02248148355029a09d439e407f804201fa044c02108c1018e18780891086018a04cc1ab018a031c0a5408383e6163c2dc4081848e068203ec07d010226dc080839b13b502064898021103a1e54a1780c100f901fe015800480fb01fc03e88ac80ff19544db407d81ea275403f808300fa042404089a5112626bc04c897b25521f943a592b9037a236408b839106260d6a04cc9d5021202044d786dd112603d44d2807f010601f491889950a0615640dd87e503da1d2c0de811701b5) (q (ReplayFast.packedGroup 6 0x1f40cc80110202025400b80c3022615e40b1881d0f02432c08b8948813700440808163103a1e040cc90cb2396030c015881b013617b40878b08813704842f6810f14c902560cc83490022225c08080c30226058c40e8781005e105404a90cb022e398a04ac0cb00fb28d40cc810102c6209c3d5881d0e8a00ec2428c75159a04840fc975b012a185a008c14f02e2032c08080c300fa044c0088ce50186040401d8163103a206c83e81990022034c6568045010a1ad404f83fd133a026c28b87570b09034e3ca80891932364c19a86952c625284708812b0a9e0e0a04fc0110c6206640808163103a00ec6fe8c99066a042c6c9401189a6021409181990202058c41187bb103a1f343c0803b090a030c160840309ce37f42238089049a09243868473013e004419c811f069d027e80584a11cf501f60808199010a048c31880cb013e058c40e87cd01860b042bb85730112139c64c8d93037601f4672409f819606641a48085024604040b1881d0f9a1e543c080c301fa02242738ce51932432c08b80d327a2233432d82a306de027a069c101029e05c40618045010a058c41387ab0076121416086b5024a11b406984af083a01c419d862f04f60a5c49f815502ba061a069c1130246026c97c80d310a605643f386e6824b12ac25484a681fb32b4239855e8197030c0228101019601fc0a740cb81860e3c19482e5056651ec0808c530d6a01141df8631010a00ec49880cb096211b41e5862f1f1640747f7810100761ad4042862f090a030c16085f520261d9481180e107d60c8c2cd8466810b06640808163103a1f343c08031010a045c86580fd0112215c64c40fd818604040b1881d0332021408b8617048e04941c7938b029a03f403c8188824b0214061812502f6011407ec77908e603f428b8adc824b04040b1881d0f02021408b8199011200c430b90cb0f9a17d42928c98810b053408080c302ee021404d817d024a15cc23980fd0a2e068c7814125820205340bb8085018605f40ce82470136044cb2c827f0346034c067802f07a2102409287370bea40420d1c079146506760808163103a066430b8781239600c41a48bfc82fb19340be418986520e3c24c417d806206640808163103a1f343c08b290f7a363a0bdc1990202058c326946128be2efc3ba8cbe82ef053403c814d02e210cc24280c30582101a0aac1ed06320f5c1e48ce4829b0554018814c82ab00c40cc834908c1053e0cc834908c205360cc810102c620743c090cb19320506a4b8198824b13a42bb8471042d03f615a976681f71a1412840c38c9a19540618b830d2a22bc35a8021079e04040b1881d0f2a1e0440d803b077e2dfc00e8b7316a253cc8e580410ca609245b080fb04ca422413b827b089a2df42ea868d0d0a0554b39865b0cc603f41f686470f62049408484730ee61db4044831d055a160ca448fc51fa60e540d140fb80820d8c7d08357256a49440c980fb072a050463885d9228259cc2838088827f1594044412791020222061c655093a030c080410f8d3211fa061c163004219340e285dd109a030c5c14095812a0f2206ecc53034100ce019812281b700c40ab40c199e60e1c6e840a983360222052c129104102561e0820c80ef14ac7034073a68a114c0914067882e015c054836480c7070c0a7405b9a36174a018c03122221a1c9eb404d8c5a115a018c03124ba019c031810117124c0402d80210112103c2bc81770d7620743c087df0099018e92e806700b62a24980808919822cac6eb817b1b61016e039803100ce018c080840f2e5e04e402d82c708ba15e429784fd022e4c04044925d02ee154c3f090f329b501ce031972f02760302031d33700b715e42079651024e5cbc08b813b0062016ca6080a51c0a0f3a02dc06724ba00c4980840f2e5e04ec2bc852f0d1613f408b82b50e66192432d845d02ee022402d81f50aa61f8c41b86d51bed016e0448101014a154c3f087e321e620dc9f68278809b0cc487484d3094e11742a9906f0d022f54583965b14c500c620785792ca200c4026807925fe5cbc099852f00ba01dc28c94d10d0e1a2c347827322f6114c1bb811909c6018c122404d8042103c2bc804d002e0c1a026c0212e5e15e42078031027e013424f94df095900c60188163104a1fd440e8781007615e420796510042497403984d309d2037412d8005012a022408980db0042103c2bc805b0312045c12387e9029a026c42840dba1d628fc2de4095806201cc27484d302c620943fa8579081e5944010925d000a16042de83e480e701cc2078579004203741834073881e01cc229405f97b2048458540318af2103c29b802101b6037492e8579081e594400292990a3a1214219809503ba00c4026847b00da08847b08e5f1c2e0b7c02f40dd8af2103cb2880792e5e1c4c09c85190a5e01dc139811318e2508c8bd82c7093e11b491780630c89036e94c94c080ef103c03b8300815b13c49a28122813f2f3c58294b71939014e2b98088804f040401380b118a9009e01381a5033a02b404f850b01ba036c89392f50b3a017497f805307e10376056809f0a1606742b9810101ba043c0be8b7b0ca2378c1f380c90cad05f6056809f021e1fb406e80a50d76206c4c585dc821f0404056809f0a1606742b980dd03624b746788117081a38140298abc813f) (ReplayFast.packedGroup 6 0x2bc030857f00c505560c9808882471094091414f886a048a0a6c43b0245052e21c8122828b10f409141418882048a09bc54d0b6102262b38088826315ac044412f88e60222096c5a5011104ae2cc8088825315c404441258ade022208fc511011101de1f9807682271aac52b410fa21216ea085c57903a104264fe85fb054d00ce22880328203204c01fc335066600fa07fc64d003d00160028de481fb00142a5405f800a017a07dc005151103de00281f481bb001412f406d800a01b2069c0050555032e00295b88187001443240c1800a1f5205ec005266d02ee00281cc81730014a2b40b1800a065a057c0052a5502a60028db0814700146d0409f800a341204cc005163102560028b2a811f00145c04087800a375a042c005189902060028df680c700146da4061800a376a02dc005198100fe0028c0a807b00145fb403b800a2cba013c0051b21004e86c8012803f00146f9401b800a0aec5444013800a53ba004d4c1000b002404c808f000a058c0048021012a02042ee400980420024009801b02c606a440e401b800a004c058809e802702640188027003600ec009801f0d6a40a414380d9249e437c3a78584803f0264009825500121464043884b1106243c0548f38802702642bc801f2e0a009c01d8485001200f401f80130a3240a47c38229052a192a01fc09900620ada009c0990af2007cb828063007e009c018801b004201ec07585d3002500f602d803d1cfd016e02d8099004e018c02e8579003e5c14429803f0042146473f8e2d04e649a416d93bd048a493c68e967480b702642bc801f2e0a00fc013803100c249a402d82e1007a0be428c405b883e048a01ec0210132018c2bc8307003e00fc0138031000a016c2e883ab0109007e04c8031004e00240518063003e423c3b2848505821ad473f84930079028e0318099004e00c400f876507fa134c0b188230f7600ec0918485058205c41b48446803f026402e80310246009c2bc80212ca21e4429b83070d0e143c00f81811875018e04c8031024615e40108623082a077461d403f8132009c01f827b2e06028c20a840d10a600c400d806301b21d3c927406380c60264013803f04f65c0c0518415081a214c0188579058205c428c818f07f2542414b86250cda06bc0ef80770369018e04c8027007e09ec35785f92e06028c20a840d10a61b3406e80310af201ec1bb818f07f204c4a848fa10cda53c40d7927503060a5479c84b11ece3e1c0318fea81471b34b8180dd0132009c0518113015e026401881230af21ad429b85192cda10fa057c099004e028c08997030062006c13d87910a320362051c099004e00fc13d86af2e0615e4002879125fe14dc345868f188a118c30c94ff0622449201fc09900621ad43178099007e009a049c50b0111001600280af011254d4002809302c620743c080a3028a0262057c005017200140498163103a00843ca8099001209f405782cb0bba52dc59040b980122dda057c005012600840e240a3804205940d04093800a0264047c02702ad001604c8005004e0024010819e800b0e3c1948163103a1e5400280a3048e066404782e509320a8ca2e8805072a4944049408f822606640518247000a058c40e87950f0202640d080310c46023c04940a382c620743c080990042024c8e5827c800b0264015803b0042002400282470146243c46595dd137d028e03f8098800b0ca401085150009027e004817e813302640048d84813730ec0914099828206640948009164102160048163104a1fd44f68085005603fc2dc80c0810b00244f68085011102560048de68127002465a4085980e4bdc06040838bb65ba405a80c5056604da013c031004d020600486b516420f3c3ba8cfa80fb5a740444009820200840b1881d0f020024040812e8013020c3268009033204040b1881d018601f401582c51b1d01f6326807d001236ba03ec07d01070024a30407d8202058c40e87cd010a048ca3e800903321e043268d8f00fa045c041407d80120664326810102c620743c0807d0107432c65f407d820200ec0cc809302c6207403e822707fa37f42f68249049a002432687812dba1a6441287f5103641f441380c306961bcc2828cbf04e202541c785871baa4aac04192e524b614ec08480df02950256004945e812700245df407d833204040b1881d0f02206c044807d2396024c2f6810e8127024c0048101018600ac2a240938202058c40e80890f9a021409184e7001205ca03ec00919bd0046a2e84eb10e9002600480c304ba04040898085024600ec0b1881d0332091c6fe840307fa185c08b87812396326448a826c8013032c0cc80110202030c0428163103a1e543c0803b0d6a044c03e8623011e00240998915005e033c23786088013188c0b881130af214741b18c9b012622e4017846f0fd203dc0ac80090eae0ff43178dfd15623c44126824928a63dac0518485025a203c7418727093604d41f5901c812715e4b74937d0d1637c2047d0cb022e024cb74884b0d16023a049cc9b005e214c23781590012023c3ab819301f61c3ca36408f993615e47cf8df126fa1d5c01781590012064c0d592b503c20a8cb21809880fb032c0cc83490202030c008802b010a00ec35a807d015e02e405d80bd11de212c152808f043a288431780890126026c51a407d8196)))) (q (q (ReplayFast.packedGroup 6 0xd200dc081010e02f400780bf00420f3c00d832900b60e8c00180050c9a007c04a80d3136a251c029811f025e01f409681ed03f604c40a480fb2522518a00dc09f012a034ca88400f800a193400f801d004e02f402d90d9010e00841e780952cd61e1c3a4803f01f6006c1d88053023e003a01fc09500b6009c04090b9041607b4029811f025e04c40c982ee803b008404f8027000a0f3c04a82c50f4a00741e281ed017213a42e5805b0256066c0524035823e025401380dd0dc6029409581548047016c054802700420f3c0698876803b037402d4011ade618a4b7982870226015c35580110d161a341c684f480235bcc14381130022007402b80210d56059c22a84491c465b64638401d80225ba4b79828702261aac12a811911364f4424480f50955004602b95cf006a44b4008951710a615e49be4011806a5bcc14381130686226c355868f08aa004409e82e88023103401095cf00220afcb0f80b5018a032427c85af00465c44b4282230c72007457080d7028a05e201ad6f3050e573c355869106ee0dec03b80a703ca5a840c8402b8002075a011c0530955003e0c9812f0261000601580bd01ee00ac01f89b9000a003c284857927e61e4402e8001006a02c428c8255076a07ac3af4001805600840018023007e34b435689b9001e0ca400486d10be6176c0008bc7020e0ad41a3403f8056008c0288049000a00fc9f9864d21be007c2f98584807f012401f8057005601440328023001e13c4061841b20460334317403f8056008c03285090f2200fa028c10100a2012408082550652000c9c7851901ed0196080802b001a00d2024c0cb002600ac01083cf00ca134c011800f018615e403680fb012a02fc043808100924e5c046878709561fd40049797025d01b6015802300ca030c269857902025c14001800519e201b496e40cb805602f4028c02b00a2000c01a843680db03fc56f40658042407c01580050046142407b857900ca33c419b818f092e1934088801f09ca01141c68adf0c9246e4356824080cb048480f80230056003c0f583b500ca00d4065406580ca01b47af411199e215e496e802b000a008c9be8adf0202000c07fc11101fd048607b85090f22407c07b84a1005651ec05e40cb800a07ac1da80cb1f0904469c582b50e260bac24d8648820300ac05e40f78056030206dd5210a5d02c6110806d1ecd012605f8087037e025201fc4f10186407a015c3e30d52003c22c94372a7e00ac00181330a12008c35480a7001e00fc2bc8cf10a8e4df40af8181021609541208c5305d60b9411e83090eca4cb40a486a90a12150498d86f4807f003c35492310d9649e409c80230042240a015c1390a12008c01086a9001e48c4a9f86cb02b649e4015803f0836548c2a383f503020a5c0b486432a6900fe015850900421aa4918815b0d9650dc099802326fa151c0858181047a0a5a015c6a92a7e1424053813302725bc443781570216090420240238046036a007c021001e1b2c918800f0af200aa007d2dd24f24da4007402b805602c201ec05b118602a404a808101ba37c43fc8092807717344338136803b03dc80b400b865209ec4e28eab0016012412a96d72b4200bc4a181d6802700f4006c00d014e0252006c0a7001a0074009400d814e00841e7800d00761dfc01f403b814e00ec01083cf001a1b8401f8101024a431a080d1ad071e1e1c3a4805b12960f7c8a2405f812a016c0a880a8807f00fc1a7403d814e02f201dc0a7065202f2006c0a7001a0084069400d801a449c05380fb022e230c01085750a62024c01d9026801b045c01e80a7118615d402f80fb0202086c10985371be20fdc343868b001a595a080c117014e017c07d86e10201017e46189551be207c40d6403b80be164c01d41018aea14dc2e985cd211e5a1a01ec031014e030201dc03d024200ea07bd0210aa23cda05dc61b017642ac03140bb800a03dc03185f10176002405e84970bb6192486c82a30102016c08e94a3013d03de03189b902c6021c27880210af2103424b8415079e03dc2848009017a176c32483850be60ad41a3811100b6025456d801b026103de09d816309f213c420a8497081a021c03184d3172203dc45b815881ef2e440548021079e00144dc85030afe179c00485b70eae1fc407b81008277018c30d84cb0c2609ec063813b02ca48d484780fb016e087cb9a41658276423c07d80630992031cbde816d218a4fba09dc61b00c6132c309813b02e6112c0b2413b80c6186c265861313720154296813b0266059413a8b5a82e7018c26497bd018e0634aa0924f018105964dc84f104ea14620acc129027d018e03181631a59018e053815900c613c42bc80ab02ca0d8c30d817b02e62614b1797c30fba05da0bdc06302f605941cf94b882f733fc25c8cfa82ef36a425c8da482e7573415c84f880c705640b283630c36112c018852314de029c1dd8177130a05cc0b6957700c505de053861b06c6148c53783bb130a05ccb17816d2aee05dc0bd8cf51a0e33a4521858927c105ee1cf88ea82ef1f741348a6482cb5bb40b28c5482e7029c4c2921b03d213820b2d6ed02ca12e4018889482cb5bb462c415d812604a4298415982ba05640b1c0310181057669681598c364342057cd071b66330c63083970fb9018e53e8de719f631541cf826880c3) (q (ReplayFast.packedGroup 6 0x25c01a975704c608cc14f807901d60614298800f21420012012c0590d0a5cfc14c4019812e013a00bc14d208500460088a82802700dc801400f80da0062002d70700da005c009900e80070014043800300ad001605980b500c20094006800501de00b4001800f09160264014c037002f40fc0a7903480070014077901f011a00340718021000602cc016802900ea122c56c9763034e18e400b4025801a0014077802d091600ca006c00500420034015815c803305d48f6806f02123efa00bcb1706362bda006c019004a00a405b802d000a03bc005800d2492038c2558321019e000c05680b3000216a407680b5009a21fc34380570d9a027404580171ca1022e05380b3020a00140718003005208ec19380a518e205bc01b80750fba28bc72589ea809b0014010802b80ea0352006c00501de002c07180ed0a5e1a1c02b86cd2ec602740ab4005800a0064016802510a6021c13980a706ed0016016800300320034000800b0056106c0268073000a13c2015c0b300060034000921b005205bc0058021016a018405b802b01aa05749f785a9017e1f74532402b89da02b2006d70700e603a405980b500c200340108003005200640d3814700560242041c57f0b263762001c0f301d600b405b8083000201cc00c801703c6106c00580f101ca039c089808d011612acaf0809304e613dc0018296812703ac07880b7017a002c01680290032388c190815d01264a240444113805a005c07880e50052009404f8113130602d44eb80568227005c07580f1017b41cc0e7408381e603acb838072802f020c0079566802702f408180c08023005c00940038022000a057c017015d00de00b80368223005c8c5406980d2000a087c017063d042e1378002820f10bc0014101802e0e4a07fc985000503f600b886e81f722fc00140f7821e000a06ec0172de1036e00b832e81b3005c0d9406f802e01ba06bc0170741034e00b8a2c8123005c04840cdafaa000a065d7c70005030e00b927e8183005c60240bf802e286a05ec017173902e6b7980028163005c4de40ada496000a054d5cf0005029e00b924c814b537400140a3a86e000a04fd321000502669188002812f43440014095802e42d2047c6c90005023636e800281171afc00140878d56000a042c6a90005020e35380028103005c674407f802e339203ec01715c101de00b83b880db005c1da4065802e33ea030c0170775017e00b821c80bb005c67f405b802e307a02cc6c70005015e362800280ab005c67a4053ae8e36ca028c0170615013e00b8220809b002c04980db02b900fe01f800280934a64001403f8c5a443200fc0c7016e0324264801e807b005c5d8403b9a4a000a01cc021002900d6a9f8002802b005c2308014805706dc0a58df8804f18b40014023805215b40b5401f9162007200bc0a70005005601082210382181a009cdef19fe36a41028cba801b40d40a58e388017000c36586c9000618b4005800300721b2c3628687001a14b4990857900021b3ca038675252a0162007c6290005002e01c800b00061b2c4ad800c801715d42bc800b0526003a005c5790a52002c2ba86cf012e003e27882b6801b4c1c2978791001a000c36586c900e64a5414982950d85003600186cb0d9218b4278400b8006002c2098533008e0132005c3370aea006400a80170216003429980470015003619b85750032005400b810b09e2012c15b400b80aa02b2004c0090016000c1c88575014e010c92586dd0b9a06e4006803b001e1b1400181e70d565cd452a400d812604c41258790801700241c885750086001404989388013000c2ba9334800b000c36e924b2a9a00ea001c0c1001200140018001010200340544009823a00240018001010202a42c9800a8013000c00980230011004e00182e30af200840098093026204bc00440138afa0f3c005c0050006000401e811700bd0016009800300020014005801f01fa028a00fc08100b6002c002801f010a0e8c3fc8098803f02fc4da80948017000c0b18005006a000c00f800b0011007e00180010186021c02d8081015208d405f400b8796009a002c0350006000401f801f0186002c002809300c201ac13d804f01b1002e01f801f018600d4001800102520184035862b009e0142002c03f003e030c002803500060004015806100d61954047838f0c56013c194938f001500ae01a8625007e007c061800300020124045802a809300d4312803f003e030c0018001003a0654015cb1f03ad007e01f80350d5e000c00080490252024c029802b003a006c19696a709a2007cb1b863a8057000c01a80490d5e0004045802b04f629a452b81a72aaa049a015c02b0005014e0498625025200049af801d0bd2049a024c03f006a000c000806100d601242788053009f18ac027811a80a700fc02484f100060004030806b006a18ac028c1d7009f26e4816404980060004030806b204100fe001857900624df405e807f017a00d413d80030af200c49be86af14d2295c00483cb0106013c2f78118806b000c0b18584804f15e40008093025e0cb4011c12f003b024c0ac401b818a44ca007d6c70075000e0608021012a016c0018005004e040cb9883ce8007000c011400d80b6021c04f80b90411000e01083cf017a000c00780bf003615dc0069087013e016c04a80d30a3e) (ReplayFast.packedGroup 5 0xd40078f6701be0034269814d096a0024814829500960a4c1468feb1f0e001c7d0822b01ce01ec0b8818f002648f477d90032bde3f440e393de8027031c2688d5b02de409c8018f0d0a7a09aa006c00d0092003e0a7900e801b02e401a804900120a347d08087001a295c0388293052a0d8c26980051ece037c25a8feb1f0e001c17981d50cd61d846498045019e043473f81c90ba20f44813400d801a02a4024802100d20a94004400d800a00340c58001015200e2006c049154e0004010800d2ade2b64009400d800a3e8c275816101ee011c3f74005800a00340074013a01e0504716400f800a034c0518005001e009c01a8d5b0025003605480d2800b00140078027001a524c10880a3001e009c85190270032005c04a80cb031e026a00bc027006a3c340e9853d1b52048c00b4019801e009c85190270042430c04d818f04965c4480c801d0aa25a1479c40179e1a05c40c68ed505260a3407c96231f0e3e84393822b008204d2006c00502e2003c013901f0012060c0c2829505260a347f58ed501c23c3480f8035000e48f477d84b5200621ec3f98fd0800b0014051804e801305147164005809e002400b8035001e009c0548005011a076c3ce8577082e00a2002c035001e009c004801701520014061828100be205407880eb052e019c0394009802e00d400780270042002c02780c3011a0334054879d01ae04dc00680f101d60574004828107d20a5a00bc00f004e0084a49915f002e04040834017801e009ca4980f30152457c08381110086009c01a80370042050c2308ed0801f025c02780590d0e023c36580ff012e005c011803f01e60064007802509c6578409f849708ad0096537852326be22c409f40198062034c6a6400f81fe025c03580b9006a005c011803f08ae00645378523128a04540b78675001e50ac6104019817200d404b80ff00b2006400b8023007e115c18b806b01e61a1401084e3094246e43358025018a07640c6800f2d825c42012c035011e016434291b90cd61b34a41802505061f22012c0b9053e4ddc49f4023821e078a00bc097017201b407f803501d601e4011801700d6020c8209067018212e48f6401780b21a1c04786cb017203fc04b8035004a407c01b8016804b02acb1784f9098e04fa011c0ff017201bc04b806d002e043c80f40198046006402c86850d0e023c36580b9012e00d401080fd02d2039c3358299053e26041be856d00f201c40c2802f089214c400284cf09f1008e05c80ff012e00d401280db00a203c406e92112bc2003c01090a9004605ba012c0b901fe0084012856d0ce2008400c80590d0e023c36580b901fe))) (q (ReplayFast.packedGroup 4 0x400480a9013e1b2c003901f09e24df401080690156021c28c800304e60d0c27c8377019201da000c00901520004003901f0042002c0b08014801702140e590a10a9100260048007203e002c6dd800f20060e5c1cf8cc2801f002c003901f1b760024630800f200500360a98db28017002401a8021011a015c343800d1bde2fbc62c83330022002c29880a12261004601a800d18b200845f783331bba362c0818ae8801b023401a80a3001200840068cbd02a6189c6d28bd71b66194c6a78577014259f4584400d814632f4005808d00ae1a1c298811701460024010815317ae1bc46d9400980b600d402e80090002054c040400980ca00840084007801a001c07d8001004200246f38c611b262fd4199810315ca2cb2004c00701f6003400080210012016c0328011807a01fc199810315ca01f2004c00d092a0022007c39d18110026801800d00d9001e003803b00120154006800709a600fc01d80091bb2312c0108be714ea54bc58b4009801a134c004800f000a01b42da400f801a001c01d8d59200600260048007001a00ec03580b101b215fc8134009872a001c01380590d0e023c365800d09a600fc00480892c4a042c0588419015d00260038027011e00ec00684d3007e00d4004810b205240ac2fd80108013006c97e4007800a) (q (ReplayFast.packedGroup 3 0x164343808f0d96012401d80fb000e407c01a8021205200340018d7f0012002a006cd7300c614ba005c07f1b2630dc5e691131b0900262c48d928007000401380590d0e023c3658049007603ec003901f006214c4297852326be496405d80d0800300340058009015200d404f86cb000e407c278937d0042000403480ab2c5e409c31381530a32014c001801f09f10036003901f001202a405580012c5e00d404f86cb001e409c3a88103201e092c008800d1bdd00462c18589027e19343458daf01ea190a007c035000200240548dd302a6367a005c007203e002405480ab000258bc01a8da9001635fc20c8d8c8017) (ReplayFast.packedGroup 1 0x100760014001851d00710016001851d00020014010807903222e5cb888001004e5652001c001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34751 : (runProg 6 (evenMask 217) (s34751,get4 s34751 0) p34751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u35 := (R (R (R (R (R Z7750 u28 28) u44 44) u92 92) u99 99) u108 108)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s34751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R (R Z7736 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z774,Z4777,Z774,Z774⟩,⟨Z1724,(R Z5422 u93 93),Z1724,Z1724⟩,⟨(R u35 Z2632 35),Z6732,(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4098 u78 78) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R Z4893 u114 114) u127 127),Z969,Z969⟩,⟨Z1921,(R (R Z5531 u93 93) u127 127),Z1921,Z1921⟩,⟨(R u57 Z2947 57),(R (R Z6998 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4371 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R (R Z5015 u78 78) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5646 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R (R Z7217 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z574,Z4592,Z574,Z574⟩,⟨Z1461,(R (R Z5310 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2403,Z5772,Z2403,Z2403⟩,⟨Z3564,(R (R Z7518 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7760 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R Z807 u78 78),Z4808,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1764 u114 114),Z5441,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2674,(R (R Z6814 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z296,Z4216,Z296,Z296⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4941 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1963,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1963,Z1963⟩,⟨(R u57 Z3031 57),(R (R Z7043 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z452,Z4427,Z452,Z452⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R (R Z5044 u56 56) u78 78) u114 114) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5684 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨Z1562,(R Z5333 u93 93),Z1562,Z1562⟩,⟨Z2434,Z5800,Z2434,Z2434⟩,⟨Z3613,(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R (R Z7791 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4832 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5480 u127 127),Z1831,Z1831⟩,⟨Z2764,Z6861,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),Z4274,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R (R Z4966 u78 78) u93 93),Z1076,Z1076⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7097 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z488 u78 78),Z4474,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5216 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3447,Z7368,Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z4698 u56 56) u120 120),Z705,Z705⟩,⟨Z1614,(R (R Z5370 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2488,(R (R Z5827 u114 114) u127 127),Z2488,Z2488⟩,⟨Z3670,Z7631,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4030,(R (R Z7844 u44 44) u108 108),Z141⟩,⟨Z907,Z4869,Z907,Z907⟩,⟨Z1882,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1882,Z1882⟩,⟨Z2842,Z6937,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4318,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1116,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1116,Z1116⟩,⟨(R Z2055 u56 56),(R Z5607 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3306 126),(R (R Z7159 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z529,Z4534,Z529,Z529⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5265 u56 56) u120 120),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2334,(R (R Z5742 u114 114) u127 127),Z2334,Z2334⟩,⟨Z3501,(R (R Z7445 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4735 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u92 92),(R (R Z5394 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u121 Z2550 121),(R Z5858 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3737,(R (R Z7683 u44 44) u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R (R Z7740 u28 28) u92 92),(R u1 Z14 1)⟩,⟨Z779,(R Z4785 u93 93),Z779,Z779⟩,⟨Z1739,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1739,Z1739⟩,⟨Z2646,Z6746,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z4901 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1927 54),(R Z5535 u93 93),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R Z5652 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,(R (R Z7248 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z594 u108 108),Z4602,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5314,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,(R (R Z5778 u114 114) u127 127),Z2407,Z2407⟩,⟨Z3570,(R (R Z7528 u28 28) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),(R u65 Z31 65)⟩,⟨Z811,(R Z4813 u93 93),Z811,Z811⟩,⟨(R u35 Z1773 35),(R Z5453 u127 127),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u84 Z2701 84),(R (R Z6839 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4236,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1041,(R (R Z4946 u78 78) u114 114),Z1041,Z1041⟩,⟨(R Z1973 u118 118),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3047 121),Z7059,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,Z4438,Z459,Z459⟩,⟨(R u84 Z1219 84),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2167,(R (R Z5690 u56 56) u120 120),Z2167,Z2167⟩,⟨Z3425,(R (R Z7316 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4662 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1572,Z5342,Z1572,Z1572⟩,⟨Z2449,(R (R Z5808 u56 56) u120 120),Z2449,Z2449⟩,⟨Z3618,Z7597,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,Z7795,(R u65 Z64 65)⟩,⟨Z873,(R (R Z4846 u56 56) u120 120),Z873,Z873⟩,⟨Z1856,(R Z5488 u114 114),Z1856,Z1856⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6891 u28 28) u92 92),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4290 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R Z4972 u78 78) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R (R Z5595 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7108 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4490 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1288,(R Z5221 u127 127),Z1288,Z1288⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5714 u56 56) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3456,(R (R Z7388 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z4706 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5375,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3696,Z7641,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4058 u78 78),(R (R Z7850 u44 44) u108 108),(R (R Z164 u3 3) u20 20)⟩,⟨Z935,Z4876,Z935,Z935⟩,⟨Z1898,(R Z5511 u93 93),Z1898,Z1898⟩,⟨Z2864,Z6957,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),(R (R Z4996 u78 78) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2067,(R (R Z5622 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3319,(R (R Z7169 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z541,Z4554,Z541,Z541⟩,⟨(R Z1364 u28 28),Z5280,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z5750 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3517,(R (R Z7450 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z4740 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5402 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2564,(R (R Z5862 u114 114) u127 127),Z2564,Z2564⟩,⟨Z3754,(R (R Z7692 u28 28) u92 92),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3833,(R (R Z7745 u28 28) u92 92),(R (R u1 Z18 1) u3 3)⟩,⟨Z791,Z4791,Z791,Z791⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨Z2661,Z6764,Z2661,Z2661⟩⟩,⟨⟨Z268,(R (R Z4118 u78 78) u127 127),Z268,Z268⟩,⟨(R u84 Z1009 84),(R Z4927 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1937,(R Z5540 u93 93),Z1937,Z1937⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7022,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z5665,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R (R Z7255 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4614,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u126 Z1544 126),Z5320,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,(R (R Z5786 u56 56) u120 120),Z2412,Z2412⟩,⟨Z3579,(R (R Z7535 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7768 u28 28) u92 92),Z35⟩,⟨(R u1 Z823 1),(R (R Z4820 u93 93) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5461 u56 56) u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2719,(R (R Z6846 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1050,(R (R Z4952 u78 78) u93 93),Z1050,Z1050⟩,⟨Z1977,(R Z5570 u93 93),Z1977,Z1977⟩,⟨(R u121 Z3060 121),Z7073,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z469,Z4450,Z469,Z469⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5696 u114 114),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3433,(R (R Z7339 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z653,(R Z4672 u127 127),Z653,Z653⟩,⟨Z1585,(R (R Z5349 u56 56) u120 120),Z1585,Z1585⟩,⟨(R Z2453 u127 127),(R (R Z5814 u56 56) u120 120),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3642,Z7604,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R (R Z7812 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R (R Z4856 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5494 u114 114),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6905,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4304 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5599,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7128 u28 28) u92 92),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4504 u56 56) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,(R (R Z5729 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3471,(R (R Z7401 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z4720 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z5382,Z1641,Z1641⟩,⟨(R Z2505 u108 108),(R (R Z5842 u114 114) u127 127),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3712,(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4071 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z943 u3 3),(R Z4882 u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1903,(R Z5516 u93 93),Z1903,Z1903⟩,⟨(R (R Z2875 u120 120) u127 127),Z6987,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4346 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5002 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u120 120),(R Z5631 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3326,(R (R Z7184 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z546,(R Z4567 u114 114),Z546,Z546⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z5754,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,(R (R Z7464 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z761,(R Z4749 u78 78),Z761,Z761⟩,⟨(R u65 Z1692 65),(R (R Z5412 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2573 54),(R Z5868 u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3759,(R (R Z7696 u28 28) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R u65 Z22 65)⟩,⟨Z803,(R Z4798 u127 127),Z803,Z803⟩,⟨Z1760,(R Z5437 u114 114),Z1760,Z1760⟩,⟨(R Z2665 u99 99),(R (R Z6789 u44 44) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z289,(R Z4200 u93 93),Z289,Z289⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4937 u78 78),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1954,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7030,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z441,(R Z4415 u93 93),Z441,Z441⟩,⟨Z1182,(R Z5040 u78 78),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5677 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R (R Z7287 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨Z1555,(R Z5327 u93 93),Z1555,Z1555⟩,⟨Z2428,(R (R Z5793 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3595,(R (R Z7553 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z7774,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z4825 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1822 35),(R Z5472 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u54 Z2726 54),(R (R Z6852 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4262,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,(R (R Z4960 u78 78) u114 114),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7083,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4462,Z481,Z481⟩,⟨(R u57 Z1245 57),(R (R Z5205 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R (R Z5702 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3441,(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4684 u56 56) u114 114) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5361,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5820 u56 56) u120 120),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3651,Z7625,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,Z4014,Z7835,Z87⟩,⟨Z895,(R Z4862 u114 114),Z895,Z895⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5500 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R u54 Z2795 54) u56 56),Z6924,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z4982 u78 78),Z1108,Z1108⟩,⟨Z2045,Z5603,Z2045,Z2045⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7135 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4518,Z522,Z522⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5244 u56 56) u120 120),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5737 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z7420,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1653 u92 92),Z5388,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u57 Z2515 57),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R (R Z7656 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4084 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R Z4888 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,(R (R Z5520 u93 93) u127 127),Z1911,Z1911⟩,⟨(R u57 Z2940 57),(R (R Z6993 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4360 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5010 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u120 120),(R Z5637 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3337,Z7200,Z3337,Z3337⟩⟩,⟨⟨Z557,(R Z4586 u127 127),Z557,Z557⟩,⟨(R Z1390 u92 92),(R Z5301 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2391 126),(R (R Z5765 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R (R Z7485 u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z770,(R Z4770 u93 93),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5418 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3764,(R (R Z7723 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),(R u1 Z5 1)⟩,⟨Z775,(R (R Z4781 u56 56) u120 120),Z775,Z775⟩,⟨Z1726,(R Z5424 u93 93),Z1726,Z1726⟩,⟨Z2635,Z6733,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4100 u78 78) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4895 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1923,(R Z5532 u93 93),Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6999 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4374 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R (R Z5647 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨Z577,Z4596,Z577,Z577⟩,⟨Z1464,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1464,Z1464⟩,⟨Z2404,(R Z5773 u127 127),Z2404,Z2404⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R (R Z7761 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R Z808 u78 78),(R (R Z4810 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u35 Z1767 35),(R Z5442 u127 127),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2680,Z6830,Z2680,Z2680⟩⟩,⟨⟨(R Z297 u78 78),Z4220,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1023,(R Z4942 u78 78),Z1023,Z1023⟩,⟨Z1965,(R Z5557 u93 93),Z1965,Z1965⟩,⟨(R u57 Z3032 57),(R (R Z7049 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4431,Z453,Z453⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5045 u78 78) u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5685,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z4646 u127 127),Z625,Z625⟩,⟨Z1566,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1566,Z1566⟩,⟨Z2438,(R Z5802 u114 114),Z2438,Z2438⟩,⟨Z3614,(R (R Z7594 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u78 78),(R (R Z7792 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R (R Z4835 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5485 u56 56) u120 120),Z1834,Z1834⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6874 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4276,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z4968 u78 78) u93 93),Z1077,Z1077⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7098,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R Z489 u78 78),Z4478,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1276 121),Z5217,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5707 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3451,(R (R Z7373 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4699 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5371,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R (R Z5829 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3689,Z7632,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4038 u56 56) u120 120),(R (R Z7845 u44 44) u108 108),Z156⟩,⟨(R Z915 u114 114),(R Z4870 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1885,(R Z5508 u127 127),Z1885,Z1885⟩,⟨Z2843,Z6938,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4319,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z4989 u78 78),Z1119,Z1119⟩,⟨Z2057,(R Z5611 u114 114),Z2057,Z2057⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7163 u44 44) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4542 u56 56) u120 120),Z535,Z535⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨Z2339,Z5743,Z2339,Z2339⟩,⟨Z3503,(R (R Z7447 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u78 78) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u92 92),(R Z5396 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u121 Z2551 121),(R (R Z5859 u114 114) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3739,Z7687,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R (R Z7742 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z780,Z4786,Z780,Z780⟩,⟨Z1740,(R Z5429 u93 93),Z1740,Z1740⟩,⟨Z2652,(R (R Z6754 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1003 84),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1928,(R (R Z5536 u93 93) u114 114),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7007,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5027 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5658,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,(R (R Z7252 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4608,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5316,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,(R (R Z5780 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3572,(R (R Z7529 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4815 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5454,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u84 Z2702 84),(R (R Z6843 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z316 7),Z4240,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R (R Z4949 u56 56) u78 78) u120 120),Z1044,Z1044⟩,⟨(R Z1974 u118 118),(R Z5564 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),Z7060,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z461,Z4439,Z461,Z461⟩,⟨(R u84 Z1220 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2171,(R Z5692 u127 127),Z2171,Z2171⟩,⟨Z3427,(R (R Z7328 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4663 u56 56) u120 120),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1574,Z5344,Z1574,Z1574⟩,⟨(R Z2450 u127 127),Z5809,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3619,(R (R Z7601 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,Z7796,(R u65 Z65 65)⟩,⟨Z882,Z4847,Z882,Z882⟩,⟨Z1857,(R (R Z5491 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2771 u125 125),Z6892,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4292 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1083 54),(R (R (R Z4973 u78 78) u93 93) u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2013 71),Z5596,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3202 126),(R (R Z7114 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,Z4494,Z493,Z493⟩,⟨Z1296,(R Z5222 u93 93),Z1296,Z1296⟩,⟨(R Z2241 u99 99),Z5715,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3458,(R (R Z7392 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4711 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R Z5376 u114 114),Z1634,Z1634⟩,⟨(R Z2502 u108 108),(R Z5837 u127 127),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3707,(R (R Z7643 u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4060 u78 78),(R (R Z7851 u44 44) u108 108),(R (R Z165 u3 3) u20 20)⟩,⟨(R (R Z938 u3 3) u20 20),Z4879,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1899,(R Z5512 u93 93),Z1899,Z1899⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6972 u28 28) u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4334,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2069,(R Z5624 u127 127),Z2069,Z2069⟩,⟨Z3321,Z7173,Z3321,Z3321⟩⟩,⟨⟨Z543,Z4556,Z543,Z543⟩,⟨Z1378,(R (R Z5282 u56 56) u120 120),Z1378,Z1378⟩,⟨(R Z2346 u125 125),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3519,(R (R Z7451 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z754,(R Z4742 u78 78),Z754,Z754⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5405 u56 56) u114 114) u120 120),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u54 Z2566 54),(R (R Z5863 u56 56) u120 120),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3756,(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R (R Z7746 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z794,Z4792,Z794,Z794⟩,⟨Z1753,Z5433,Z1753,Z1753⟩,⟨(R Z2662 u99 99),(R (R Z6769 u28 28) u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z269,(R (R Z4119 u78 78) u127 127),Z269,Z269⟩,⟨(R u84 Z1012 84),(R Z4932 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u54 Z1940 54),(R (R Z5541 u93 93) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3018,Z7025,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R Z5035 u78 78) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R (R Z5669 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R (R Z7261 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4618 u127 127),Z599,Z599⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5321 u114 114),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2413,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2413,Z2413⟩,⟨Z3589,Z7536,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,Z7771,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4822 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5463 u127 127),Z1818,Z1818⟩,⟨(R u54 Z2720 54),(R (R Z6847 u28 28) u92 92),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,(R Z4953 u78 78),Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),Z7074,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z470,Z4454,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5699 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3434,(R (R Z7349 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z654,(R Z4674 u114 114),Z654,Z654⟩,⟨(R Z1600 u93 93),(R Z5351 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2454,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2454,Z2454⟩,⟨Z3644,(R (R Z7608 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R (R Z7813 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z890 u20 20),Z4857,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5495 u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6906,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1104,(R Z4979 u78 78),Z1104,Z1104⟩,⟨Z2030,Z5600,Z2030,Z2030⟩,⟨Z3231,(R (R Z7132 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R Z517 u3 3),Z4506,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5233 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5731 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R (R Z7407 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4722 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,Z5383,Z1642,Z1642⟩,⟨(R Z2506 u108 108),(R (R Z5844 u56 56) u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3713,(R (R Z7649 u28 28) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4078 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R Z4883 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1905,(R Z5517 u93 93),Z1905,Z1905⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6988 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4348 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R (R Z5006 u78 78) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,(R Z5632 u114 114),Z2078,Z2078⟩,⟨Z3327,(R (R Z7192 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z547,(R (R Z4578 u56 56) u120 120),Z547,Z547⟩,⟨Z1387,(R (R Z5295 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R (R Z5758 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R (R Z7475 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z762,(R (R Z4750 u78 78) u127 127),Z762,Z762⟩,⟨(R u65 Z1694 65),(R (R Z5415 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R (R Z5869 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3760,(R (R Z7701 u44 44) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R (R Z7756 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z804,(R Z4799 u93 93),Z804,Z804⟩,⟨(R Z1761 u114 114),Z5438,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2666,Z6790,Z2666,Z2666⟩⟩,⟨⟨Z292,Z4206,Z292,Z292⟩,⟨(R u84 Z1019 84),(R (R Z4938 u78 78) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1957,(R Z5549 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R (R Z7031 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,(R (R Z4418 u93 93) u127 127),Z446,Z446⟩,⟨(R Z1203 u20 20),(R (R Z5041 u78 78) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2131,(R Z5679 u127 127),Z2131,Z2131⟩,⟨Z3386,(R (R Z7288 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4627 u114 114),Z609,Z609⟩,⟨Z1556,(R Z5329 u93 93),Z1556,Z1556⟩,⟨Z2429,Z5794,Z2429,Z2429⟩,⟨Z3596,(R (R Z7561 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3895,Z7775,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4827,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1824 35),(R Z5475 u114 114),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2735,Z6854,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4263,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1073 u93 93),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7084,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z482,(R Z4466 u127 127),Z482,Z482⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u35 Z2200 35),Z5703,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3443,(R (R Z7359 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4686 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z5362 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5821,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3656,(R (R Z7627 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4018,(R (R Z7838 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4865 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1870 u108 108),(R Z5502 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4312 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z4983 u78 78),Z1110,Z1110⟩,⟨Z2048,Z5604,Z2048,Z2048⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7136 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4520,Z523,Z523⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5246 u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2321 u61 61),(R Z5738 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,(R (R Z7424 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u92 92),(R Z5389 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2544 121),(R Z5852 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3722,Z7659,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z189,(R Z4086 u78 78),Z189,Z189⟩,⟨(R u84 Z952 84),(R Z4889 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,(R Z5524 u93 93),Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R (R Z6995 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R (R Z5011 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u120 120),(R (R (R Z5640 u56 56) u114 114) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3339,Z7203,Z3339,Z3339⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4587 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1391 u92 92),(R (R Z5302 u114 114) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2396 u78 78),Z5766,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3550,(R (R Z7502 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z771,Z4773,Z771,Z771⟩,⟨(R Z1706 u99 99),(R Z5419 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u35 Z2619 35),Z6715,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3776,(R (R Z7728 u44 44) u108 108),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R (R Z7738 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z777,Z4782,Z777,Z777⟩,⟨Z1729,(R (R Z5425 u93 93) u114 114),Z1729,Z1729⟩,⟨Z2640,(R (R Z6738 u28 28) u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4108 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4898 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R Z5533 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4379 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z5020 u78 78) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,(R (R Z7234 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z583,(R Z4598 u114 114),Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2405,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2405,Z2405⟩,⟨Z3568,(R (R Z7522 u28 28) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R (R Z7762 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z809,Z4811,Z809,Z809⟩,⟨(R u35 Z1768 35),(R (R Z5451 u56 56) u120 120),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6835 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4224,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1032,(R Z4944 u78 78),Z1032,Z1032⟩,⟨Z1968,(R (R Z5558 u93 93) u127 127),Z1968,Z1968⟩,⟨(R u57 Z3034 57),Z7051,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z456,Z4434,Z456,Z456⟩,⟨(R u84 Z1209 84),(R (R (R Z5046 u78 78) u114 114) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5686 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,(R (R Z7303 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z638,(R Z4647 u127 127),Z638,Z638⟩,⟨Z1569,(R (R Z5339 u93 93) u127 127),Z1569,Z1569⟩,⟨Z2440,(R (R (R Z5804 u56 56) u114 114) u120 120),Z2440,Z2440⟩,⟨Z3615,(R (R Z7595 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u78 78),(R (R Z7793 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z859,Z4836,Z859,Z859⟩,⟨Z1837,Z5486,Z1837,Z1837⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6878 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4278,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z4969 u78 78) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z7103 u44 44) u108 108),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z490,Z4480,Z490,Z490⟩,⟨(R u121 Z1277 121),(R (R Z5219 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),Z5708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3452,Z7374,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4700 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5372 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R (R Z5832 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3691,(R (R Z7633 u28 28) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4046 u127 127),Z7848,(R (R Z162 u3 3) u20 20)⟩,⟨Z917,(R (R Z4873 u56 56) u120 120),Z917,Z917⟩,⟨Z1893,(R Z5509 u93 93),Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R (R Z6942 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),(R (R Z4990 u78 78) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,(R (R Z5614 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3317,(R (R Z7167 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z538,Z4546,Z538,Z538⟩,⟨Z1358,(R (R Z5274 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2342 u125 125),(R (R Z5744 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,(R (R Z7448 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4738 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5397 u114 114),Z1659,Z1659⟩,⟨(R Z2556 u114 114),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3741,(R (R Z7688 u28 28) u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R (R Z7743 u28 28) u92 92),(R u1 Z16 1)⟩,⟨Z783,Z4788,Z783,Z783⟩,⟨Z1743,(R (R Z5430 u93 93) u127 127),Z1743,Z1743⟩,⟨Z2657,(R (R Z6760 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,(R Z4114 u78 78),Z247,Z247⟩,⟨(R u84 Z1006 84),(R Z4921 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1931,(R Z5538 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7011,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4399 u93 93) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5029 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5660 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4610 u56 56) u120 120),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u126 Z1539 126),Z5317,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2409,(R Z5782 u127 127),Z2409,Z2409⟩,⟨Z3574,(R (R Z7530 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R (R Z7766 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4816 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5457,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u84 Z2712 84),(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1046,(R Z4950 u78 78),Z1046,Z1046⟩,⟨(R Z1975 u118 118),(R (R Z5565 u93 93) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),(R (R Z7064 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z462,Z4443,Z462,Z462⟩,⟨(R u84 Z1225 84),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2180,(R Z5693 u114 114),Z2180,Z2180⟩,⟨Z3428,(R (R Z7333 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4670 u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1579,Z5345,Z1579,Z1579⟩,⟨(R Z2451 u127 127),(R Z5810 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,Z7806,(R u65 Z66 65)⟩,⟨Z884,Z4849,Z884,Z884⟩,⟨Z1860,Z5492,Z1860,Z1860⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6897 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z334,(R (R Z4302 u56 56) u120 120),Z334,Z334⟩,⟨Z1088,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5597 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R (R Z7118 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z503,Z4498,Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5224 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5716 u127 127),Z2295,Z2295⟩,⟨Z3469,(R (R Z7393 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4712 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R (R Z5379 u56 56) u120 120),Z1635,Z1635⟩,⟨(R Z2503 u108 108),(R (R (R Z5840 u56 56) u114 114) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3708,(R (R Z7646 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4062 u78 78),Z7852,(R (R Z166 u3 3) u20 20)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z4880 u56 56) u120 120),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1900,(R Z5514 u93 93),Z1900,Z1900⟩,⟨(R (R Z2873 u120 120) u127 127),Z6980,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4338,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),(R Z5000 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2071,(R Z5626 u114 114),Z2071,Z2071⟩,⟨Z3323,(R (R Z7178 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z544,Z4559,Z544,Z544⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R Z5752 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3521,(R (R Z7457 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R Z4745 u78 78) u114 114),Z758,Z758⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R Z5407 u114 114) u127 127),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u54 Z2567 54),(R (R Z5866 u56 56) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3757,(R (R Z7694 u28 28) u92 92),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R (R Z7747 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z801,(R Z4793 u114 114),Z801,Z801⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨(R Z2663 u99 99),(R (R Z6775 u44 44) u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z270,(R (R Z4120 u78 78) u127 127),Z270,Z270⟩,⟨(R u84 Z1015 84),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1943 54),(R Z5543 u93 93),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3019 57),Z7026,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R (R (R Z4412 u56 56) u93 93) u120 120),Z436,Z436⟩,⟨(R u71 Z1174 71),(R (R Z5036 u78 78) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z5672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R (R Z7279 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z602,(R Z4619 u127 127),Z602,Z602⟩,⟨Z1553,(R (R Z5324 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2415,(R Z5788 u127 127),Z2415,Z2415⟩,⟨Z3591,Z7537,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7772 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1819 35),(R Z5467 u114 114),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u54 Z2723 54),Z6848,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4252 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z4954 u78 78),Z1056,Z1056⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R (R (R Z5574 u56 56) u93 93) u114 114) u120 120),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z3071,(R (R Z7078 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z476,(R (R Z4458 u56 56) u120 120),Z476,Z476⟩,⟨(R u57 Z1242 57),Z5200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u122 122),Z5700,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3437,(R (R Z7353 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z657,(R (R (R Z4682 u56 56) u114 114) u120 120),Z657,Z657⟩,⟨(R (R Z1601 u93 93) u127 127),Z5355,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2463,(R Z5816 u127 127),Z2463,Z2463⟩,⟨Z3645,Z7610,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,Z7817,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z4858 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1867 u99 99),(R (R (R Z5496 u56 56) u114 114) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6922 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z4980 u78 78),Z1105,Z1105⟩,⟨Z2035,Z5601,Z2035,Z2035⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4510 u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1322,(R (R Z5234 u93 93) u127 127),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5732 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,(R (R Z7413 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4723 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1646,(R Z5384 u114 114),Z1646,Z1646⟩,⟨Z2507,(R (R Z5847 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3715,(R (R Z7650 u28 28) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4080 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R (R Z4886 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1908,Z1908⟩,⟨(R Z2877 u127 127),Z6990,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5007 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u120 120),(R (R Z5635 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩,⟨⟨Z548,(R (R Z4579 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1388 u92 92),Z5296,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2386 126),(R Z5760 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R (R Z7479 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z764,Z4768,Z764,Z764⟩,⟨(R u65 Z1695 65),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2579 54),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3762,(R (R Z7708 u44 44) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R (R Z7757 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R Z805 u78 78),Z4800,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1762 u114 114),Z5439,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2668,Z6791,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u78 78),Z4212,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4939 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1959,(R (R Z5550 u93 93) u127 127),Z1959,Z1959⟩,⟨(R u57 Z3029 57),(R (R Z7032 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z447,(R (R Z4420 u93 93) u127 127),Z447,Z447⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5042 u78 78) u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2136,Z5680,Z2136,Z2136⟩,⟨Z3388,(R (R Z7289 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z615,Z4636,Z615,Z615⟩,⟨Z1557,(R Z5330 u93 93),Z1557,Z1557⟩,⟨Z2431,(R Z5796 u114 114),Z2431,Z2431⟩,⟨Z3610,(R (R Z7588 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3899 u78 78),(R (R Z7783 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4828,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1825 35),(R (R Z5478 u56 56) u120 120),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2758,Z6855,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z4266,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1074 u93 93),(R Z4964 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7085 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z486,(R Z4467 u127 127),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5208 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u35 Z2207 35),(R Z5704 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3445,(R (R Z7360 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4688 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5366,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z5825 u56 56) u114 114) u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3663,(R (R Z7628 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4019,(R (R Z7839 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4867 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R (R Z5503 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2836,(R (R Z6928 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4314 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,(R (R Z4985 u78 78) u114 114),Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R (R Z5605 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3302 126),(R (R Z7141 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z525,Z4523,Z525,Z525⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5255 u56 56) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2325,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2325,Z2325⟩,⟨Z3498,(R (R Z7430 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z4730 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u92 92),Z5390,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u121 Z2547 121),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,(R (R Z7674 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4088 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R (R (R Z4891 u56 56) u114 114) u120 120),Z958,Z958⟩,⟨Z1919,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R (R Z6996 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4366 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z5013 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z5642 u114 114) u127 127),Z2083,Z2083⟩,⟨Z3341,Z7204,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4590,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1392 u92 92),(R (R Z5304 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z5767 u127 127),Z2401,Z2401⟩,⟨Z3551,(R (R Z7508 u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨Z772,Z4774,Z772,Z772⟩,⟨Z1712,(R Z5420 u93 93),Z1712,Z1712⟩,⟨Z2620,Z6716,Z2620,Z2620⟩,⟨Z3780,Z7732,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R (R Z7739 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z778,(R Z4783 u127 127),Z778,Z778⟩,⟨Z1734,(R Z5426 u93 93),Z1734,Z1734⟩,⟨Z2644,(R (R Z6744 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),Z4899,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1925,(R Z5534 u93 93),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z7001,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5023 u78 78) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,(R (R Z7244 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z593 u92 92),(R Z4599 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2406,(R Z5777 u114 114),Z2406,Z2406⟩,⟨Z3569,(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R u65 Z30 65)⟩,⟨(R Z810 u78 78),(R Z4812 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u35 Z1770 35),Z5452,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2700,Z6838,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z304 7),(R Z4232 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1038,(R Z4945 u78 78),Z1038,Z1038⟩,⟨(R Z1971 u118 118),(R (R Z5560 u93 93) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z7058 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z458,Z4435,Z458,Z458⟩,⟨(R u84 Z1213 84),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5687 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3424,(R (R Z7310 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4648 u127 127),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1571,Z5341,Z1571,Z1571⟩,⟨(R Z2448 u127 127),(R (R Z5806 u114 114) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3616,(R (R Z7596 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,Z7794,(R u65 Z63 65)⟩,⟨Z864,(R Z4837 u127 127),Z864,Z864⟩,⟨(R Z1844 u44 44),(R Z5487 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6879 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4283,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),(R (R Z4971 u78 78) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2007 71),Z5590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z7107,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z491 u78 78),Z4482,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1282 u93 93),Z5220,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5712,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3454,(R (R Z7384 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5374,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2500,(R (R Z5835 u56 56) u120 120),Z2500,Z2500⟩,⟨Z3694,(R (R Z7639 u44 44) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4056 u78 78),(R (R Z7849 u44 44) u108 108),(R Z163 u3 3)⟩,⟨Z928,(R Z4875 u127 127),Z928,Z928⟩,⟨Z1894,(R Z5510 u93 93),Z1894,Z1894⟩,⟨Z2863,(R (R Z6955 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),Z4326,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),(R Z4995 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2061,(R Z5616 u127 127),Z2061,Z2061⟩,⟨Z3318,(R (R Z7168 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z540,Z4548,Z540,Z540⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5747 u56 56) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5400 u56 56) u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u54 Z2561 54),(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3753,(R (R Z7691 u28 28) u92 92),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R u1 Z17 1)⟩,⟨Z790,Z4789,Z790,Z790⟩,⟨Z1749,Z5431,Z1749,Z1749⟩,⟨(R Z2660 u99 99),Z6762,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z267,(R Z4116 u78 78),Z267,Z267⟩,⟨(R u84 Z1008 84),(R Z4922 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u54 Z1934 54),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2963 121),(R (R Z7012 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4400 u93 93) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5030 u78 78) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5661,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R (R Z7254 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4611 u56 56) u120 120),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u126 Z1541 126),Z5319,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,(R (R Z5783 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3575,Z7531,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7767 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u1 Z821 1),(R Z4818 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5458 u114 114),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6845 u28 28) u92 92),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4244 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R Z4951 u78 78) u127 127),Z1049,Z1049⟩,⟨(R Z1976 u118 118),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),(R (R Z7072 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z463,(R Z4447 u114 114),Z463,Z463⟩,⟨(R Z1232 u120 120),(R (R Z5056 u78 78) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5695 u56 56) u114 114) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R Z4671 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,(R Z5346 u114 114),Z1584,Z1584⟩,⟨(R Z2452 u127 127),(R (R Z5811 u56 56) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,Z7603,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u93 93),(R (R Z7808 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z4853 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1863,(R Z5493 u127 127),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6903,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4303 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1089 54),(R (R Z4977 u78 78) u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2019 71),Z5598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),(R (R Z7124 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4502 u56 56) u120 120),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5225 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2308,(R (R Z5722 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3470,(R (R Z7394 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z4716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5381 u127 127),Z1640,Z1640⟩,⟨Z2504,(R Z5841 u114 114),Z2504,Z2504⟩,⟨Z3710,(R (R Z7647 u28 28) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4070 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z942 u3 3) u20 20),Z4881,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1902,(R (R Z5515 u93 93) u114 114),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R (R Z6982 u28 28) u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4340,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R (R Z5001 u78 78) u127 127),Z1129,Z1129⟩,⟨Z2074,(R (R Z5629 u56 56) u120 120),Z2074,Z2074⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨Z545,(R Z4566 u114 114),Z545,Z545⟩,⟨Z1385,(R (R Z5289 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z5753,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z7459,Z3524,Z3524⟩⟩,⟨⟨Z759,(R (R (R Z4748 u56 56) u78 78) u120 120),Z759,Z759⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R Z5409 u56 56) u120 120),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨(R u54 Z2572 54),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3758,(R (R Z7695 u28 28) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R (R Z7754 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z802,(R (R Z4796 u56 56) u120 120),Z802,Z802⟩,⟨(R Z1759 u114 114),Z5436,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2664 u99 99),(R (R Z6783 u28 28) u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z285,Z4196,Z285,Z285⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4935 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1951,(R (R Z5545 u93 93) u114 114),Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R (R Z7027 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4414 u93 93),Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5673,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7283 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z603,(R Z4620 u127 127),Z603,Z603⟩,⟨Z1554,(R Z5326 u127 127),Z1554,Z1554⟩,⟨Z2423,(R Z5790 u114 114),Z2423,Z2423⟩,⟨Z3593,Z7538,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z7773,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4824 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1821 35),(R (R Z5470 u56 56) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u54 Z2725 54),Z6851,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z322 71),Z4254,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u93 93),(R Z4955 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R (R Z5575 u93 93) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7080,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4459 u56 56) u120 120),Z480,Z480⟩,⟨(R u57 Z1244 57),(R Z5202 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5701 u127 127),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3439,(R (R Z7357 u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z663,(R (R (R Z4683 u56 56) u114 114) u120 120),Z663,Z663⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5360 u56 56) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5817 u114 114),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3649,(R (R Z7623 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R (R Z7833 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z4860,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5498 u114 114) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6923,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R Z4981 u78 78),Z1107,Z1107⟩,⟨Z2041,(R Z5602 u114 114),Z2041,Z2041⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7134 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),Z4515,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1331,Z5236,Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u61 61),Z5736,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,(R (R Z7419 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4724 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R (R Z5387 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7652,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4082 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z4887,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z5519 u93 93),Z1909,Z1909⟩,⟨(R u57 Z2939 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R (R Z4359 u56 56) u120 120),Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),Z5636,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3333,(R (R Z7198 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨(R Z1389 u92 92),(R (R (R Z5300 u56 56) u114 114) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2388 126),Z5761,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7481,Z3547,Z3547⟩⟩,⟨⟨Z768,Z4769,Z768,Z768⟩,⟨(R u65 Z1703 65),(R Z5417 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,(R (R Z7719 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R u65 Z26 65)⟩,⟨(R Z806 u78 78),(R Z4807 u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1763 u114 114),(R (R Z5440 u56 56) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2669,(R (R Z6808 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z295 u78 78),Z4214,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4940 u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1961,(R Z5555 u93 93),Z1961,Z1961⟩,⟨(R u57 Z3030 57),Z7036,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z450,Z4426,Z450,Z450⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5043 u78 78) u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5681 u114 114),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3390,(R (R Z7297 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z4639 u56 56) u120 120),Z620,Z620⟩,⟨Z1560,(R Z5332 u93 93),Z1560,Z1560⟩,⟨Z2432,(R (R Z5799 u56 56) u120 120),Z2432,Z2432⟩,⟨Z3611,(R (R Z7592 u28 28) u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R (R Z7787 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4829,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 Z1828 35),Z5479,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2761,(R (R Z6859 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),Z4270,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1075 u93 93),(R (R Z4965 u78 78) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),(R (R (R Z5581 u56 56) u93 93) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,(R (R Z7091 u44 44) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z487 u78 78),Z4470,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),Z5209,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),(R (R Z5705 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3446,(R (R Z7366 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4692 u114 114) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5367 u114 114),Z1606,Z1606⟩,⟨Z2482,(R Z5826 u114 114),Z2482,Z2482⟩,⟨Z3666,Z7630,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u114 114),(R (R Z7843 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4868,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R (R Z5506 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2840,(R (R Z6936 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z343 7),(R Z4315 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z4987 u78 78),Z1114,Z1114⟩,⟨(R Z2054 u56 56),Z5606,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3303 126),(R (R Z7148 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z526,(R Z4530 u114 114),Z526,Z526⟩,⟨(R Z1339 u122 122),Z5256,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2332,(R Z5741 u114 114),Z2332,Z2332⟩,⟨Z3500,(R (R Z7444 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z5391 u114 114),Z1656,Z1656⟩,⟨(R u121 Z2548 121),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,(R (R Z7682 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R Z4892 u114 114),Z961,Z961⟩,⟨Z1920,(R Z5530 u93 93),Z1920,Z1920⟩,⟨(R u57 Z2946 57),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4370 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5014 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R Z5644 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R (R Z7211 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z573,Z4591,Z573,Z573⟩,⟨Z1393,(R (R Z5307 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2402,(R (R Z5771 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩,⟨⟨Z773,Z4776,Z773,Z773⟩,⟨Z1723,(R Z5421 u93 93),Z1723,Z1723⟩,⟨(R u35 Z2623 35),(R (R Z6727 u44 44) u108 108),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3783,(R (R Z7735 u28 28) u92 92),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34751 ok34751)
