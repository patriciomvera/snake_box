import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27339 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 963870381587251254) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369543813) (lf 7674566193072293806102) (lf 15369543813) (lf 15369543813)) (lf 1071983720075411622)) (node (node (lf 221195) (lf 131950455947322) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 1080983764853276730) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362766885004) (lf 1343524) (lf 114362766885004) (lf 114362766885004)) (lf 2023603)) (node (node (lf 12013707411) (lf 7084369463003828371480) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 126458467762266) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 1769560) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 972865490711117960) (lf 125355869110316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548469) (lf 90169080578056) (lf 1548469) (lf 1548469)) (lf 122610245099679) (lf 3277119))) (node (node (node (lf 1204363) (lf 10200743947) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8855301946572114755638) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7969930271034297679894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207784521898)) (node (node (lf 11610988677) (lf 13422878792) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7969786166841337839658) (lf 14966989007) (lf 14966989007)) (lf 16712130791)) (node (node (lf 12147957909) (lf 123155503644696) (lf 12147957909) (lf 12147957909)) (node (lf 3557187619) (lf 131957099724906) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 111063962566726) (lf 66526426882073) (lf 66526426882073)) (lf 3227927)) (node (node (lf 10805747853) (lf 8855473077860397006892) (lf 10805747853) (lf 10805747853)) (node (lf 106115691372719) (lf 108860778528776) (lf 106115691372719) (lf 106115691372719)) (lf 141302345490649) (lf 3260747))) (node (node (node (lf 9463472261) (lf 1053936877918584843) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 8634085132875273601078) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 7969885237237047148570) (lf 119310502125765) (lf 119310502125765)) (lf 132507192090799)) (node (node (lf 1695903) (lf 15301959780) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8486511185782886891584) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 118759067680816) (lf 15101206735) (lf 15101206735)) (lf 2105533)) (node (node (lf 118209782210711) (lf 7379508371979579588652) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 8855491117547673960538) (lf 99517816152213) (lf 99517816152213)) (lf 1008925627905540248) (lf 3162407)) (node (node (lf 6375596055) (lf 1035926877187293236) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 7969759128750899150860) (lf 141300197744817) (lf 141300197744817)) (lf 7181492323) (lf 3457381))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 1035937872303685690) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 7305766425083811184672) (lf 13893198019) (lf 13893198019)) (lf 202317723467824)) (node (node (lf 10805715081) (lf 1035951068926492768) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 114362363281476) (lf 14430134467) (lf 14430134467)) (lf 3195139)) (node (node (lf 10330573015638421454868) (lf 1008900880973905964) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855784546461073558) (lf 6051207670890045292552) (lf 855784546461073558) (lf 855784546461073558)) (lf 122060489244826) (lf 3211569)) (node (node (lf 10625756967207516225560) (lf 125356405981236) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14161584323) (lf 104463537258516) (lf 14161584323) (lf 14161584323)) (lf 125909316706469) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1035927976698921014) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 91269531746326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1925227)) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1117015860944044090) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 108862791794726) (lf 1695823) (lf 1695823)) (lf 135255098540210)) (node (node (lf 14161207443) (lf 8633895965198249279512) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 125359358771296) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1949806) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 10404224882845061103626) (lf 136350985551916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244511) (lf 93467615510536) (lf 35738356244511) (lf 35738356244511)) (lf 1008928926440472734) (lf 3440961))) (node (node (node (lf 1597587) (lf 1026904286984699928) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 117659958689846) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 87971265249306) (lf 1646665) (lf 1646665)) (lf 7584211051)) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 128655746220096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 118758665027626) (lf 16040714443) (lf 16040714443)) (lf 16577781943)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150566962934502342742) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 130855172161606) (lf 66526426767385) (lf 66526426767385)) (lf 3162395)) (node (node (lf 103364831690892) (lf 7084369478396991160372) (lf 103364831690892) (lf 103364831690892)) (node (lf 105565935550622) (lf 130851011411976) (lf 105565935550622) (lf 105565935550622)) (lf 123709622460577) (lf 3277139))) (node (node (node (lf 10000375941) (lf 900818890580885556) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 9150620988537844842550) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013061) (lf 91270202834976) (lf 119311039013061) (lf 119311039013061)) (lf 131407411994799)) (node (node (lf 1140957193) (lf 16107266160) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8855464081656258527296) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 108863462883376) (lf 14027399313) (lf 14027399313)) (lf 210014640652350)) (node (node (lf 7896026205551489900678) (lf 8855247897879028072492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99517749035156) (lf 9150612004428334268512) (lf 99517749035156) (lf 99517749035156)) (lf 1794139) (lf 3309863)) (node (node (lf 12819112095) (lf 7896071253637961613364) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 104463000387596) (lf 869299194305052832) (lf 869299194305052832)) (lf 15369789635) (lf 3424615))) (node (node (node (lf 1122313) (lf 1008906378532012043) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 15033172026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246211) (lf 8191246169420499304480) (lf 15772246211) (lf 15772246211)) (lf 141303419117745)) (node (node (lf 14027071633) (lf 1053968765702455398) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688749) (lf 8634112164368642523208) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 114362497499206) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 88520954929289) (lf 1116987273641410604) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 6051225685288554807304) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826911) (lf 3424565)) (node (node (lf 15100813471) (lf 136351522422836) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 122055723565076) (lf 15235342531) (lf 15235342531)) (lf 125909249589412) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 7379562420672666271798) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 114359276273686) (lf 118210990497987) (lf 118210990497987)) (lf 1630363545428901930)) (node (node (lf 9887652990688889487364) (lf 12886040640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 1117019159478976570) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1359910) (lf 5302214727) (lf 5302214727)) (lf 8121147479)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 136354475212896) (lf 12953460881) (lf 12953460881)) (node (lf 9076770979996205891734) (lf 118760007204926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 14698111123) (lf 8486484153190006341676) (lf 14698111123) (lf 14698111123)) (node (lf 4362592303) (lf 111059801817096) (lf 4362592303) (lf 4362592303)) (lf 6510338129) (lf 3178821))) (node (node (node (lf 1409359877) (lf 1080947482513244184) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 126456051843126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 104463939911706) (lf 48933703852103) (lf 48933703852103)) (lf 7584210991)) (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 8412679173491640680512) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8781650092566125297862) (lf 104465013653546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 206716307161176)) (node (node (lf 87421443301523) (lf 8412679151501408124952) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388627) (lf 8634085152666482901082) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 118761215164496) (lf 136903762043081) (lf 136903762043081)) (lf 3293467)) (node (node (lf 2214846491) (lf 8264961099116549947444) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 5903651734897633214476) (lf 1581121) (lf 1581121)) (lf 1013431976446263456) (lf 3211615))) (node (node (node (lf 13221666949) (lf 1116991672963498036) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 963875879145439290) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 107762877497376) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913600174)) (node (node (lf 3288473609) (lf 1035945571099918422) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 108864402407486) (lf 132506252353737) (lf 132506252353737)) (lf 17249018081)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 9150621013826612281444) (lf 34638307581975) (lf 34638307581975)) (lf 6107586587) (lf 3260715)) (node (node (lf 14966579355) (lf 8486367063997741006900) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 1146892) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15504007331) (lf 3441003))) (node (node (node (lf 9740205143287027277830) (lf 1116992772475125814) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 16107044922) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 130852622024736) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011731607728)) (node (node (lf 1543675923) (lf 7084324427007554584600) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 123159664394326) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 114362765934666) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 119307817394325) (lf 8043645201829859950636) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814629402) (lf 7010456377123196321800) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6376087639) (lf 3408183)) (node (node (lf 12953329817) (lf 9150566944242804670516) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 84672461881366) (lf 1613893) (lf 1613893)) (lf 13208400242012121219142) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 819738704125280280) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 8265006136212335362102) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 130851950936086) (lf 127008023060679) (lf 127008023060679)) (lf 129207851638955)) (node (node (lf 1187981) (lf 1035933476472012864) (lf 1187981) (lf 1187981)) (node (lf 1053937981860438154) (lf 8043681241621995257920) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731143) (lf 7969930279830390702118) (lf 7449731143) (lf 7449731143)) (lf 974903)) (node (node (lf 10268876947) (lf 7896107267041817853976) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827497320592) (lf 136354743648356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 114362363281476) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 12684894363) (lf 8634103141776224976940) (lf 12684894363) (lf 12684894363)) (node (lf 4228341815) (lf 1114120) (lf 4228341815) (lf 4228341815)) (lf 6510288929) (lf 3260743))) (node (node (node (lf 2483134469) (lf 900814488306286599) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 8486466144289054965814) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 122056126218266) (lf 44535120437257) (lf 44535120437257)) (lf 7449927759)) (node (node (lf 1302663) (lf 14630871130) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 8634058116775067467840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62127843385361) (lf 118758665027626) (lf 62127843385361) (lf 62127843385361)) (lf 140754200477912)) (node (node (lf 118208171548823) (lf 8855446045267516456984) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347856932) (lf 8855464095949909688410) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709622395033) (lf 130856380121176) (lf 123709622395033) (lf 123709622395033)) (lf 3244321)) (node (node (lf 2080595991) (lf 12080070708) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 8781370831999322030092) (lf 175926222913568) (lf 175926222913568)) (lf 1859683) (lf 3514795))) (node (node (node (lf 73735) (lf 900819990360948790) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 1035933474257109050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 118757993938976) (lf 1663051) (lf 1663051)) (lf 62129856716849)) (node (node (lf 5436219409) (lf 1053962168901124186) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 122058542137406) (lf 5839151171) (lf 5839151171)) (lf 17248821441)) (node (node (lf 48929945346057) (lf 864785690750566444) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 9150639029324633423974) (lf 105015642841255) (lf 105015642841255)) (lf 122610245066907) (lf 3440941)) (node (node (lf 1318945) (lf 8486403092794760036404) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 130851279847436) (lf 5570601027) (lf 5570601027)) (lf 1876069) (lf 3309935))) (node (node (node (lf 13490069641) (lf 475147) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 1008926169741606970) (lf 11141415048) (lf 11141415048)) (node (lf 14027415693) (lf 7969786163542802956324) (lf 14027415693) (lf 14027415693)) (lf 811059)) (node (node (lf 5570224147) (lf 8633850929201975492632) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 131955757547606) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 130855440597066) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 8486403088396713525292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559221) (lf 6272613635771236352008) (lf 12953559221) (lf 12953559221)) (lf 123710025195679) (lf 3391803)) (node (node (lf 15101075617) (lf 9150639001836842729524) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 87970996813846) (lf 15369543875) (lf 15369543875)) (lf 131407143297191) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 981884780365168694) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8191075027137100775446) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108012517094375590)) (node (node (lf 352267) (lf 136348502523962) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 1117012562409111610) (lf 58827831877675) (lf 58827831877675)) (node (lf 13960298636) (lf 130852890460196) (lf 13960298636) (lf 13960298636)) (lf 1859795)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415255) (lf 130856380121176) (lf 135804250415255) (lf 135804250415255)) (lf 3326217)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 7010501413119470108680) (lf 1548461) (lf 1548461)) (lf 1008928926708973774) (lf 3350935))) (node (node (node (lf 1335435) (lf 963853892201398296) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 9150449851752004452406) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 8191291199919214952470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071985919098699946)) (node (node (lf 1417357) (lf 13422911560) (lf 1417357) (lf 1417357)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 96768432144426) (lf 16040730831) (lf 16040730831)) (lf 16712130775)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 114362497499206) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 12684894349) (lf 9150620983040286703660) (lf 12684894349) (lf 12684894349)) (node (lf 106115691372703) (lf 114358336749576) (lf 106115691372703) (lf 106115691372703)) (lf 123710025179297) (lf 3342667))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 8855446061760190873654) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 7969930273233320935450) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058063)) (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8634085138372831739968) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 122057602613296) (lf 16174948559) (lf 16174948559)) (lf 2097340)) (node (node (lf 6715326495144419672198) (lf 98967589650476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 9150639022727563657306) (lf 103915996881045) (lf 103915996881045)) (lf 1117015867454570648) (lf 3211559)) (node (node (lf 6375858207) (lf 1080962874132086836) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 93467883945996) (lf 141300197744801) (lf 141300197744801)) (lf 6913024067) (lf 3539301))) (node (node (node (lf 1237127) (lf 963870385144250422) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 1117002666804314170) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 7453340377673756033056) (lf 14698537163) (lf 14698537163)) (lf 141303419363537)) (node (node (lf 11879456905) (lf 1080987065200279648) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 8265105225299742343240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 122058944790596) (lf 14430134419) (lf 14430134419)) (lf 3219847)) (node (node (lf 88520954929301) (lf 1035922479140782124) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161190) (lf 82472499068936) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122060489179290) (lf 3309873)) (node (node (lf 10625756967207516176400) (lf 126455917625396) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15235326147) (lf 108861583835156) (lf 15235326147) (lf 15235326147)) (lf 15369781444) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 1053942375476838454) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 104463671476246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030076604459)) (node (node (lf 1400971) (lf 12885426183) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 1053967664244621370) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 111061815083046) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 12013756563) (lf 864774695634288664) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 126458870415456) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 108864402407486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685)) (node (node (lf 10404368998033136959498) (lf 8412679162496524402732) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362592315) (lf 104462731952136) (lf 4362592315) (lf 4362592315)) (lf 1004422578034032798) (lf 3473729))) (node (node (node (lf 1597603) (lf 1026904287253135384) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 7010483408616565243930) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929871)) (node (node (lf 1187975) (lf 1026930675532202056) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 131954281152576) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 122057199960106) (lf 14966972615) (lf 14966972615)) (lf 16577650871)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 8855446079352376918102) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 114362765934666) (lf 123709622509769) (lf 123709622509769)) (lf 3195163)) (node (node (lf 103364428988556) (lf 7379517383576880857140) (lf 103364428988556) (lf 103364428988556)) (node (lf 105565935485086) (lf 5903633720499123699724) (lf 105565935485086) (lf 105565935485086)) (lf 141302345441441) (lf 3359063))) (node (node (node (lf 11074117765) (lf 12080701492) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9150666024534118629430) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 7674593220167616217120) (lf 119310502109321) (lf 119310502109321)) (lf 1080995317913796814)) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 9150611986836148224064) (lf 7449468967) (lf 7449468967)) (node (lf 16175079633) (lf 8191327243009885143088) (lf 16175079633) (lf 16175079633)) (lf 210014640521278)) (node (node (lf 7896026205551422750854) (lf 819749694074175532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846776247694688404) (lf 8855473106447699329120) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376087627) (lf 3326247)) (node (node (lf 14966595743) (lf 8043645206227906461748) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231151792) (lf 108861046964236) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15369789603) (lf 3457383))) (node (node (node (lf 9739988966106397196292) (lf 1035927978913873974) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 15301640250) (lf 11879637157) (lf 11879637157)) (node (lf 15772377291) (lf 7674755349754201849888) (lf 15772377291) (lf 15772377291)) (lf 140753663541456)) (node (node (lf 14027202705) (lf 1117019160485757030) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 8855473093253559795784) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721043) (lf 118760544075846) (lf 52232775721043) (lf 52232775721043)) (lf 3293443)) (node (node (lf 119307817394327) (lf 7379562415175108132908) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653868811560468630) (lf 6125012661583527231496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690034775) (lf 3473717)) (node (node (lf 106113677910169) (lf 8412697181293080428596) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161633475) (lf 1212436) (lf 14161633475) (lf 14161633475)) (lf 15369535652) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 1105931) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 118757322850326) (lf 127007083520195) (lf 127007083520195)) (lf 1630361895557480490)) (node (node (lf 1206973497100812292) (lf 963875882433953856) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129204361715875) (lf 1117024657037197370) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 130853024677926) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 29138736029715) (lf 8412580072309605793816) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 126459138850916) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061472918) (lf 130854635290686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 981871590588432522) (lf 8634058105779951190060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (lf 6510338081) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1116976279532273688) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 128655075131446) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 108861986488346) (lf 44535120453641) (lf 44535120453641)) (lf 7449960551)) (node (node (lf 1302667) (lf 14362001419) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 8634040102376557953088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8781505956480817807402) (lf 1712209) (lf 1712209)) (lf 25233924214)) (node (node (lf 100615582834835) (lf 8634040080386325397528) (lf 100615582834835) (lf 100615582834835)) (node (lf 819754100241744018) (lf 8855446081551400173658) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311441666201) (lf 122059750096976) (lf 119311441666201) (lf 119311441666201)) (lf 3326235)) (node (node (lf 2214846487) (lf 8855256909476329340980) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 6272613637970259607564) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564909216) (lf 3277151))) (node (node (node (lf 13221798021) (lf 100064618299446) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 981890277923356730) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 108862389141536) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080995317645164718)) (node (node (lf 5435957257) (lf 1117010364392734806) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906933904) (lf 111063425695806) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17249018049)) (node (node (lf 48929945346069) (lf 8264961094718503436332) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578662) (lf 8855491123045232099428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6107521051) (lf 3309867)) (node (node (lf 12819095703) (lf 8633941016587685855284) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620096835744) (lf 7969885229540465754124) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 15772442819) (lf 3457387))) (node (node (node (lf 10268778629) (lf 105562176487482) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 16643981370) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314768067) (lf 91270471270436) (lf 129207314768067) (lf 129207314768067)) (lf 140753663295664)) (node (node (lf 1812111379) (lf 94568200896536) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 125358687682646) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 118760812511306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795)) (node (node (lf 119307280490633) (lf 8633941012189639344172) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371814563866) (lf 7674539163777948139528) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 105784551419033653416149022) (lf 3424567)) (node (node (lf 15100813465) (lf 8412724202890844700724) (lf 15100813465) (lf 15100813465)) (node (lf 1459205866317692932) (lf 7010456384819777716246) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13208400242012121219110) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 864774700399067160) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 8412580088802280210486) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8191210135125922136086) (lf 127008023044291) (lf 127008023044291)) (lf 130857656139978)) (node (node (lf 11611021453) (lf 1053947874981527616) (lf 11611021453) (lf 11611021453)) (node (lf 1053936882281627786) (lf 8265042170506912530496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 114360350015526) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 99516071190675) (lf 8265042148516679974936) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 118760409858116) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 10403094669) (lf 8855464070661142249516) (lf 10403094669) (lf 10403094669)) (node (lf 4228341807) (lf 130851011411976) (lf 4228341807) (lf 4228341807)) (lf 6510223393) (lf 3293511))) (node (node (node (lf 2483200005) (lf 11543085063) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 9150566945342316298294) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 130852219371546) (lf 48933166948361) (lf 48933166948361)) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8855419045659984740416) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 130853293113386) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17181909238)) (node (node (lf 118209782161559) (lf 8634103130781108699160) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856916) (lf 9150612001129799385178) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930329) (lf 130856782774366) (lf 136904298930329) (lf 136904298930329)) (lf 3277089)) (node (node (lf 4228112411) (lf 981883680853540916) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 7969732107153134878732) (lf 106115691421873) (lf 106115691421873)) (lf 6913040483) (lf 3375461))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 1053947873035026490) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 122056528871456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 202317723713616)) (node (node (lf 9731940489) (lf 1080983766396960858) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1556542) (lf 5839151123) (lf 5839151123)) (lf 1157561459784024256)) (node (node (lf 18143619751945) (lf 900814488306401324) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 9150666050922397696102) (lf 105015642841239) (lf 105015642841239)) (lf 122610245001371) (lf 3457325)) (node (node (lf 53330676293657) (lf 117659824472116) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 82473304375316) (lf 5033746499) (lf 5033746499)) (lf 195719848542276) (lf 3342703))) (node (node (node (lf 13490135177) (lf 1138746) (lf 13490135177) (lf 13490135177)) (node (lf 11812520072) (lf 1026940568519524410) (lf 11812520072) (lf 11812520072)) (node (lf 13624713357) (lf 96768029491236) (lf 13624713357) (lf 13624713357)) (lf 1666396739890462770)) (node (node (lf 5570256915) (lf 7084360455804573614104) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 136353804124246) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 118761215164496) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 972865490711134356) (lf 117659287601196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953559213) (lf 87970057289736) (lf 12953559213) (lf 12953559213)) (lf 123710025162959) (lf 3440955)) (node (node (lf 106113677861009) (lf 864791188308705334) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369576645) (lf 7010483406417541988374) (lf 15369576645) (lf 15369576645)) (lf 135805189808295) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1008906378532044854) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8781370837496880168982) (lf 1630279) (lf 1630279)) (lf 1108016365720617126)) (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 1026943867054456890) (lf 58827831894059) (lf 58827831894059)) (node (lf 13557596300) (lf 7969930278730879074340) (lf 13557596300) (lf 13557596300)) (lf 1859763)) (node (node (lf 10403111059) (lf 7896026202248525037592) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 131956025983066) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1818718) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 50031738740763) (lf 128654404042796) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 91268592222216) (lf 1564735) (lf 1564735)) (lf 1008928926708973726) (lf 3375425))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 1597579) (lf 1597579)) (node (lf 55528357404707) (lf 109963377180726) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489772093574) (lf 118757322850326) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999)) (node (node (lf 253969) (lf 963880280480464968) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 104465013653546) (lf 13893198023) (lf 13893198023)) (lf 16712130743)) (node (node (lf 12147925125) (lf 126454038577176) (lf 12147925125) (lf 12147925125)) (node (lf 3959840803) (lf 136355548954736) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 118760544075846) (lf 53332287234073) (lf 53332287234073)) (lf 3293463)) (node (node (lf 87971266199692) (lf 8855491092258906521644) (lf 87971266199692) (lf 87971266199692)) (node (lf 864796144030826654) (lf 118756383326216) (lf 864796144030826654) (lf 864796144030826654)) (lf 123710025113761) (lf 3178833))) (node (node (node (lf 11074084997) (lf 98959939239943) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8855464076158700388406) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013063) (lf 8191327230915257237530) (lf 119311039013063) (lf 119311039013063)) (lf 132507192058031)) (node (node (lf 7600842271574581133446) (lf 15436177510) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 15101206729) (lf 1441840) (lf 15101206729) (lf 15101206729)) (lf 7449862207)) (node (node (lf 7895918115861830975622) (lf 8043591158634331406380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241173668) (lf 9150666044325327929434) (lf 103366241173668) (lf 103366241173668)) (lf 1117012018962432152) (lf 3227943)) (node (node (lf 10805829787) (lf 7379562419573154644020) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 7969786150348663422988) (lf 106115557105825) (lf 106115557105825)) (lf 15504023779) (lf 3359079))) (node (node (node (lf 1368199) (lf 981884783385329718) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 14362001466) (lf 15503581351) (lf 15503581351)) (node (lf 15772278987) (lf 104464342564896) (lf 15772278987) (lf 15772278987)) (lf 141303419363505)) (node (node (lf 14026940553) (lf 1117018060974129252) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 8486466154184659615816) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1605700) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 84122774184073) (lf 1053936877918699564) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 7674521149379438624776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 120410617757850) (lf 3375413)) (node (node (lf 10805829785) (lf 128654940913716) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 114359142055956) (lf 13624729795) (lf 13624729795)) (lf 15369781412) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1080963973643714614) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 107762206408726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630363545429098570)) (node (node (lf 1663115) (lf 12886007872) (lf 1663115) (lf 1663115)) (node (lf 96218878664867) (lf 1080989262411497530) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 118758396592166) (lf 6376005711) (lf 6376005711)) (lf 991351)) (node (node (lf 14161240211) (lf 10201022488) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 128657893703776) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191327264458147414166) (lf 7969930293024530235454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 10671579283) (lf 8634040091381441675308) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 107761266884616) (lf 35738356211743) (lf 35738356211743)) (lf 1843297) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 1035911486239457304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 123157516910646) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 7453205266386399789082) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929839)) (node (node (lf 1302673) (lf 1053952273296474184) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 136352327729216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1392682) (lf 16040714439) (lf 16040714439)) (lf 1117028512710705334)) (node (node (lf 84022336846697872777953286) (lf 8043744270026546003992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 9150593984532266614870) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 118760812511306) (lf 136904298930391) (lf 136904298930391)) (lf 3244315)) (node (node (lf 103364831641740) (lf 100067638165556) (lf 103364831641740) (lf 103364831641740)) (node (lf 864796144030826654) (lf 7010438364923710062604) (lf 864796144030826654) (lf 864796144030826654)) (lf 141302345375905) (lf 3424599))) (node (node (node (lf 13221601413) (lf 12080021515) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 900825483422728250) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013001) (lf 7674611234566125731872) (lf 119311039013001) (lf 119311039013001)) (lf 1080995317913796782)) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 130853695766576) (lf 15101206673) (lf 15101206673)) (lf 210014103650366)) (node (node (lf 1253401) (lf 7084369473998944649260) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 8855491120846208843872) (lf 103366241058964) (lf 103366241058964)) (lf 6376087579) (lf 3195179)) (node (node (lf 10671579287) (lf 8265006135112823734324) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231151776) (lf 118756651761676) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15772475619) (lf 3359083))) (node (node (node (lf 9740205138888510980100) (lf 1080963975187660854) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 15435874362) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 8191291205416773091360) (lf 120410416439491) (lf 120410416439491)) (lf 140753663541424)) (node (node (lf 7674638256168252833928) (lf 1117021359777448042) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 8855491107652069310536) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 122059079008326) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 119307280507017) (lf 105564659515436) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 6272586614173472079880) (lf 34638576050203) (lf 34638576050203)) (lf 6510338139) (lf 3522869)) (node (node (lf 123708011454623) (lf 8486484157588052852788) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 130851816718356) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 774702707851493400) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 7896071254737473241142) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 122055857782806) (lf 118211393167559) (lf 118211393167559)) (lf 131407411962027)) (node (node (lf 9887652990688889487364) (lf 981890280943468608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 109964048269376) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 107763280150566) (lf 7449731147) (lf 7449731147)) (lf 974951)) (node (node (lf 29138736029701) (lf 8633941001194523066392) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686353) (lf 128658162139236) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 108864805060676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 10805797013) (lf 8855419034664868462636) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 118756383326216) (lf 34638576148527) (lf 34638576148527)) (lf 53332690018337) (lf 3211591))) (node (node (node (lf 4630585349) (lf 810742500255236140) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 131953610063926) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 111061009776666) (lf 48933166964745) (lf 48933166964745)) (lf 61030076833839)) (node (node (lf 1433739) (lf 14362435670) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 8412697187890150195264) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62127843434569) (lf 108863060230186) (lf 62127843434569) (lf 62127843434569)) (lf 206716307161176)) (node (node (lf 118207768879251) (lf 8855401009271242670104) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 9150593986731289870426) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 130855843250256) (lf 136903762043033) (lf 136903762043033)) (lf 3178785)) (node (node (lf 4228128799) (lf 864790088797077556) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 7453205258689818394636) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214564843680) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 864791193073483830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1008911876090232890) (lf 1368103) (lf 1368103)) (node (lf 972891882211819656) (lf 111061412429856) (lf 972891882211819656) (lf 972891882211819656)) (lf 1076488969238724782)) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 114361960628286) (lf 1728595) (lf 1728595)) (lf 17248952545)) (node (node (lf 18143619768329) (lf 8412535047308448284716) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 9150639028225121796196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 52232909840411) (lf 3375405)) (node (node (lf 14966579351) (lf 8855301945472603127860) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 108861046964236) (lf 4765294659) (lf 4765294659)) (lf 15772442787) (lf 3539307))) (node (node (node (lf 13490004101) (lf 109960223064122) (lf 13490004101) (lf 13490004101)) (node (lf 11812520100) (lf 1008923970718318650) (lf 11812520100) (lf 11812520100)) (node (lf 8634058124478159274122) (lf 7969759141945038684196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947)) (node (node (lf 5570207763) (lf 7895981166252251250712) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 126458199326806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 122059347443786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 119307817394313) (lf 9150449846254446313516) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414162721943142426) (lf 6051252706886319079432) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025195735) (lf 3522871)) (node (node (lf 12953329809) (lf 9150593965840568942644) (lf 12953329809) (lf 12953329809)) (node (lf 13490495683) (lf 7453178242589612261398) (lf 13490495683) (lf 13490495683)) (lf 13208400238163494748198) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 900803497418096664) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 8486367065097252634678) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 8191246163922941165590) (lf 127008023109831) (lf 127008023109831)) (lf 130857656139946)) (node (node (lf 11610988677) (lf 1116998269764829248) (lf 11610988677) (lf 11610988677)) (node (lf 1053937981793255562) (lf 8486403099391829803072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 122056931524646) (lf 14027448523) (lf 14027448523)) (lf 7986798647)) (node (node (lf 12147925139) (lf 117657945423896) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 131956831289446) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 122058944790596) (lf 53332287348761) (lf 53332287348761)) (lf 3277077)) (node (node (lf 12684845205) (lf 9150611975841031946284) (lf 12684845205) (lf 12684845205)) (node (lf 4228309039) (lf 7674701293364533772296) (lf 4228309039) (lf 4228309039)) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 8412724203990356328502) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 8191210137324945391642) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090855)) (node (node (lf 1695879) (lf 15033524320) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9150566950839874437184) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540187664) (lf 104465416306736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16712122584)) (node (node (lf 118208171532435) (lf 8634112137980363456536) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387137825643986964) (lf 8634112174264247173210) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136903761928345) (lf 3227941)) (node (node (lf 6375596059) (lf 1008905279020417076) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 90169349013516) (lf 106115691421857) (lf 106115691421857)) (lf 7181475939) (lf 3391845))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1116998268757737530) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 1310752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 202317723713584)) (node (node (lf 10805715085) (lf 1117012563684425818) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (node (lf 12470404365078690807826) (lf 130854635290686) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3162371)) (node (node (lf 48929945329673) (lf 11543199788) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 9150666053121420951658) (lf 105015642742935) (lf 105015642742935)) (lf 120410684874907) (lf 3522861)) (node (node (lf 10625612834976808763408) (lf 119858847760436) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 82473304375316) (lf 13356277955) (lf 13356277955)) (lf 195719848542244) (lf 3375473))) (node (node (node (lf 7379382255801213173892) (lf 117656804573242) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11812503688) (lf 1035947767908483130) (lf 11812503688) (lf 11812503688)) (node (lf 14027366541) (lf 104464611000356) (lf 14027366541) (lf 14027366541)) (lf 2023651)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 1704016) (lf 135804653084887) (lf 135804653084887)) (lf 3227913)) (node (node (lf 972861642219094152) (lf 119858310889516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581245) (lf 7010483398720960593928) (lf 1581245) (lf 1581245)) (lf 123710025162911) (lf 3473723)) (node (node (lf 123708011454617) (lf 900819985864540214) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495621) (lf 7305631311597431685142) (lf 13490495621) (lf 13490495621)) (lf 1108016365720846534) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1026920777309962294) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 90170020102166) (lf 56630687899719) (lf 56630687899719)) (lf 9076870067985174806694)) (node (node (lf 1155211) (lf 900825483422728199) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1035951066443415610) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13960249484) (lf 118758262374436) (lf 13960249484) (lf 13960249484)) (lf 1728691)) (node (node (lf 12013723795) (lf 8412535036313332006936) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 136354072559706) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 130856782774366) (lf 135804653068487) (lf 135804653068487)) (lf 3195149)) (node (node (lf 50031738707987) (lf 131952938975276) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 7674593206973476683784) (lf 35738356244535) (lf 35738356244535)) (lf 1008928926708908190) (lf 3408193))) (node (node (node (lf 1335443) (lf 1026904284635267079) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 8412616117599299239990) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 8781650060673777647638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856929895)) (node (node (lf 81605370723245044590002182) (lf 981894678989979720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 108863060230186) (lf 14966972619) (lf 14966972619)) (lf 16577781975)) (node (node (lf 810731505810817156) (lf 128653061865496) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840787) (lf 8855419057754612645974) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 122059079008326) (lf 66526963769369) (lf 66526963769369)) (lf 3490073)) (node (node (lf 103364831690900) (lf 9150666019036560490540) (lf 103364831690900) (lf 103364831690900)) (node (lf 105565935550638) (lf 122054918258696) (lf 105565935550638) (lf 105565935550638)) (lf 141302345441489) (lf 3342673))) (node (node (node (lf 13221568645) (lf 900818886352863239) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 8855473083357955145782) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 130852219371546) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994831)) (node (node (lf 1187857) (lf 15704612970) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8634103152771341254720) (lf 7449468971) (lf 7449468971)) (node (lf 16174948553) (lf 130853695766576) (lf 16174948553) (lf 16174948553)) (lf 210014640652382)) (node (node (lf 7896026202252887867526) (lf 8486313016404165951532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241173652) (lf 8634103170363527299168) (lf 103366241173652) (lf 103366241173652)) (lf 1117015867454455960) (lf 3260711)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 96766418878476) (lf 141300197630113) (lf 141300197630113)) (lf 15772459235) (lf 3408231))) (node (node (node (lf 1630343) (lf 1008906378532012039) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 14630469690) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 7674728328156437577760) (lf 14698504387) (lf 14698504387)) (lf 132507191877809)) (node (node (lf 11879587985) (lf 1117018061242564708) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 8634103157169387765832) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 111063962566726) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 119307280507029) (lf 1080958476085575724) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107986125593821334) (lf 5903651732698609958920) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 794715) (lf 3391797)) (node (node (lf 12953329823) (lf 131953475846196) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 118757188632596) (lf 14161600707) (lf 14161600707)) (lf 125909249589412) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1116992771199549494) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 108861718052886) (lf 113812943986883) (lf 113812943986883)) (lf 1630363545429098538)) (node (node (lf 1155085) (lf 12885426187) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 1117018059967332410) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 122056931524646) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 963853888912834584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 131956428636256) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 8191327250706466537534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 14698143899) (lf 8265123224305089069100) (lf 14698143899) (lf 14698143899)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (lf 6510338137) (lf 3547567))) (node (node (node (lf 872488965) (lf 1053925885017407512) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 125356540198966) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 7674593216869081333786) (lf 40136939708425) (lf 40136939708425)) (lf 7584211047)) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8043744292016778559552) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 130853293113386) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 8265105198911463276568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 9150621006130030886998) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509721) (lf 130855440597066) (lf 123709622509721) (lf 123709622509721)) (lf 3277083)) (node (node (lf 1302559) (lf 8043600170231632674868) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 82472767504396) (lf 105015575691422) (lf 105015575691422)) (lf 1153045214564909264) (lf 3490135))) (node (node (node (lf 11074183301) (lf 12080734260) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 12885426234) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819716) (lf 104464342564896) (lf 972891882211819716) (lf 972891882211819716)) (lf 8855513644349823500462)) (node (node (lf 2214731785) (lf 981902375571374166) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 9150639008433912496192) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 107764890763326) (lf 16174948497) (lf 16174948497)) (lf 17249018097)) (node (node (lf 18143619768341) (lf 7379517379178834346028) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 9150639026026098540640) (lf 1499191) (lf 1499191)) (lf 6107586635) (lf 3244331)) (node (node (lf 12819095707) (lf 8412580087702768582708) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 122055186694156) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15504007363) (lf 3391851))) (node (node (node (lf 9740205143286557491204) (lf 1116992772206690358) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 15704342586) (lf 11879637129) (lf 11879637129)) (node (lf 129206509461699) (lf 114359947362336) (lf 129206509461699) (lf 129206509461699)) (lf 132507124760752)) (node (node (lf 1204243) (lf 1117024658043895920) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 119861129461846) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1622086) (lf 52232775720983) (lf 52232775720983)) (lf 3449251)) (node (node (lf 88520954912905) (lf 7896071249239915102252) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 84671522357256) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6510338135) (lf 3359031)) (node (node (lf 10805780625) (lf 8855419039062914973748) (lf 10805780625) (lf 10805780625)) (node (lf 8338874188302428700867) (lf 5903651740395191353366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 810731504870522904) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 8043645207327418089526) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 1228822) (lf 127007486189767) (lf 127007486189767)) (lf 131407411765419)) (node (node (lf 11611021453) (lf 1035933474257108999) (lf 11611021453) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 7896107289032050409536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 108862791794726) (lf 6375989319) (lf 6375989319)) (lf 974935)) (node (node (lf 1243006692703223812) (lf 109961363914776) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132504104607889) (lf 131956697071716) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 111063828348996) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 10805797005) (lf 9150566939844758159404) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148511) (lf 122054918258696) (lf 34638576148511) (lf 34638576148511)) (lf 6510288977) (lf 3227975))) (node (node (node (lf 1409392645) (lf 94561892663303) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 136351656640566) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 118757591285786) (lf 48933703852101) (lf 48933703852101)) (lf 7449960527)) (node (node (lf 1695883) (lf 14630838362) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 8486484164185122619456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 8191327239711350259754) (lf 62128917192777) (lf 62128917192777)) (lf 25233924184)) (node (node (lf 100615985504407) (lf 8265123213309972791320) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 8634103167064992415834) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930377) (lf 122060286967896) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 6375612447) (lf 900818886352912436) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 87970325725196) (lf 175926223028256) (lf 175926223028256)) (lf 1153045214162190496) (lf 3342687))) (node (node (node (lf 1105927) (lf 900819990092513334) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1026926274868150330) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211803272) (lf 114359947362336) (lf 972891882211803272) (lf 972891882211803272)) (lf 1974385)) (node (node (lf 5436088337) (lf 1035947770123173978) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 118760007204926) (lf 6107619411) (lf 6107619411)) (lf 17248952513)) (node (node (lf 48930482233367) (lf 8633895976193365557292) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 9150666049822886068324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122610245066955) (lf 3391789)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 8191327223218675843084) (lf 5033730115) (lf 5033730115)) (lf 8634112179769926238370) (lf 3285391))) (node (node (node (lf 10268844169) (lf 1105978) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 1026938369496236090) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027415749) (lf 93469494558756) (lf 14027415749) (lf 14027415749)) (lf 974899)) (node (node (lf 1812127763) (lf 8486276976612030644248) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 128657222615126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110882003) (lf 1654858) (lf 122610110882003) (lf 122610110882003)) (lf 3383707)) (node (node (lf 720660063086346376) (lf 109962706092076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834533905444192282) (lf 6125039683181291503624) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123710025195727) (lf 3359035)) (node (node (lf 15100813457) (lf 8855473082258443518004) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 8191048005539336503318) (lf 125907571876035) (lf 125907571876035)) (lf 127008828350631) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 10201653272) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8633941017687197483062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 108861718052886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857655943338)) (node (node (lf 1155205) (lf 1116998270033264704) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 130853024677926) (lf 14027448519) (lf 14027448519)) (lf 7986667575)) (node (node (lf 10268876933) (lf 119856968712216) (lf 10268876933) (lf 10268876933)) (node (lf 3959857203) (lf 136354877866086) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 130855037943876) (lf 66526426882121) (lf 66526426882121)) (lf 3162391)) (node (node (lf 12684845197) (lf 8634112148975479734316) (lf 12684845197) (lf 12684845197)) (node (lf 96111964126363120197550110) (lf 107761266884616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123710025179345) (lf 3195211))) (node (node (node (lf 4630814725) (lf 981879282806915079) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 8486511180285328752694) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 107762474844186) (lf 114912455614661) (lf 114912455614661)) (lf 132507192090831)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8412724209487914467392) (lf 4228259887) (lf 4228259887)) (node (lf 14027448521) (lf 108863462883376) (lf 14027448521) (lf 14027448521)) (lf 17181909208)) (node (node (lf 118209782145171) (lf 810742494819418156) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 8855473103149164445786) (lf 169328347742228) (lf 169328347742228)) (lf 1117015867454570696) (lf 3260709)) (node (node (lf 4228112407) (lf 1026919677798334516) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 7010528436916257636364) (lf 106115691323553) (lf 106115691323553)) (lf 6778806339) (lf 3424613))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 13422362682) (lf 12282290339) (lf 12282290339)) (node (lf 12175328519692063694858) (lf 130852622024736) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1657386792661942320)) (node (node (lf 14026940557) (lf 1026943869671735392) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 108864805060676) (lf 14698602707) (lf 14698602707)) (lf 3187075)) (node (node (lf 48930482233353) (lf 981879282807029804) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 81372987424776) (lf 135802505322647) (lf 135802505322647)) (lf 122060489244874) (lf 3178801)) (node (node (lf 10625756950164884619280) (lf 123157382692916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 87970862596116) (lf 13624713411) (lf 13624713411)) (lf 195719848296484) (lf 3408241))) (node (node (node (lf 106507) (lf 119856096297018) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1053962166686400570) (lf 1400875) (lf 1400875)) (node (lf 13960298692) (lf 118758262374436) (lf 13960298692) (lf 13960298692)) (lf 2023635)) (node (node (lf 10403094675) (lf 819738698957897752) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (node (lf 122610110881943) (lf 122060286967896) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 972865490711134344) (lf 123156845821996) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058221) (lf 6125057697579801018376) (lf 12685058221) (lf 12685058221)) (lf 122610245099727) (lf 3522875)) (node (node (lf 123708011454609) (lf 12214288438) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 7453205264187376533526) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720846502) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p27339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52a03ec06100f9051e0318146828b018c0a2442380ce108a212c0670849107e033841e9b531a846d44d7187ca35c20bac04702e934fe0328d3e9cc738d40354dd9838e018c0b18dd89cc3174c016475b8fca1d6a718c6d50ce535ee36c8d7a9bdb1a8c35c4dc7810606ec1b68dc703111d366f6874c9c4f06ec7128e2703b938960dd805d06a238c2213c067084d371e1e8828a9afb161c2c4872f89be15921e8ce250e5d0f261e886c107911e8e3c187a28e531ffc394480f9b8e0a0c6be4749801a203c3a44e5f8112074472a4e5d87ba100a72dc4190a21396616d86548e2b12ac303425980ba0962053c715014d38fe02e8e3e9caf14e42db4e5581d6394e25080c49ca30bfc0624e418602031238ec7d70e391c3e0538e410e1d393e3c986f88fcf1f9c3c7878d07711f1e2f887eb0f8d379e6f380a69c9b0b0c6e3479f90021e7a725c08b059e03126f4c0a71bd204ba724c35d075d11d604684748f4b1e9425d4e47899619ca722c0a70e1e1ffc37c806c9c8701640aa812e9c831ffc3d284bc9bdf1c3c0534dc99b9209623f5c8030fd619ea500c38f1401375e067807180b201c2380c155019e0af4380472580b2370a380c0590e021ed43a482570012000c6eb470180b21c043928dee9bcf379c12d47818fae1e0271fc0f70372020c1b68351031238c4396c7210e591cd600680a70e6a1b823a9c7b50ea538f616a86549c77018c0ea84ff02891c4638880a68f430db405387a1031138e616a866a9c6f388c1dc4e359c160772719c6fd0e1138c607b812c850f0db41434e2f85a60eaa716c083050d38ae1c583b49c5320243bcc8030ef1389e39087389c4b1f5c3a8470d8ea61ed43864e238f721e22407c7b50dd51fd634686b28f731fdc3fa47178e2e029a3d7c7af0f72203a710c31f0675368e1da87779b461dda70fcdb10671387626586709c371a5c2b786ca9c330c7c19c4e17839e0eba70ac3231c270e641b84805900e20146db4e11863e0dc43bb88070fe21aca707c4a30189381e25785868c730c7c703425d80ba1c543a380a70c720972706c289014e1cd43a647458fde1d12705c7390dfb1fbc37e4e0982aa0772703c3391b360dc2702c8070eed380e07485a90401025603f82a70129380606083ae9bff36c43594dfd8e9a37b417b4d77808635da6d9cdb30d651c1e40087068ebf1d7c17b4dfb9a961eea6e9c5dd0cf6374c3dd4df1810601741048df1051237e63a18df790021d326f3cde70e8937960fc83d2934301746f8479b82ca069a3a0c041008606aa376c62913411b7e3a087490dbe1bb437c879b1bc91c4e38980a69bcb379403647978fde1e5a6fac5870a1537ce3a487b50f3537c610482589bdf01ac000812c9bdb20043b04deb893a0312390c7ef0e4137a63908de78fde1c4a3b1c6ed0ec53796002840a8e3f1ffc38f456b80b615aa6e1c06b014e370c37c4de38fae1cba6becd7d05e937860dc812c9bbf0b741b34ddd8ffe1d02395c8010e55376e15a82b901160b64107829c8f271ffc3c947a18e561cd640087108dcf1cbc3eb87a08dc71cd40ef456b81ee029c38787110e261b7c37186e70e6a1cac39081df031615ac0974dd981fa050a391c7230fae1d1a6ebc12d00d61c7c3ff86f89bab1cdc38dc8010e35374e40387e89adf02346b74dd18dda1d226e7c1f90b69373640487cf90061f3a6e5c0d703b937263a480a70dda1c5a0c9c0890325371e1048256832704140c94dc585ea1d7e053875f1b871ffc3874dc1815a36fe05783ae8fc7203432e86f18de21f8a6a6c68d0dee1b223bac08903250ea63468d4c874f0ea405f83a68deb1bd43ba4d9b9b361dda10cc21704321a226c7c37d1b1d36f66d086f78dee20126ddc13b06cd36e634786b09b6f1a343654d979b2e1dda6dac31f0d6a36ce19d8db18fe61d9e40187668ddf1fd4377878907691bde37b87f10d6936be1c086c289e71a6c20384f29b5b0ca41a34dab8d9e1aea6d4c6cf0d71369e34686b49b4b08440164da38dee1e126d0c6990d95367e1db83550f0a1dbe403876e8ed31da41db86ef0f1136764028d9b900e1d926ccc31d06751fb609583548e4f1fb433d46f38de61c9a6cbc8070fe136560fc85b69b271bbc3b983548f57201c3d543178fee1da2181c317060603126c8c21d05b60a5a6c7c1f5013206a26c6c12b09e91e4616c82948dbb0b5c14b43f387e600343c887ff0db9362e235847e9b131b1c32d8d87900a201c3ee4d858d320e3c1a94d83811a12941f284749b030de41a24d7f8da21afa6bec7410ffe1d7a6bdc37b0d8535e603384210d4e107a6bbc06101c205bc03e4d758fae1c8a6b9c1cb0b0d084e05b80bd0059084610882130d111436353850d00ce12942104d7180ce129420f4d6f894e11d26b6c6a30b0535ae335867305aa35a625780c49acf1b4c35f4d658d421af20bac0e100c205d4225807c9ac705c42a34d618a6e1afa6afc5a51abb12842694d5b85aa194a289c5130cfe14326acc50f0a1a1a9c2c2c49f00ce10fc1ee84208b0716140608582847b094411e802c9aaf0e0c3614d5586fa1b0a6a9c2150529354635985dd1a9f1fcc3dec8030f79353635986c90fe2352e40388049a931a4429086b49a8f2c3c28d8af89a8b1a4c35a4d4385de19826a0c323070e0dba69fc21505ae09a269ec2ef0551) (ReplayFast.packedGroup 6 0x120a41ac08d01121cba3b8c87b004202cc0a18129010e02244388f690ee21b0441a4f69804202cc0a180b5010e02241d28ded86fa07c40d447718ee20df40f883cc906b3da40d447719b5e355c42f88910d260c8c043808b01120e1c6f68ca517920d540ec87710ee606943b3878902220ed419d82a310693dae26285b69c2330dc654836d19ad37b63498323070e367a438c0210166050c7b2887b029602d47b586c107060df41c083a5011a021c008808b1bda21c444f8843070e32945e48283054a23b47088c7c9ed7021c0448f671ed337640d54f67810e02240d44f65810e02240b3816b03493d8e10d821d0d113d8604182bb0e2d103624a83db0bde10327afc2c903861c4a7aec6950d913d6e0e480c49eb3039c7abc1cb01893d562568424855f0b3c1578f53841e0a527a8c04500f9201640287f09e9f177c7a6cd4f0d653d060318f409e97014c73b4f499d7a183a7a3c65d1e8b1bc43fc4f439d8e351279ac6a31e693d0603385128e1b0a8c048870d1c5917e62fc82689e7f06e407b81889e6b14b479a4f3d805e024a719ce33012100f601e81169e77042c3ba4de980b637a2396c1b903121cb40974f39854608247164f3780a600b279ac6d10d713cce2e786a90d113cc605880af0ca11d3615d82f50e9a38b2797c2bb040e0a841444f2d839a04140a54f2b89f63ca625584249e1b12947864f2786520e041a34f25862e1e226dec3991b793c8e05181ac9e430b4c1d74f1d9e3a0f4a78fc4af1ab53c7674185b69e3716ec2ee4f198be61ed43dd4dd38b76374a78bc121068d3c5611f83449e271b4c3614f1189be1582787c6290d913c361f284209e17176c784c7bf0fa13c1e36786c29e0b1db419c4f038d0a17a2780c7f30fe93bfe33c85da9dfb0e2c1b94efb80fe020c1554ef9849a0d2a77bc13b0d56145277ac6ab06c93bce36b83130cd93bc636a86c29ddf01ec0c04eed8daa13442db4eeb863a0e3c1aa4ee986f21b0a773c32906913b961bc83469dc711ac2b24ee183e616c276fc77b062e388276ec5690ac13b6e2e3861a9db307e41e64ed788d6157a76ac5cb00593b4e360866a88af01ec22b4ed18dae0c4c1e94ecf85b20eaa766c6d70d853b2e2e585c900593b2676285b49d8f388c1db4ec583ee07a406242ab85de0aaa761c5c70bc93b0618f83749d7f02140418eb89d7b1ee43e84ebb8f721ad275cc5bd0c25385e16c8e169d6f021424a879c987b363c1be80c5010e06a260dc3dd0882107a5fbcbf70372306a5fbcbf717e6070461e4bf7837e06ec0e18bf6983706f40dd8c1a9c9f102c036ce4f00d9394e0e580e91ca53ad62e6861a9d6715fc758c4df0abd3abe05880af1bde3ab62e68650825b06fc1a8812c9d57137c2ba855e9d530a84103880e9d4f075c2c44ea5814606a2738c6531ce21942730c5d51cc13a8e02782789d430fa41f386888f43020c16287a09c4b0e041a2472386a2389439182569d3f0d440788e4d0e4604b274ec3c7078a1b0a74dc49f08413a6622284249d2f19f435d4e9586520d12749c06303a60312748c5a504013a3e0ea81429d1b0b5418c8e8b8cca1b0a744c5c70bc53a1e6e88e4c8fef00bc3fb4e858cd21b0a741c2d303ae3952740c1d71ad11cf610382890e7a08c273fc6530ca239f62e6862087ab0f542044e7b8c7e031273cc0fd029539de1f084029ceb12bc6f74d6985c235a2739c5c70c4139c62e686029c17382c0ef4e6f8e52062a38dc0f3005e032403586fb0e36045a3fbc7f700d539b618f836e9cd7127c20f4e6986721d9c3c383b49ccf02bc05683aa9be303dc6f846e38f3a1b8a732c11d046a00b2721c1171c631c743744e118c42171c2ea82529bfb07241d54df18ace062a6f7c2e10ca5379e1ec85da9b9313147184dc781fa050a407c2bb1bfa0a22403c2e10755200e0138107068e094a1f1c78d076d0f861f183e10d1120063b787648e7b1cf43a747ff809e049a3fbc6fb0e0e024a1b4c6ab06c50d861b0868106d11fbe6f9840a8fd30174407456b837a15aa3f2c05d1b911f6e02e8de68fb31a4c708425d8596097236fc05f0dbd1436286850e8faf0b146e3428781060a1a3e9c1b31c851c060d987008f9b0b0c6f8406d80b201b2035c05900d501be02c806e831302040c4425780ba095a144c0830511062e040818a8817017c205409180fe024222ec08508b9102602f8408881b017c206425b80ba096a097c05b025d04b602d812c88b7021422d445f810a117a049c07f01250a2e041828a8e4f1fdc39347c98fee1f223d6c7f70f591dce3fb87728f7f1fdc3df475790061d5a372c7ef0dc91cf63f7873c8f3b1ffc6f7478f8ffe1e723c6c78f0f191dfe3c7877e8edb1e3c3b6475d8f1e1d723e5c7e50fa51f163f287ca8f831f943e0467b900e19ea3dbc8070f991ed640387c48f071e0c3ed47b38f061eda3d3c7830f4d1ea63da87d889bb1f5c26e473b8fae1eca375c7d70e751b8640086e08cf71fa433d44dd8f521372006c6eb00191ba6374800c8dcb1b9400646e18dc20032731c0cf00b2398a726c05d1c99378607b805b1bc136460458d908dbb022c36e479181161e426afc0e91abd09a60328268853b022c14e429581160a5214bc08b052d0a6604582989aa7022c6a9429b81160a6a210c0670841050e03181428293018c0a4414b80c6)) (q (ReplayFast.packedGroup 6 0x6c007814d024e36bc2d585a70b4231a40aa8c1d0866308a634cc6d086631a200fc01f1175406e0338cee9aeb1fcc3b38d988f33348c21e8d248f2f1ac433d87f0800f1e643cb8d750e26001c097401f8b1a007c60150198b8a179280bc06500c209e280ac6830cfa14427eec01b001e36bc0934c9d993a3b3410046058ece0cfa300c6050cfa18026e1c02f1b85007e5f5801f202605c47ee501380ce4046680843519dd3f76214800b0a8d007e214800b00c6007c0a685250a8e3f727f1cc0d02aa31427eecc1302aa316200fc00b00c6018400f817f1066148c680401f803e10a4005853e99c333942178cee8fa733a42178ce0803f3f9c21487d319fa10a405e80ab09a610bc0328061003e003c67284031fba324413d86671fc63422807c47d17a11f4e274806700c633a46078c53019e403c61980f70fa635d437f806b005e00d45e5847d19bd403e0ce80bd0156134c0328061201b3a1413d4fe780ce3f9c6774cbf994e0a8c65f50078ab611ec0d24fdd8d4e3f72801c68d0d8d3ff6235861a9feb028c2434fd9840a3f627f3c43318053f8e2f788c29f170e2c6db4e4f87b6116a693c7670671307e2dd85da91a33e2c35b48258456177a40dc0b9015605341008fde8017401c7fe88d11036002c29888a1017202ac0a68201104a300e0308b988017002c40d88b1025602e480380ab029a080400d800f183e216a005c0b9200e02ac40d814d04023f9c05e80b900c6300a001c00b0006393a601c5891805307e80181271fbd2096033806308663f8c60f481b91a2206c6938ffd017a02e47fa86cf0b1214d4412481ba00e3ff405e80bb01723fcc1d6881b201a222440e838f0a6a162466c481b8172401c05d83ad1ffa02f4298853d1036162440c838f19b1403640c853d10ad402e1bd830d07a53f7e03180611fbd4026219843919bd401e36986bb1ffe3412802c6a51f2d349e0338061200a349a7fac8d100c21aec7ff8ff5200b10cc5d34825904a12dc41850038d4a3f82734c31d1cd140067828f1a9ff702f405c806700c616247fd85869fff02f405c86a30b1123464688ffd9ffa34126c4c6950c5e36227fec0bd0172019c03185890b0e1a8c7fdc4df0a213e667cc806300c23fe65ca815716c53f7e5ee8fdf16be018c0308ff7829e2d8a7efc06317ba3e660308b7a97bf006c0078381024d2f765ee8bdf02a22fe2756c151182134ee0aa8c5a993b02e4055837d040123464688ff7029a1504351814d017a02e405586bb1f2e1b3c10084d31fbd234664e8ff7017202f429885891ff2019c03280611fe63ab44688d331a76199c13d48d1817202f42c4806311a132767fb80b9017a14c42c48063193a3fcc75688d190d63e644684ff980ca323a64ec0bd0176019c03285ed0ca6327469dcd270bde34ea7fbc81f1fe6216c7568ff3017202f429a85890a7a02ec7fa8ff7075a33647fc8ffb080e22c27fdc38f11113fe61c788989d5b02f405d806700ca1a8435d86030c0a1b3c7564ff7817202f429a85891fea3e5c35088b11fee101c4614ff78a7a22827fac06719d93fce05d80b900ca018c1b086a51f2e0eaa7f8c38f1b423fbe1da8fed8f1a2042791c3831e453fae1108fe985ca09da5eec15502b62f727f3c81f1176076c4464fe580ce018c0308c0f171e3f8e0aa8c529e073c0c1a24fe180ca018c19483669fbf018c0308c111726055462b4fdd80ce01947edc5c50c053f6615e87e48dbf1b7c12c4d9f837206ec6cf4fd7821604040d34fd585960962020c04101b601f27e9c21308413f4625684209c93191c2e685fc8e1b0b747244559816202bc32a42878ab21dd20c4c36d05460a1c0c4800100121c32143c7311bc61d4c385828700060242386c2bb0e193f3e2708fcd87da1a220b1c16302893f2e2318eb28f0717bc042860b04121f9412c87cd0e960bc43c1863a9f93076c7e3cec70d6d3f160c184590ac53f0e0c183709f831b5426585b69f7f1fcc3de85da9f7b1aac3444fbb8b7a176a7dcc46b09093ede2e285e29f6b1aac2854eff9dfe0cea7d9c46509053c2e31485bd1e1618327d8c5bd0f761edc3064faf8c4e170430643ff8706028c15a43f787ee0ffc0164fad871e0eda73ec08d011639f27d5c3cb05ca19727d4c7bf0fc13e9e3508f969f4716f42ee8f059e0a1f0a463c8c710793e7e043808b049a0ada463c08701160c1411f82b290bf08fc1a6483d90f6217c7cf883d07323e8c14188c69f4b0234045867d0c413e8e05a80b301160ebc6524f9f917a3e7c41a856711713e7e45a8f9f0ad223547d0c08d0112158a7cfc85f09d202dc05a80b3075e16247cd4f9d8d421aea7cdc39919b123562b8856f11a93e660958c149f2f1b4c35d4f9583fa0f4a463c8c71f1302340458e73010e00940088f889f270c4c3394ded810e02246f64f918c4a1b227c7c63d0cd93e3612385e49f171fcc3b38e209f13121424184c508053e1e3e0876a9f0b1fcc3594f8386f6021c045830d05693e06043808903553dc61be808701123dc27bfc0b71efb02cc0468089106a16242b14f7b862e38627bcc39907513dde3f987671c313dd604680870996120a7b9c5bd0bb93dc60fc81a88fdb0a0c307469f8d3e1fb27b7c28306ea183c3bec7cb0ef93db63498f6c9b27364c4054f6d86aa1ad437a87fc9ed309c41e9487189a6) (ReplayFast.packedGroup 6 0x435e0ec83b8a1ab132c2d750d3899619aa720c3151c814346263866aa19f1a9435d50cd85ca19ba865c60104de1142864c22b218f0c7419c4fcd87d63f32862c6cf0cd5430e1109018a1831704319860ca17f076482750bd8cfe158285dc30d0ce542e624d875ea16f0b9415850b584ce180a859c63313a10fb61f685d6a163060c78850af8d4e17f2856c6331eb942ae254865487c70f8c40850a9871e28aa454c0011151387e18e8e1e893b127426950a79c420cec18e8a06a14b1a9c303504786f6411a82cd0590d69428e23a849d090d3aee3468eba8f7f1f443df8fba9e870e1c7a148af800222ba850c0011111427e1c78f42a13b009c014829d018611d284dc1cf075542660c18ec0a12f00a400b8126a12b159c551509387f63fd2848c4c90189423e36886c2a11b13840164e379c6e1ad2845c30905711f763db87dca1131a641c786c8a10f079406250858222060c0d5508387da11d2840c4b30b6941fe6cd8e6ca0fb0e2c3fa8d971cd936c67108db10fe941ee1f683df0bc541e610e820f0bc941de832903fa07e202a83ac6830cfa142a839c3fb1f6d41c63178d4ca0df03a4269506d9c3e1ada835c4a90ca1404e34690130fa141a63e790678fbe196a832c6950c5e1b1a831cb210c5e2c6a575c6290c662baa830c1eb07992d2e31486331695417e3148633163941762b6856f15dd416e28d852315a53f767ee83b8a0b318143f9505789c61a22829c5150a1604d42a34b4fa0a62d3a82acf250771414e2b68b42a0a3388c359504f8daa16d2826c01d01760a72825c30b0571201640286b4a093101c2f85047860a0ae22d5c5ab15d941163148d4ca0870ff42434d759aea3512820c7cb101a1b225f6c401049e17a25f4cbe117da1b145f4503f8f721fd281ec1fd0a8940ee3178f5ca07307140625037871618e2424c001109140d612185eaa067090c2f2503185b619ba817c17b089605da450c001114140b625b866082f301ec0bc4215842a0b5c14e502b8a362472221c44304ed40a618382b8a04f18a47bc50258732385471486c893ef18cc4fb4fc98c5e3de27afc2db0ca11e0e15d878283130afc0c44e9f8a4e3f226dec6991b7939961228e648f4306ec3d0480381fa200a0cec695033931b602e8f5e8e4706fc74f40db85921c8a04ac08701b500e601c809498d331a4636472d81ee1cb2756c1d11d593c5e1c08f16a0171b5c8054163838e058a386c1d30e1917e616f85f8a0470e3c6d04d618da23582143c1d1050d3e7e1bf8f9ea04304847934d918c2a36426a9c2d71aa5407e0258252800717bc001501d8102020c760501b895e0b6c0624c1b895613ec60d50138f721aca808c569184536562628d94a01f14cc289500d802600a42014fe78d0a180a6b4c6611e8a1ada36fc68706cd000e00186de8f3333dc684860b195916ae317862915d101ae3cc85aa805f00bc0354287821a0a1a06dc06101b635a27eac2050592095a7dfc5d1005910d634684349ec30f747354e338dae19c236ec2150db901ae0648e3300d53c66086855d0ee93ab6253855b0b0d341e2e984690c3533861c18ef08c9b0834134464b8c96030c3264c9d8b763c6c3178f188a3b14742908b1098071a3c2dd8fbf0d651fde45d851b11611bde2f78fd48dcf116c373818a8dc3158423a44358dee1b1a048ce2d0ea63d8202bc1b3019e00c43fb40018002018402b8091086a05440a98b94886b024480d806300c22d8c21a8c128123000408880571fbe0534030901b0852018c0488b6308663ab405e80b9015616a464e84d28123015c00081511805015e0308b992036019c2198057019233848078cfc80af0004018806b203610cc00080310176019c032806300ae007437c86fb0f1e1c1c6708c91182e33f4078847708fa33dc5e8849107b6117404886e10c120a7c14b8cac99eb341c67a860b19553f7671186b69f3315340c54f8785de0ee2705c1b31cc537a60d980cf0fed1b8604182090dc100060008c0297c710ac5cf47f782aa382c03547e58ff21ada000c00100ce3382334c20504ad169e1418d40833b18bc2f8401f80ce018c341867d0a29001e317838f1eb9000621487e5003e02f4055806700ca01846f4847708fa00045f18bcb000e134c2d3819d2019169e0338ce70ad230cc2b18555116d001e0308067171e03242d48fe50fed0006601801f092e37a4214847d08ee1f9405e80ab00ca018c02b8beb19ee305c6488bd1010a070427880c90b4e134c0038cc5000205347ee86cf0a8d001e0328c9100c6305c23b8cf700ae199c3348d091fba0b2c206814d000d169e2d38fdd0a5e22c26f4cfe719f934ce34886b48003034415e879d1bd21be4000806a8fcb019c8088c028f331f943cc4c6d9a2a10ec6924c69885e10d468d47e5886a10cc69845a184121f9200fc5a12026007a4d0cf870bbd169616189a0803f16840338061003e2e840308ba500c21692611c8050fe916ae5c78b950b4b10c45c9401f803e16842d5806300c216940bf8f99103d30765d0842d173d2f3e3498ba79bfe36622d5c061174d1686601801f0b4210bc21c83f100ce16ac2cf8cec8b57019c3e945a1803e2fac2d0859f19fa019c2198cee8b43019c2d085ab1fba05c462d45ab8b56169c63445a180ce33b42d084331a663474067847d0fee2f3a2d0c06700c6))) (q (q (ReplayFast.packedGroup 6 0x1b1a917c1ad035607943ba522da1120e2c502856d140548ae5448567150536ee3558dbaa453028c241522782760d82017cb95005e2f32912c1210699488e34383629def151c77b853e94030e2c5005149a2922ab2524c6951491486690c8d4c926f0e2c1b7492f95e215c457e492d925a24dc2b8892ea443293c1cc8a12a43f0e3c1c58a0ea43b284c7bc8a4ea437063c2b24ac5957a15b45625219a4020e2c4ff52158d4a4852080c10102061a2290bc1a901620304100521586620d8a909c1cb0b11421e0f7908682e306ac0b887fea423072c0d34171835205c40d5507f9c320e2c83f520f84020692557caaf14a940ce2e39032a41b3ddc3fa520b871640ea904c0630172481e1d58360a40b025c0d4520389ce158281fd03f200548061c78d4ca3ff148449451fd953e148448851fb871e0ea28fcc9770a5223ca8fbcadd0a52249a48ec5291239476601091d8a3eb25ec29088f2a3e72bdc2908926a3e325ec28f8976a3df2b7428f8af6a3db2a5428f8a9ea3d71a9c2ff49a193420ce2747c5111d1e142a8f4cf2d034d184e13f8612965f1a54597461388b2184a8f3c22104e5479612f8366a3c70f7421151e18b7a18328efc27b1ea209d26c6c5711b1946d629591b4a3bb46f41a251db871e0ed27a3c6291e8e369a6c6c4d71b193bb629c8eec9ed714ac7b551d98022049c7c051d785de43f2824c6272091419e3de9066a3ab0e3c8ea44f58d2e13d436351d58c52474e1778feea3a33fb436451cf8d42473636885370d71472e36885371ed542fe2b490be9caf131472b4afb89ae2bea266c4c508a9130626684c10189472628d8af286071b5c18183d2a38f11ec0d551c58d4e1a247dfc5cf1f7d45ae2e8916aa38701ec13c47afa23200b227ac7af09e9470681f9134900b1a3440247e58fca177215fc2bf01b237127c9c4c71f25439e36b90e69d77386c75d880a95df146c57751bf8a3625ea8dec235048a00b28ddc6a904ce173c2098602a37308846c051b7863a1a6439351b58832113a8d9c4e11e6546668cc8d3ca36303643a647e58f821f923dfc7bf233946b68d686b681230aec04847978d261e5a8d7c6b1235b353c7b951ab871e18a4872473b814e1cec2b951a9813e06b28d3c629208146561159194a34b060c0d351a39bf63dca6e6d19d1b9a1b328d0c5310d79458e1779162964f15b42b78b26a33f408c6ce90c6925b15b42b7892c955f15b45575041a08246762de860ea33718cc37651999ee61d743e14fa384563e8a3f3c7e70cc10cee792833aa32f12a47e68474a12312fc8485195863a40028c9c673232309c4228518f8a1e14442558586a31b069c0d48049024d462e05885888a4b149457051898212051a8c3c2470bcd46162708688a30718a4898518188b20fc423f517f824a09441a5517d8d761afc3518540a2f7112c13c5179809a06aa8bbc3f70bc545d6314908895cb1a54572517385de19728b8c4df225945be31482ef226145b613f860ea2d7098430151698c0609b42295167863a0d528b2c6a90832180a8b1c1db07714586314865aa2bf011c13b4495849217aa0e0ccf31a0612540e0515d87f217a27a4cf490d65456e349868f146145661fd85e2a2af1a6436451558b82454e319860ea2a3159c56a514f8c520ea28a6c31d0d260d4a8a4d1491545452e4f489df0a46275a8a4c5231529416e253858890e3021c04680a9016e21c24eec9df116f159c4ee4519916e416c28c51478ace2c128a2c8b7123224ac8a1c51d15f545060f881a71e5a05ea45bcaf11622147c56b47838ace22da0e0ccff1a06304c6758c8d198232a467981c10f05146657d851915c144fe2e086270c1d44f630185fd04ca194200fc0b90b0e007a89dc1c9034d44e631484349233149c28d852312313d9e05480b304023d9a89bd1370a4214a457151379236147c49740dd834e06ac06e8200a147428c2424dd585de0ed20efc1171baa077a89ac629200544ce35482670b8a17fa557c56f155d3fbe7f786c89fa7172c2e28fd2a2633d1c3fa512f8c5e196a896c6030bfe107e256841ea25742241c78feea25309b430051278c52183433a86c8a24b14d46b251238a7a3592581cb0d0ace2c0a890c4b3089d3d3e1158d278d1a349a782c2ef045639a2693c7f51aa21fcc33c8d26904b08ac7a788250cee3c1288fc7570fe544760a18514a2370e3c70d51198d5217443444b499676159c5a44b2d8ae215b4596511780fa09f288acd4f0d61404e80990c0a227172c11b85e4a2230684243510f8b8217c2886c2610ba2087a885c4a90cdd44261c791090b32163c1db8fed1b4144261c78d45213e1fc42c991079a963682882c633218237347ae4f938dae3e4a881ca2b0ace28b2880c97d0ace25fa377c6ef0d6543fe31282e50ce143f611590fb871e39a27a6cf4d1f75435e17290d6a12b425455050f9960e159c58850f795fe159c58450f5a182373487850f380a6100a878c6330d2a1b1a3cbc31d0f2d43be2638ff48be3101c28f85f10d691ed63da87f08be31fe43e285f0a1db08ac875c5bb0d1e3542874c5c10c66412276ac5eb0bca100476a50e786260f2a71cce390ce543967f790889c7b38f433950e38d520d9a85ac6a9216943861158e1f9c3e351286fc31501894376312866aa1b71b3c8674e33862638ca86cc4cb0b69) (ReplayFast.packedGroup 6 0x1b0c17181ab034e11f43918169172a335c6548cff19e630dc67d805901a6124c3d04723874e05340be8cd71952304c5f3826d0e4632324fac67f0d02043a171c119020a05f40bd826d04e2065c17149d3823211ec5e281ab04e204140be45f9996e444c1fc802d0bca21246228ccb0bf2198e92192508bf300b409a84e30232088414d83a70d8617e423e84c30cc648cc0d581ad0b0e060c08581d91ab21a2428b868b13ea1ad43f987fd0f1a274c94949f5944627d491549d3a4ce280c1db45f9890649ac04c813509c6046414d814d03b2065c0f2810f0d02463c28b817513a63a3413d82df0bf2421c257905293a70e9c110866f05ca09ac2ff8c1924be1a3435a87fd0f1a0ee491d8e1f13a549ae1d3813509c6046411081a724923f5c0bd818304e21a2428b84fd0cde189490e8a23243e48ac31c89e885c7120c0d684c30cc60b8c8434ccb87f22124622847b178a11d46b79233060212a41d5928c996f100424a4849988a444c2e385e30bca10041108edb08f611dc2328cb701da482442440ed811a31e491980c5210e0c540764cb7860219043374c4586fa3b325ebc6a904ce44b2332c3150602199244fc37d03f23b420c4cbd7196e332c6228d0f01960622442c38b136d21462a3926b0a7d210e4288843110a227c92d88ec93eb40dc4fa521d886a353490e8fd107324a42959c5cb046e097c197821ea5630d8413585e5255f1a1433e8364a47f097c10f46659d0a199491f52ad80fa09e2597c68d165d4aae2b485b291ff0e2c47f52a983ae0eaa935c13b1dea37f40bb4129a2964524939919f100215a4094926a9d67157c2b28eb303a20312454c6a90c05212642490a1115e000442b88a9071e467c18e8e1f0b2a1da2076c07701d949ce9398a36a54f172c11d85e4a54b07143ba47ff835a06a407f87fea5470144093505d832204640d54b2d965a417459a52a18716280a94fc4e107dd49de0448775017200b28c2c6ab2309094615b82b905fa0a7211ec25104791fb62e087ec9f370e040d681a9023a3e6a8f5c3291e653fde14182a897bb2f745bd8ff716bd442e15083b4a0f70a8473650578d4e415a7cdc08900593bde2e390190c7a3b6c30e8d5323d5330636081ac958b047c02a4a23958a288c7cd8a5c99430e2c9154bcd995233041518bcc98f3023493b401f8d0619f42e58ef70a2a1dc400f4c758d8219b25e2d07b08ea2f06261910a97772eec6508bc5054a31e25ddcbbb05420a9c5e04bbb97760a8c63a529d84fe3bf24a5c38f0716252a94dc38b06e14a669218fbca52f1cbc2b1929589421622949c7790ece4a4470a8e1913514a464da8e1f13f54a3e04685eb1daa11dc0c88ed3035145c633f9170a3d718048f58d70a51b341468486c519b5480e0c89202a5170b3c14c4fbd89be3ef277bcef71f694a2616782d50c394a1e1678294a50b0a0c1b75283870a0ea2940c1cd028932f665e8bc9054e31f293fc0530bc549f6107829aa4f707340828142a4f3073c3ba527787be00b292cd25914d133d6078812e93f30b6414e49f593e227d467a89f8a4eb0d9c1b181d3028949ce516852314491da63b4833894931b2c6d08a48965f1a5c597423d870208f2938c3810d0a19f480a8f17068e142c0ea811d0285416e82d8564a4df065c0cd8180a4db0b8432a44218956108292fd25f13113bae34c8eea94ab29542b68a52a4d7145c2898518803f19f43419053003d49a63ba81a6a4cf0e2c1db4a03871e280c2b38a049db7171c76d8621041e4932932c3291f79498e233847e9fa3285c2b68a189beb02fc06184211be9007e109801f00592c1e74d8fd10cdd2bee57d8b069003431c4008eeaa4c3063c2b0525f955a29cc59189e924b70a0c83f423d847a492c92d525d8d52490c3445241a43e490292dc11d068d48e61c589fca43b1a3435a84350fe215a46a58eb124591ede3db860ea4330f7492550b3a47242ca89bd2192439246648c9136a4b3148c52f5257955a0e2c539525586ce494e084868889ef13dc27e8210a4a31aac82b4cf58ada33d2927c5e50d0a0d1283cc5c70c4241e4926c6210c820a52387c5e50d0a17242e5834b058b047401640d18cde3f4433986d50cae179476a86830cfa364490890530a3214fc66b8cf319522e546608cfb19fe01ac0e182c5010a124c02c80d10e1d484690884af03a206442c3524b86560cb40165243865e490a904c06501764822655d24902ee04e43ba4c398a0613e4344472d987232ac60a8cd906da1cb2924c13502ed491e2be904ea46f47e42925207a46e195406082130266481a91bc0bb05c248dc01652459a7234de68886c51a6d490e198802c9927066c6be4c3b922e149c56b4c19987632bc6498cdd1c7e3062908c4af1afa02fc32a4cc38d8e1b3434a8a9107162b3262dd21101b91c066478b97198630543808c5aa48329741cc8a22a0bb15bc594492fa0ba24ba292c92b0a4a2c4291fc02d248248fc2585241805a03140f2818d034d48fe2c1923d8322159291ac583246a1622859c435184648ec1cc90b2a477287c3198a1ca167296c3198a5893a742cc4e952398fea308c3f8838b071e352c50590f1141148de0998360a46b063c0f281a6a3fb47f45565233831a04640f281a4a4631aac27183310d1113ce26b857109e52abe36486c707322aba916c6c9245a)) (q (ReplayFast.packedGroup 6 0x373a04ac1d7012900e6065803882c703f40b1456b8362367a142c2850fd11036040856a84b717bc2068df304b51bde2f787ef0ded01160228da49087415471047a1883214cc22a430b86160bec0624771808601f2396c37f1e291c8e2f1911307ed1b9e0748e0e8ccb3b1c35945f985aa3d6219dc33b24cd178671e866a8a1717147c6449780f604ec299817c88bf2b742918b0c85c72f9c5ca81511825025e04b904a81df013402881a481a302fc0608650803f007c1c08247249d007e00f83830146090c845401f803e1b542658c450ce619ac172862501de034485088af000221d4346813187163fba077c6d5099638e43358fb70bc611fc2e390aa81a3007c2658f750daa19cc18a80ef196e444c1fc802d026203442a241318daa19cc18a80ef1c7219ac0f981190a5e413c6b584af031a48cc098847b13ea41e432a90190b8a09ac89640ef8daa16bc2db81e91ad5034636a84cb0ce60c5471c866b1eea03442bd84a90b6a120c0d18ef081a33b1492380c4805f021c0468484803f22840178547188a32dc88980d11f6e17ac2f182210b9203bc00f82e302791086044808d0ac90b8e33e86830a8e20d42859015005a15a409f845f1a01007e0688fb70bc617242e3802f0a8e32dc8518099003e04f20e0c547027b1464680412998d22e9200fd1130bc617242e390a3010e00b4077867d0d0617ac2a38df5003e070480a8d6f0c9a477c09e8e5508fd03be7868e9b08fd03460178547188a32dc88983f901a204a434185c70b8a17842fc80ef24060644210856508f6118c0e08589017e072c32a928e838304fc80a40ef8bf219f434180d10a8e199421181c105c6160c28c80ef0a8e33ac67f8cf3186e125c1ed8555037a1b9a38dd15115ad0b8e23d908305c6485a0e0c67d0d0a04140e0836b1cce426c03e830104ed17e62fc80af0602445a332cdf50bf204fc28884210a1d17e613492ad062a09d222fd14b2292467c93941898d52099c0b8c13f06cd04a62f28221005e31140b885e50442444c65b8c45005e0fe406880211dee3b6c78681350a3214943468663025105c60b8914b2292149491b91f724b649620b8c02f026b151c68040d1805a4a8c0448087015202cc907402f914232dc889802f0bc61a0c34285c901a2199401682131ef9034601785e30b921a1434191131092311465b90a3010e00b408c817101a2043c09981350a7e160c1d3845f0d1a369c3f88d4b248a189421a922d155e3f42068c1190bc617248518cb7031a04140cb81890b9219f43418fb70bf211fc2618e9b0b0e007a017ccb722260fe401786830d0a03443328c79005a02242b246658232480c0c8810f0aca04d409884630b11034601785c507f221246228cb701a2008405980b5016e3f4c1d586550b0e007c29f85192489034601785e107f23b540b880d08bf3360c6b7851482e3046433e86850d06145c28c8135231e063408740d1805e17841fc8ed50b8a444c424829b196e034423e84c3099e161491980c50b0e0c0400f853f17764402076c13306cd034601785e107f23b5408c85c50d0a1a0c4248c4501da043c0998135074e05c40688ed30c4a160c29f83a7226e117a068ced5026a108c08c8cb72226069c36181690cca03420b8c47b05c606aa076c02f0bc20fe476a85c50cfa1a143418849188a060c08280ed0906065c0b8836703830d94131909a82e304640b881898a7e05ea0b8c17105ca19bc58392110a2905c60b88aad220232840e083b482e31a3435a87f30ffa1de43c6817125420ed20b8d0b31fa2385452a40ed820a06341fc8849188a2f146c18d6f232e0c0428a83ab0a7e4912017d11310920a6c62285e501da0224043808d0166120c94b802f0d8208844218171022206248a5914924b222e419f838b206e1d946a5854d1b6d0626427868d20b105c60438089044206940ec85f9016e02cc2c380b50756023404481710312335c6548cff19e630dc1b6855510fd06260448087034a02cc05a83ab0a7e3d940ba88510d56489c34382670b0a14520b8c0b70166161c05a83ab011a021c04482210ee21a346d387f11a9605c438d818904e205f20c4c0b3016a0eac04480b70b0e1dc45fb80870cda062431288d5245a2abc431471b9a6e48720b8c1a50a7e05d40a684e90e5a088490e86250d8a2fa46188b8b0e362f22017c0b30112023494b8087004208840a68171245e06a47428d7703b2021c421802f0bf3452c8a49259063e0e2c3b4402f979a00ba22fcb2d155a487c687441f8602191433741c18f0e1e143bc8d4b14e6292477e8283169d03b665b911307f200b42f28849053631140e086c1083e139c0c8856508f611dc2318e3901d9107e07782e30bf214fc28c85830e4632a467f8cf3186e124c0de855503161ccc3d1845b08be0f6c3058ceb083e340a391c119020a06640bd45f985c61b0408c82210bf21c8c23e81a30ce609c49244723823204d44fa84e3090648cc0d284c3099e463c0628175060209ec16f866c8bf3138c360819f031a042c24192510d12130c267868b018a35e418081290cda189490e925e85c711dc23a84a91da5070665b911307f200b408c81c109ce06448e38564838332dc88983f9005a04642f28849053631142fc853f0a32160c4e982e302662f5c0be842304da09c490381c085c7160c08c80ef074e) (ReplayFast.packedGroup 6 0x195290bc02b00520cca908c267061209d2907c23f109d413615b82b9209a392a88ad1151f753c2e243848307e21164785457788c615dc2af52078116023473951d186fe08fc15851c787164744933486190c2499a070c0e11ea1468e7c1883c882b105428851a18d2637fc86351998cf20ce28cbc1f90b6519963498664a31f148c584517f9616149c492515183e20602180c30104c609ea2fcc5f90cd544de18f828306e9445e8d18f0ea17b173430e50b79922305c1a88cda9e9317043138f48a1670e1c6a083b504fe42da855c2e5119d42861419198a11713ec6b843eb87d6155c23a5083820200b283cc2211aa1198e331802c8bf312bc2fc41df895e129c75a40f181e206cc0ef506987320c8c1b750618c52183a82cced1233941562578fc2a0a703fc0818560a09f132c23f504b8c7a3ad27ffc08b05b61b9a7fcc46707dd3fb633f92229fd71a9c8b58d6f00593fa652c83991439000e24c80029fc30b6c14e4fd3893e10926d1cd41070e368a7e8cfed1f593f0e170865082bf3fe40af8155182504be07b812e9f570df40d44f8d9ec60a5217ac2a305760bd27becf630f212fce0da8bf2887f10fc7b0440b87b612442054f658212052a78ac4590abd0dc619183709dfb07540a44ef786ba0f22768c20705421d32763c02b00520ccc1f046bd8d4a1af275dc6d10b6d3a6e06e81c7034d041608292809d1b010c0934e858292051c056801300f9395625283e5084d0d5e02d805d06ad33d602082728dcb1c8437284d919e9391607e81469c7b074c0a44dfb827605fa6fac1f11be70df47684deb9ade490c6dd4dcf80a6094a6e2c6a32341369628d8eba9b3f492c016811b068d364e300844704f51e8603d87a09af315a47f84d6f8b9e106c3014d598d1e18cc3634d3b91e6149c4bf4d37a3ea26223d8c57303161cac3d845db8cb63ea42ed4d0f8c5e3c6c5f487bd070a1f7c7d549d3870a274a685c5e308ee49325eacd0b19922f543c882a31969340e13386a919f717342ff42bf891a070c15f4ced87460f22675c38504aa0d8a66bc7c5101932a61bc8e9499430de4647c2471d293236239855e91af099c13a439d83860e7446b4c3786261b5c1bd83ca98331db470c4c1586261b5c80c86730cda179425185c70caa0b7c13a4be9a07637ec78d4a238452386246dc1f10791235e06c848d1b89233e2de87c10f96288c2ee43cf8c524a0c1e782e522611836834860c9173014c63c48018d32200244ec5ef19dd226e34c8d931b4122560e2808901d237aa449c0591c89102624883db0811087614c8295043a186a1dec3c3077a1b0a435c5c70c39218667587868e0332341a88cd68adf22c444988610a2e22ec69987f11a9602f405c85890e02145c45d80bd0172162469987f11a96019c03280630ade386c21a8ced191e0e143128c3706c21804435470180ca15bc3808e1a912722c445d88cb0ade002a430c0bd0172162445d88b10ade002c45c8cfe8e03306464746cb912a1a8c0058bcd0cfe3ffc2b0818311761a9443087010b2a1b2c357889310ee226670a87790f0e499a44ac70111961b2c3fb888d0e02145c3558f410ad2216c425806500c23fc47f5919e9047367471047018e02208c00588ca90471b2c3808893117602ec05c88cb0d4a1a8c1d68861071e00044408d110d461b2c45d80b90156006c007853d024e08047ef8822912722ec44e800b0d4615bc44947018d96223445d87010b261a2c35a87fd0f1a0edc44a889910b61aac467489999421c0244ac68b0d6a1ff43c6887391ae0eda42ac3231f851c0645d86cb0d1619f405e80b90d6a1fc46a5885509d221cc35485890e02226487884351136189430d856708d62252380c34f0d161ad43fe878d00ca018c03088db076e0ed40ec82e50e01236e0328063070a0d82439c84b10b61a2c43986b50fe61d9c86382210ffa1e34032806111ae3fa41da48d7870e21da439c6cb1119215636588d711b62154402839910e5236e46b868b0d6a1fc46a5880520460e2c42948d78d961aac4498805119f0e2c43e4783982a34ec5cb46f78932081437b46cb8f061b2c65488bb17d2019c03284350c4a180421a856711ae18bc1be8ecd11b51e0e3c18be91176146c46786cb97d21e0c3fb86ca99d71de466546cb99f6060c654884b17d21a2c6818ceb070a1b2c4048779199621da681c85b100a0e6443b4cfb817a1e0c05c8589217933ae032806306c1233e2b388ce99970c7c1b84ca98f0622c4650c56f117532762c8865a986f17bc21a4c1980c60d4460a4be991962f9e3698d54979b22ec2b7856d119d208e2b78822910315bc45248618ade21823c1c7831102018c0308bcd02fe207a5e6c1f1103d220645d88810f06018c030801b001e0534293812705c5220635188ca8f071a8c46586ab10b61a2c28b88bb0d6a1fcc3bc86a711862f343c1837d09fa3c440c18e151d9a22025e6c62f1ef221da5e2c6ab1fc12e5632e8f450d652d3e2e39158960f088413c4aaf80ca018c342867d06cd19ee18f867a94ab0c8c1c3835294474674110827f0561280e36b830d0cd927d63548fe093a70b941e548d580ce019430048b989d21fdc46548af83ae0eba43fcf6305391d2610287491fa921d6369906090c71a5464e485181461212427c381244921261bc8ed08fdf0e048bf47e98db2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b42044dbb84be36ea815c283227d040e081908c99f733ec1b04fe984c60e84913477d8c1e1df41b747af865247ac3d74fe39d9609342f44fa5a4961a2272dc5331cb528565008a148af315e49304f8580560a5414d82db1a0d3d6e2ea87a28e4705cc27a45e79d96179a24ac72322263b2c1fb84948a7b14f435e4d9da18e36748444e7b8dae42ea320c6411cf53d5e1bf924b06953ca61bc834c9df30de4654804f1b593b66194812306912f961c181a697b710645e3c2670c012f0e2e7841b0bf92ef61948dba96bf0dfc77c4b3386fe08fc74a4af1850632b228ec51d2286149c578492b811a129c7ab42a385462f1c5de82a1178505466088be502a22e4a490cb2716650b8e490892a82bb0df40d6415985c605645ed815d16c505660ac815316bd24868158920966319fc343836493631b641be8ed88bb716ec2ed45a1858616820afc15f13610db60c1836d0aca11648824a7986fe0cb408e8ef8931f189c32d492f8c4a21aa485c90b0d4e1a8433f892f131e2c245348a791b4e1fcc3bc8f28931f24bc58486a70d42263c53cd0730a31263e6d387f11a963d6c485868b0e16263c2b88db7073229a24c7c98f14f21fc46a587f30ef20e6436490690c4a09fc141886b16613d6e3538af0925f1a2c4978f8495fb03543af44ef86aa13bc6d0492f92161a9c57e892e87a341a470a828907a2062a79bc3f108b22142497c97f07063cdc4978a690732308a79bcaf10ef21d9c33f8a69073236344908f3713be38846658111030615842b284a724693cde3408f169b1b0e64191812b0a423db257ec7790ece242c35390c913be2bf40ef8b0d194629a257ecaf10d022bf46c685211e6d363634586811b4e1fc43d58d8d1e6f3c5c4904f299c2a0e640c18edd1009328e141906898f7369c1c787fd1a9a1e3431290cd076931de1f890ee92171aa451641df8d4e19fc7718ed7031e077a3d6d1e902ed077e0ef85888f4711ac310479d965a1b1a3aac6850cfa0d8a399c6270b821d52385c2432031199e24681c30f39116e1708f5a819b1eb41c783991215001624680cd0aaa062c3998de30f461c2c22d800501250a8e1518ca3054a31ea151c2a7054631da16ac2d50cce0c6277ac3791b593b7e325865309521882707c4651d691ece28d8a9e85ef0aec17b45fb8b8e17a22fbc0eb1c1d162e2fb85fb0d11155e2c585570ab63b8a3a5c7b30e953aee24782cd0e25383e16a8e0e9d53005c03e43d588560f52704c5ed0ca5224e069889287d718741f54d6b895a109a0a5c1d3029533ee13783c899cb041c9294c5980c2038c0624c3b87c23cda5fcc00904ad0bde15082f68b43020c2d04be385c20eba407c659101d2f7e76f8cca8a4b14945e6cc3b0a52148c4904b7b8a4e2c22572c30923a1295e552838b14d528265048a1b0732295a504c38f0716281a4accfe9071e28224a5c94b129a0e644ac480f81b2203a502c64d04f926c662c8b7b02b22fe24a9d22107160e3c4ff49018d1a1b2247fc0cf1c11228e69d89889113490c77a450f82821aac28748819fc62e3239fc0d51d511c7638e873e840b493c15b40db840a036a40ec3df080518f631e8cfa8f5b23fc48046bf9362254c1158a3c80171b3c00586ba8c7f0e2c1c78a048a6b161c7bf80c48a0f11ac30f44f581ca1dc218ac38f2471002e00584cb0d4619fc25084f48017002c367866b0c7e38e433983150d723e947ac86a30cfe3aec27acd6d0b12074477143158a0e1b3c335863d0c7e18943398e390016145c18a8f350a7613d456990cf122e15a4363880b0f5a228c5128d8d15aa15e486f44f58d2e2b9218ac5070e36362c367866b0c7e38e4339800b11020c540e890de862b1b3c33586731102141c31e86250ad214d435f8f35062a245c28b82e515b62b4c56a869b09ae1b1c27a881102561e345129005152a38ac52f46bf8a0e1c6c367881c8a6b1b3c29a45078d9e19cc00586bf1112220428380e3008e35ac03e81d10a6b207429a4a0987162822283c6cf0cd618f428388a799de33f42198b98914b10cc5f148898d9e19ac31e850719de33f42158ce48a0f3cac79485070d7122060088025240e100a29ac53b0a6a160a30bc61709050c563678673001615e418a8d6a903b11ac2b2867f0d750f1600a802b0805002e000800b211e1b3c452867305ca2204005806300c21afc29d881d17be3fcc5ee8857078a3fc444448a58996002a440c6cf0d7615a40058f350cfe3b5c00088a50ae2229a005cbcd001615a445d806700c60004440856d0a2a137c4534bcd801615a433f86a31dae2f32946c31304f93bb60f98eeca50708ac92d5247816a02a413c924704f54a06133827a917b04847c048b5916a146c45e526b9a8a365c6a05249898e492200cc087011200640d2524f8022008c927525f81b23b427e8cfd12045006600c8087004a008400880231f36049a928c08701160ad2927c30904a54926046808707f61202923c23f06311ede34086850bf91d567fb82830f6e1d5273fce7f0c3d48ee6278155181532fe0a88be086770c7c19d487190e20fec0174bcb997e2f2a7f3c6811fcd48de36b8ee8a46702d405983aaa45b3e4c6bb522b811a022c31052258d520eba90fc6a9243d488e043808b107a0dec18282b4a43f099c301868506c548767ba8e7e9b5302dc05a86511b52) (ReplayFast.packedGroup 6 0x56645085391142019c03084cc82a304840bb411580ca018c030836106ce0e1418d8b070ed102ae055814d114210a444680b900ce019403180610036003c000884b024e204c0ac8bdd10360764701852b02a222c46a487f30ffa1d9c3c683b7070a0d8442d8d9902560e3408a8c0f16c63024245889282c31c0460940ab911a02ec05c806500c60184055815f170a3f9428b800102c2215c42d416180ca018c1b089f5070a17bc46140018002232a055c00111960e9408881d9111a234c05588530d261ad43fd86f302c204ac7a1887c815702e4055814d0402228403380610a563d04748845491a7482442d48538a4222c21d2c0b90156053410081d91142000444680bb00c601840ac8f270a2e14ac1d288d3169a4a4c4294b4d911a02e405d83a500c2370c1c78b4c9b87018c1c78c0a91a7018c469888310de0e2c8cc45ef8bde353242bc3ad071e370a000cff31ac202ec05c83ad00024bb442b4d619ac237142b752ed80ca018c85b52059ffa1a0c76b517987023bc2572c27f15c940260fa920491d301448bc48a58d621fcc3de91af1e3623a23e9c8a50fa62e8a0bec06100c605f27c6c61b0c420b6c7c648a5a01222945d052eb8986133c29a45cb8c5612d432d420d8b9608342f251bfa37e25fa81cc089207104f629f813c9fef1d747fb4d25a032100a331cd1b1a4a10ac69843b38766331228ed1850cc50b8e28e82e289af135c55052e98d124b3e27384e500593d262e38cbfa59e4932615c6b30fe61f3c5ca82a10c1d2fee3478f4897e7351c592420984120b0c144480f8412203a5f7c5d5052218720ddc1bb037206cc0df8c2a83772fbc0d881bb17f52fbe5f98bee969b32fc5c5485f86fe217a5a5cb4b1699043e273810ea037022c80d4ebd815a03042694db99b723af489f508380c2010c84152e786ba486244ecd09113a32424d1c99d134e2fa44d144738ba611cc31152e5920628a42908a36a5c70fd493140eb81d6134a1f1c3e320754b8634086850bfd4b7e1108e18a47f0a442ea923e80ef01dc13952dd88d63ad2430c18310c1087e2ea821ea5b709fc1b94dfb80f614cc6fd52d99d82365c35852d78716388a955c6c10f0e20241db92ab1f154b560ec8fd08a1f15f428752d38d8219ca711c3b71c461fd2968c13f021d4b3635592cca59f192475a52cd8a222cc416e86de911302d492188889bbf08cc120802c91131aac6ef8888a557076495549a9936a38544d452cb8ef20dd2950c38706e145de342833122ed4a4e9508da6a4ab2f84627814f1815208e4118f8aa06f088481b501585761cf2224c4490b0a40528cbc6cb1ff53ce61c58cca82971a04343887e820f041c0a54e1b8d0a1a043438f63042a3f842ff445b8732386a074c0e908b53a8e34a929283b7076c7514e5b8d4e396a17ac2bd1e71032e06582f491ff06cc47f4e9183963a427ccc1bd1f31025e1be8096a2331a0c88c4e4f8922393a759c6d9232d0f5624583d497871a9c5e142d581d60b526b7c6a71add1c8e2268722832707340c9404580c20112387c3810e1d330e8018cc29b6f137c7594a499b6e29228b8c33124a9096e165825aa23313948b848038026200a868c32f22313d8636790d097f335c47b08482940b281413d412f837204ba096c7210e8a2fe409652c987064a1a1ddc3bb258f0f0436146df8cfe1b7a962c3fb08fd435636a90d49d47499c7118ea2a5870b94960c4b30cc1067e0cf8482a57f0e1c95d52bd8306159295dc3230d3d3c7636c837d1e3a26c295cc4af0ca1469608891a49bcb0df46f252b78a7635fa22dc4a308b54ad652a87cd1a81179e11b85e6a55b44f425190aea543388c93350d98daa43623f1c2ef0c5e1f8c832523b845640025add23b16b618cc5ae523b8c5218bc5ac4dc3a4762e2a064c46707f2121203fc07f00b203246e152938b8218cc2f952919d6611c406285818b024982947c5cd0ba20a72929c54309a21512927c5c722b2007a66bc5bb20ca335c0ce50678c52419c7dd524d8c42186c16d86529dd31b6477445db8c5e176a48ed24d0a3e2472926c9170a422b4a2fcc5f90ce538360418e0ca4730144201523581ce0802913c51101fa3a3a912c2551b090cf618f833c970b312460481551709486616e8268a33304ac6054fc78c5e44c20fdc1fb06b13e46611858f0b263f1a7bdc22b0f7a1d9c8cc85dc9eef16e433a8f910c393abe3d186831dc53a2e1c58da7100a1ff42c98e8a9d47149c6d34e8b8f1a499a73acf771b4d34ce7bd87d098e7146c6994c0783aa16222adce610c410c366398c7d06a2301a181c2e103ae0ebc186922724720df425783031d4e1b641acc31107a50c0e17081d7243248e41be81ad01fe49e41869227011212bc35583031cea3abc7de83591ade4a640218ea2861b0b840eb92192472019c03281d705c212bc7458e070b120ebc3558e710dae019c032801d06fa075c17084af0ab60ebc1e98aaf115239d4936830d24993a2e36c806700ca0df40eb82e1095e48d41e98e8b244a39c291cc2e1255148d67788e74a44f075c1708e81011248667d583aa9c17055470551eb89fe3bf24d0c31f134147a636983790799450e1fd85eaa1df019c90c50df8702423a866c02700563b5420150bb824a04747df404d809a39da846c6292339224e1648892809306a402481a680db)) (q (ReplayFast.packedGroup 6 0xe64191868d240235147a187f30fe21ff46de81b70ef21dbc3c6849b20d20d4c71580d50b41011652f83810326399428b84ef10b239841cc8f7f0a4a14640f881211e2e137c0d38f2903021a041968183008a09b470a84670efe35bc2af88110ad22922277ce6514be064c2a483150d1a289454a83230cca3de43fa8c230b3206dc24d87f30fe21de46a5876f1c2a13bc3d883549ccb297c0c98da70fe61fc43bc8d4b144a0e6470a8da1030615a4788856115a61a1c6c68f17122d094631482509cc3145c5a64e5f90123c3a42fd20f10be08fc182812504fa025c03e419395c2397c0c98a2514be0e6434986b10fe61de41b88ad50a9a36f20c9c3790a2e2d3429281f10242064a5a6c1f91ee22d3242cc51724e621640fc8b4d969a3aca3d8c0f70f61397e18a8e53874e336a728c1f30327069c0c9817a9c930bbc8ed4a118c8e19240624315862a284418a8399149912963238e49094a3ad2725cf6305353906141919c9c07154c75c4deb85063ae26f2c2f9060e03126efc1c70291018e03181aa9b872f741624db7a5863fd26dad0c71b3f366411081111a3935863fe822102221e3468e4d49845626823eec2830c4e44fc3ee91729a3b3c8c86b811499cb46b44f242c587060b12646c1d30a2931e6071807c98e749ec74d4c59a1d6276261fc27518b209e261ec1cf227522c618888b0987708841d24c1989aa116495e40018002406a609c00125d5302600092e897eb0004967451d800214725eec0011bbd22260008888978b00048bb4b8580024a42074c00101d12d360008f1c8bf300042fc4b07800239022adc0010ab52abe0008f5693eb00047f1492b800224aa497c0012199040e000810291df000476448eb80023efa472c0012389235600090ba91a700046f548cb80023e923d7c0010f5d190600086409187000461d48b9800222e22fbc0010bed22fe000925c917700047654535800214d2458c0011ca122960008fea914300047ff430b80020c2a373c0010dcd22560008d9e892b000424a48938002421a446c0011b6d1c3e000870e9107000463c487d80024a6243bc0011f3508f6000823c90e7000492544c180021302437c001248521b6000909090cb00048de485b80023b521fbc00107ed215e0008e4a90a700047ac484b80023b12419c001187920c60008e5290530004732482580023a0240fc0011d05206e0008e5e818b0004062402d800200b240ccc190f85205e1108f72902b0c8c2de82830ef9204e00080a31e463fd4428889503551fde1da878384fe0b941ff475b8442411a39acdf50a49179e22c904e8a0f09fc30e44cd870e39a20c3c1871ee50efe110884e861f1d6c3e08d3d0bba09fc2dc861c85fb07cc79142c581460ada128c6f1215619720f0c0a30355061e7fb87c2830b06140c3873482bf347468b8555187d02f63ef9172817700049678c8d005902e60008e60815700048ee406784fe24ba032c0010bcd018e95281ac80c3000409282c4803b0004051811505fa0c3c79181ab2072130c914846508c6094401392a4803733940a2400191423584000400f8b824122000c06300c202ac1df80010a2e057c40f4001801e235480b82211032000440d830501760194031801d00360d843fb8067052a133434685071149019e000806500c60d8442d83bf00c226c445d80bd0172161c3c1856d25da219200dc0010776206a007c81b00020eec00783bf103600040558313017a02ec033806500c601841b0885b02be356c73886a70a85003e00780ab0036078440981268fef206445f43bf90a6206a0f0c7f7077e07841f8800110360c140558fdf1066205440b8819104a20a240cc1e107f622823fbc3bf0002206c77a8fdf0776216a1dfc00110360f1c6d783be899b21bc441839910ad0efe0f088a107f6212a0f0c063182e01845cc81e11142018403384510966114c28b81550fee13340328063216e206c1df80008fef206c000806500c60d841dfc3bf18b9133640d800106260b944378d6910d90786450800103c2206c18980ab05ca019c030883310621334349845108a612cc28b86611e8a1ac2266c0ab106620645578bc50fed07862668517001e02ac00d812710360004032806104f208840f08e9d1fbd07860558833102e387c0f044cd899a228242dc0ab25da20620f0c819155e07823fbc7f703c30004032806306c20e1440d83130156019c45481e090af206c000831311de23945f488ea90a73a74000484b903600040328061001e0074182815184a609e2055c0ab0002018c03081f102fd02ae0a880aa905b0de436c81fd079902ae45085390155206e032806104f5204e774800083c71b646f241e1906620c4838882c814b078c05281e082a30004031806103e205423fdc2830f7d1fde429881e8e03088476146f38c4e45ca365c08501022fd22f7c569086915be1c3910b1a811336033806108a505f6347817c88ab1b5472343a5861204520bec6271729056617281158706028c15c40ab8d96019c031856f0a663fec80740018156207c446800102b205f445886910fee018c030811502ee0444090884b1b6a21da08ac8bb116231cc3fe878d03b20454425902110e6216a08ac8bb116231cc3fe878d0fee0194030833507721b2c172811510b6479c70f417d82b2228403380630a66403c0be8121232d) (ReplayFast.packedGroup 6 0x2aca813ca6f03022aa2563c68d204e1ac43f88d4b2392208c5635191a3922a32813c6af23aa47f206ec0dd146615fe2bf89509c070e2c822457fa2de284a06ec0dd074e15fc5548cb1871e336a2bfc57f204e25722bfc693098a46d41f8857f1e9a2a922bfc69323a90376353841922d60a6c1d380dd2532254c65840dd87023d9c353841922d616048c8857f227a3fe434288d501ba0d2c0c8886495430c8c2d3828306ea380c5505299a2022c0c141929394ce159c534529187ea114a3d0c6a7255a1e82411c6930d621fe437887f30f9e46bc2de90450c523d1c8308399104549765378af707324aea925c5431a01479e35391e6a37316e434291b90bb9490e463851705c61064353916b22ed135e26b8a9e958f2824563489590e62252904c26523ff034495c911ca26f28cc4d68951226e27fa3d6c37d03e21eb27fcc5cf08260fd42728ff8a2ef45946c08ee5048a45da865c6d903f2465c4d881e3098a16d420983f520aa432a8e4c629240127464f2917513a1225644a8027015512568e48b208693091c8c3834902361252221c261088645aa8f3cfcb22794776319920093ef27dc4f251878d0a0cac19683f7230d47264c38ca314e13ca612281231e51471636c81fd1cad46f68ff8af8a35b28b42938902a25328b428d8a289ddf14e47774fdf86f60c140c94e59920e0e3c4894cd5894619425e0c4c724520c241ff866f17823962002ccd519a63364618800517913e5670c90c7140d28e613a8d3f0561111e2239128839b07340cd81768bdf29ac5178b151302169c55244fb8d1e28e223ad1590b9219f426392c507f61abc28b854309f63f7c5e0866f08ea18942f7919088af115c03d85331ca92dee5bd89228c9b0c4c13e827b0c9a0b7c7ca5199845641fa8cbd15f048a08d489f5043813e410a8c8c58109be480c88e518b8702213c8b2834b024a45de0819226a2cb1a1c1968e8ea2bf0e04712834d024a21ca89fc38100c221cc1a3513b83ae074c2894d9386261b5c87383d303920ebc32282651b26107a5a9c4c700f63c5c427832b065a091401683f50826114235ac6b515931fcc3bc8a8d92da293c6518aa894731a443498a3893ab090c08a49c38d5e007a4a4c9e51292275483d89c293372d4c522899b151a41ec564510b848e213a87fc9e51292328c4e150e1808209f255fcabf03022a1286bc111214d434e1c78f0ea19b15a42598ee0a177430c70f50b18a5e2d32855c2e5213f189463a50918a3e2bca843c6251e4940c681884eea0f70a0c935507192462bcc6c68a6a95fb35143fe878d2402126c84f91db036e2bf2827cd991dd6053c84f5049875e40e6057826523bd365e6cb8ca2a0630e9c42481eb075e1914779501b8a52248a022c6af0089405e2e483f90bc5403e025804f03593f6e44981ac9f8b17147ed83dd2259184614191371f8a18427ffc86f005a04cc08c810e9ff71b646aa4ff797ea157a72ac4511caa11fa7f9cb0f0a4e24a27f5d0191fcb444c124802c9e2b43042b48f149fc7148c5874fdfa32217aa7e8ce9d0b6939ee0308f26939b171c91849bd937a0e2c4e64297852e0b3c8184d6b9ad619aa20ac533082904de1d1813706c1360e532851b14d11ece3d98aa289f7360c27d9202986f280c73d80e9186d133e26784c301892f5e7db85c507f22f5a7dfcda70ffa1e343f98779071639d483d8e2a9d8b3b14579492595ea14844924fa58ace2c022c0c4df0b013e6e0f383cc9f2b1b5c3364f6d843a187a2fec643083a17f27acc0ad23153d5e8e48b0881bb018406e4f458652051407e83469e870264062404d88fe01342414f4180c206b2792c6d521a53c76029915e9db30c246e44ed5a4064632765cea108a53b2618883c89d8b14844914eb38d52099c0768a9b0f5d03b619880ec9d2338647928e2a821f06440874e8390da11426fac8eb18112b1e7878ac69b7b0ca477a8a9901fa0d9a6d2d17124e92b8e133916495af097c11a82789537091476c4a9990ca32a254bd08921fe476a40ec4cb022a48a47fa80531039246e36c81fd079d226e3468b4d03c626c428b82e5070a1ac440287f90ad21bc496087e890ab1384472435983fe0d62411d25f0cb51cd66cc89e481e3053c078471b847e04522cac2211b39056611081588adb011457044ef86f2439a022c56d008a13bc39a804509de15b45128a5f1bea36f42b48da70fe2352c2ca850d0e3516562ca845b15a5165648d8d8d15c5143678884df0a1a3ac22b6c4ef113e0112277ca250d260c5452f882309de452454d8dbd0d6a36942b4856d0fe62a5c54c877910aa3c42277cad703b636942778ad30b2a16647e84899824205ea2cac5690b2a15b444c90b115a9208e52f8045062a289456c8a9522f21b542c6832313ae3a0c0a681f309de145c2d9856911363fc47e88823233e035411780f09d07275c48b8ce112ee08ac870880102ae1da2277c3231a8a36f490092931eda1fcc3fe849b0ef21e34834929b1c560aec2774e818ece4322286c54724f6144c286841b1e1939960ec87d89cc3060c42cc3831d491f662b490d88f6318a42d0c283208113be06a840c86a70a0c8464045808a2b820c9c6d91f29011652f804515b2289456f89d707321fd43ec8d271e9e36c47bc8c230fe606f42a6822701e618c4314877907a101160228ae08303))) (q (q (ReplayFast.packedGroup 6 0x884309c2c50c2621422fec8f912ae263495f89648bf325dc291897e8b171abc925457d9c8a051c1968ee48a4324442948a948a1b24342908a648a17026c814444785720adc17c829c883f0b8c68043e78b161142128cfe10c01006e00d823f0e5a386c16241cd8fea09443fc401b8a16006a06ec5451a01006e00d81cd01ba3bd41898849245a4a0206ec1cd0036037419486a904ce0d8c1b381d304ce0eac7178645083e0c0481c844704e9073600d83e72062006c8bc81cc89c317e486a41cd80360f9c1d385ed0d5e07343468381109e22f41108b530a3214fc6888a09235e1ec20e6c01b07ce1a9c1c08f170242213c45e8685065a21942fe8d6f04ca09b44498fdb034e07347a143e780360f9c1bc884921ce072421ad0e70626364c82443e780360f9c36a84e10d1a132c7928e470a1a189417284350ad243640ec8e370d6a284a286c6af0a2e47f497285af071e4042270c6d509963c947ba8e47083e190c583857d11dd0f9e00d86af07ce0b8c2a183a70a19015604f805487cf006435783a707ce13842a3850d9a2203340edd221071e18fc0ed89fe89c31a9c20c916b0536131c86592e3253232b224ac3f507fa232a1f3c6a70d5e145c29291ad16f61064349916522d6462c11082451aa216e42de8c091605006605480b3040200620c9d28b04e9006e00d90210325043e6a380e68037006c35781930d520ca4133836306ce074c087837919520e847a2880309c20f9c2a388c90a190f9e36c8b4d1ee207e471d911e821f064c19486a904ce0d8c1b381d30f421384087419380361a3435987f30ef2059624a8a3481cf2aac51a8b21130e41ec538401b81ce408400d40dd86521aa4133836306ce074c06e8ee71c5e059413940dd8d52099c194836324660ca4354826706c60d9c0e980ed15363acc43288eb07ce201c303401b81ce0ca4354826706c60d9c0e9838501ba006c1bc8ca91df23d1440188151a9a411440286250326205c04688d90a9633da40bcef904ce1aa46de88eb0836181a40acca904420ca4354826706c60d9c0e983791e8a1a341c285170a1a2054294882f222e20aa286cca9046a3be477a81030a19205645691171155143677c83290d52099c1b18dbd11d6106c7da90552149006e19486a904ce0d8c1b381d3070a043c00d8105028a1a0c2dc85cf01fa0eac773891d018608846d39045100a1fcc2b487bd0ac21b842ee8cf70a962cda087c3290d52099c1b1836703a638bc73383ab021e02d40c04193906a137c472418186521aa41338367027e46cc432410f9dce1dc413940e781ba17b4357856d01ce060428683790d1a043c35887f90de2064c1bc86af0a7e04848a0410f821e246c8f7450d8a1a20523d8d0271465143628f8aa11451064e36c819303fa20b41728f210cc2075c840445b902e213a0c0c0e701ba17b40c0868d0d5e15b422d86b10fe21dbc44d83790db21ec42868a3291371a3422d86b10ffa1e3444d88d508b6226c81347b1a08a274c7a3445b8a3e14a4487890511ea24c4499832307320a0c31485bd0ef9060607380dd0bda246434686b10fe21dbc3f987cf03020ec422d8a33145e3d1c84691af0542254222dc45b0a1b4974493445b904641c20c0c68d0d621ff43c687f11a96226c0c08a411212287c0ed8a0a830306045618ab308b6296a0c0c181221239244b040e781ce1ec42864815902a28cc44dcda70fe61f3c34690450c523d1c504894b233a0bc48d782ef05063b423d8c89b0d1a2a8451789ff12a228cc509838b0f61226e2978379118e226a550c68d15422aa44c290511c912a863468629154247ec527896d24421682550ca090751226e7948193105a2254790841b2275143607380dd0d5e15b42f6850d11362a825ddc62916292a866d387fd0f1a20542bf88d5941646d44ab48159b4e1fcc81387792321143629491f9203647dc481890d05061a4c1cc91a681cf0374357856d01ce043c1c08f170242213c342832d1f0208844328bdb0836479a087c6af0a464964939845f0c520e64584881512fd039e35380dd0d5e151c07388c7232e00ac20d917681cf0e0406e86af0a8e14943538f671542160426f850d1c9615a4087832b065a459420d806110e621948d4809f0402039c5dd894b1845043e1c08f670d12173c46a834b18e6043c432511f898216d288ec4d30901432e1c08f67232d2b5e122805106992a8694c910322021a4c35887f30ffa1de43e7878d15ae2c0c5508a4f121a458c5344ad7954a49ac56b4bdba53248bc8819101011e1a4c156911f0d612b5e542856714f5037606e86a90652099c8dd836709c2286c03d8a9b01da2b5c01692471dea059c8e288b51a01286e19486a904ce0d8c1b381d30f430e047a244e186521aa4133836306ce074c8dd8bdb1f860b8405b8dbd0755037606e88c72196465c27087a1122b01ec09087ac8f431abc921924a89c3104c2e780290d4e1e8485784e1227a0344257911c81bb0e0406e807b02423c5c34086851f02465c20983f50f6e44f4251845081bb1abc06e891525ca286c4a5904512ad286e34686af25ca1ac43fe878d1436282c8daca1f1b1b0bbc7154a1b8d1a1abc97286b10fe61f3c56389fb06a6286a563c2ef1e8d245648a894b23ea41144c689651b1a23e248ac68d158e47cc35887fd0f1a392452d89151b1a) (ReplayFast.packedGroup 6 0x54e0a989b882af1a4c35987f10ede0c8c1c3835502ae19920a9cd9902a63baa31fc5bd1e9a18fc6a846b58d261acc3fe878d0fe61d9c6da410982120e9c0668cda8a430c743cc41098032149c14f86930a42223c4458aa31db22aac35986290ff244c481f83a90de204222f8c4670ac915fe00f84c721250e361c686e289bb151c74741db9fea220c91440dd9b6e0452010c3f102223bfa00cc01914660064010801b03b603746d387f11a9615fc26e8ac71296411226ec4dd141915fe4a68a21143a1cb44fd44dd948e0e2c85641db804245e40ed4475a206028c7e5850b0b0241320edc0191426240c51681db1d3d0e9611f83a48043006406e8021057f15fc51a40218d5e008415f86e9003e006406e83b2857f037400c83b30d5e34042a39113196e405c92484750059037600c83830d6e1fcc3e780dd057e090c385870f11360b947a38a47058a1704319916c857f006412ac7a1145d03762f8838301ba28ba084c2bf0cb503762de86b70fca1fcc3fc82210f7a1ad406e401984aa042400c86930d621fc46a584dd0036208a26ec71b09ba08fc12a86930d621ff43c6811505ca476a411cb21000e2c6a26ec25502121a4c35887fd0f1a1fcc3b3885a8033208c00c810909ba208c00d825522f2232c34986b10ffa1e343f987790f7a23964c28b1b14de15bc78d48cb92762d1c4658a8a9047137438dc69302121ac43fe878d0fe61de43b389e5063a0ce455489850ade29ba26ec3090e3609541c183090d26042435887f30ece2794863822101ba340413e844d18f50956554810982124724411810904aa006c47242558212208c26e825511de472434986b10fe61d9c4a488f1a186431a477d1c911cb477458e425582121a4c41186b10ffa1e343f88d4b0ff21f143f9876709ba090c385870f1b6a1a4c12a88d993ee422212ac25513a123564b68aab154e40ac52745fd896e263a084c5fd0d26208c35887f90f8a1374121870b0e1e2aac12a8aa68033091c2f2868522f20064084482390460e9c658482389ba17c4889829b195a200e527828312d917c6121870b070617c23f7d1c912911e6619189b48e5b0a0c6dc46e98a56340235ac8031a0117c61848a3889bb137400d85f10bfa35143f9877923ba19164c185a714d917f634986b48be3137400d85fd0be2477458945fd847e1a4c55285bd0d621fcc3de87cf115a3eea2a8c68122ca104443944dd8d26008435887f30ece1de426e854f0bde1a4c35887f10ede1fcc3e787790ece1ef42748fbb1ee600344a185a713710036864800c8a9f2a944b690c9138d137634986b10ffa1e343f987670bfa17c4322400d807e3afc2de8693063a3664113879706ae0f6407a800d0dd21d4c26e854f0aa2478475c92a1058e38b2322cdb513c117f634986b10fe61f3c3de8645154917c6349872c81bb0c2487082b880430084519802101ba006c2f88aa88b6313142d845f189f61ac43f8876f124e2bdc95f8a6e81bb008451986af01ba00844f286930d621fcc3b390c70442450c01085f113ca17f458a45f1804228cc01086b70ffa1e343f9876713ca0c745548d9f20d90ece4d68a2f1e9e254214bc5c10de6189c4bb85f112f5008635780dd00420a5c00d83b3146213ec35887f90de21e6451a86f30f0625423ccca310b8213ec35887f30f9e2f044a889ff0506454a14bc3b3052e28a2370d1af0b7a18fc88a42978d2200841d989ad052e28d43708a2f0e1e2b1c4a8470f8e16090c1c19035254e235451c82d185a209a2370c6b70fe61f3c8d785bd222a3d3c11083f10c26254214bc3b30d5e34042a192531db226b44a88f4f145e444c14b8cad050627fa1d9c3b3004235143fc86f10e1e006c3cc86e08c9f091c7cf864e8dc32be457a86f317f605f4370897a8f331c3c01083b314ca41ec9358ae512f51c3e1d98d450fe61f3c3b389db218e0884387914315e51c3e11086930b7a44547a783f10c2625ea370c27f05ca4742327d18702110ece010864f0766305c09591c912510ece0a48f2d1c7a39140e380bf015a336c62e8be506320eca327c6af1a02494c63d40218d5e008406e400f954e2aac0078a948043008450941098fde1c3a010c0211a0204248398aab10462a92084c6af0a86006c67092530daa41cc46c40218042042460b8a9f02562442084c14702923cb477e80270052042405f80c1053a1b84327879891ab45ec68040218b163b6426891790daa236488988d50042244246cc8d9004225bc5588f4f1391236647d89131e9e23c2010c12b182e051c0a48efd004202fc06088ee91ab25bc528829b15e11cb639686b0919316f446448d39316169c53b47b18f622662465c3871d3d232631f8fba915b0fc430948ab8c5e45ca3c1cbfb0f0605f244dc2b1057234fc67a485b9b6a279212ac5c117f6189c0be827f0be60b94159825519e900761c1801c905f0dec8044815804620521f5c4a707d51b9680b885a86b7132c243410786b6041a07cc0f90dc920b614f8bd48e931aac469405d80ba1d22415c68324e1205e26f8b84902b00544974807924a2c7a001c2cb000517e62fc89888d373e7c4fa400f8d36003a11ec23d22bd200e1848f73119e0884312827d089a19ba3d8c56f151517f635b87f10ede3d3c2fe89728f431adc396c7f30f9e1ef4322c5bd1f76190e7b9863f87e2)) (q (ReplayFast.packedGroup 6 0x1de48d0831d1b6600ec1c38d41202a0ed201ec00d0d2600641c1800f0d661fcc3b38779007a028c0d58183254229ba01ec11102421cd2007caa9001b00f4006810f0d261acc3f88d4b001e1fca087c1650706006408d803d001a1a4c35987fd0f1a1fcc3b38db50fe2352c26d400d8032116c00641098116021c15b400d80320034084803d02ca1a4c35987f30ef244240874165803200f434986b30ffa1e343f987671b6a1c3c90789e0807b00f41d24123835a0594728411b9f3e05e4091811b0d360fe444a4179849a0d2c0bc868522b905e61268f9f06962abc3428bec807b0064907801902f20dfc0a6803d0d261acc3f987cf0ece271c47888d486ff00641bf80a3070607cc0d48183035a044434986b30fe61de42908db313510dfe357817906930e0c36d86c284631c2c553403d938e0c7434986b30fe21dbc1ab87f30ece271c5528db3007a431a102c5bd0c863d320bcc3a50d5e05e4118801882f30064006869302121acc3f98aa50f9e1ef435786e11f7631dc8a441098a5e04220b2c52f1d5615d423c8ee082af022c04382050569054e866865a821f25fc2d38a6881cf352c8ba400f8ef2434c0b2400d8032003c00680e7021e145c0f981210702069c7968898821f1abc0878519116a0d22087c6930d661fcc3bc810f237e169c6c1410f8d263d5c2de8d5104421acc3fe878d0fe61de41bf90b31b05039e00680192216039c006801903e604848bc8f23001e055c1ec40e7801a00648858019001e003490786930d661fcc3bc810f01ce234a087c01902ae0032073c6930d661fc46a591dd02a50036349800f0d661fc46a5801901ce146c349800f0d661fcc3b38d990222468411080e7001a1ff43c68019029a153c6da838d0b1a05e4087438d8d5e450c28c410f871a043c8f8438d95f2147c56f410983e63f02073c109001a003c00c86af01ce0a5c3f7800f001a042407386af00320a5c38586930d661fc46a588d90f06274214bceed003d039e1c6801902121a4c35987f30ece3664088817923420884006858d20321a4c00786b30fe61d9c3fe878d1b6a1fe43788019029a039c14b810f13050e36357801902121a4c35987f30ece36640888179003e0032087c6930d661fc43b7831d06ae1ff43c687f90de21fcc3ab8efb1f0e45cc1778d4301ae18b4315838d0ddd04262a7800d001e04241cb89e70f061c2c4f14109801a153c2ec8693001e1acc3fe878d0fe61de43b38019029a46846da8221021e042480c864482131a4c35987f90de21bcc084454f801a006422dc6af046303d400f410992ba468434986b30fe61d9c6cc803b063a1fc43b7877920f60e1c950926b06aa03dc10382310e3a045a006c00f0032003408486930d66115c3fe878d0fe2352c4ed851f13ae131426d845b08ad146e4ed851f13ae115c77684dba2ea279a22bc9db0a36277a084c6930d661fcc3b3814d021236647ab811102f2115a22dc6d5152d115e8488ad887b347244cd400d801a2784007800d0d261acc3fe878d0fe61de43b38db50bdd00360078019029a003434986b30fe61f3c3708397937241ec4a1400d8d2646bc88a803f0d661fcc3e78ebf0b7a1fc43b787790ece0c746cc82270f2e0d5c00684d909b6390a17ecb070ce1054e88d8abe81eb131c83983fb08ad003e00c80f505fa442c54f869302a6271c4e191ed0d621fe470f87c50442406400741538d2605e40a989c685fb03d400c81f30d260e5c1ec8381034e060c22d82fd23da1ac452788030fe60c8c965445b83e63bba1ecc01901ea0e5c0bc91ed0d260e5c17e86b10fe61d9c2a7417983e614e40bc8f2d034e1b0472b43978d2604440908ba7138d0afe1cc904481eb2a8c1ec80f500321ecc34986b10fe60afc3fc86f10ef21d9c0a68a95072e442c4e34397a18e3664110803b08b6200c5278e6d1d820e5c07981170ace1346737871888b7007408a8aab05ca40b21ecc0f50d261ecc35887f30ef2006415f91430442387c4e383d915190fde885801887b33e7c1268a7916be1a1419583f70bd103d634987b300320f6407a8aa487b32a9434986b10fe61f3c3b386e10a9d0afe08881211aea271a0abc69301eb1ac43f987bd08b5006607a8a3301ea249c00c85270a5203d428b8aa915ba2c341c78c230ad219940ec85b082a704445d340f582a603d44814153803214a407a86af14264b948d68a2502a6055c8398a3082af1fd43f88d4b0fe61f3c31990c121e20ea422c854b1d5642a20a9c0f5003246b43fa87f11a961fcc3e787bd0d1a145c51785bd1e9a3dcc1108153115a0afc36a84d10b5e15a400d90f11461054e3fa87f30f7a28bc7b982210d1a3d341f885bd0f9e184c1d940f581ea054c1ec86930d661fcc3bc88f30b4e24320a9c69301ea0f6435987f11a961fcc3bc8153211218cc00d864482a700640ab86930d661fc43b787f30ece054a1ecc0f5074b1a4c56486b282131a4c35987f30ece36648d087f10ede0c741ab803c81eb0f6408486930d661fc46a580f5074a434c49443d98d2603d4084801902ae0f6435987f11a960e3c7878ce114e10f6600c8bcd0c9e006435987f30f9e18fc5bd40f58dd223f435a8108807b00ec35987f30f9e16f475f8f4d044e1fac07a83d91c6200f2387c6b30fe61f3c31f46e98d26042435987f10ede1fcc3b3801902ae) (ReplayFast.packedGroup 6 0x4e4070834f19523bd477c83290d560884138826d1aee0f245de8367070a010403e84f5027e323c5998235015202c406380ab11861e4428e81811bde3a847e785d3024205bc1ac8cb5192e34a4664882d101d05be0b783d508561e5428d823d1bee32ec64f8ccd17b20a1417a416f992a345c12d8d1e824334d464d8d2b04b6348a070c1390096041c1bc88c7232e00ac01480e11e2e07c41df8121109e442c907831b0ada0884138826d07920ecc6b783850f22069c126818324f237bc239846724c63ac41f8856902de092c52488090f7a1de42ef838d0a462c62125cd39100a2d6a0b7c517100a1912070c8c7232e005c025837901c201f405780ad06220ebc1e441399092012c1bc8d7701c205bc1a641299d421442025c107009604a44d883a1074604e2094d2370096328402581070d560ca477c8e770d22012c77c8329020e1aac73b8ca92042465c0c091851d42174c8028128847b2b9c5748be915d907ae8dc90f68253192c292854702521482025cffb009504e67b883790696031406fc57b09821fa2025c85f009501ae8af8239049644fa025c83d009608f41bc82470749012e91b837900960d1c0928f170272041c34d85470ada01ac1d9906f1abe127c309406b80d607aa025c139107a041c1bc80df03e2048442785e902ee0f4c66084ff0096069c4398cab08ce3ac206fc32b065a1a04343883d020e0de434d84dd0ada10f41dc849f0b0a134c837841b01be3d022c3c6850d021a1c94f851508ce161a332cd530afe0b7c3114139862604e478b81070d36199209cc83d02721ad21c6ca3d1c262a1209cc341065a1a04083837905fe0c447cb838d03e205dc09c80c51f9649a235ac3131c4a1a041bc8107107a213c1a6811d1f2e0e322d8d0f725322c0c31487be871b1a04343856d0a4a151c26e838d087a16c234dc6a31f2d18b631683f68d23021c04680a9016e44722c2cf0d093e161426980df090919962a3864f8a4a3402322cb5b1a1112c625880c48a9f4ae42a74643a2220f2231fc36304d60f22316cf2123d118ae6c08279065609a2309cdd91ac6144a2a7c6a711d6181a21ecad721dd01ae03584028773151c0f5437f9a5a0ee465c412986fe04a221dc5cd068b415c42a802c83d716c40f5843b086e2e8a0f5cb9f087a3462083c379020e153c1df834481c303840f5454f820e04f45a681e304e2213c2a241078a9e184c369810721be1502309c54f0a7e1b6408385448a9f359c2f48b4d0a9d17be04c84d28bd304848a845b19a3634c421c8ba4820f07c409081068b572f8c311457f9ea618821ecc3d9201515d623680c48adf0a0c5fd44819ae212022a7d1451a01148669c851b95d616aa28cc92d1a0913ee1378fe689b7100c1ef848289a31e4431043b387660f22237ca1104ca3ad423780c489733b7c30e44b588de186a23ac2db0529116e30e861f011a02e21fbc3790da60f4a0f5cd77069905be36b837904e205bc1e983cb1b5a07ac46383f717c619ba1fbc0e91de5041e1bc810707990f667c18c3685870b0c16582c919650d163698f9722fa1a041a58f5106890efe1bc8d671f2e05cc340834680d70f7403543b98c1634e21d9c24d1d7a36fc26943a587f23c0a1cbc46101890e3624f80ea87133ec47b94107868e041c0bb437f98d230721accd291a42182c65a434b8db20d62127cb27049d0aee34b90e8852f192c68442898506262212ac4af0b11093e5958571124109360618e008477075c75380c3075d05be0b78f6884533f8c56f41798f6a1aca0b2c7bd0f9e3eec8c091e082a71a343148c2a82473ccc47588be822f045416282cf10fd03d62338191005900f6348910e803304541ff8ff52452083c45c92032139003e4888527154500360068a33007a0064007800d022e14bc3fa87f90fe21bc46a58a350c52054c89a400f81ea0fdc00740f5807a003400c80f5022e284c5148a3512a21a4417786291729045e00c803d001e1abc14b40f583e63c8c088868d0d661fcc3b389ad1c4227fa007c019007a03d4007852f03e604841c08122801f0034517800f01eb03d40068a2e821f25547df8a0681eb00341d980c98d1a1c3a007c019001e16f41df8d50807b00f400c910b007a003400c86af019249cc509907301ea28c451a878302fa0bbc4a840c9801a1adc3f98767019226b407cce1913fd0326006803d0032032488185490d6e1fcc3bc8767029a254450989ad13fe44dc114831f1c420a0c1b780f3021d0326881814d0d5e15fc1c180a310e2032407c824f0476417401640f98d5e15fc51a86b70ffa1e343fc86f1022a037417283fb1ad2197451284b5097218b425b8a1910d2219c1dc83b5036a1b8a01ec0f9001a28bc2de8019109e00f483c40f981f200341d9410f822e0e2426840f9801a095451789ad22520e0c693822108e900f600d915a801f006c27d400d801a0fdc007400d801a279400785d9155229bc34986b30fe61d9c86387fd0f1a1de42b7810e801f003458a803d001a003c07c86930d661ff43c687f30ef21ef400d88e481f300640a6800d007a003c4f291a10d261acc3fe878d0fe61de43d886930d661fcc3bc87f10ede0c746d991a100760d5c7a78227108225941c392a11a82295437783550ad60aec14487cd0e9e16ec07c867a82370e6481d410f8d261acc3fe878d0fe6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c2a8841100c6093409c80e11e42050c13d858681c31a0434381d71919018e021837900f208d411f824500da3bd41a3883d10e60cb42a8868108221a143438063017e030c0a184950b0d018e070826903d60c44138812102aa018a0f5c411079209ec0f381f5072e4a7a0aac41107ea4a7c23c845081c3104430180e1241242ba09cc70d05ba22bc28a40e18c06354c054406d80863e4c036819501c2010c03c8235048a01b408e8155074207ac1d186ab048e0d0412581390bae009420883e110da113a09cc24b00f205540218235048a01b408e83a103d60e148028341048e088428e8139049e2c9458f88ed11ce1a5488b424f9fe645fc5f48b7a8273010c11a8245023a0e840f590050682091c1108138849701e40aa8043046a0914036811d074207ac11f87910682072411dd22b0a39038628b804300f208d4122806d023a05541d081eb047e1e441d186ab200a0d04123822104760d9c13681390392175c01280e082730e141bc8fbd0a3a49e4043922b03520f0c09c90f9228e4114581423b8f22010c27f8501187207241f685d70c963ac401292791b1e21b425841eb88322b8c13386010b9e1734109865082ab01b4355811d0086401403c8341048a091c11f823506ca0d8c31f81c704da354c131826703ea07ac0aa8025016e20d4329853508b6175c932850508a60fc492290f90b623fca0f5c07900da1aac1a0836304d608fc13382631aa60d9408e8245048e08d461c81c90bae0f8412541c98ba6116c1098652832b401411e4155846a010c54c88c31d9504e647088df1a1e238a036c0431f2604e403c823f107a08d4030825b00da0d0412281c902aa2fd4132819507920fdc11d86ad1f9a157a0e4c13903d60722125cfcd0792068424241eb827215f403c823f107a08d4030825b00da091c11083790a861b4c1e58385049a37bc683824b03d643dc5f48fa483d707ac584424b8b06093c8a38a4312722d2c595812b184d07ae5f48b0a827304e403c823f107a08d40308043082207ac415841108ce0aba0f5c245047e20f411a810300c20d04233872f0abe066c27e83e1090904e60f58d6721f2010c0f58079048e08fc41e823500c21044415825b044209d409c824a83d7010c0f5853121f107ae021851700f208fc41e823500c2091c13a8da70fe61ef40f5867d05bd09ee225827a85bf145c125c41104960abe1fa929e8497369c3f987cf08b2092a0f5c079047e08d4122883d02060d0412381eb0d1109d603c8245118e08d4081811d017220a4021825b00da08fc13a824d0f2237bc30e427588220f246ec81e704ea144c6b98e07096909d620882df089622e4332827a84b701e4463882900863fe412d4265a0b6158212dc0431f4e01e412282350682231c08e882908260994171854311d601b411f858304ea006c12d4275882609d4157879105ea22e42bf80bf0b550bd633f841305bf11a41f742af8792079c0fa8a1108de180213ac41307c245a2132c103114a1a9c21d92091785096e5968cfe82732dec875917e81c31044070406d80da04e40e4cd67083d0556272818f0be104e603688c700f220a418882ff0a863e5c33f813902aa18b4062819508da15920aac1e724c2075c8f4413980f2010c03685430afa231c414831105fe09c409c80c5081e038402141399f2e35b40f380c70a3101b6463807910520c4417f827100861044090806d252104862c08575111901b603c88c71052091411a81030086104417f8271068201b406080e0820f0f1c7d540e187ea3a0a036c51700f2010c6e2826b1ade1044157831105fe09c417288c7048e08840628d5b03ce01b406380e10a2a19f4345810721f2369c3f987bd21ee46bc78d893c81c3145c20884fd0d120f842dc8451096603846d390f8820f11a4311406d8a2e104427484290a0630e41f08fcf0b72174c22884b301c2369c5ad8c711a3e2ea46978d29019e00d403640e18fe61fe43de86f10bba198458b40c7973231740aa8c1680f30de46548d81065601e4424831309de072413a8435243101e603c8107022901e60838379069a36043408685065632a446380e12106010c34380c704ea01e47fc8269243202fc06183c90b1206542b04079820e09d46a980431b021a047cb80c71952038403a832b065a01e4134813905be116a03cc27506f20d346c086810d0a0cac65488c72106010c03c868704ca104c3db825b20d6048212dc46f03ce0f2423484d0818f010c6c086811952231c0838379069a1a1419580e1210601d419684110aa21c8c22582751aa6031c90c8642818f1a14340868704ca031c3db41079b021a047cb8107047b150c20f413985c6150c94c8cb8820f08f40218d8101c20de41a686810d0a0cac65488c7210604e418282ff04de0b9403a8f97230e1a1c20885510a2e1c8c22583ef08b2118461f8581020e369c3f987cf049743dc94c8eb9160508f60218d8101c20de41a686810d0a0cac65488c7210604e417f830502df0a5425c4139882613ea070d28d04fa010c6c08ca9118e0cac19682ff060a0a548af80e10c5504861fa83ee820f2d6c5a48b250cba1f7c0b28b2281c30bfc3408f970d0a1a1c20987b7018e150c94840c7a3fe02a6234862080971a047cb8542808702a4025810706f20d2c8588f5100fa010c1a640a98096041c27483790762) (ReplayFast.packedGroup 6 0x10ee0c186b70fe61de421d846508fe188430d83f104fe284421e8f4f1d82300c4b1443d9806278a21dc0c5197e11ac78c8f3b0d1210de21b81ff116e242a21bc46b086b3d3c88041ff83fe440a149c4790c42048430d82930946284432943af99823eac07f92a31f721dd216cc1d705b20eba025c04b14d110b671091a51995107e4f28f4f13090cb66a6832d1009104e844832d2045103e3fa87f30f7a3dcc2de87f90de21f3c4b3893f0c52460c83082272362196a0a9c7f50fe61de43de8f4f13ca16f47b9815321fe26ca050c0a107fa3ee2203c9b91e9e25721fbc7f50fe61de47bc90690c4a141a0ffc9e713c63f244dc41ed83da07fa1f7c27f07d7189485e43e18b9a22fa1e9c9c707973d3c4b643c784fe41f21dcc26723850d461c1881280470054011412d86a204b20c2c68307d50206040818487131b647e840bb87164aaa032cfa10175008e0118064868b030c7a44343865e2f12096c2c9025901d67b8857700e90d064418ff68653027456242f586fa07c41e9427d868a00b4343841b0a2909ee1398ef702ed05a61e4816906c10916033906883ff07fc320423d9ec63df494383c8846b092c18a840712b108265fa87ae830f22ec60441819c9a37e4104414387ea3572025c5271219006e00d81870d4e012c0a1832904ce0d8c919801b03020bd20c3c1432042006c50d8142827f1b04867401b8036050c59990db048e09ec094c64b055e3422092c5410d7902a6201802e8037012c1c0818702860ca48108f27191e3a543558125023a08d400d917904fa39ec08182450a8e14744618fcf1d4208f40949075090a130c0a08c92803702a41c081431d2a08846478b330036012c1a140a982862ccc0c3813f0151061e1c0801b0096050c59990211e4e323c74a8125023a088411a8187068245e413e919721f22fd423385650abe486c0cd929509050d065ad834115a22a4c4d38b5716ba2cbc1c585a086830d044ba8acb159a29745678f1b05063c24846434196b60e241a083b9078e2d64597838b20810f1e78d87bb1a96482a1dccb5b07120d041c589a317d20a0c5ac434192d20d047d4917287132a3c5a8899d16aa0bbc39943679f72120c2649238827f04fc17a434394e62ab44c48b19164a4284591434195223c6c54742e1a13637f40d441c985c20722123c6a50da21aea11dc56103aa0992055c25f04c605ba036c27f1b45006e00d8b330285006e00d824705ea006c123804b1d86003200dc06d0156006c0a180ad8d52099c31e40ab80da45e40a1823b0d5601b4194804b20423c9c1c0811d1c4a04947b380ab046a040c12280ad0a3a3a84094823d20ea050427a83011825091626383f51f9e11fa11ecfcf009908ee036823b02861abc02582450a2e0d0436a84cb1f8207cc11e4341a0420b8a122c06d22f20f1c2c5423d8d5e145c8fe8d37100e14348f98ec50b5e0e2c31982830ad2373211dc34100da050c11d813f827e09ac22a827a830f061c0e9423b878e0d040a186af00da3c9c1a18ef1047904fe12282350652012c355823b06ce0d8c2e9813f246621921a0c14305eb0ca471241d381720bd20e4d09b2552158203bc0770189061e059923324560514957406d82860ca4025806d0d52099c871801b06c6074c2e686892042369428286070c920eaa036c04b03920f1c1a0818716f6406c460919700da2b620c3c14306523894110818721d62c720c3c04b028607241dc83c70652389411083411e4e047411a812507961aac325851707aa23148bf8aa7232e040c036850f23f247dc3ba82ef0c520e2462381870aa629f21eacbe919d6218a1e5cfbd07da3ac475585691fe6003c69d87e322fd0f1e8108142877302a40a143418d5e14348fe8d37237a201c905862f06810b6617082d90c3907260a18329009640841c08e2503921aa413390e306c6074c7a292330301072602581430652389411080a9078e0ee46d340a98652389411a8f27024a047413d8f89039202a21dcc7f11a961fe43788aa507722c5a054c0a91cf50f1e1e386750fc90f1e35891af0fe61ef478d8b1a8787284430e43bf895e49321dcc2af22e6257490589828767196c259816484f70e04025827d04f50e96950834d1a810e5e13f8eae871b3e945854379a28e2c3a1acc1d90fb2308a1a6c27f03063aba1a5cfcb08d649321a3c64b1a250d066c39172849f02bc1278f6c865b15a4312920484a3085412840758af2031202ac07500a90cae7aa8fd30cd50bf632082fc808f011c03e43198baa072217ac0a900590b7e24e8484839302e40e4808b08b501b6208852b00d900165fb8c0b186203dc00242dd874e254c66d42d18da23e72144cb23051229ca157d05f20c509f645e8f6684f7465c13ac5d301533e14054425b99aa1142127c0af0162194a0e4c64b0172185405a81c8849728541cc8a0114a108fe56c918f163101b6262806c83d7198c0f58d19086234520f5c437085a348a0aac6291649050e02589530096394a09cc27d05a209e2090c62108ea186a070cf2b0b6902b62a085470d4636aa03cc0bf015a0c62036c3f5089d012e02590210096010c03d85e90096010c29989150085018e2e980a880973ba40218f9300da018c1bc83470d023e5c20f806d00c60de4025834680c70de40368347065a01e411f8ef5107a091443986810d0e)) (q (ReplayFast.packedGroup 6 0x7f436c83a1098216dc2da852f094e155a2bbc5f7095e16d22bac1ff16f63d3c451455987321df22aac38b25ae41f47a783a918461bbc06a81b7058e18bc85c40bd9ef602f2276c4ed09e230922a9c9ab0456253a2a8c8851389021602f808509221c4a2a7c2bd0cd1151e0d681a901fe3a322a0c48308fe027c20145319a4e3392290cb91172e15545b745199ad6114228ac20f0036094a289c3fb003d14460ec9266868b39cc1a28f528a1f106435392268a1b08848d04425a4f614cc79642b7851e0ada0e3c425084602c475441c1838e0412092c1250381141e2518652832749f40c94505860a27520cacffb0329140e257871489f7009c009825286833b3c71782b484ab0d0490d825489eb11dc94b43b99b360cf204dc37b19da0f246ed83a101350b6605182d90ffe3fd428582de82e31aac0b8433189aa11b457d42fd86620bf206fc6d903c60ee417f80df116113be897859120c9137631485c120563dbc3e887cb03061c9c40684d520ca3b743ce416997ae05a2131d113196e405c0164249a2263b0c4e68edb11723a220c4c249031105a688983130dae3bcc33984a309ba19542ac926d04c60c040b491de8313099c6b7886f03123f92271d113196e405c7ff44dd8b8e342a000c4df000113466d387f30f9e1de42684001865a00043d183851aa63fb226dc62509920aba25cc4670971134689c86290ad218421eec275005a3f9420085fa82831aa42e2913304ce22a425683dd05fe22c432881411f8a3a221eec2670b8a1aa48b888a911ae3f941ee85e28993171c7fe44c5a12a0bbc88043f987f2100443744b989ca498c94a855e86cf0e0c0f980a309960d9c26d835a896b0fc47dc423d9ffa11ac341867d047a187a258d0671e6e183204dc09b0189113e227917282830e8c0a08360828b1a941338d6506c248543aa921f0bfe1404068814481eb0ffc051811510a2083c0d5824101e912561448b25211a2c8a0b8c33102e10ece1be8361079208540cb82b4865f0cbc24a4105820a099212dc3b304b600021fec3fd013e3ee220bc27506fa11ac00a809f02423ee42418683188a10f46af8ed687730df41d18f9a843f0cbc12f82111ec6087a1d9c34b04b73b8c0c883188477099c12d810504761a9434186871b49096e13381c9a1c60d8436f81c925c103b603d801b0d52099c0769281077204dc189831105fe22c41d9841722d62f1c6e7825a88370df40f8836684fb074c016827d0836153a24ec37b04ce07c41b38748883f3ee420f85ef1b15125e89686030056407c6b88bf909090ece2e683b2892b08cc91f40019dae3ff43d18ee31eb20744000446f88de09e2239c625198511be0b6836088db3b5c23583be88c31abc8a58e5b13c51046027825287671aa41338a110bfd047e2c084df0765040e09d86ab092e14cc08c811f005a040c208851088a70cbc6dd444f8c4a0c3a225c29100c91056264840285fb138c96840ed8d52099c07691bb17ba0ee200ec221022200720f7cdfb03ca07bc17e43b3882a031208ec11d03b502a64fc821506c5009631483b28023004401280a8875702fc060865485fb14cc09d82fd0d56031420a83ab16610bf64448411259907de013832f04be49d20f4c1e903ee0bf2224c0b91ff910f62019239235110de3b3877908590bf636081a30906023423282fc85b3028c1c18f2305b206a216ec43505b90efe1df861a80d711a4016402f805e2144234806a886b006c0254065a406019215fc0a3208e0df415f87fe883f030c2328f6d081f1194251847e875f16047e588b085b303fc951404d81ae389a025c5d90096013416c837d01460c1482383ff044209fc3fa87f30f7a3dcc4f28605022206ac0c187bd0ef23dcc4f28ec114dd0b661be81f123b20afe0fa81e701460c1482383ff051e03142328851245212fc3738d0721e5013602580a31f56013470b830507fd0136026804a82a70054223404d860a0f22025c3af009a3fec1d881f1083e012c62282d902a6103c15f895080971abc02588a3235a07fc1fbc3231f450ebe0268c45083e0b641d78385229d0ebe0268c4505b2107c1e482e523050b6616c89e6839f075c0e78ed486cf047c8d4415d88d602641b3815c85b33d3c4c341ff91fa149c4ef404d9ff63114911804d03ce07c416c85cd03fe1734341846b1dae3b8c0cb927b1f72120c6af844925290b660fa81e71ff631141fb846b1ffa1e8c5088001114249342b181971f6501369118ffb188a01341268dc105b21a0c33e85cd1efa37bc30f846b03fd0b6616c824d07ee0a4e2358ffd08762844926404d9d9235549118c451ff60df4149804d0d0619f42ea85cd075e0f2411e8f1f0c3e3ab40d380490232074a1d7cffb188a17340ff868308d63b8c90d8191075e027c05c404d852631147fd837d0bb210d41e482ff07ee11ac7fe87a3024212bc78f8d5304363d4c0ef91c301d6013221ac3f708d63ff43d181210002009c0e8918c85273fec6228293079210dc17f92231ff617641fb846b1ffa3b5c40b87a30876158c33f86871eca215c2fb8fb308fe01340cd902e85273fec6228437052610ec1fbc43513720fdc881443b88d6063c2b144378d06173476b81ff886a07fa149cd55075e488c7fd8c4506fa0a4c21d81a7231a009c829810102423fec6228436887710ec02583f72359) (ReplayFast.packedGroup 6 0x4640b986e5061a0584698804b190d0166001842904e201cc18982ff062207c401f803300d1013618982ff03e2000c214803f00b2000c18982ff03e210a4453803f894200fc4d880ea800700cc0f8814d06fa0c1418882ff06260ec4001881b094200fc4d883cd1aba041c03d841b1066021c0ea817f088a06bc2998583243619fc5fa820322d6141c10e81fd009a2e2c5b18b8917222dbc5cd80f70c161f5a01fc1d7007e207a026c0cf1c6a375a001c003009a01bc5c780599bda0162037c04d00dd01c604a830280df01ec138807300660c4417f8cef00d312ac03481d71bda22c2034c4ab03e20df44d88535016607440d381190dca397423f404d809a000c17f831307b601a45cc826f04e2320464886f71a1101a678f85ed08161e543cf849107b64ae4304845c80b300cc0f884ab116207540bf8c1b08fd01360198cf6800700cc0f8814d06220bfc1d88069010a016402680710dfe1bac0fe81dd014a06d40d8807f186a33c466980890b3a3a4c4128cf3095633e427f8ce7000601bc1ae8c8a80ff05340f88085009a01c437f86eb076207f4052858d03ba06c40da86fb0e0e1be43c78ddd0f260164182807f081213a42c185491c9d01fe2c6806900fe01bc1a7858909563344619835d06be0a1c7be8c891c9a329a03fc4ff0a1233a40348f3d0b3a2f4c9378c4080df39e43d6405983e201340f8806902ee053403886fb0e0e036c02c819b1e7a2eda02cc0db00de053403886fb0e0e1be401981f1060a0bfc0968303025e034c02c807e81a73cf45d8405981a601640dc8eb7058e087479e8bb2825f07c462a412d81b601bc0a680710e061e9c37c872903e202140198311010e22c44128489095604b46358c2d17fe12ec0dc8df0825b0c140f8814d00e21c0c3d386f90f1e1e4c17f8c5318be0f6c205845d0c12189c30584bd0532313206dc14d00e21bfc37583b103ba23fc0d88bf1029a01c437f86eb076223fc37d870703e201a40bb819b1e7a2eba037c14d00e21bfc37586fb0e0e01a40f88177076201bc0dd819b01b623fc0da8f3d1759036e63281bf00ff3cf45d5406f85fe021418889b103e214d425784ab0912053403886ff0dd61bec38386f90f1e1e4c034817700b200cc1d881dd00de066c069807f18c6318475b83db081618d422e40d39e7a2ee203fc059059a01fc75b8bb480df053403886ff0dd60ec40ee82ff010a0c444d881f10a6a12bc25586fd00b200cc632806f0d96300475d8c04810b01a401981f1029a0ec406081af03ae07440ea817f08fe306c02680710dfe1bac0ee8c4f076201c437f86eb03ba1be43c986fd00b20bfc189806f17fe1b2c6008bfd1d76102c7048c0480df0ec403886ff0dd6077437c87290e3e1bf46298c55185202146f083951e7d013606780d318ad00ce0f8808d094e22c40ea804d00d205fc1be81d103ae0f340d3811913620c4c0838479060a11ec0248875029a0ec427c806f1aa600cc214908b0fa500ce1d88313060a05340f8808d094e22c40eb89b106fa21d41e681d10092041c23d8479009a0754034817f034e046427c806f05fe00cc835865304c2074a019c08d094e22c40e881d707620c4c182814d03e226c41be8875079a0124083847b08f201340ea806902fe069c08c84f900de061422d80db0066097c10c84fd0d5900ce135808d05fe0c4c016826907ca00cc228851b1905036e00d826704c20ccc1f3856c80df01a40ea81d103ae06bc00d827904a6145410184f70b0614fc72a846b085217b4068806f01a601c437c86ff1bba1bac06d8dcb189101be608806f01b6312c617812f11fd036e161825880df1d1c6ee86eb0df223fc037803518cd01360f8837d011a129c45881d103ae0f340d389b10626041c23c830508f6006c43a81d5029a087c124804d00f609c40b985eb025a0c346868c991842310c06d8c84861b49cc11f85f9229608ac186412d825a012c0b0823f0bf208ac8a5404b8d7e012c25b8553144d012e525804b148904b6186927318fd01361d881f1011a129c45881af03ae07440ea89b106fa0f3408384790492053402683dd16c6155c5b38b7116d6372c09687388aaf04bc6e58b7d01b62dda1eecb87173a2d9406d8b72809b07c404684a7116207540bf83b1060a06bc0eb81d113620df41e688750092041c23d8479034e0464124814d1726013427c83dd16c501365c18b7f16c22da40268b7489f322ec2f143dd8036094c28a84f70a7e39542f683dd1b962df45bb8b671c7e2de21eec739025e1d145b585a516d909261378b98825f1cdc39587390e4203dc097818b09d215242c1421f83e204dc67d826b00662e0201fc089016e20ca019c1f1029a0ec4019803f03fa087c5cc814d1cc606d466d421f83fa0ec40a681f1006600fc12f826725ce2e647058c1683fb07c462e403398a22e340198e0b1cc630340da835d199d05be29f8d0082d346fc7ab8f4f08ad00ae8198b4f240e05a40ca89cd07ba481c0b48195139a1aac80280df002a00ac10f81fd09f2193a0b4d11302d101de458807682d3092490381690282171c0b783a12512236a124c5c7240e09247f48453028205ba0fec02d10de479206fc1fd1ee2037c0ca41fd93620e847ef81fd016e0234045921d1ed907f636c82f513620e8c458855703fa3f7c1d086d90aee3db22abc9b10746))) (q (q (ReplayFast.packedGroup 6 0x1894844409f802625b40bb895d12a20e1c00d818306e21de43c383b505ca06440448011130e03d43508ec7013e3494221802c813f004c4b6895d12a20e1c00d894303060dc43bc8787076a0b943bd8773063e489478e408782ee004c4b680110ac615a496a856509ce139400d894312ba0c7c1c38073013e03bc20180872246049a043c0ef0d4206940d380870d8200b435c844122d5027e2b284e709ca158c00d89430d42042c3b28d99022206940d38087013e0264360847f005a1ae46ae844522d5042e2b1856912ba0e1c88340f58036250c4ae8221218e1d946a58e05074a03468ba898480e71a84438901904c617147db82210322139c90181010ed215940ec900680cb06442738ee2802705dc008801280930e641c78a4e80273dfc024801300360e0c03780a300ca01cc9718ff52452118c0508de5022a08cc5ee80190bae06442c481ab0d460402050c0a30706063c2c08ea50356484c0f29203254501ce0518f7f00360e0c25f8073017e063c2c08ea50356484c0f2909724062f7409382c5002a0a72039c4bf10da37941ff8115051a01cc27a83f503222f72039c11504822fd4037838310a203d423383ed17ba064408086a304c901960518f7f00260e0c03280731d7a4a54901809d05be12e45ee850a813b028c037838308ee157c33f86871e96054c73b407380de0e0c7fa9229201a0f7c2318bdd080610f416281150a1623a40e2885680cb01bc7bf80130b02137c7e586a31bca0ffc08a8f6310fe090405784d31fea40340ed40498d42004c00d83831efe012410a80650d0617442e7928f04a202bc0618073017e162420c912504020b62039d20317ba045a032c5ff0c0612b47af40499efe004c0bd801b0092480c03292171b8501960bd80130092480c7bf86a100e60b141208df480930194024807384664432024cf7f0d420e0c02485cf00e606440168bdd013a111a039c68307063a942b283ff039601ca024c3830d123024143809d048223a43a0804905660ca40e5923480cb3dfc350801b07061a140328333032204040f040658d0a1a8400a8233042e45ac2ff850301a23cc46f2858904ee1064892807c802705ec8198f7f01421a842e684a500ca1e8c00d8383051e0a440858c090482004a085c33302163f5c080889318b5004e1c18013013a0ccc15c868910a60a1c0d44065814217347bf8065030a0c1c14940a1814205fc0c28065848208cc032418587060ae4158809d089505fe7bf830702fe1a0c23592050526128c914417f8abe49842388de481430e0c051846b1f7248a41df84a10d06096c050906f0ba610f20bdc17b065e3dfc0bf824100ca2fd412d86a504ce359425281c909fe301a0bfc17b07063dfc051850b08d60adc7dc881724520b8421f817f0a0e3ff490292af03aa4a520bfc5cd216905ee0bd8383014605fc1a080bf05c105fe0bf821504d60ffa0bfc23304823dfc5fa80a300360e0c1b0921517ba076c23388510abe486c1fa8d5f252a04ec3ff417b8d4a0e0c0518115058a045c17c821505c23fb20bbd101212a4a4c1c580690259004636780110d8504b600d89dc82330e2c03440118022189408c83830702250c4b6812d1302436c4a88137a202422407b8809101626143bc87cf0b7a47849508c19236d04b6008862502320e0c1c08943220225b436790db222625441c3812d05ca19cc2ca812f996e17ac2f284770d061a1433e8565084206440c3412da1b643944a8401182320e0c1c08943220225b436780111302431463a82e5219e25441c38e69076a08843c385eb0bca1de423b8683257a4a82008c3830022436c4a84011870625b408c83870d3200447f782e518e904661c1895c80230e3c1c1838112863d842ec8011220215247698c7509860b941da8ff11d22368c3c387890ad2089c16387670ef22c1c7108e15035e498407984d507a216f48db40f78d320e6436488090ef241a41a68e1481d70bbc87d40db9e2a3562069c87120e640640c48bd6816741cc0a040a58d4a3edc83985c508020fe43448c09041a446204ad10121ee42544ee90fd2205021635086a70a8901fe437836880eb199c3d2407388c63792038d2291036157a037d03301460e0c12192a7088d01a603481111c421d943b38e050f0e1fdc736406981460e0c79181ab03b2218202cd20304c501361c580a3009a1e1c3b387791c424214665404da4ce38ac0ec82e51d4a04540c19036809721b4914403fa1ce192c65740339cfa2842001c31305fe07c4019804d04de01646f68003095e3c7c0388e7111621a9c4d8867f2436160a001c003009a0c4c17f81f1085200fc0258cfd0006016467784311a01012e00d831305fe0c1400181f1085200fc026826f1bda09c41be816d00fe1b9403489b1079a11bc3698cfd216e012c640406985fe000c18981f1085200fc03980591bda0c140198069003609bc037807f0782030418882ff0eea0a1c03a888d049a433c29f407f85fe0c140198003085201cc138805900d2006c18981f1007e09bc037819102da0eec4d8846f216e440a037cded04e207c41be879b00de05cc0d3406f885207c40bd81eb023220541098b4d1ace0df43728d0705324b1c1b0830d1c2205841bf8a0a80d30bfc001831303e210a401f8ded04e209bc1be8305003622c40eb81d103aa21d409b89b1034e) (ReplayFast.packedGroup 6 0x43e4025838d20323d3c87b404b803627745f390f9001e00040258b0321da43dc60a802b06f2440c7e4929280972f9c87c8001053e182494c8bfb188a0de2007c37d001e3c4c87c400f8442006c4ee920d2525000600d804d009643e400780010a0a43dc05189dd0eb6349a025cf7f012e01840078001014614141be86c300961a0c342867d022e084405483ff05f6041c74e80710322403c09183ec8097003c000837d0d863dfc04b86d7010e030c05880c108c6012c91488511aba0272043c00f000201847bf8097010e119c062809b0d5621f4120811681373dfc1be81091d4a026c0c7830a821307c40f383bd1d3a07041d98264818b0df405184df0aba3a940d583bd02c62cc2043cf7f012e0184000800f018a19fc34384e7021232a408a8087061504260008851001e230c11c820f010e0c2c1ff40c590a248a41be86c30dae3dfc2af921b0b120c2c3558fbd07fe04547b1814b00a602bc0a1809e812f01840078001014614141be846b00ca3ee49148f7f07b2040c25186c302121e8c92680970522014c1048bf504aa127415f40618002003c062806108d648a41be8f7f0206128c1ec80a31f72019436181090f46493414881df012e014c461809f06660fd4021409787b211ac65f92290146045404b810710360a4a084c6850cfa175430a88c30589040e0518fb900ca11ac7fe8bef0c3e1a0c342867d051e3b8c03888c30571031600780010a0a013487c843521ed0186000804d001e040c21a8a370d322c8c5398399018a01840c18e150efe20443648f0f0c4a280c59240c5809a28dc1cc80c5030638543bf88111b42163c58840c58a2e0004051804d001e0df475281ab03e2149417184df0e5e143c22c9105163d01860268a371efe0004051800f06fa3a9441781ab03e2079c0888dd9018a042406182fb1afa0ffc146811508ce09fc110806114e627a41dc9068821324ac41892288207003c0008505009a2c64517868d02062dec35887f30ef2042453540c5801e079c0fa8001009a158c78884630a863a741de80c502c20b5c1ff410986fa41a470a827f03060ffc74e8ea48207013400780010a0a2c6400d81f11e4604445e789e0800301340079101131225740008951086a26046228987073203d48a7898481eb132431280f68003000400d894280ab074c1078f5a8003003c02680550dae261c4c487f50fe61de43b3910112ba0df400081f1085a0e141e482e52262460c312823d13090006007804d00aa1b5c4c389890fea1fc46a587f90de24404451897f09de260c35480a1130a11ac2e680011f1902863148c9d226901566aa800e809b2f9c0074011835609fc84c400f8022003c07a8054801f013400880550142028c16e801b001e042461d8d27020622da084c38300de055c2b385230a4e04245778ad5123e131c82181ee821330ec69390eb0211003e05082dd0146049c00782211a4e43ac081810983fe054422b41038d6e353c0a9400f81420b74093838302120b1408a82e5059e040c555850b001e1adc6b487f309661ef47fa922907e211ac7dd8aa8801f4524007811f0f65040e1628115059e0b941c18109024a042c4f3850b02062fcc1148ff3023f1aac09d811e8207040c5384127a12a27741bc8d2702b2049a026c01100aa059c5448aad0706013406841678022015405080a302ce42541a4868d0fea1fcc3de87cf040a2b0c2358fb920960fc46018ac082cf004402a80a102ce0d240b58177803626e20b5cc3b1a4d059e09b805482a7177c25a853082a3137c09d8460826f0e0c3fa92d707161fcc3fe81d90ef21e347528137076902860378aa501422a1408c801b13e504de172818325b60ffa081c31f0d6e23446b0906c814301bc5528103145e29ac00d80a113c1040e0378b19154a040c1628115059e04dc35b87fd0f1a3474535811111a204fe00d89e0826f230458c90f716f63d5c11f85990b2e16047e5886d112631ba081c06f11822c64110801b13c208cc09b8b7b1eae040c11f413780de41b418f8a6a824f042c092c59b0b2e3f72085cd690b321f9a07acaad00360e0c4f4804d14e503be71087651c0a0c7c1c182c5022a09fc17283751086060c0ec8ea481a3006c4f440a1870e01a204fcbf5247a00b2043c0a110a10156008898912ba25b41c5808700aa388a044d073003d021e008898912ba25b41c58c2280ab164c4bf4013863e0e2c34a86330b823d743be88090ef21fac79c84d506d900460088177002625b402a8983010e2544044895d130e0e943bf881124150226009801102ee01544c189850112260443882630322139c90185650ad2116487a4089802626144ae805512da004404389510036250c0448986810f260c4c3801b128625741c5920b07c620240ec813f086d015600d801302ee004402a90cf04ce1af406981c90d8201cc88c90d1010e04940b5816702da46a40a8408784ce3f2c27f85011dae18047e1921e80e714f46e2823a80ab004c0bb895d0036250c18f8011130e25b44a8838700e6260402a808708d62614044c629026d01560bb801312da00444c389510036250c4ae838701ea060c1b8877b0efe0c5c4088d990222027c06880550111034600989510022261c0bb896d083e0342044c08902ee0644475801312da25744a8838703060dc43bf88110d423fe401682610bfe)) (q (ReplayFast.packedGroup 6 0x15602a8071805a003c5094055805a006c4d6910313fe004c0198a32809b00b45184033805a006c4d691031efe00044ff806504c628bc16e822b146e41fc13f809a805b003c000829f00e2006c04e8f7f00662aac53889e7009a2c740098b2104ea11ac032802c809b006c4f3800114e2003c555804d1642496c110822b20322c5a026c01b13ce000414f8a71001e2aac13a80650b9a3fac3d18b1704fe4662019c09d1efe000414f804d04ea11ac032805504ce17347f587a30242005410d80330132120c20a8fb880674b7432385cd0d5200cc14981d503ae0daa02ac09d009a01942358001053e09d47bf801b005b018402a86a5049e01cc1fe853d1b8a07dc016407388d6000414f82750a82357426984a3240901560328609001e1b6c039831907fa015403f407388d63ff41df924d0ac6128c0cf86c2809b000414f809d0036003c03c8a4f00ee012c141831f009a0e1404b80a500e62ab47a784d1154a41cc8a440a5801e2a9a04bc00f00020a7c04e8079149e006c025831f00ee18a414185ed0d2a17048158bfb0c96025c3e886a50e4e32bc26a8e4a80f302747bf8001053e006c00782ef01520e141c58a6f1372460c3148a7300e6192c6638079017a29ac13192b10322139c09980fd05fa0412039c6a51efe006c13380a500e635940a2875508de449424b40a980020bbc00d83b50f0e1e2c3c287cf0de2352c81d80ab015227941418f0f0cee0132055ca6f0c52449c787865f0d9a116434b85690b223ac453a40a9876a1e1c3bc80011d2239b4110822b05062c5480c8b1a813b006c0078001053e42541bc89dd013a2c0c94c929307160c7c026409d86f2027487c800f00020a7c262801b13ba425405490f704563a4494940a98d4a21c42e38263198a3b0c1359170813b003c000829f098a006c4ee91311e9e189431790f722660e32030c0611d8501de0078aa880e301c486d80768137019423587a30ab61a0c1fe800b1dad01de00d809b00ee01fa04dc01b1efe003c00f9017222632dc271924f0112144c13184c722b20d0c04f81912406121c33e84630bc21b0462d80fd03420d940e7926d1c5e19ba03bc001001e026c5398aad00ee27a418f822b0c723e8c83f8183072e2c8a04dc0010fea3d3c3f889b90096352c96b8f8b0b26277a03fc00f154a29ac58c838b1f222c2202ac00100fe29cc58f805513d101fe000800f00fe3d3c4f289bd22960cb204bc00f14e62ab458f801313d101fe0008f4f1372452c745804a80ef003c92b4071a1b6003c84a800121f2006c4ee8f4f21ee007c92791431606088492d929280ab08ac40c8f1a8097003c4e3403f8d3a0e3c3178fee801f0df476680710096015401f800f1efe000414f86af003601dc0b4819501da05ba03bc0550096099c038800f1efe0df4000829f0b02137c7e583af02e2434403f807711d61d541de91a880ff012c02a8ae3001e3dfc26f801b00e200fc000829f0d5e434403f8575026901fe13381710d52106c09d8fe904f901de0b8801b082209cc7468fe900ed01c602a800f1efe012c62280b280c311ac1a24055801e3dfc0258001053e015413a80651fd6003c025805525ba189401f843500e1015601f843500aa0184038c071145d018601f8d550dae012c00780010d5e41cc021806100fe28d44ff89ad24e6134203fc04b20e6010c007803f012e01ee86191a080c3015401f8a6f1ef228ca02ac03f1aaa1b5c21a804b00aa41cc021806113ca28cc22f90ba80c3355436b8001007e18a45388a351b2e1fd202acbbb162d012e622800f1efe000401f809b0096006c02a806113723d3c5354061807e000403089e31e9e2c4a030c0010d1e1acc3f987cf0fda000458a90ed13c9015604d807f001e3dfc000829f007e1abc235806500c202e41a58ffd08da02ac1df924d00aa065409e8fed0ac6128c7d981f100f60eec0cd827a813700fc04d8693001e136c000801b012e027435991a10ff20884378914301520a8432e8f7914e102a634986b30ff21bc47bc8a7114de2fec32d8a61096e2a1a04ec00f1efe0194131409b81360274050c01b13590276000803f0056006c4f389e3137215bc4f2409b801e136c04d802b052d026e00784db007e27fc51a809d01361a340008a330d660a0c3fc87f117f61bc46a580a1147d02764ff8001053e1a0c33e85c71c96192c5198283195d026e235868d06961e8c1df8563225209fc0c192d8812f00044f389b9073203d419189e5010f0a0c026407f807e10d45178001053e20f4038804b801e000414f804a80e3003c0008a6b073200fc48080f710122c543bc8ca280971894157806500c2112201fc03f17ce034201fc37d007e3c4c539403f801e012c6228be7164a00fc59180f5005628da01fc001050618240258be7001e3dfc18f8c4506fa0a7c314804d070a0e6451b80d3163e00fc34a829b0dba3e1426e801500fd012e0258be716310136314836f0efa1dfc33a88111e1d012e1be8f13188a012c5398001045634cc000829f0929012e622800f00020a7c13a804b00c2003c0328f7f01723ff402687a280c30ff420b404d8c4a003c1be8f1308d6000414f8a73063e022c6a982db1b2211d440b821b009a486c21d867f03ae0d8c07b8a36809b00041158033163e0cc434a8dd2809707d40ae400f80362774000800f17ce) (ReplayFast.packedGroup 6 0x8ac3e787bd0b7a3eec0898ce112f1044e05b834f0c66430475183a90c1e0f5c1648fd500ba1d0c0898df71b6238b2038c7f50fe627944ec863300e1031600d80c513ad050e0a182210036034c4bb8f4f18b1050e11080ad1e021ef47b98adc827b42f458f413b93de26547a78b38802300443bb8d1c826b2d3c0064133a56e0002069c30901a504be34c9024813f02dc04f412d82220042074c6930d6502de07487f3016d049e232840f0c3503a63bc8879203a03a2092cffb000102de3fa80b681d3006c42640cb99c2000205bc8cd000202dc00d884d256e3cd4368888f104222cc43c901d0ef61dcc95f90cf10b902de00088cd06fa423a046c01b138d00e618980390002037c26591a30dae19c40f683c90b6a37044124039862602dc36b814d0ce6039401c8f9323bd00e605b814d07b2023418983b1022e09b42268041007102de05b83130dae4a048d18ef30ce6032c1be90e6819703a46f940b786261b5c33680b70c9a0c4c18086d70caa128c33940b79f260c4c36b814d016e3d440728672816f053402083d9011a0c4c1d88039998a2f4465680cb0ec21c1c01c8c80811b1b740c9408b8116023405a80b71cfd01ae046806a824714ac000411f9bbe3bf42d94117969a0002085cf7313c9042600d89e2820f19dc35940b1816240ea082c34f1ca503f6847800081ef0e648ab40f58d26459a076d07317ad008e013802281cf191c70740d380de2072068ca2500eb2b6405c800100ea2b82062d20d14bd01d62c6809515be01bc7fd8075203208843fa920d0ff21bc40624075812a2b7c3fa87f30ff21fc43bc86f11a96031480e8adf01a20ea402c90030736221c54e8fc700ea44ba068cadf0c4a18bc28d886b078e2a72062ca4d12b60bbc8b98fc70c4a44cc530407581b2123403a40c3875202f63128d028173091c00040b18b7618bc404880b101a1ef43e486f1183e0674215865a81571a7431780a9871e474a052c6b30fe61fe43ab86f100cf34f4033917281430e64043402181ba008468e409f983e1ef43ef87bb1a9618bc81d85db20ca001c1ce865c813b006c47e409b8a6e000204ccf350001025e3688000812b001400040898c521fea041c43500c3037c00040138c522792005d27f0bc9001600290d90996002c8e580128017132c00286d5003e144c0448f6b00c2450a002c6d5000a1b0c0d1851306b50016265800b0daa43140028da909c1001629d80830bc605d42d185370daa19cc71c90c51e6a002c78383890346433c7ce8ddf075617841d6832b0952229c0cc83150009020e36a8e968017002c36a84cb03d21b0a005c5c722b24364005924e80ff0e2c1ac92d6801f18a4007407983860e7a03bc4f111e901ce07f927680e3132c0b24065a39e0002030c67304e2178c8c983e90a3100461c180a300220b1202dc68f02f217ca02cc38b0751012e2e08633009501561c78fee809b49ec77e91890ac1012e14183230ab101263678f9c805b05cc3b84013a18a002c36784af1f3a1782007c5bd01463c2c25984b0800301340098033005a015402580010092169c00982831b46003c3bf881105ca0162025c013009500ce00d89e6801f00b41a7800f00660034068404980260134016834f001e00cc0068b2113ca2c8c3678dae8027004c02a8033005a003c000804900ee0fdc55240498092004c02a802d069e003c019800d0002016c5918b151e0e08ac26690ab1b39016e024801300aa00b41a7800f0066003400085a705061dec3bf8da3062e204417290c916320166783909f211101260098055009a00cc007800115562c849418b16802701540268033001e0004024837915562c8492d80130442406458e404980aa0004019802d001e016c84a80771efe0124651877f102236842b4805880b7003c000829f006600b41a783a700aa0034889829b00b62c0c5918f071efe098c9018569233e3fc411082e5025e4b4a02dc3870b4e0a0c3bd8da3062e0b9470c8221054e450c2f58bbf003e11f4367867280ab0134538805514d600b41a7800f00660034539901725263c1c1c089b914de293c7bf8263222632dc901809f0ad2116487a919f218629b202ac02d000200cc0268a71069e003c0068a731e0e0e044dc8a4f21921d943b38d4b0f0e408c7d6859314d1013602681770002003c0268a4f05de00b418e805500b60ce41109019007e29b202dc02d001e00cc0268a4f14de039c3b24055805a0004007804d149e475c535404d80020a7c019802d009a0bbc1c38da301524a62026c02d06460004019800f00ee0124043404b8036012a019c02d00aa013402a8f7f00ca00cc1318a6a80ab00cc94990f7025a00b434c800f212a0e1c000805504fe21ac3128d9d05423fba02ac00f212a1c0483f4033801e00b41a78001053e1764019909525260e1c34c832300aa41a49508083050215ac00d89dd012a4324115876905da1d948cf88011b3a164c3b7849b0a9a016c20692bf0e75015601680010ef60c5c864812c806700b4019804d88d60e6407b8625240a187c2b4827f1b4238a48344033805a003c0008a4f0826006c4048e81137100b601680a1000201c40168033146a0bbc14f910313fe0e2c74880a9045601845174033809a00b400d89ad00e200044ff803324b628ca026c02d003626b402a804d000208841159019145d)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c077862101ee196c8b985cd14762af458f80df20ca164459a411b803627c2082c3f1096611dc8b0865b0bb62d0c3128eb5163d03ee0928abc81df1894317813c8023004407740e98ffa1e343f9877924ce38ac39f893681a3433c51540cf94f6025454040a98d1a0ea46d8920d0dde18c401d82a10e79027e0678152813314e4000409782aa2c8a03cc52f000101c61479289056900ae015807115b500ae04f802a80230444008407582220d42038c07112ee355c04b802a80e301e40388adf00ea00ac068923b04560c6c18f89fd0d4a0f52040c2ef026101e600d8075135602e4015407180ea00ac86d801b0266245c01c829f012a2b6403889aa80eb01e403a8ad90b76006c34a802b01022b7c3179195108e27140b189b70d363d745f48323025e2b4c404822d044a1fac07d84d90f7a058460f408180360d3c14f802b0266245c01c8071138901e61c783b1020901d634a809515be18bc054809515be006c03a86f51022046c4db809515be01d437a8811023601e45264075805601d403c8081122e03a404c8ad281d30c741a783150d3d0206099802a80f30c74015809515be3e5c33e85e504420ce43b28d4b0236297a03ac02b00362f9c4e24071805625dc0008113144a08ac79a880102562b4a022c0d9050900ae00d89d715c200ac000804515b23d3c3fa87f90de21fcc4bb8add004a338456f404595c200ac00080450bb23fec03a800c808b006c4f2800515be011436c837d03f20f3a022c01b00de25044f2800515be45bc4e2402b80022b84015804501be2b8403887f50ffa1e3456f801b00f227142a889b71baa04dc4a0407995c200ac56c80711e9e03a403c896b010241f41f7805881d32b6469382210fea1fcc3bc876701d229340968e2081d32b7c69382210fea1fcc3fe878d0ff21bc43b387bd004102de96b81d901d101c60158ad915c20b74570802b00e20002040c01b15b22b8441c894112f201e44b5868d016d01c6040807081d30e2c216407195b201c448b836712ed02063fa87f300362b647bd89d6805702041a785d901a2025456f8081003603a401589c481d326dc57087f50fe2352c02c920b0c4a44cc4ec4081812a2b8400d80e9144a1a4c56f86b30fe61fc43fe87791a9604d4003c007010103a600d80e90fe61fc43b38d4b0002289456f8ffb138a431c1109019153a0c5481d40e995c203a45124135936e091407b411f8d320e6421b8e5e811b16bc81e85b48007000c17a4081a112408c24d838f063a1e343b686f5076a0edc8638d8501aa06dc0a540658036012c0328aa5010208c2032c9c70002059c5558113155a1fd43fc86f10fe61d9c025808d07e203741108064811b012c051838302262ab43fa87f30ef21ef40408aa71122177c7dd822115520b1415b80e704fe212c5278e611d81012e02580b9023e2a944b68aad1e9e023208fc113155a1fd43f9876701022a9c527801b023e4062040c167155618bc04041138172012a040c04b010202e455640b181b21234089408180961fd43fc86f10fe61de43b383a902ce2aac83b81c3069e222c527839b016225b47e3912f05e2123400d8113014e271c6e88de3241a36c418f8a230a9e088c150805b06ea170c0798081031502c652787f50fe61de400d89c7241a088403dc12d1b61019670c8a4e809b18bc2dd834f0fea016c83b8fc721d60ea43fc854f0f8a1bc43a2819d225e122c06c81448097012c5528065154e013454a81671556254c058404b80f625b40328aa71426059c5558a4f0096046c55488090b8e006c3b385e5023f4b7c4e3407b82ce2aac0328aa70c5e254c1d39033068d019604f8aad00ca023404f8aad00f6284a04fc2d10001013604f8aad009a00048e6867d22b1027e09a804d809a2ab4032c2dd154901360268065154d01360268099153d0136509801b138e0c740b38aab0c5e2a942dd869d09d204cc488812b00021b4429b809f19ae1f1c26b84eb009a309204fc88b02ce2aac5098aa50036271c00084e9063a101491d811f013e13b41f891211b11059e0008ce1000a2a944b6801b138e05a45568167154e436c5098f35256e0c74864869d153e24443b2812b0ede254c1aa416980360f4c5524167803601245568001000a2a944e380cb0795055e34682ef014a460c4f24107880e29aa03cc95b0036298c56c8f4f136d00de11081070eb21f84033807904fe0aa415682e905e2059c110810710161a3435987f30ece0ce419f8679064200dc0ab41678056088408387e10cb6189489981070fc21a3435987f30ece38648978a5882af00ac34686b30ff21f14047834f0966196404987090e0a1d1412b85f30c2e44cc44b890102ae40fa03cccad0442041c3ac87e100ce21ac312865d05d21824110810710160d3c34686b30fe61d9c70c833906420a2c3a88781120201e481f4107862e1ee4083833882c70e644db40b7816e15520b0c0b707e5057605b8afc82b302dc3714157816e199a0a9c0b70e49054605b873a80bb02dc02e414b816e3f620a2c0b718d9029e05b80a6828702dc3884113816e1c5a069c0b70fb5031605b825c815b02dc3af4071818a01c405680df022608ac06980b7107225e44b5868d0aaa256a038c0710227006c4eb407180e203140a1822b242225da038c01b0fea1fcc3fc87c500e22b74062822f044e) (ReplayFast.packedGroup 6 0x355a00cc001048e002600c8125005e00240068609003a493c01e87f480430b946e4401d805e0b74004c02f003a00847a78009003626ea004c02f003a008400080090fea1fcc3de8fbb07e21f3c00c85e71bd5008600c8095003a00240108283005e049455a801b20fa27aa010c0190cae033a00ec021006e00740378a7a803b008401787f50fe61d9c00c801d006e006c00c809513d500de0108009019200ba010c95f024a25c401792d70fea1ff43c68e2b01aa20fc3f88d4b1f1606dc00c865700b20b0400486370159002601787f50ffa1e343f88d4b0ff21f143f98779069e1a3400c8657024a00dc0298971107e257c96b8e2b00b23e2c0db82c101aa126c01081431c1a1cac004820b03164a6a029c02f0fea0064029924f007a1fc46a5812500023d3c8bc89bb13964b5c7328f8a80a700dc01787f50ffa1e343f88d4b0ff21f143f987790ece0d3c34680190cae049455c8a7f13264b5c71580591f1606dc17382ed0936006c01089e50542386201ec7f30ece006432b8125156a006c53d89eb1c320c7c074403781960062010c38b126e0dcc33c8327064a062c3988de30f520314053863b00be17d200ece19003a388200cc03d00de006401e802f006e1fd43f987cf0f7a006c4f28069119227aa00cc03d005e00dc3fa87f30f9e1ef434680191682081459c4019805e049401e80370fea1ff43c687f90de21fcc3b387bd00a6294c00c8b371a4e08840104019806e00bc3fa803d0fe2352c3fc86f12306458489a82e5096615a400c4053805e00f43fa87f30ef21d9c027ce191c420884096403d805e049401b805300ea00f40278971132618a402c895e809f00bc0928f4f156a45bc59b403d807a00dc029802f0fea1fcc3b380751c3229fc8c1802f0fea1fcc3b380751c320cd4029895f05de013a01ec02f00a600dc09287f50fe2352c3fc86f10fe61f3c110868d00f640648a1802b015225c441f89932336264417582f31e1e44d42e5803d0bfa0e4c0a840a985de0a8455c9155156d01ee01782211f8e460c80c8b3c80eb014c0178125006e006c4e589e522de2512034c10b13d5014e029801b13dd014e0008125005e00dc19a813b168200343fa87f11a961fe43e287f30f9e0d3c2c680530442450c80c802b167e0aec80991550c663a8c87884931c9a0ea40e1874b0ae5014e01787f50fe61d9c0344037805e006c01b80530276006c02989ef024a2aec01787f50fe62a043b3831f067208840084053824a00bc05480f71e9e01d44b887f50fe61de4029807b14a501d601780a901ee3d3c3048075044e03ec41f895f0fea1ff43c687f11a961fcc3bc8f3920fa4b5c7c58e2b00b206f416380d50936383207dc0a9005e03dc3fa87fd0f1a1fe437887f30ece1ef4029802081ef03ec00d8125139603dc01740fb824a006c4e5802f0fea1ff43c6894505de38ac4dd40a9806e006c4f58125156a18240178a7b011f0e2c054907c80eb00bc01b807480a70884029802f006e006c3fa87f9011e01d437889eb089e2512047c01b006e014c017808f01ef04dc4dd408f805e01d69068d2714f5014e01780370036049455a8d27139500de00d8125005e01bc0298abb139625c47618221006e468450b40539d8600bc02987f50fe61d9c00d89ef044201a670c8a8080a701a4110802f00a61a34052807481132d3c0154075805e01bc906895e80d300bc03790190fea1fc43fe8d4b0f1a01a44c8920b12bd01a601782ef1c563f1c53e405380de006c4a287f50fe61fe43ab86f100ce45cc11090190c5e27b2027c12513963864529402f805e2d1402780951675013e0178b45188a2a0c0178b45157a0e2c00086d5009e265c00d89f1063e08ac3b48e911c32496c0ec82e50eca2d0c86c8e1d1f1e352c2b48472809f2a0c1c58069023500be0178b3b00de014c03a83fb1686265c541865711ba022480c8221003627c4027831f0282028451d4089963e1f7407d407580a62d0c0178b3b00de265c03a85c90b8a428c58f808f150640ac14187d50eba00041558ffb157901d601785e31675014e0178b3b1d8600bc59d806f132e2a0c0008ffb0442006c027c05313e100be541804f0f9e00bc5a18353001e265a017c04f0ef21d9c3de802f132e006c7bd89f0805f00bc08d8221063e0222017c0a3070600bc2ee85df13e216e41f8833d00e201d2044c0a3058a411c13f8937157900be2ef83f1005d014e55e82ef1d21013e3ef805301120e0c007885101ba3fd45a184b30d86196c31280ef17de0a3c1a8804f00d603fc42c85ad0001022654188090fbe265c00d89f104560c7c0448fa31c322d0c3b587c101de177432d91730cea2af436385911ff62cd2044c9f1132e09fc541822b20fe03ea029ca8307e2014c4cb8d490235014e044827f0fbe0414541800f24522d0c30c829101ee18bc58f8053022a006c4f8830500222af2029d22908d2028c1c183f111ba088402988b90bbe1eec702810d14760c8c1cc8e6d06ee27c40c1811d0355043635483e1020204340d540f78112003c5a1828f05221f7c08292290c3211a423280a307e22a0c40488dd01ee197451d82e5022a088402989a110de14744f88b2910ee1a5c425879c81130fc404482211506006c4d089f081130fc454187df058a265c0448b4301de04ac32e847b05ca0a8a095ca831012)) (q (ReplayFast.packedGroup 6 0x11428e897b15ea22ac57c4045800640643fa87f90de200f4959827f20fa29b44ae88ab14e1010e3fa87f30ece000c2e3800b240e00f470c833906360114021890c808b000c4bd80a515f100960018a35000e00944a8402f807a0d3c2868007a286001a001c0010036000c3fa87f30ece004c55287790ffa1e3401e87f11a9600bc08340038026260401e8a6b063e000400187f501be1fcc58a8779250a0e144d840038002004c535803d145e0e640018da70fe60df40fc84368007000c00086d90a2e365201ec001003600f44f3804500de250c7fd804b05de3f1c08490190442055a022c013027d00f60098001000a1b5400d84cb137e355401e89ce8073431c07c40378b9a48ac05780bf051e0f0a017c0551c31009611080a4802700943fa87f30ece00bc3bc804f002500be3fa87f3005e1f3c3de801314de1a34102402f8072020c01287f50fe61de43b38013009e00dc538402580361fd43f9802f13ca1fe43788039004a279a01cc0cb002500ce0318bdc805f004c0178037019600ca01bc01305ba0cbc3fa87f90de21fcc3de86570026355c05183830d5e022c36d80370442045406e82b705ca197433086250966040c6838fb3109606b40d4805100e500de05183830bba177c2dc83f100e23fd406e8485024e212c260824100d606340d4402f80360b7402d82dd0026006c3fa87f9005e279c1bd81cc805f0dec182925100361b5c873803907460e8404e84cf03f638cc3128641119e2792009c0010026227c02940138026261c009804d005e01144b2402f80a6004c21a87f50ff21bc4026802f00ba1984172865b0fe61ef47b986ed0442235a017c053002610d43fa87f30f7a0ec42ec85ed1e3600bc01b405d80c201160228053086a1fd43f987671c3208bc0098e21009a1de43de87f1069e1764346805f00d2017401b40698d1a1fd43f987cf0fe216f431491c10cf647842b4854b09aa11642af800880c3013402980130fea1fcc3e787bd076225947b9908d24be460a02ec267192206047608e6d01e60172026c08300a5011602984350036004c026894704ce324449f804500b701844f24045886a1fd43fc86f10fe61f3c1a783b122c2423402291828027014c21a87f50fe600047bd805b00d2006c06f801280d31fd43f98f7b0065016e3fa87f31ef600cc029801b086a1fd43fc86f10cba196c06c87f31ef600043e787bd0762037c4f2810b1c824162029c01b00ca016c02987f51e9e1fcc3fc87fd13ce1d5c378878d1a860bbc8b98dd51f0e189424782cd036a035c45591831c56279442289c1028642f4187870704fe08b404982aa80b7019400d805305ba1fd43f987f10ef2352c02d893f13ce0e2c02c8f8b0d1a01347878625128e279496e85cd001218742a6929c80bf16fc6f3867a80b7014c16e8d27044e1fd43fe878d0fe2352c3fc86f10fe61f3c3bc8767000201544b38837009a258c02d896500be02f4898405f80a6000416e87f50fe61d9c3bc87f11a961ff43c68d2700aa1f3c3fc86f1044e259c41b805b12ca01344b1868d00be02f4363405f80a6000416e87f50fe61d9c3bc87f11a961ff43c68d2700aa259c3e787f90de2089c41b805b12ca01344b180c300a6000416e87f50fe61d9c3bc87f11a961ff43c68d2700aa259c17582f3009a258c13387f90de20d3c1c986c50cb612340698c9080b71a348c191c122c23c3c84682f303861234048405587164b5c6d8907d199602dc7c58e2b03b203540798f990d8215a439885b30ea61d8c28b8f2f1c060bda029c05312ba000403f806480a7006c0008f011ef6014c4f284cb210e0592029c0010fea1fc46a586d51de2132c34681e921b215a486e86c6807b0e2c01e404388a6147201ece23217e308a017c5c10fea1fe4378834f17f6189c4c7817d040e016c06c802e806f267c4d2804d133100be142874c80331adc3f987671c32387c4ff4007800e00047fd800c800f3b0c001c2dd0006001c00d806513c200640a68a09005e145c0008a2f130229ac0f980370f0e02ec6ea8ef1162d00de3b38779086e3e546a086c1054235e42d9402f9412369c3f987f10ffa1d9c3b7878d1f2a429c19b810f076e0ed406a869301ea45341ab81b3057a442490088050936056200cc00d0c1200045358ce1011e2c5a003c0030056406c09f8da70fe21dbc3f9876700320a7c0038a2f209e0192003cda70ffa1e343f8876f1a96241c4138e591226408c003914d23b60af40ae40199246369c3fe878d0fe21dbc3f98767009628bc7758fad029e3662001c02b0032000c21a901b145e35d40888001086a28bc1be8da70fe61de40fc81a7030638545354003805e369c3f98767003210d46f6837d0d5e000436c81e3136242c400182d3011a130486b8c3c805f145c08b4019808610d44f040098012049400c8112803b1f4c0154019803600740178019135d00be01b802f003a00f400d89ef128a27944dd8323014100f600d8037005e0e3c34c801d13de251417780ab13da26ec01e862523a500f603690bc806f00241c180fc805f000434c8f2508aa18941728054803b00bc00e809515fd007600e800105a2002200ec019003a2c1458080ab145500be000802f00121b4400e822b160a03ac068402f8012012400e822b005e3c6c580402f8f861db470c8a66803b00044be80090da2) (ReplayFast.packedGroup 5 0x1c38080030096003c1158018801f0034005ce190ece1e1c001800d001601946c680188007001c00f808b00360034001802f00de355c18f804b0db6003c1108e1920021d940218e050d521734073803710962164791818302023b0413f8032801f004403240078016001c0078007003200340058629009e0192005c01f0015000e026801f0026003401c800b00ca009434c80010b1a00841c1803d007e0b94179803b04fe01140038003023e07648e3403b926e41fc3bd877900761dcc3c38eeb01e2499a022c2b1008a165201fd1ab1b4600fc895800704fe0fac0214021803203ac1778f05004100f634c8383053e388419d876503b2352c3b78e05023e482c95a40218096088401f8062803f019400d800d005e0e2c08c80190042007c025822b1c3241fc3b5876504fe00f43e08d4b1eee1772010c00d012a012c1158e9100420002035c15f00aa1482034c57115e901860308b9880cf23f448680cd17bd018e80c804280b7016c6298de9181d018602c8cfc80bf1514368805d8a8a021435d405380a60022015c42b0055016e217802a80b310cc0154055887200aa004c5630011014e235800880a3127c74c400f80de003c025404f81020e2c33b8086809b006c0174013863e0c7400940038006025a025c0031631011600180ee8087000c58f403d80060a2201cc003248100be00189e8804b000c51b401980062622009c003141d00360018a728017000c592400780062c8a002d2030011000e002806f000500160028003007a004c032838314d6295c3fa87f30ffa10dc3c68510800b00046bd80038002000c346803d0016019400280df000e08846ff8038800b002c0328003000a00f43fa87f30ece003480c82211c32006443d80b28033000c006901904421fd43f98767007200f2006c003000a04a2005c003000a002c3fa87f30ff21fc43e786f11a96003434185c5055e40fc02c802500322c7459080db001100361d8800d000600bc076913304ce22a46b7841d2462194405a8fea805f0abc02c8a71004b0ea41c98391207e1fd43fc86f10f8a1fcc3e783b1001a0d3c3469173172a196c41d8983130a02c42e08ea31d0e183a00cc7cf0a9629c48b989831f5e2612005c003000a00f400986090b8e481c00580251b4e1fe43f886f10f560064021802b005e088480c85fb008a0fe428e812108d60024025808f14da18bc279917312f5012e58e84f315f100be6d387f90de21fcc3ab803d1cea29c4001806712b90066001803d000e088400c40258006001401780250111010e5a78002804b000c2e3800b240e1a34294851f004a1fd43fc86f10086088480c85fb07f2))) (q (q (ReplayFast.packedGroup 4 0x540cb801d1ae201ac0044015807a16a400880130076120400e40118022005401e803b0072011c6e08cda802300f401d80390026005c0e38041003600540238175015e038c2a38383009601245e580110529005e01e8013007200ec02f4015807a00e401d80130066007c0338c7900ba005c211801519fa010c0154015807a00e401d8c79002e004c019805d08460054071802d04e209bc00f8041003616a42a38d572592011444e804f18fa2f2492a8ca5054a23da033c01f007a00e401d80410026006c033859f0b521c8c072854700fa3d441c180171cd6010c009803d0072302c65e925519b201dc6684067807a00e401d8041090d00ae667802b19a1003e01e8013007200ec019805d001d01960098000807b00f4000401180220f12031c0330001004611b801080c304940334049824a08d2001c04900050166092824a80ab36ac001404f824a2562026c1250199012e092894a808b049416a4043824a254a01fc1251d3500f66bf8002807714dc00140398a76000a01bc52d000500ce3688002805f1a8c00140258d42000a011c6bb0005008604d8002803f04941d340198172000a009cf350005004640a8022801f478c003400d804e13ec09c400b80162e7c0158ba08017015402c8d14800f01846774003824a006c017800d0016) (ReplayFast.packedGroup 3 0x240a38029004e05240d780c1017e377c71e8e45001e008c01282690ca6109c648889d009e33745c58be119a2313c24c82cb0062056c04f400f80ca00f40048021001705b474240098002007c004803d00720044005801317d6003c2d4858d009a2e2c6058057189d004e01e80390036003c2cf81112546001400f804d00c2153466c400b807a0044004800f0b52031a004c017002600f40088033001200ac011867d0bc600f401d801d099600f401d801d0b3e002c2c68015173200d402d402b807600cc02880e0802b004c01e80391102303466f8ce309e22bd449885db1269002601e85a919fa168c00880130076)) (q (ReplayFast.packedGroup 2 0x109c44e8d050caa15c4029400b807a00040918009013238f402c8cda800300f4000800700060254004803d00360154017800b0292051c00680bf06122812003c009007a00442808123006e003c0098ebd000d004e004803d002201e401780230d8200dc93d8dc7007d004601e8011000300e4000401180c6) (q (ReplayFast.packedGroup 1 0x12006c00b007a000404c8009024638f48f580070006013c66c400b800e00f40008009084a02648f581230292051c014800b004e000c05f82690182) (ReplayFast.packedGroup 0 0x3200f400080990012048c0a391eb000e000c005800d00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27339 : (runProg 6 (evenMask 217) (s27339,get4 s27339 0) p27339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h78 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have good : Claims4 f s27339 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,(R Z5422 u93 93),Z809,Z809⟩,⟨(R u102 Z1757 102),Z7197,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4410 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5563 u93 93),Z1025,Z1025⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),Z4800,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R (R Z5763 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2224,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),Z2224,Z2224⟩,Z3357⟩,⟨⟨(R Z598 u92 92),(R (R Z5271 u42 42) u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z6796 u28 28) u92 92),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2440,Z3610⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z5440,Z864,Z864⟩,⟨Z1814,Z7283,Z1814,Z1814⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u102 Z292 102),(R (R Z4474 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1077,(R (R Z5609 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z7639,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z4861 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1244 57),(R (R Z5783 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,(R (R Z7821 u52 52) u116 116),Z2252,Z2252⟩,Z3425⟩,⟨⟨(R u78 Z689 78),Z5304,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1584,(R (R Z6867 u52 52) u116 116),Z1584,Z1584⟩,Z2486,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4239,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5490,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1846,Z7379,Z1846,Z1846⟩,Z2855⟩,⟨⟨(R u71 Z331 71),(R (R Z4568 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5633,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2058 102),(R (R Z7693 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 Z3203 126)⟩,⟨⟨Z538,Z5196,Z538,Z538⟩,⟨Z1322,Z5832,Z1322,Z1322⟩,(R Z2290 u106 106),Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5335 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,Z6978,Z1641,Z1641⟩,(R u57 Z2518 57),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5527 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1898 102),Z7454,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4656,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5670 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319⟩,⟨⟨(R Z569 u28 28),(R Z5228 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1388 u92 92),Z6750,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z3546⟩,⟨⟨(R Z781 u14 14),(R (R Z5376 u42 42) u106 106),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z7128 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5426 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z7217 u28 28) u92 92),Z1787,Z1787⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5570 u93 93),Z1046,Z1046⟩,⟨Z1977,(R (R Z7590 u28 28) u92 92),Z1977,Z1977⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z428 65),Z4809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R (R Z5768 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2233,(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),Z2233,Z2233⟩,Z3375⟩,⟨⟨(R Z620 u14 14),(R (R Z5275 u42 42) u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1556,(R (R Z6819 u28 28) u92 92),Z1556,Z1556⟩,(R Z2452 u127 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,(R (R Z5464 u42 42) u106 106),Z881,Z881⟩,⟨Z1818,(R (R Z7297 u28 28) u92 92),Z1818,Z1818⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5613 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z7648 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z493,(R (R Z4865 u42 42) u106 106),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5794,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,(R (R Z7832 u52 52) u116 116),Z2262,Z2262⟩,Z3441⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5314,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6883 u52 52) u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2498,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z5501,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1855,(R (R Z7413 u28 28) u92 92),Z1855,Z1855⟩,Z2864⟩,⟨⟨(R u7 Z335 7),(R (R Z4580 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5640,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2069 102),(R (R Z7716 u52 52) u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z544,Z5205,Z544,Z544⟩,⟨(R (R Z1338 u92 92) u122 122),Z5841,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2295,Z3505⟩,⟨⟨(R u71 Z739 71),Z5343,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1653 u92 92),(R (R Z6992 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u121 Z2541 121),Z3787⟩⟩,⟨⟨⟨Z141,Z4343,Z141,Z141⟩,⟨Z969,(R (R (R Z5544 u42 42) u93 93) u106 106),Z969,Z969⟩,⟨(R u102 Z1903 102),Z7471,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2924⟩,⟨⟨(R u71 Z369 71),Z4694,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1186,Z5698,Z1186,Z1186⟩,⟨Z2189,(R (R Z7749 u28 28) u92 92),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z577,(R Z5233 u93 93),Z577,Z577⟩,⟨(R Z1392 u92 92),Z6765,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2401,Z3566⟩,⟨⟨(R u78 Z788 78),(R (R Z5380 u42 42) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1701 65),(R (R Z7134 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u118 118) u122 122),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5431,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,(R (R Z7252 u28 28) u92 92),Z1793,Z1793⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z268 u14 14),(R (R Z4432 u42 42) u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1056,(R Z5579 u93 93),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,(R (R Z4828 u42 42) u106 106),Z440,Z440⟩,⟨(R u84 Z1225 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2239,(R (R Z7792 u52 52) u116 116),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u78 Z632 78),Z5287,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u63 Z1562 63),(R (R Z6842 u28 28) u92 92),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u46 Z2456 46),Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R (R Z5468 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,(R (R Z7353 u28 28) u92 92),Z1823,Z1823⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z322 71),(R (R Z4554 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),Z5619,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2024,(R (R Z7658 u52 52) u116 116),Z2024,Z2024⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z520,Z4870,Z520,Z520⟩,⟨(R u121 Z1277 121),Z5819,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2276,(R (R Z7844 u52 52) u116 116),Z2276,Z2276⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z5320,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6917,Z1606,Z1606⟩,(R Z2502 u110 110),Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,(R Z5512 u93 93),Z910,Z910⟩,⟨(R Z1867 u116 116),(R (R Z7445 u28 28) u92 92),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z340 7),Z4602,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2073,(R (R Z7734 u28 28) u92 92),Z2073,Z2073⟩,(R u126 Z3302 126)⟩,⟨⟨Z548,(R (R Z5212 u42 42) u106 106),Z548,Z548⟩,⟨Z1358,Z5855,Z1358,Z1358⟩,(R u46 Z2302 46),Z3522⟩,⟨⟨(R u71 Z746 71),Z5347,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u92 92),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u121 Z2548 121),Z3805⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4364,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,(R (R Z7488 u52 52) u116 116),Z1911,Z1911⟩,(R Z2928 u118 118)⟩,⟨⟨(R u1 Z389 1),Z4771,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R (R Z5754 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2207,(R (R Z7754 u28 28) u92 92),Z2207,Z2207⟩,Z3335⟩,⟨⟨Z585,Z5239,Z585,Z585⟩,⟨(R (R Z1470 u30 30) u61 61),Z6770,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u63 Z2413 63),Z3574⟩,⟨⟨(R u78 Z796 78),Z5395,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1712,(R (R Z7178 u28 28) u92 92),Z1712,Z1712⟩,(R Z2634 u52 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z5436,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,(R (R Z7256 u28 28) u92 92),Z1799,Z1799⟩,Z2764⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4450,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1073 u93 93),Z5590,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1996 7),Z7623,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u78 Z467 78),Z4840,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1232,(R (R Z5777 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2247,(R (R Z7810 u52 52) u116 116),Z2247,Z2247⟩,Z3412⟩,⟨⟨(R u78 Z681 78),Z5299,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u63 Z1566 63),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u46 Z2467 46),Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4205,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5476,Z895,Z895⟩,⟨Z1831,(R (R Z7359 u28 28) u92 92),Z1831,Z1831⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z327 71),(R (R Z4560 u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),Z5628,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2049,(R (R Z7683 u52 52) u116 116),Z2049,Z2049⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z526,Z4886,Z526,Z526⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5825,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2286,(R (R Z7851 u52 52) u116 116),Z2286,Z2286⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6945,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2507,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4324,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z5516 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R Z7449 u28 28) u92 92),Z1871,Z1871⟩,Z2888⟩,⟨⟨(R u7 Z344 7),Z4636,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R Z5666 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R (R Z7738 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z555,(R Z5222 u93 93),Z555,Z555⟩,⟨Z1378,Z5864,Z1378,Z1378⟩,Z2334,Z3530⟩,⟨⟨Z758,Z5358,Z758,Z758⟩,⟨(R u1 Z1668 1),(R (R Z7036 u52 52) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2560,Z3824⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5559 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u102 Z1954 102),Z7518,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z402 1),Z4780,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R (R Z5758 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2219,(R (R Z7758 u28 28) u92 92),Z2219,Z2219⟩,Z3351⟩,⟨⟨Z594,Z5253,Z594,Z594⟩,⟨(R u126 Z1539 126),Z6781,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2431,Z3591⟩,⟨⟨(R u78 Z800 78),Z5413,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1744 102),(R (R Z7192 u28 28) u92 92),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2658,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5423 u93 93),Z811,Z811⟩,⟨(R Z1762 u106 106),Z7199,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5564 u93 93),Z1032,Z1032⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z7530 u28 28) u92 92),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4803 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R (R Z5764 u42 42) u106 106),Z1217,Z1217⟩,⟨Z2225,(R (R Z7765 u28 28) u92 92),Z2225,Z2225⟩,Z3359⟩,⟨⟨Z599,(R (R Z5272 u42 42) u106 106),Z599,Z599⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6797,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2448 u127 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,Z5441,Z869,Z869⟩,⟨Z1815,Z7284,Z1815,Z1815⟩,(R Z2771 u125 125)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4476 u42 42) u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1079,(R (R Z5610 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z7641 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z480,(R (R Z4862 u42 42) u106 106),Z480,Z480⟩,⟨(R u57 Z1248 57),(R (R Z5784 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R (R Z7825 u52 52) u116 116),Z2259,Z2259⟩,Z3427⟩,⟨⟨(R u78 Z692 78),Z5305,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1585,(R (R Z6876 u52 52) u116 116),Z1585,Z1585⟩,Z2487,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z5491,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1848,Z7388,Z1848,Z1848⟩,Z2857⟩,⟨⟨(R u71 Z332 71),(R (R Z4570 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5634,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2059 102),(R (R Z7694 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z540,(R (R Z5198 u42 42) u106 106),Z540,Z540⟩,⟨Z1331,Z5833,Z1331,Z1331⟩,(R Z2291 u106 106),Z3500⟩,⟨⟨(R u7 Z725 7),(R Z5337 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,(R (R Z6980 u52 52) u116 116),Z1642,Z1642⟩,(R u57 Z2521 57),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4336,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z5530 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),Z7455,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2912⟩,⟨⟨(R u71 Z366 71),Z4664,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5673,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3320⟩,⟨⟨Z573,(R Z5230 u93 93),Z573,Z573⟩,⟨(R Z1389 u92 92),(R (R Z6754 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2345 u110 110) u125 125),Z3550⟩,⟨⟨(R Z784 u14 14),(R (R Z5377 u42 42) u106 106),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z7130 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z5427 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,(R (R Z7248 u28 28) u92 92),Z1788,Z1788⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4429 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R Z5573 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R Z7591 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R u65 Z430 65),(R Z4813 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z5769 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2236,(R (R Z7780 u52 52) u116 116),Z2236,Z2236⟩,Z3376⟩,⟨⟨(R Z621 u14 14),Z5279,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u63 Z1557 63),(R (R Z6839 u28 28) u92 92),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2453 u127 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5465 u42 42) u106 106),Z882,Z882⟩,⟨Z1819,Z7298,Z1819,Z1819⟩,Z2828⟩,⟨⟨(R u71 Z319 71),Z4492,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5614 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z7649 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z503,(R (R Z4866 u42 42) u106 106),Z503,Z503⟩,⟨(R u121 Z1270 121),Z5799,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R (R Z7835 u52 52) u116 116),Z2273,Z2273⟩,Z3443⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5315,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6902,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2499,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4274 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5506,Z907,Z907⟩,⟨Z1859,Z7418,Z1859,Z1859⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z4582 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2070 102),Z7727,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z545,(R Z5208 u93 93),Z545,Z545⟩,⟨(R Z1339 u122 122),Z5844,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u46 Z2297 46),Z3506⟩,⟨⟨(R u71 Z740 71),Z5344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u92 92),(R (R Z6994 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u121 Z2542 121),Z3789⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4350,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1905 102),Z7474,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨(R u71 Z370 71),Z4702,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,Z5699,Z1191,Z1191⟩,⟨Z2190,(R (R Z7750 u28 28) u92 92),Z2190,Z2190⟩,Z3325⟩,⟨⟨Z579,Z5235,Z579,Z579⟩,⟨Z1393,Z6766,Z1393,Z1393⟩,Z2402,Z3568⟩,⟨⟨Z790,Z5391,Z790,Z790⟩,⟨(R u65 Z1703 65),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3935 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5433 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R (R Z7253 u28 28) u92 92),Z1794,Z1794⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4434,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1062,(R Z5584 u93 93),Z1062,Z1062⟩,⟨(R u7 Z1992 7),(R (R Z7596 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z443,Z4832,Z443,Z443⟩,⟨(R u84 Z1226 84),(R (R Z5774 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2240,(R (R Z7796 u52 52) u116 116),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R Z651 u93 93),Z5288,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 Z1563 63),(R (R Z6843 u28 28) u92 92),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u46 Z2458 46),Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R (R Z5469 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R (R Z7355 u28 28) u92 92),Z1825,Z1825⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z324 71),(R (R Z4555 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),Z5621,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,Z7659,Z2030,Z2030⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z522,Z4872,Z522,Z522⟩,⟨(R Z1282 u93 93),Z5820,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2277,(R (R Z7846 u52 52) u116 116),Z2277,Z2277⟩,Z3449⟩,⟨⟨(R u7 Z710 7),Z5324,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6934,Z1614,Z1614⟩,(R Z2503 u110 110),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4314 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R Z5513 u93 93),Z915,Z915⟩,⟨(R Z1868 u116 116),(R (R Z7446 u28 28) u92 92),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z341 7),Z4614,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5663 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2081,(R (R Z7735 u28 28) u92 92),Z2081,Z2081⟩,(R u126 Z3303 126)⟩,⟨⟨Z550,Z5215,Z550,Z550⟩,⟨(R Z1363 u28 28),Z5857,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u46 Z2304 46),Z3524⟩,⟨⟨(R u71 Z748 71),Z5348,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u92 92),Z7018,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u121 Z2550 121),Z3806⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4370 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1914,(R (R Z7491 u28 28) u92 92),Z1914,Z1914⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨(R u1 Z392 1),(R (R Z4774 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R (R Z5755 u42 42) u106 106),Z1202,Z1202⟩,⟨Z2210,(R (R Z7755 u28 28) u92 92),Z2210,Z2210⟩,Z3337⟩,⟨⟨Z587,Z5243,Z587,Z587⟩,⟨(R (R Z1471 u30 30) u61 61),Z6774,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2423,Z3575⟩,⟨⟨(R u78 Z797 78),Z5397,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7179,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2635 u52 52),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z7262,Z1805,Z1805⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u102 Z289 102),Z4454,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1074 u93 93),Z5591,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),(R (R Z7625 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z469,Z4842,Z469,Z469⟩,⟨Z1235,(R (R Z5779 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2248,(R (R Z7813 u52 52) u116 116),Z2248,Z2248⟩,Z3413⟩,⟨⟨(R u78 Z683 78),Z5300,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u63 Z1568 63),(R (R Z6847 u28 28) u92 92),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u46 Z2469 46),Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4213 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z5486,Z897,Z897⟩,⟨Z1833,(R (R Z7361 u28 28) u92 92),Z1833,Z1833⟩,Z2848⟩,⟨⟨(R u71 Z328 71),(R (R Z4562 u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5629,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u38 38),(R (R Z7687 u52 52) u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨Z529,Z4890,Z529,Z529⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5826,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2287,(R (R Z7852 u52 52) u116 116),Z2287,Z2287⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5332 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,Z6955,Z1634,Z1634⟩,(R u57 Z2509 57),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4330 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5517 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z7450 u28 28) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4638,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5667 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3315 u127 127)⟩,⟨⟨Z557,(R Z5223 u93 93),Z557,Z557⟩,⟨Z1379,Z5866,Z1379,Z1379⟩,Z2336,Z3531⟩,⟨⟨Z777,(R (R Z5373 u42 42) u106 106),Z777,Z777⟩,⟨(R u1 Z1672 1),(R (R Z7043 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3825⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5560 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u102 Z1957 102),(R (R Z7520 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z405 1),Z4786,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,(R (R Z5759 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2220,(R (R Z7759 u28 28) u92 92),Z2220,Z2220⟩,Z3352⟩,⟨⟨(R Z595 u92 92),(R (R Z5268 u42 42) u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u126 Z1541 126),(R (R Z6783 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2432,Z3593⟩,⟨⟨Z801,(R Z5418 u93 93),Z801,Z801⟩,⟨(R u102 Z1750 102),Z7193,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2659,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5424 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z7201,Z1765,Z1765⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R Z5566 u93 93),Z1038,Z1038⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7557,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z424 65),Z4804,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R (R Z5765 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),Z2230,Z2230⟩,Z3372⟩,⟨⟨Z615,(R (R Z5273 u42 42) u106 106),Z615,Z615⟩,⟨Z1553,(R (R Z6808 u28 28) u92 92),Z1553,Z1553⟩,(R Z2450 u127 127),Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z871,(R (R Z5444 u42 42) u106 106),Z871,Z871⟩,⟨Z1816,(R (R Z7288 u52 52) u116 116),Z1816,Z1816⟩,Z2825⟩,⟨⟨(R u7 Z304 7),Z4478,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5611 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z7643 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z483 78),(R (R Z4863 u42 42) u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1253 57),(R (R Z5786 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,(R (R Z7828 u52 52) u116 116),Z2260,Z2260⟩,Z3428⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5307,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1600 u93 93),(R (R Z6879 u52 52) u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2489,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4257 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5496,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1849,Z7392,Z1849,Z1849⟩,Z2858⟩,⟨⟨(R u71 Z333 71),(R (R Z4572 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2067 102),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u63 Z3231 63)⟩,⟨⟨Z541,Z5200,Z541,Z541⟩,⟨(R (R Z1336 u92 92) u122 122),Z5835,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R Z2292 u106 106),Z3501⟩,⟨⟨(R u71 Z733 71),Z5340,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z6988,Z1646,Z1646⟩,(R u121 Z2535 121),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4338,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1900 102),(R (R Z7459 u52 52) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2913⟩,⟨⟨(R u71 Z367 71),Z4686,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5675,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨Z574,(R Z5231 u93 93),Z574,Z574⟩,⟨(R Z1390 u92 92),Z6759,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3563⟩,⟨⟨(R u78 Z785 78),(R (R Z5378 u42 42) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1698 65),(R (R Z7132 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5428 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z7249 u28 28) u92 92),Z1791,Z1791⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4430 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,(R Z5574 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R (R Z7593 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R (R Z5770 u42 42) u106 106),Z1223,Z1223⟩,⟨Z2237,Z7787,Z2237,Z2237⟩,Z3378⟩,⟨⟨(R u78 Z626 78),Z5281,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1559,(R (R Z6840 u28 28) u92 92),Z1559,Z1559⟩,Z2454,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R (R Z5466 u42 42) u106 106),Z883,Z883⟩,⟨Z1820,Z7301,Z1820,Z1820⟩,Z2829⟩,⟨⟨(R u71 Z320 71),Z4500,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5615 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3069 u127 127)⟩,⟨⟨Z514,Z4868,Z514,Z514⟩,⟨(R u121 Z1271 121),Z5800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,(R (R Z7838 u52 52) u116 116),Z2274,Z2274⟩,Z3445⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5317 u42 42) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1604 u127 127),Z6908,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2500,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4275 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5509 u93 93),Z908,Z908⟩,⟨Z1862,Z7429,Z1862,Z1862⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z4583 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2071 102),(R (R Z7732 u52 52) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z546,Z5209,Z546,Z546⟩,⟨(R (R Z1340 u92 92) u122 122),Z5847,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u46 Z2299 46),Z3519⟩,⟨⟨(R u71 Z742 71),Z5345,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u92 92),(R (R Z6997 u28 28) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u121 Z2544 121),Z3801⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4358,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z7480,Z1908,Z1908⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z386,Z4716,Z386,Z386⟩,⟨Z1196,Z5702,Z1196,Z1196⟩,⟨Z2194,(R (R Z7751 u28 28) u92 92),Z2194,Z2194⟩,Z3326⟩,⟨⟨Z581,(R (R Z5237 u42 42) u106 106),Z581,Z581⟩,⟨Z1461,Z6767,Z1461,Z1461⟩,(R u63 Z2404 63),Z3570⟩,⟨⟨Z794,Z5392,Z794,Z794⟩,⟨(R u65 Z1704 65),(R (R Z7136 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5434,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R (R Z7254 u28 28) u92 92),Z1796,Z1796⟩,Z2758⟩,⟨⟨(R Z270 u38 38),Z4438,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1070 u93 93),(R (R Z5588 u42 42) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R (R Z7610 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z454,Z4834,Z454,Z454⟩,⟨(R u84 Z1227 84),(R (R Z5775 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2241,(R (R Z7801 u52 52) u116 116),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u78 Z679 78),Z5289,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,(R (R Z6844 u28 28) u92 92),Z1564,Z1564⟩,Z2461,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R (R Z5470 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,(R (R Z7356 u28 28) u92 92),Z1827,Z1827⟩,Z2838⟩,⟨⟨(R u71 Z325 71),(R (R Z4556 u42 42) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),Z5626,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2036,(R (R Z7671 u52 52) u116 116),Z2036,Z2036⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z523,Z4873,Z523,Z523⟩,⟨Z1288,Z5821,Z1288,Z1288⟩,⟨Z2278,(R (R Z7848 u52 52) u116 116),Z2278,Z2278⟩,Z3469⟩,⟨⟨(R u7 Z713 7),(R Z5327 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6940,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2504 u110 110),Z3756⟩⟩,⟨⟨⟨Z87,Z4318,Z87,Z87⟩,⟨Z917,(R Z5514 u93 93),Z917,Z917⟩,⟨(R Z1869 u116 116),(R (R Z7447 u28 28) u92 92),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R Z5664 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R Z7736 u28 28) u92 92),Z2083,Z2083⟩,(R u126 Z3304 126)⟩,⟨⟨Z551,Z5216,Z551,Z551⟩,⟨(R Z1364 u28 28),Z5858,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2310,Z3527⟩,⟨⟨(R u71 Z749 71),Z5349,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z7020 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2551 121),Z3809⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4374 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5552 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1923,Z7508,Z1923,Z1923⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z396 1),Z4775,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R (R Z5756 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R (R Z7756 u28 28) u92 92),Z2212,Z2212⟩,Z3339⟩,⟨⟨Z590,Z5245,Z590,Z590⟩,⟨(R (R Z1472 u30 30) u61 61),Z6779,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2428,Z3579⟩,⟨⟨(R u78 Z798 78),Z5401,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1739 102),Z7182,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2637 u52 52),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z7275,Z1808,Z1808⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u78 Z290 78),Z4462,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1075 u93 93),Z5593,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z7630 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z4859 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),(R (R Z5780 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,(R (R Z7815 u52 52) u116 116),Z2249,Z2249⟩,Z3417⟩,⟨⟨(R u78 Z684 78),Z5301,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u63 Z1571 63),Z6851,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2472,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4216 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,Z5488,Z899,Z899⟩,⟨Z1836,Z7367,Z1836,Z1836⟩,Z2852⟩,⟨⟨(R u71 Z329 71),(R (R Z4564 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5630,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u38 38),(R (R Z7688 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z532,Z4894,Z532,Z532⟩,⟨(R (R Z1312 u28 28) u58 58),Z5828,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2288,Z3491⟩,⟨⟨(R u7 Z720 7),(R Z5333 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R (R Z6957 u52 52) u116 116),Z1635,Z1635⟩,(R u57 Z2512 57),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4331 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5519 u93 93),Z943,Z943⟩,⟨(R Z1894 u38 38),(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5668 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2105 u42 42),(R (R Z7740 u28 28) u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3317⟩,⟨⟨Z561,(R (R (R Z5225 u42 42) u93 93) u106 106),Z561,Z561⟩,⟨Z1384,Z5869,Z1384,Z1384⟩,Z2339,Z3534⟩,⟨⟨(R Z779 u14 14),(R (R Z5374 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z7051 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨Z189,(R Z4386 u93 93),Z189,Z189⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5561 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u102 Z1963 102),(R (R Z7522 u28 28) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4789 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5761 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2221,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),Z2221,Z2221⟩,Z3353⟩,⟨⟨(R Z596 u92 92),(R (R Z5269 u42 42) u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6784,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2434,Z3594⟩,⟨⟨Z803,(R Z5419 u93 93),Z803,Z803⟩,⟨(R u102 Z1751 102),Z7195,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2660 u116 116),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5425 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z7205 u28 28) u92 92),Z1773,Z1773⟩,Z2665⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4421,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5567 u93 93),Z1044,Z1044⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z7562 u52 52) u116 116),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z427 65),Z4807,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R (R Z5766 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2232,(R (R Z7767 u28 28) u92 92),Z2232,Z2232⟩,Z3373⟩,⟨⟨Z618,(R (R Z5274 u42 42) u106 106),Z618,Z618⟩,⟨Z1554,Z6813,Z1554,Z1554⟩,(R Z2451 u127 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z5448,Z873,Z873⟩,⟨Z1817,Z7291,Z1817,Z1817⟩,Z2826⟩,⟨⟨(R u7 Z317 7),Z4482,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5612 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z7645 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z4864 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1254 57),Z5793,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,(R (R Z7830 u52 52) u116 116),Z2261,Z2261⟩,Z3437⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5310,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6881 u52 52) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2497,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4265,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5500,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,(R (R Z7397 u52 52) u116 116),Z1851,Z1851⟩,Z2863⟩,⟨⟨Z334,(R (R Z4576 u42 42) u106 106),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5639,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2068 102),(R (R Z7696 u28 28) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z543,Z5203,Z543,Z543⟩,⟨(R (R Z1337 u92 92) u122 122),Z5839,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R Z2294 u106 106),Z3503⟩,⟨⟨(R u71 Z736 71),(R (R Z5342 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,(R (R Z6990 u52 52) u116 116),Z1652,Z1652⟩,(R u121 Z2538 121),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1902 102),Z7463,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2914⟩,⟨⟨(R u71 Z368 71),Z4688,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,Z5694,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨Z576,(R Z5232 u93 93),Z576,Z576⟩,⟨(R Z1391 u92 92),Z6764,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u62 (R u46 Z2351 46) 62),Z3564⟩,⟨⟨(R u78 Z787 78),(R (R Z5379 u42 42) u106 106),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1700 65),(R (R Z7133 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2610 u116 116) u122 122),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5429 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R (R Z7250 u28 28) u92 92),Z1792,Z1792⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z247,(R (R Z4431 u42 42) u106 106),Z247,Z247⟩,⟨Z1053,(R Z5575 u93 93),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R (R Z7594 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R Z4817 u93 93),Z436,Z436⟩,⟨Z1224,(R (R Z5771 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2238,Z7791,Z2238,Z2238⟩,Z3382⟩,⟨⟨(R u78 Z629 78),Z5285,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u63 Z1560 63),(R (R Z6841 u28 28) u92 92),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u46 Z2455 46),Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R (R Z5467 u42 42) u106 106),Z884,Z884⟩,⟨Z1822,Z7327,Z1822,Z1822⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5617,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z7651 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨Z515,Z4869,Z515,Z515⟩,⟨(R u121 Z1276 121),Z5809,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2275,(R (R Z7842 u52 52) u116 116),Z2275,Z2275⟩,Z3446⟩,⟨⟨Z705,Z5319,Z705,Z705⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6915 u52 52) u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2501 u110 110),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4276 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R (R (R Z5511 u42 42) u93 93) u106 106),Z909,Z909⟩,⟨(R Z1865 u116 116),(R (R Z7444 u28 28) u92 92),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2874⟩,⟨⟨(R u7 Z339 7),Z4590,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5648,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2072 102),(R (R Z7733 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u126 Z3301 126)⟩,⟨⟨Z547,Z5210,Z547,Z547⟩,⟨Z1341,Z5848,Z1341,Z1341⟩,(R u46 Z2300 46),Z3521⟩,⟨⟨(R u71 Z745 71),Z5346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,(R (R Z6998 u28 28) u92 92),Z1656,Z1656⟩,(R u121 Z2547 121),Z3803⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4362,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1909,(R (R Z7481 u52 52) u116 116),Z1909,Z1909⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z387,Z4722,Z387,Z387⟩,⟨Z1197,(R (R Z5753 u42 42) u106 106),Z1197,Z1197⟩,⟨Z2196,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),Z2196,Z2196⟩,Z3333⟩,⟨⟨Z583,Z5238,Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6769 u28 28) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u63 Z2407 63),Z3572⟩,⟨⟨(R u78 Z795 78),Z5394,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1706,Z7173,Z1706,Z1706⟩,Z2632,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5435,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z1797,Z1797⟩,Z2761⟩,⟨⟨(R u78 Z287 78),Z4449,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1072,Z5589,Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z7616 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4839 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1228,(R (R Z5776 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2242,(R (R Z7806 u52 52) u116 116),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u78 Z680 78),Z5290,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1565,(R (R Z6845 u28 28) u92 92),Z1565,Z1565⟩,(R u46 Z2465 46),Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4197 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R (R Z5471 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,(R (R Z7358 u28 28) u92 92),Z1829,Z1829⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z326 71),(R (R Z4558 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),Z5627,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2047,Z7682,Z2047,Z2047⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z525,Z4876,Z525,Z525⟩,⟨Z1296,Z5824,Z1296,Z1296⟩,⟨Z2285,(R (R Z7849 u52 52) u116 116),Z2285,Z2285⟩,Z3470⟩,⟨⟨(R u7 Z714 7),(R Z5328 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6944 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2506 u110 110),Z3757⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨(R Z938 u20 20),(R Z5515 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1870 u116 116),(R (R Z7448 u28 28) u92 92),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2878⟩,⟨⟨(R u7 Z343 7),Z4630,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5665 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z7737 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3305 126)⟩,⟨⟨Z553,Z5218,Z553,Z553⟩,⟨(R Z1365 u28 28),Z5860,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2332,Z3528⟩,⟨⟨(R u71 Z751 71),(R (R Z5353 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z7031,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2556,Z3823⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5553 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1951 102),(R (R Z7510 u52 52) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z398 1),Z4779,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R (R Z5757 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2216,(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),Z2216,Z2216⟩,Z3341⟩,⟨⟨(R Z593 u92 92),(R (R Z5248 u42 42) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1473 u61 61),Z6780,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2429,Z3589⟩,⟨⟨(R u78 Z799 78),Z5409,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1741,Z7185,Z1741,Z1741⟩,Z2655,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,Z5439,Z859,Z859⟩,⟨Z1813,(R (R Z7276 u52 52) u116 116),Z1813,Z1813⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4464,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1076,(R (R Z5608 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R (R Z7632 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u78 Z477 78),(R (R Z4860 u42 42) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1242 57),(R (R Z5781 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R (R Z7817 u52 52) u116 116),Z2250,Z2250⟩,Z3422⟩,⟨⟨(R u78 Z686 78),Z5303,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1574,(R (R Z6861 u52 52) u116 116),Z1574,Z1574⟩,Z2485,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4221,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z5489,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,(R (R Z7375 u52 52) u116 116),Z1845,Z1845⟩,Z2854⟩,⟨⟨(R u71 Z330 71),(R (R Z4566 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2057 102),(R (R Z7690 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z535,(R Z5194 u93 93),Z535,Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5829,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2289 u106 106),Z3493⟩,⟨⟨(R u7 Z722 7),(R Z5334 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6973,Z1640,Z1640⟩,(R u57 Z2515 57),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4332 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1895 u38 38),(R (R Z7452 u28 28) u92 92),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4652,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5669 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318⟩,⟨⟨Z564,(R Z5227 u93 93),Z564,Z564⟩,⟨Z1386,(R (R Z6738 u28 28) u92 92),Z1386,Z1386⟩,(R (R Z2342 u110 110) u125 125),Z3545⟩,⟨⟨(R Z780 u14 14),(R (R Z5375 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z7072 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5562 u93 93),Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z7527 u28 28) u92 92),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R Z4799 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R (R Z5762 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2222,(R (R Z7763 u28 28) u92 92),Z2222,Z2222⟩,Z3355⟩,⟨⟨(R Z597 u92 92),(R (R Z5270 u42 42) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u126 Z1544 126),Z6793,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2438,Z3596⟩,⟨⟨Z804,(R (R (R Z5421 u42 42) u93 93) u106 106),Z804,Z804⟩,⟨Z1754,Z7196,Z1754,Z1754⟩,(R Z2661 u116 116),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27339 ok27339)
