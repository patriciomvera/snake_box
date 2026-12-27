import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 10625756967207516209176) (lf 8855464061865049227292) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5973286983) (lf 9150666036628746534988) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 972878684514615316) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1188989885655097350) (lf 136348502523948) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 10994736881380117200906) (lf 1053958868151468076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583948877) (lf 1103490771497566246) (lf 7583948877) (lf 7583948877)) (node (lf 974931) (lf 101166075904032) (lf 974931) (lf 974931))) (node (node (lf 46730922074131) (lf 1117018060974129252) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578646) (lf 1035927976698921014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 101164196823048) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 9150593950447406153752) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624272048) (lf 981890277923422272) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (lf 3211583))) (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1116991671687872556) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 9150666044325327929434) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 999881586956828694) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887797121270128132100) (lf 1008906381149601846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819243183) (lf 819754093999734836) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1103500669249847366) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 130854232637472) (lf 2007269) (lf 2007269))) (node (node (lf 117108525703317) (lf 1008889885857513496) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974297) (lf 8855392018564662329398) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 7453232278088559411208) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 1053928081825562652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1026926274868330560) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 101164465258508) (lf 7181492323) (lf 7181492323)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 125351036928044) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793849541) (lf 1103492968507588616) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 909828289865531414) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 112159246352456) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1116991671687921716) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 5682263782215928414216) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 7969786163542802956324) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 8855256894083166552088) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 1080969471201902650) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1071957875511640072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7969903271426765963326) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 954848888547131420) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 1053954470104891464) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 909828289194442764) (lf 195719848542276) (lf 195719848542276)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1008892087498440732) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 116553870278700) (lf 1368201) (lf 1368201)) (node (lf 778319) (lf 134702523695130) (lf 778319) (lf 778319)) (node (lf 16175194343) (lf 828753601236353050) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 1008922873824018516) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 6493929528659879837704) (lf 52232641470487) (lf 52232641470487)) (node (lf 16510730462) (lf 7453277330577507614758) (lf 16510730462) (lf 16510730462))) (node (node (lf 48930482233367) (lf 83568655663128) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 1080980466318344250) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 8781559980984648679432) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 10671579287) (lf 918820091662532636) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 136347495612488) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 101165002129428) (lf 56631493189671) (lf 56631493189671)) (lf 3375457)))) (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 98959939239980) (lf 6644080675) (lf 6644080675)) (node (lf 4899512329) (lf 8855419056655101018196) (lf 4899512329) (lf 4899512329)) (node (lf 1892581) (lf 7453367392674450538516) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 98959939239947) (lf 106507) (lf 106507)) (node (lf 128654337392778) (lf 131948912230444) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510190665) (lf 1103489672657010736) (lf 6510190665) (lf 6510190665)) (node (lf 2023669) (lf 891803990382395424) (lf 2023669) (lf 2023669))) (node (node (lf 46730922074117) (lf 702645108646051864) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 864791189785149494) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 972852292208558088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7453340383171314171946) (lf 3260681) (lf 3260681))) (node (node (lf 828746454143238280) (lf 8855473066865280729112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953518256) (lf 1053947873035092032) (lf 12953518256) (lf 12953518256)) (node (lf 6510288929) (lf 828744804203675660) (lf 6510288929) (lf 6510288929)) (lf 3178821))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 918834384642424876) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314768067) (lf 1103458883646619656) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245291) (lf 7453223278585886048278) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 702640716170477700) (lf 112159514787898) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 8855256909476329340980) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 5534653800828964536328) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 999906875724562464) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 1080947480969183256) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 123159866671256) (lf 7305676339897124077576) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195157) (lf 999906881764573252) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 810733699665920028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1071933684510359564) (lf 7181459491) (lf 7181459491)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 918817895927611416) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368157466630) (lf 136347495383084) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 1103463281961631756) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7453340372176197894166) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 123154362794056) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 6493920521460625080328) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924184) (lf 7453340379872779288612) (lf 25233924184) (lf 25233924184))) (node (node (lf 84023517546408279781031942) (lf 1008889885857628184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 5771952186) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 7969849198544423469064) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 8191327255104513048646) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 1035913683047759900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1008922871206674504) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 7453367388276404027404) (lf 195719848296484) (lf 195719848296484)) (lf 3490135))) (node (node (node (lf 73735) (lf 100064886702124) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 125351037042732) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 134704670638112) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 7453277323980437848090) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 126452897726550) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 1035926877187522612) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 7453160220494521352200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 909828290939273254) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 1116976278525247512) (lf 48929945329673) (lf 48929945329673)) (node (lf 1432179870104207390) (lf 126450683002938) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (lf 3244331)) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 1117012562409111624) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 828752501322055700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 954862082686615596) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 8781541973183208931348) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155211) (lf 981883683873701940) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1080987063388209196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256589733960) (lf 134703329247300) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2023651) (lf 909820588183601184) (lf 2023651) (lf 2023651))) (node (node (lf 83418980732527781374738436) (lf 702645110525100056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505322647) (lf 8855301946572114755638) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 828752500516749320) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 909828291610361904) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850651272) (lf 85765799641116) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 5570601027) (lf 8855355995265201438784) (lf 5570601027) (lf 5570601027)) (node (lf 123709958095064) (lf 7969669056758351577100) (lf 123709958095064) (lf 123709958095064)) (lf 3293509))) (node (node (node (lf 1335435) (lf 83571943604235) (lf 1335435) (lf 1335435)) (node (lf 10773348927599370608674) (lf 1053942375476805676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8634058123378647646346) (lf 1103472077786349576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 7969741119849947774998) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 126450682773515) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 954862082686664756) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 828739306377019400) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 999910174259494944) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822122132367603810436) (lf 810731500642664472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 105557948629050) (lf 106115288703129) (lf 106115288703129)) (node (lf 1117015867454554264) (lf 7453277314084833198088) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162391) (lf 1071965575314260038) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 819740897981153308) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 8634112159970596012096) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 1026904286984699928) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 105558888153132) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 1103490769752735756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856897103) (lf 8191246163922941165590) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 128651921014856) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 98961818452020) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 7305577260705321746440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 7969885242734605287460) (lf 2007277) (lf 2007277))) (node (node (lf 819738705199775878) (lf 864774696171208728) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 483357) (lf 126450682888250) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 8191237149027105013768) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 2214846487) (lf 864776895194464284) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 1080980466318344264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 675621310113693716) (lf 15906676933) (lf 15906676933)) (lf 3440987))) (node (node (node (lf 1122439) (lf 116557561364524) (lf 1122439) (lf 1122439)) (node (lf 1515697) (lf 136347495497772) (lf 1515697) (lf 1515697)) (node (lf 13893198023) (lf 1103489671851704356) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 972878684917268506) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1008926172358901850) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8634058110177997701172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 693629111553441800) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 7453340380972290916390) (lf 3227907) (lf 3227907))) (node (node (lf 10330573015638421454856) (lf 954846689658306584) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575599) (lf 1035953265466703930) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 6272559594774731063308) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211569)) (node (node (lf 53330676293663) (lf 1026906483659030556) (lf 53330676293663) (lf 53330676293663)) (node (lf 113263053914246) (lf 1080989262411497544) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040911047) (lf 7305658332095684329492) (lf 16040911047) (lf 16040911047)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1026919677798285356) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1053968763756265558) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549855972) (lf 101165136347158) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1155085) (lf 1116991672695062580) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 1053968763756265516) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 1103492972131467326) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 108863999754272) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 864774695634173976) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1035927976699035702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 7969732104954111623176) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7453376415266868084784) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 954848888547016732) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 8486457142587358347328) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 1597603) (lf 9060401163) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 116553870164012) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996941) (lf 134702523547656) (lf 5167996941) (lf 5167996941)) (node (lf 1071986469458493610) (lf 7305703369191469744150) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 105557948629003) (lf 1187975) (lf 1187975)) (node (lf 1369155863667154988) (lf 1026919677798334516) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1531272257522516036) (lf 7969624018563054534664) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 7453232293481722200100) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957885309060) (lf 8264952076524132401176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 136901614280857) (lf 1008911876090232890) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275482) (lf 891813890416492552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 1071975470918910040) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 8855256896282189807644) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 981896874993221704) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 7453277316283856453644) (lf 15772442819) (lf 15772442819)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 1053947873035026476) (lf 1368229) (lf 1368229)) (node (lf 1062970472097415308) (lf 1103472078725873686) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648379043718676558) (lf 101165404782618) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 11879456905) (lf 1008918475777507404) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 8781316786604770230280) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577847519) (lf 8781559996377811468324) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143619768341) (lf 8486367048604578218008) (lf 18143619768341) (lf 18143619768341)) (node (lf 434221) (lf 1008918473160097850) (lf 434221) (lf 434221)) (node (lf 15101304989) (lf 8191246156226359771144) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 4228112411) (lf 1008892084880998428) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 125351037157448) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074083391570215076) (lf 7969669061156398088212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244383))) (node (node (node (lf 1122313) (lf 123154631229484) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1053954470104891436) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1103512761596231716) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 7453376403172240179226) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 1080987063388209159) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 100060390441014) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 7453178234893030866952) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 7969885243834116915238) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507029) (lf 9150539907251877609496) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592289) (lf 1117024657037197370) (lf 4362592289) (lf 4362592289)) (node (lf 15101321375) (lf 7231790286609372577804) (lf 15101321375) (lf 15101321375)) (lf 3359031)) (node (node (lf 10625612834976808796184) (lf 8412724189696705167388) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1035941177349128326) (lf 1117024657037197384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7453277320681902964756) (lf 131407143526567) (lf 131407143526567)) (lf 3391851))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 1008922871206690900) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 7305766418486741418004) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268844169) (lf 136348770959404) (lf 10268844169) (lf 10268844169)) (node (lf 95668988559498) (lf 1117009263874179116) (lf 95668988559498) (lf 95668988559498)) (node (lf 6510207049) (lf 1103512761730449446) (lf 6510207049) (lf 6510207049)) (node (lf 811091) (lf 891802890870751264) (lf 811091) (lf 811091))) (node (node (lf 46732801122323) (lf 1080992562489983082) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 1053942375476838454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 882780298318970888) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 8486529178191163850776) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115624272048) (lf 1008911876090298432) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338137) (lf 8781316788803793485836) (lf 6510338137) (lf 6510338137)) (lf 3277119))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 100059450884140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 6272631657866327261206) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887797121271134789642) (lf 1035927978913873974) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16040468655) (lf 8412535051706494795828) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1103503968053215306) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 891817184522125344) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190661) (lf 1026904284635430936) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297269) (lf 1026920777310191670) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026649) (lf 7969741112153366380552) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293455) (lf 891820490707484740) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 1080949679992438812) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1035933474257289280) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 891789696731185164) (lf 6913024067) (lf 6913024067)) (lf 3490121))) (node (node (node (lf 2483101701) (lf 83571943768088) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 126450682773548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871749) (lf 1103500665089097736) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 972878684648833046) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433739) (lf 116553870278663) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 864790089333997620) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 666607513789169672) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 882806693040783396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447049751) (lf 864774695634288664) (lf 47832447049751) (lf 47832447049751)) (node (lf 9150449853405433594008) (lf 1116998268757737530) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999920078253867210) (lf 7231979435594699227144) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 8191264200311683235902) (lf 3293467) (lf 3293467))) (node (node (lf 86321998758028) (lf 85767678803996) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 1117004865827602504) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 972878683977744396) (lf 195719848542244) (lf 195719848542244)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1116978478555529244) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 5771952172) (lf 12416589989) (lf 12416589989)) (node (lf 909391) (lf 16443179040) (lf 909391) (lf 909391)) (node (lf 16175194319) (lf 7305658335394219212826) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 1035944471588290644) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 8855392017465150701620) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 828744803935240200) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510730430) (lf 855785095410728998) (lf 16510730430) (lf 16510730430))) (node (node (lf 48929945346057) (lf 1008889885857742872) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244511) (lf 1117009263874179130) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 8191327221019652587528) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 12819095707) (lf 8855355975473992138780) (lf 12819095707) (lf 12819095707)) (node (lf 47834057990211) (lf 1008926169741606984) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 891794094777696276) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 864790088797028396) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8412724220483030745172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081639) (lf 7453376399873705295892) (lf 16712081639) (lf 16712081639))) (node (node (lf 221195) (lf 98965375107124) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 136347495612460) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583932489) (lf 1103490772168654896) (lf 7583932489) (lf 7583932489)) (node (lf 2007267) (lf 909818389160312864) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 7084252369413516525592) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 8412580088802280210486) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 999873890375434248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7453376411968333201450) (lf 3293449) (lf 3293449))) (node (node (lf 972861642219094152) (lf 9150666008041444212760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 1080969471201968192) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 7231799293808627335180) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 954863182198259756) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 1103463281693196296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900137643) (lf 828753600967917590) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7526974222789667537028) (lf 9060401210) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 864790088797077556) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 5682227753418909384712) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 909835981346619424) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 1116976278525018136) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 8634103147273783115830) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454554264) (lf 7453250292487068925960) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227925) (lf 909835988728627270) (lf 3227925) (lf 3227925))) (node (node (lf 981871590655615114) (lf 7527082315773431414812) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 8412724209487914467392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7453223273088327909388) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 83571944112152) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140550) (lf 105557948629036) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 7305793441184017317910) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1695879) (lf 123151745351691) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8633941016587685855284) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 828743704423596040) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 7305793448880598712356) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615582834835) (lf 1026904284635545624) (lf 100615582834835) (lf 100615582834835)) (node (lf 532539) (lf 119852807815226) (lf 532539) (lf 532539)) (node (lf 999919527894007962) (lf 7305793433487435923464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 8781623065464292442182) (lf 3277089) (lf 3277089))) (node (node (lf 120956816359564) (lf 1053928081825677340) (lf 120956816359564) (lf 120956816359564)) (node (lf 125908377182341) (lf 1026937269984591944) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676963) (lf 7453376395475658784780) (lf 15906676963) (lf 15906676963)) (lf 3342681))) (node (node (node (lf 188423) (lf 3892674571) (lf 188423) (lf 188423)) (node (lf 1515685) (lf 126450682888236) (lf 1515685) (lf 1515685)) (node (lf 6375989319) (lf 1103473179177041956) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 882806692369694746) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 131950455947350) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 1080962874132316212) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 7969669054559328321544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 7822338305145354944536) (lf 48930482233353) (lf 48930482233353)) (node (lf 1432179320012849182) (lf 128649974693946) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 52232909938719) (lf 666609712812425228) (lf 52232909938719) (lf 52232909938719)) (lf 3260715)) (node (node (lf 14966841503) (lf 8855392004271011168284) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1026943867054456904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 7305649324896429572116) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 98961818288172) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1008926169741606998) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 828747003898052630) (lf 1974501) (lf 1974501))) (node (node (lf 1269899) (lf 1008905281637974068) (lf 1269899) (lf 1269899)) (node (lf 3020251173) (lf 1117015860944044076) (lf 3020251173) (lf 3020251173)) (node (lf 1513271052682756168) (lf 134703463465030) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 2023635) (lf 891809487940616224) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 8412417942723020161048) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 918834384642572342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 7231862342004387381256) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 7453340386469849055280) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 864776894657429532) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 954868679890862144) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 8781325796003048243212) (lf 15101313244) (lf 15101313244)) (lf 3342661))) (node (node (node (lf 1597579) (lf 105562176487435) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 105557411708972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 1103473177297993736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 828755799991205910) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 131950724382778) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 98961818337332) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1071967769371164704) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309074) (lf 7527082313574408159256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 136902151184565) (lf 918839882200645690) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 7969786148149640167432) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 972888582535184458) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 819740898920677404) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 9150666030031676768320) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008911876090232876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 1103472078591655956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076833871) (lf 7969903249436533407766) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 131950455947336) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 981883680853655604) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 7453151213295266594824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 8191246171619522560036) (lf 2007261) (lf 2007261))) (node (node (lf 819742003801809030) (lf 7822284261949826400280) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 532533) (lf 128649974579258) (lf 532533) (lf 532533)) (node (lf 14832853149) (lf 8781532959386884407304) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 4228128799) (lf 918820090991411228) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 828744804740546580) (lf 15906676901) (lf 15906676901)) (lf 3473755))) (node (node (node (lf 1237127) (lf 9060401196) (lf 1237127) (lf 1237127)) (node (lf 1450121) (lf 954875276826345516) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 999900282681540634) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 828747002958528520) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7453367402570055188518) (lf 3252619) (lf 3252619))) (node (node (lf 10330573015638421438472) (lf 8265096191712208519192) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953575583) (lf 1080989262411497530) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 6493920523659648335884) (lf 15101321435) (lf 15101321435)) (lf 3244337)) (node (node (lf 35736342732825) (lf 1035913683047989276) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 1053968763756265544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 7453232284685629177876) (lf 16577781959) (lf 16577781959)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1035926877187244076) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1117024657037197398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 891795194289324054) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 864791193073483830) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1080990361923141676) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1103490773510832196) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 111063023042592) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 83567715909656) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1053942375476953142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 828753600028393480) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 7969885249331675054128) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 85767678689308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 8634031095177303195712) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 5771837484) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 1103486371437723656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 7453277321781414592534) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 1008911878707740736) (lf 1302673) (lf 1302673)) (node (lf 167133284139057) (lf 1035926877187293236) (lf 167133284139057) (lf 167133284139057)) (node (lf 1531272257522515988) (lf 8190984947447971807240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023655) (lf 7453250307880231714852) (lf 2023655) (lf 2023655))) (node (node (lf 30238247673875) (lf 8412526029114077249560) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526425) (lf 1026926274868150330) (lf 12953526425) (lf 12953526425)) (node (lf 1558295504352788506) (lf 909828288926007304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 7453367415764194721854) (lf 3162395) (lf 3162395))) (node (node (lf 2214830101) (lf 9150404801462079504412) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1008918473160097864) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7969786150348663422988) (lf 15772442787) (lf 15772442787)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 85771235459100) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 1080969471201902636) (lf 1450151) (lf 1450151)) (node (lf 1695823) (lf 134702523662358) (lf 1695823) (lf 1695823)) (node (lf 1648378493627318350) (lf 891797393312579610) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 96766755176584) (lf 1008918476045942860) (lf 96766755176584) (lf 96766755176584)) (node (lf 12282388643) (lf 918833285802065972) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 675614713043927048) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577847487) (lf 828755801064947750) (lf 16577847487) (lf 16577847487))) (node (node (lf 13745439023113) (lf 8633941001194523066392) (lf 13745439023113) (lf 13745439023113)) (node (lf 434205) (lf 1080976068271767610) (lf 434205) (lf 434205)) (node (lf 14832804045) (lf 8781541966586139164680) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 6375596059) (lf 1035913683047874588) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 126450683002952) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 828747003763834900) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1188963496369373188) (lf 126450682658827) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10994520700901422022666) (lf 1080976068271767596) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040845519) (lf 1103478676869480486) (lf 16040845519) (lf 16040845519)) (node (lf 16175177905) (lf 8191246166121964421146) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013756563) (lf 1080987064931844192) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 954863182198292534) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 738665108095631368) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 1008889885857857560) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 918839882200711232) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 7305577262904345001996) (lf 14967070927) (lf 14967070927)) (lf 3408183)) (node (node (lf 10625756950164884652056) (lf 8486511165991677591580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4899528773) (lf 9150539935839179931724) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 882806691967041556) (lf 127008828350631) (lf 127008828350631)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1080980466318360660) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175128805) (lf 7453340371076686266388) (lf 16175128805) (lf 16175128805))) (node (node (lf 684626317392527492) (lf 819754091852234759) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 125351037157420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948873) (lf 134702523826218) (lf 7583948873) (lf 7583948873)) (node (lf 679987) (lf 909817289648668704) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 1117024658043895920) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 864791188845625398) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 891787497707929608) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 972878685991010346) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 8855464059666025971736) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953567416) (lf 1026926274868215872) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018337) (lf 675616912067182604) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 864791188308672556) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 9150666047623862812768) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245347) (lf 828752501456273430) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8486322028001467220020) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1103512765085892696) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 909831583300042784) (lf 2007221) (lf 2007221))) (node (node (lf 117110136316053) (lf 1035911484024389656) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526455) (lf 1035927976699150390) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930329) (lf 8781397851398063046664) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 810733698726395932) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 1053947873035206720) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 909804095509102604) (lf 6913024035) (lf 6913024035)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 83572212203544) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 128649974464556) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 1103503963624030216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 999900282413105174) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 116557292929096) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 864790090273521716) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 6051198663690790535176) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 909828290805055524) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 83567716024344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959775259) (lf 112155286896698) (lf 3959775259) (lf 3959775259)) (node (lf 999920078253867162) (lf 7305766411889671651336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 7969885260326791331908) (lf 3178785) (lf 3178785))) (node (node (lf 120956816408724) (lf 1008892084880883740) (lf 120956816408724) (lf 120956816408724)) (node (lf 125908377182403) (lf 116554004594760) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 999900281742016524) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 98959536521227) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 119852807815212) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 134703462531104) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 7453232287984164061210) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570207763) (lf 1080980467862077524) (lf 5570207763) (lf 5570207763)) (node (lf 3557072917) (lf 981883680853770292) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 7231799291609604079624) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510599358) (lf 882806693175001126) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143619751945) (lf 1026904284635660312) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732417495893935570974) (lf 119852807929914) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332690034767) (lf 8781623031379431981064) (lf 53332690034767) (lf 53332690034767)) (lf 3162411)) (node (node (lf 14966579355) (lf 9150503880653881835548) (lf 14966579355) (lf 14966579355)) (node (lf 56630151012419) (lf 1035947767908483144) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427854647335) (lf 909808493555613716) (lf 65427854647335) (lf 65427854647335)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 98960878764076) (lf 3422871587) (lf 3422871587)) (node (lf 5973286921) (lf 9150593983432754987092) (lf 5973286921) (lf 5973286921)) (node (lf 1974503) (lf 7969885233938512265236) (lf 1974503) (lf 1974503))) (node (node (lf 352267) (lf 98965106786356) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1008926169741606956) (lf 26941055131685) (lf 26941055131685)) (node (lf 7584096333) (lf 1103500667773452336) (lf 7584096333) (lf 7584096333)) (node (lf 2007251) (lf 972868784883023904) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 702645109585575960) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 6125057697579801018376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 7969903260431649685546) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667668) (lf 810733698323677212) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4765294659) (lf 1116998268757803072) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 7305586270103599759372) (lf 123710025212121) (lf 123710025212121)) (lf 3227973))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 1026920777309929516) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634004080183119200394) (lf 1103464381204840456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 7305658333195195957270) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918813498284261508) (lf 119855827861562) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 98960878813236) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 630578716770140168) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 972886377069330464) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 810731499703140376) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297241) (lf 8855464076158700388406) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354006204568) (lf 7231916385199915925512) (lf 136354006204568) (lf 136354006204568)) (node (lf 3277077) (lf 972886383511928902) (lf 3277077) (lf 3277077))) (node (node (lf 981871590588432522) (lf 8412526031313100505116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7969732107153134878732) (lf 15772459235) (lf 15772459235)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 981868290710913048) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 918839882200645676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 1103473177566429196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7453376400973216923670) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 125353386082376) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 918833285130944564) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 7010429355525432049672) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 7453367401470543560740) (lf 16711884985) (lf 16711884985))) (node (node (lf 6715326495144419672198) (lf 1053925882802421784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 483381) (lf 123151745351738) (lf 483381) (lf 483381)) (node (lf 15101305051) (lf 7453367386077380771848) (lf 15101305051) (lf 15101305051)) (lf 3293473)) (node (node (lf 1302559) (lf 1080949679992553500) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839618) (lf 1035944469373550664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789637) (lf 8191246158425383026700) (lf 15369789637) (lf 15369789637)) (lf 3359067))) (node (node (node (lf 319495) (lf 9328607276) (lf 319495) (lf 319495)) (node (lf 1351817) (lf 128649974579244) (lf 1351817) (lf 1351817)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 891813891624452122) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 136348502523990) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 8265123228703135580212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 8191029983444245594120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 999900283486847014) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454868) (lf 8265060162915189489688) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691372703) (lf 1026943867054456890) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309867)) (node (node (lf 35736342749209) (lf 9150539909450900865052) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 1035951066443415624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 7453223277486374420500) (lf 16040911075) (lf 16040911075)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 981883680853491756) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1026943867054456918) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040037) (lf 7305604289999667413014) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1035953265466703916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890732108) (lf 134704671424600) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2023603) (lf 909823886718533664) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 810731499300421656) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 954863182198407222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 7305649318299359805448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 7305793455477668479024) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 85766739165212) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 8265096213702441074752) (lf 5570617411) (lf 5570617411)) (node (lf 15101313240) (lf 693631310576697356) (lf 15101313240) (lf 15101313240)) (lf 3162439))) (node (node (node (lf 1335443) (lf 9060286475) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 4832313388) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 1103475376321282056) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690250) (lf 7453250300183650320406) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1216014782356865030) (lf 136348502523962) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 167130062790700) (lf 981883680853540916) (lf 167130062790700) (lf 167130062790700)) (node (lf 46734814781461) (lf 7305541231908302716936) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 6272640672762163413028) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 954868679756480570) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 855785093397463048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 999910180299456586) (lf 3277079) (lf 3277079))) (node (node (lf 2214830107) (lf 8264961085922410414108) (lf 2214830107) (lf 2214830107)) (node (lf 46734412161093) (lf 954875276826345544) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 1053925884748972056) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 1026926274868150316) (lf 11879637157) (lf 11879637157)) (node (lf 1062970472097464460) (lf 1103478675661520916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995278) (lf 8191264178321450680342) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9731940489) (lf 112159246434380) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1008905279020531764) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 7969660047360073564168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 7969903257133114802212) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 864774697110732824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 131948912115770) (lf 532525) (lf 532525)) (node (lf 15101305045) (lf 7453376393276635529224) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 6375612447) (lf 954848888547246108) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839556) (lf 119852807929928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 7305586274501646270484) (lf 15369543845) (lf 15369543845)) (lf 3490139))) (node (node (node (lf 1368199) (lf 9328836652) (lf 1368199) (lf 1368199)) (node (lf 1515657) (lf 112155958018092) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 1103500666968145956) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713584) (lf 7453340374375221149722) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 8855473082258443518004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 7231817306008113594376) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 8412670144302153367576) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 1117018059967332410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 828743704692031500) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 53328528777241) (lf 1080949679992782876) (lf 53328528777241) (lf 53328528777241)) (node (lf 126457193447558) (lf 1080990361923141704) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 7453250299084138692628) (lf 15503777959) (lf 15503777959)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1053941275965161516) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 8486511200076538052698) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 909809593067241494) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652997285959254020) (lf 100064618414134) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702699) (lf 819754092120686644) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103500669115629636) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 118759604551712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86321931657349) (lf 954846689523761176) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719541) (lf 1080963973643829302) (lf 106115288719541) (lf 106115288719541)) (node (lf 103971162662587912732344344) (lf 7231871349203642138632) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 8191264192615101841456) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1026906483658686492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8855392024062220468288) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 1089541) (lf 126452897726475) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 119852807700524) (lf 15369412773) (lf 15369412773)) (node (lf 5167947789) (lf 1103489669972656136) (lf 5167947789) (lf 5167947789)) (node (lf 1071985919098699946) (lf 882806692101259286) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 1080969472745799744) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 1053941275965210676) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 8781280757807751200776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023607) (lf 7969759141945038684196) (lf 2023607) (lf 2023607))) (node (node (lf 30238650343447) (lf 8486313005409049673752) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 1035933474257109050) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 972878683709308936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7453376422963449479230) (lf 3195163) (lf 3195163))) (node (node (lf 2214830093) (lf 864776894657544220) (lf 2214830093) (lf 2214830093)) (node (lf 97926090784102505085681668) (lf 1026932871938015304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 882806691430170636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 85771235573788) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1116998268757737516) (lf 12416508041) (lf 12416508041)) (node (lf 647243) (lf 1103492969447112726) (lf 647243) (lf 647243)) (node (lf 16175194347) (lf 909811792090497050) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 1080976069815566412) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8043699249423435006004) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 6051207670890045292552) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577716415) (lf 7453250308979743342630) (lf 16577716415) (lf 16577716415))) (node (node (lf 48929945346069) (lf 918817891968155672) (lf 48929945346069) (lf 48929945346069)) (node (lf 368669) (lf 116554004594746) (lf 368669) (lf 368669)) (node (lf 14832803997) (lf 7969903241739952013320) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 4228112407) (lf 1116978477548503068) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 128649974693960) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365639) (lf 7305604288900155785236) (lf 61029808365639) (lf 61029808365639)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 128651921014828) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994736873683535806474) (lf 116554004594732) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071978770998051014) (lf 134702523793446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990128) (lf 7969903251635556663322) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 100061329965110) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 747672307484590088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 7969903258232626429990) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 1116976278525362200) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362477601) (lf 954868679756546112) (lf 4362477601) (lf 4362477601)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (lf 3522871)) (node (node (lf 10625756967207516225564) (lf 8855446047466539712540) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166964805) (lf 9150593979034708475980) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 891813891221798932) (lf 135805726941383) (lf 135805726941383)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 819754091852234796) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 1117009263874195540) (lf 5973286981) (lf 5973286981)) (node (lf 16711999717) (lf 7305793440084505690132) (lf 16711999717) (lf 16711999717))) (node (node (lf 1138699) (lf 819754091852234763) (lf 1138699) (lf 1138699)) (node (lf 128654538793098) (lf 128649974693932) (lf 128654538793098) (lf 128654538793098)) (node (lf 7584096335) (lf 134702523875376) (lf 7584096335) (lf 7584096335)) (node (lf 1666396739890462770) (lf 101166210138144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 702645107706527768) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 909801896485847048) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 1071957877793341482) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007049) (lf 8634112137980363456536) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953567408) (lf 1035933474257174592) (lf 12953567408) (lf 12953567408)) (node (lf 6510338081) (lf 6124994649384040972300) (lf 6510338081) (lf 6510338081)) (lf 3350935))) (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 55528357404707) (lf 100060390408236) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416439491) (lf 9150666049822886068324) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245323) (lf 7305649325995941199894) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479093893) (lf 9060286522) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 8633895980591412068404) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 891820483057057824) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 1053925882802307096) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 9150593966940080570422) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354476007636) (lf 7231889363602151653384) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 972885284000301124) (lf 3178773) (lf 3178773))) (node (node (lf 711654513434574986) (lf 7084360458003596869660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 1080969471202082880) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 972854491231813644) (lf 7181459523) (lf 7181459523)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 83571943997464) (lf 1409392645) (lf 1409392645)) (node (lf 1324087979878400006) (lf 131948912001068) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 121509793849485) (lf 1103512759717183496) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 1071957876451164182) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 9060401224) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 8265006135112823734324) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237829) (lf 6124985639985762959368) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 972878685588357156) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 954846689523875864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 116553870278714) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 7453340364479616499720) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 8191246189211708604484) (lf 3211553) (lf 3211553))) (node (node (lf 120956816408716) (lf 1026906483658801180) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377247941) (lf 981901273039798344) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 7453340366678639755276) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599))) (node (node (node (lf 1105927) (lf 98965375057964) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 123151745351724) (lf 1450149) (lf 1450149)) (node (lf 6375989323) (lf 134703730999328) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7453250302382673575962) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 123154362794070) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1008905279020646452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907479) (lf 7305586267904576503816) (lf 65427317907479) (lf 65427317907479)) (node (lf 15973728446) (lf 891813892429758502) (lf 15973728446) (lf 15973728446))) (node (node (lf 48930482233365) (lf 1080947480969412632) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179870104240158) (lf 125351037157434) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 53332690001999) (lf 5534689831825006821388) (lf 53332690001999) (lf 53332690001999)) (lf 3195179)) (node (node (lf 12819095703) (lf 8265096193911231774748) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 1053962166686400584) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012121219142) (lf 972858889278324756) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 918833285130780716) (lf 6644097059) (lf 6644097059)) (node (lf 12101460469257547055112) (lf 9150611997831264501844) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040039) (lf 8191246162823429537812) (lf 2040039) (lf 2040039))) (node (node (lf 614411) (lf 98965106901044) (lf 614411) (lf 614411)) (node (lf 3288703019) (lf 1026943867054456876) (lf 3288703019) (lf 3288703019)) (node (lf 7584096329) (lf 134702926594110) (lf 7584096329) (lf 7584096329)) (node (lf 2007219) (lf 891806189405683744) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 7822122132363240767512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 8633941017687197483062) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 6272631650169745866760) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 8191264189316566958122) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667656) (lf 819740897712635932) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 7453160222693544607756) (lf 123709958095064) (lf 123709958095064)) (lf 3260741))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1035927976698888236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456714) (lf 134699301470216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 7453232285785140805654) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918820095354028164) (lf 123154631229498) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040583343) (lf 918833285130829876) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 999907975236206624) (lf 7986798679) (lf 7986798679))) (node (node (lf 6641530511650192507012) (lf 7084360455804573614104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 9150666024534118629430) (lf 12953526453) (lf 12953526453)) (node (lf 136354476007576) (lf 7305703361494888349704) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326229) (lf 999907981276201030) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 46734143692867) (lf 8486529200181396406336) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 1008889888475185176) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 954868679756480556) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097464516) (lf 134702523580428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929895) (lf 7969885235038023893014) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 126452897726536) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 954862082686779444) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406084) (lf 7231790284410349322248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7453376408669798318116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711652314142883974) (lf 1080947480969297944) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 483373) (lf 125351037042746) (lf 483373) (lf 483373)) (node (lf 14832853205) (lf 7969876220142187741192) (lf 14832853205) (lf 14832853205)) (lf 3326241)) (node (node (lf 2214846491) (lf 1116978477548388380) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 1053958868151468104) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497681061) (lf 5682272796012252938260) (lf 130307497681061) (lf 130307497681061)) (lf 3391835))) (node (node (node (lf 581639) (lf 9060286508) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 131948912115756) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 909828290133966874) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 136348770959446) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 8486484157588052852788) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511405016791359471638) (lf 8781325793804024987656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 10330573011789929414664) (lf 8855355973274968883224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 1117015860944044090) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 6124985642184786214924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178801)) (node (node (lf 53328528793625) (lf 1008892084881113116) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768159698950) (lf 1117015860944044104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 828753600833699860) (lf 16577847527) (lf 16577847527)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1008905279020367916) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1117015860944044118) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040049) (lf 7453178242589612261398) (lf 2040049) (lf 2040049))) (node (node (lf 1663115) (lf 1080962875676033076) (lf 1663115) (lf 1663115)) (node (lf 3020251149) (lf 1053967664244621356) (lf 3020251149) (lf 3020251149)) (node (lf 1513271053890732104) (lf 1103490773108179006) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1859795) (lf 107764488110112) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 83566776385560) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 100061330079798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 7453223270889304653832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 7969876242132420296752) (lf 3293453) (lf 3293453))) (node (node (lf 32437673615379) (lf 918820090991181852) (lf 32437673615379) (lf 32437673615379)) (node (lf 6644359235) (lf 8412670166292385923136) (lf 6644359235) (lf 6644359235)) (node (lf 15101296856) (lf 6272586616372495335436) (lf 15101296856) (lf 15101296856)) (lf 3211591))) (node (node (node (lf 1597587) (lf 112159246352395) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 112155286781996) (lf 15369281699) (lf 15369281699)) (node (lf 5167996997) (lf 1103478674856214536) (lf 5167996997) (lf 5167996997)) (node (lf 1071986469458690218) (lf 828759098526138390) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 105562176553024) (lf 1187979) (lf 1187979)) (node (lf 167133284016172) (lf 1008905279020417076) (lf 167133284016172) (lf 167133284016172)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 810731501582188568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 105558888153146) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 882806691161735176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 1071967774337515594) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 112155958018120) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 1080947482513244184) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 1035933474257109036) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 1103490770289606676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648379043718709326) (lf 8781559988681230073878) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 11879456909) (lf 981896878281670732) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1116991671688036404) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 8191020976244990836744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16376496348) (lf 8191264186018032074788) (lf 16376496348) (lf 16376496348))) (node (node (lf 1253401) (lf 8412580072309605793816) (lf 1253401) (lf 1253401)) (node (lf 532509) (lf 136347495497786) (lf 532509) (lf 532509)) (node (lf 15101305037) (lf 7969885227341442498568) (lf 15101305037) (lf 15101305037)) (lf 3309861)) (node (node (lf 2080595991) (lf 85767678918684) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 123151745466440) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 7453160227091591118868) (lf 130307497435301) (lf 130307497435301)) (lf 3162463))) (node (node (node (lf 1630343) (lf 119856096297004) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 981896874993221676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972615) (lf 1103503965503078436) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 7305793443383040573466) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 1053965467167572064) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 864791188308705334) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7305604282303086018568) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 8855392002071987912728) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 1053968763756265530) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 7010429357724455305228) (lf 15101321423) (lf 15101321423)) (lf 3391797)) (node (node (lf 53330676293657) (lf 1116978477548617756) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250566) (lf 1117021358502264904) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143526599) (lf 7305703368091958116372) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1080962874132037676) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 972859988789952534) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887797112474035109892) (lf 100064618528822) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879702695) (lf 7527091336166825705524) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1103492972668338246) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 122058139484192) (lf 2040053) (lf 2040053))) (node (node (lf 99516339658901) (lf 83568655433752) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 1116992771199664182) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930389) (lf 7305658325498614562824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 8781560002974881234992) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 1035913683047645212) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 1008911876090413120) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 747674506507845644) (lf 6778806339) (lf 6778806339)) (lf 3342663))) (node (node (node (lf 872488965) (lf 131950455947275) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 123151745237036) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 1103490769484300296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 891813891356016662) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 1080962874132086836) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522401300) (lf 5534689829625983565832) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781943) (lf 7453277329477995986980) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 8855247886883911794712) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184537) (lf 1053947873035026490) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7969885257028256448574) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 85766739279900) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1035940071326974024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 891813890684928012) (lf 1876069) (lf 1876069)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 85770967253020) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 112155286896684) (lf 1515687) (lf 1515687)) (node (lf 647239) (lf 1103500666028621846) (lf 647239) (lf 647239)) (node (lf 132507192090799) (lf 7453223280784909303834) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 116557292945492) (lf 1543675923) (lf 1543675923)) (node (lf 819754100241744018) (lf 8265096207105371308084) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040845503) (lf 828759099599880230) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143619768329) (lf 954846689523990552) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1008922871206674490) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8191264170624869285896) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 131948912230472) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 7453178241490100633620) (lf 61029808365607) (lf 61029808365607)) (lf 3342687))) (node (node (node (lf 1188989884648439812) (lf 131950455947308) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10994736881380184383498) (lf 1008922871206674476) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6510207053) (lf 1103489671985922086) (lf 6510207053) (lf 6510207053)) (node (lf 974947) (lf 8191264180520473935898) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1026920777309962294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 792708304429383688) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007063) (lf 8855446045267516456984) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115691389105) (lf 105558888218688) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 7969660049559096819724) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162431)) (node (node (lf 10625756967207516225560) (lf 9150593952646429409308) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 909828289731313684) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x932862c0890536012404e50c381be05640a250c1806e00841e95035a06a0a027dfc0b50ce63efa85fc157010942f60368248a17701c404250b982f60212832c06d20c942de03682fb1fe9422e00d809d21161c4a85ad011014142ce1028246a1630af4069472d8ffe1cb2857c67309251c8639080b4850f025414350ad811a4092855c7950e054246034808f0df642427afc0951ebd42a62f3880f0fe542161c99084a14f001c03d4ff59fea02d23d3c82b0f4d429604a829d01a510be04b842ea13f01a405a871b10521c0c03f800720f93fde05a8ff7028d1e6605a871b0e3e20a440c87030f32427c1f54433812e10ca851c40909214286040902b03fd42660ec808b2131427e004807ea13b08bc1a982b4a1370bec7ec509981ce0bec8125097850200540cd4287853a0a1a84ad0290ed1424622e806907264242849c0692123100c1f6508f8f5e124a846c095050d422e40c86f0a11302d438d88290e0601fa843c06902be051a842c61d08351c9639280b49ed7161c7b55083a0521eca840c28d056941fe38d80b49f7f3efc15d507d9f8e0922833d0670169203e416880f0d0d41ee1cc84cb079d41c60349070a0f30d1c1b25077a0521dca1f8c39907e141d60348080a0e713d40fd5071808601ea837c15f1fb141b60348feaa0d70dec15d50478b0e125a800c7610fba411a7ecc0690e6e1f743b08247002a001c7ec473780d21c2c39b90009feb3fd41255069835e07ea833c7210f071ffc3c1506581ce075c046834705f6066c82790639ff21cfa7efc01b016a3f7c37650618fba1db2145c0950515417e076905d80e607a40a7505983b2022c82c478d90321e3282dc0ed206d1e7e3c3879ea0b30d940cd878520af1f743a15011a02202d27f0c347016a3f840cd4f6b816a125c7b5871a8e53010403481b100fa1ca40874289812a0a2282ad02b03f1414e034809d00fa41468148712a09f039c0a2427b868e09ea826c4a10ac614e2825c08d04f541261a58abca08f1c8c822c4610169410e7fc8748a0831ffc3b5503f8f721e1c38c503d8eda1f7438b501d8122035c80e46f78dee1ee23e7c82d0f9d207e410881e9f071c8c05a47bd905a1ef23b2c7651f060ad281dc20b203340647e1425584aa0c52394c72910561c1281cc0d52019201e05d80c1100d40de03981e7060e053281ac0b51fbe1d9a819c8290ec940c60af807aa05f0ddc15d502d90321d72815c74920532064383502180da4082813c15f03f1409603580b51fee0522811c7671ff60ada810c04100f51c4641587109f833f0415b41998e361d9405a81990501407e2e18fcd8d0e3f343f4501d80ba02a280dc08d00da082c801901984fa1d6c80bc82b0ecd3fd67fa875ca02b01b48015013839e06cc05a809f20231c6c414870ea01f0a6c15b500d8122014c0544ff180a601540e446fb8f3e1bde05a86fb0e491bae3ac87610dd61bdc381879d1fe1402e38f80b49fe33fc403f500990321e62803c759200540163b087dd0f39400e1058248a00301ec00281449fff027415a8ffd8e223fee41587709fe73fcc05a4ff990321cca7fbc7331feb206438f4ff38e42085c0a247758dee1dd27f8c00907d93fbe41487308ddf01ac3774fed80d6010c0af8feb80f63ef605a8fbd0e053fa63ff87409fab3f543ac4fe783ae05127f2c8290eb13f8e415873c8517084c145479590521e527f0c73d1fbf20ac38e4fdd8e8a07ea379c0b51f7a1d120d5c09303551bbe07380b50e361c7438f86eb0dde1bcc3a2873d0e6607ec0ce8563028d3f6e39a87ff0ebd3f660a2807b1faf1cc47eac8290e053f4e3a38fd190561ca27e7c25b07113f36417880c9f970c941c44fc5812a3f127bcc0971ef13f2637b87608ff320b43fc4fc78ec202d437b87229f8b0a9c1434fc38416091a7e0c0b51f7f1dbc7dec8290e353eee13383889f731cf43778fb78e3a02d2403c05b01511bf637e88069f6b0354042477d847a3e1a0d6c09303591c0633086e2843b1c043be421b8436087434e4fb386a226727d8c4bb0dff1f0436386ff1049116605284589f5f1aa43614777905a1dda7d5c6a51f553eb635783e109d53eae16a82ee94ab29541a58a4086531ae434f83290d9d3ea610a803a8ef320bc3bc4fa7824207127d2c5510dad3e8e0a083009f431a7c19e86ce902320443434f9f8d6a1b8a39cc6ff0e713e763dd87cd905e1f327cdc6870fa2208440847c3905e1f0a15fc2c5057e034a7ccc035006e16f27cbc55f014a071a7cac68b1ec13e4e15382829f23156c32483c7089d3e3e3218551084a113a3f1c81f10421f8a7c6c4f71f17126c25c4f89804200dc1e74f6787423d9a7c3c6a5065e0bb27c2c7591f0720a43b74f81817602fc2bf4f7f88ee07a42bf477f90521dfa7bec07707e1085e3ff8734842b085410b869c9ef701dc23883f09ef311cc2194f7788f6034a7bac55708a93dce22e84948faf20a43eb4f7181da04c27b7c55708b13db634f86b50d9d3dae41487ae9ed31ad435d86189ecf025c238842a9ecb01dc1cc83f29ec7090411c803a9ec3157c36b4f5f85520a1a7aec21905053d6e36285c31eb320743f5c82d0fd53d5e209853a9eab03cc07e81c49ea71ab43634f51895212ac01d4f4f8ac63d362508536973f2e7c27f850317052e7e5bf8515173d2ff6245848f17f9) (ReplayFast.packedGroup 6 0x1c1c41488190e361d243b980b5816a07fc243906a8ebb01cc1f9901921950fce046820b068e0a043b3882b0e3a1da440c875d0e0e1bc40ec806d01c23fec0d88d07008202d4801801b00fe116c2ed838b07b60fcc75550cb811a082c1a382810ece20ac3c081d921b6379285fc0731a42399474581d9068e0dec8068df3203303b40a8500d82ca06c439e81f882a701cc0a94fb581023ed47348ee11dfe082c8068db91d2a06cc83c82951d7e09a4788500da01a3c427dac0811f6a4064733808b1d220dec8278db50366432c85f8f02a19700f402b8ebb05363ffa85fc17b00e642fc076814d0176021285fcdb51bea011c7488e670366022c7ff829b217309a475d504fa01a3c0a818c55f03894066046820b2062413c6ce8e5d052209f43b3882b0ee24062827c20b209e370474d8291036641e2859c0dd01da3fec84bd097036606c46be50979b4a06dc6f2504f8416413c148828d210309a46d5504f82f602341a382810ece20ac3b8876910321d5480c8da520f206dc82780551bc941e6046834705021db43ee87171ff6001404e504f835e36940db8de501da04bc17082eb1d0a01241175031a06240ee8068e6ea063082c046806d03b20d1c14087670eda20ac3ee871d0e8e1d0c1fc8ffb033e0374070900d00e637fc74d817506f607f40a680b503d2159479a43f981aa0fe280cc37b0569403602980d500e642e27fdc08d03b20d1c869819a9f6b3b7473287619d160dec1a387611dd11cf6046874b0e8e1ffc415876b0e7a425a3b0c08d04d23ae4103828d0eca0a02391cffb0ecd020604087231de23c4c73a8f091c92022c1058ea50ec2371c14881b304fa1db43ee8717013a012439a47619e421cce73a80e703ae022c3ac805301aa01c485f87328eb30a341348ec88e67082c036807104fa406c3b487670bb6206441587330e3a051c05a83e908b6438239acec904d23c82391c7231cd23b8477f8e3b011607641a380e704160bec14087690ece1db440c882b0fba1ccc3c087430e8241e40cd81f31d291c8e12487351f6a399c71a8db50116076417d87231d7609a4781472380da081414d8049048e1d843ac87dd10521c8c38b876f016a028424082b69f6b3ed413a8e409f6b0bec105808d00da3ed46ce829120313ed617d8f3b84160234036834721b91cd676e8e651c5e36c404681d9068e039c148827f0eda1f743a190e30335092603880d500a6092479d8e671c6a42fc17d87410e6a1ffc3af8f0300da09a48598eba9e773cec70b82fb041602340368fc30eba20643b4827d051a397c1348e6e9e77082c046834705021da43b3881910561d743b8806d1f86432c17d82691c3a38a41bd90808e83076403682fb209d0926732824902ae1c7a39dceb904d23ba238fc05300e23ed2124cedd01aa09241fcc1af2019092671780e700d607641a3808d03361cfc3a088190ffe1ccc3b5904f0502432c103819984d23ae2040d03b20623bc47898e751e12351c7248f210102057c7524081a1aa075c105808b00da066470280810e3e3a92040c1991c0a016c0eb820b011601b40d78ea507ca41c403d808104923b2402280a51e76100c79e83990baa0f421f2c0e703ae022c38188290e760d140cd42498102092413e876710561c743a390ce8493020404880ad086a41142018f431e7a01dc23b83f08333039c105808b00da0104810870310521ba43ac81990036092422d838b07ca3cf403b83f8a1ab075c105808b00da3a940af90d5035e06c4702871f8e3e401e13e87690ece206441587070e3a1dc486b80808e3f057c105806d01220a34764805d015202bc05c80bf05d6439440c871f016a117c79e90e707f301b41f883f90e06176c4149006a1cf00e401b82431f2204da1f8c07b008a0fc479d50e582be01b4383875d0102092420185db21c30fdc79e5045a08a11842c3871b10521d143d781ff0566125286ac15f01ce075c045806d033a1cfc39e881910561c1c38e87470102433e05a90cd890607ea853c029006e0fca833c08b21a940c68668edd1a423994717808d068e07640739031033606d4745503180d20d1c046873f0e8220643ff87070ed60a0400390311d151cc687081d900d20d1c827873110521c0c034808d0e6e1f743b690a7050115a62b4906706d5433686682fb1c2e38ec71a808b03b20d1c10582810ece20ac3c090cea1b70dec1b350cf86ce0dec70e50cda19e33e470b81dd20de397281dd0db207643347708edd1a4239946d8808d068e00fc148827f0eda1f7438b809d21c706cc74550cd85f6433470b503ba076436c04581d9219e3b8476e8d211c5e36c41a38069052209fc3b488190e66413c870c15f1d153c661c583e50bb6116c78c90df80ee0fe2867c06d0116433c1a3820b21bb0a043b488190eba3f0a867c1d91c6a433c69550db9de23c4c73a8f091a8e39246e3806d0116082c0eb803f0522436613e87690ece206441587070e3a1dc403f90d7816a121415b503b9cca39a46ce8e6700da0224148903aa1ab0684869d04105014346366852ea19f41bc7485041a0821d02866c08b00da0bec71d8ce91c6a363c1a3820b007e0a4414087690ece1db440c882b0fba1c1c3b8871700f60ad404e81f31c391e163ee8784a0af415c3b050cb9dd20bec72047ab8f0e1eaa864c70f218f20a439d4fc79f8e)) (q (ReplayFast.packedGroup 6 0xa3475c82eb193206bc1f2807b20ea0114779840d08063bf477b8ef189963aee2ea8e0587320f4a64cc05b027204bc05780351f22090a401c15f00d2073c04681b51006001c8034803839e057c39d4765840e010c13e909500f51d860e781b102ca010439dc37d0e85066674581991b620a440d9873b0eb301241038737813a40f413e41999d161c7c7748157039e05ec0c081871c5e37cc77e80e7036206641468207009a09f43b4876b0e563fe43a5811120e6051a1cfc08d051a081c3b2439d860e054a1b2c39f073a1a72182c1db0fcd092639b8f5d20c2085c13e8709000e01ea040c08106ca09247348eff1e26082c1a382f71de10926124836501020c147848f031b6a3a441bd8e6703660fc475d81d905ee1d64695803f10063e4c3a18e351bea055c076806105d604bc3afc1350ebb15740e347599b6a3a441bd8e67036642e41f8c04905363f9a182c3650416092404082f7060a3674148827d0ed240b47bd430584161d84140827d068e0a446e3424986ca020417b8fed04920d9404082f7060a399c7848d2b01160764748837b10063e4c71a8df50eba0bdc4018e3501da01b4781905d1e1e40041238205062709ac75d430b869a043a182c365049201b404082f7011a082c3ac8d471cea3a9440181cf07e63dec7248e050eb61d7c7e48073202e1d2c3858f8304fa116c1468ec9060a055c0bc907507e23d042028f3c860b03b402d8c9901220c4c0d78ff502d63d0482e8f4308d63cf479080ed00e60c2c18282eb026a130c34e8215074a00ea7fad0cd20e91d6610582f71ef61d6c3af90170f060a041a38e5d06f6074c1b4431381da201c0a7424986ca020417b8fed06ca020417b82490626413a399c05321750c4e81d820b1ef61d6c80b828104fa0d1c3ac424986ca020412483131c921ccc7844fed9e2639a479d8efe9de30a043b0c769063740b4123431386261a5418d4731a00a0fb21b2c08105ee39947788edd1dc20d1c1b28db1052209fc3b587831f4e0dec74543659cca3bc40ec8edd068e3b8404082f701221d8469087311c5e01cc745837b06ca3fd43c08df3202e016c076828104060054103803b20b23ae40d780af1fda0bac77447619cca3bc476e87611dc13fd60e7900c8ddf076c377471d80d21c727f6c02521cd3f9e0448ffe9f87022485a482f80da41f2416c06d1fe920ae02a90ba9053119484846eb80de1baa410c1d11fd909ee046827a903311848234817811e4212394c0e10e512056044905290230744861480983a2421a401c1d120dd200622f909280ff01a403f407b80d201ea03ec06900f9066e045819a848f01b412340a18112028213ec08d04f90676045819c8343022c0d043ed80de0fb204ec0890139105e047841687d701bc1f543ef80de0fba0cfc08b033d0936036824c849701b4125414980d605220a3c06b028d05160358144882b023c20a4419811e106204fc089013d028e04480a285030234140441b811e106a13fc08d04fd1ffe41088108f8f20843e347ed90421fb23d6c82d0f591bc640c86f08eab20643aa472b90321caa3f3c82920fd1ba641486e88f4b20a43d247e58fce1f923eac7e70fa91f263f387c88f831f9c3e047a38fce1e8a3fec8090ff91fd640487f48f4320243d047ef90121fba37cc82f0df11fde41787f68f0f1e1c40147df8f0e1f7a3e5c7870f951ee63c387b88f271e1c3c947dd8fba20023abc7dd0ead1f6e3ff87da8e971ffc3a546ed90561bb23c5c82b0f151d4e41587528d0f205c3434813902a1a1a406c8130d0d1be6406868680371be400d46f58dea006a378c6f100351bb6376801a8dd31ba400d474380d21d0a7d3c34703b20d927c9c069039e059402081b10e853dee0368fc29ebb039c0358fe68edb15747d34767839e1d9a39ac0951f2510ae04b842a815f024405740ad812202b2178c6a505e10bce35282f2885b025c2164431812e10c2129c07504a50a0e04a8282850b025414246cf812a3d72268c6a309a10536039814c82ab01cc0aa40ab812202aa054c0910151053e039814e8bb31a842ec44d78d46135a269c6a309a5133e35184ce89ab1a8c26a42ef8d4a0bba17ac6a505e90bb635282ec87ef1a7c36741a9812606a20d3c093034d0fd603b83f482ef01dc1fb40b582ee416a042c3a11ef5020604080b51de23c4c73a8f090116082c75280851b8e0a440d9827d0eda1f7438b809d007e012439a8d46810b3c4c7528e75010a351c1f98e050e0e05dc79050558e9207e23b2c76504f90fce0e7837d07e50216042817b1e41021602980d500e602123acc7591e41406632486d6a00705ac0fd4fb582ae1c1a3a1d05500f502d604080b51cd23b8477f808b03b20d1c10582810eda1f743a18f111d2a1d9c6fc81770ece1c1c6fc4767811603840d8819a816b3ed404080b51cce3b7469581d91d220dec1f98df50e0e1d760bb8f028e3b162420690a08e3716e401d470781da0546039815087e705940d89055204102d67da80810e361d7405a8cf91cba1c1c6ef81771cdd02d6105806d02ae023403981d9068e0fcc140876710561c743a38771200605dc05a8e9aa00707640368157011a379405ac37b01691d766908e651d1607641a3837b201a37cc0bb8ee88e3701cc85f875d19f2397438390191bbd1c1e1bd81d300da02340b290210e06) (ReplayFast.packedGroup 6 0x37b61058c9902b235f402a839fa102055c105828d073e09f41bb8769217640b405e80bb1d723dea171c20b00da37cc6f682e31c1332dc6748047016a334a171c2e3016a363c14881b30eb209a47144df3841601b413a80e7011632dc14881b320de09f2171d0971be60b8c023908085c7425c0e7808b1afa0a4413e8ef30ed6405c3a582e31f6d37ce1468759009a35f26f6c20b193209d465b4c9983661cde14887368ec339746f28e9084930f4c3248f74833339940cc8edc8303020413a81811dc239a477f8d311d2a0f9c124431381ce0c4a1f3c16502be37e405a8e3a8493073c04883e71c76079c05a82491bf109fe2c481fa849301040e7808b049201ec1bb870304fe02f481143e781ce022c189804304d63afa189c20b00da01ec3818fe50fce1ba478c901484ff01b403d870320461f9c0648f1c830309d404081811dba399c695808b04fe37d405a8e3503ae039c748831302be01b410290710086208438187050dda116c7f78fe50716051c85e83e70bb6437c785427f9cce1d8474841819e3e09d4040902f20c637b481780bb017a3c7c036808d010206040e7827f02ae3fb464c81851be60d2638187090e161f9c811874b0eea0ddc1a44df3a0ea10341358ed49933055c7048c988e3b1c7420683771be641d264cc157039e3262704c0bb017a3e4c81083771be7408c3814c99817e01b40468c990e063f943f3901508be176c7894c99817e41d470484031c160e761cc8f7c84ff073c105806d073a02d4839839d016a016c7f6907d193206bc052826b1fda38a413f83e500f641d402284031d9a41ec7674c9980b6073c036808d015e10d48228c991dae1b7c82c8ed899330bac64c4dd780720f421cec0bb1f2205940af839d1bad37b681881571e3e09d4040902f1bda33e48238ddf00b602d40c28e171cfa0744206858920ea1c24054874b20d137b6818902f02ae3c7c04081811be6016c02e8dec9be7055c6f980b5030a02a40d7826b04ff3fb47148ed507ca09fa83ec1cf041601b480350319e3e09d4040902f2062418e67c90471bbe02d470b815f1fda09ac72f50478416059481087032066411a818d02f1e3e02040c090310042016c02e90371bda05940af8dd6a063073c105806d206202d4831907382be41cc1358e28a0e70234146804321b1418e1358fed1c5202a40d783e500f641d4022840d1d9a3b54265905b8d9a14b2803c08d200d40c68188f9184d637b67f68f91036237b2821c69f0dad40c60b2815f2082375a817cde51cb93f762c284dd03f6410c0a34f1f8332399278ec4611e3e07ac78e4f1f88b6118c06982af1e3d3d763f38fdc9c5f1f9c847474d806a090a1d9c4b702210b8e24381fa830337940e7819900da023404082e3030202f405d80d50e9a055c0c2849f1aba16241d987e70e8a08440ff474d839e082c036808d07663e0c3f38fc920c21dd43a2824704fa0bdc1468d1706ea0bac1bb8c99057606bc33981fd1ac2161c81743b388c2118c8184181810206646f282e30302073c048820b00da02341d98f8320c209f41468f5c8767116c230845f08c6357c6aa8d6103d601dc1d9418180b6060485d42e39c5e055c17180d519a606c43a642e39c5e055c7458cd303620384171905a8acf159c2b2814720c60672837c1cf0ed6405c7f4874b1f6e06740fd845b0a6615942c08d5f03d615fa82cc4630ce63e0c3ee86569e2705dc7054e2f9c5e02ec06a8cd303621d340ac8f128e9b02ec05e81cf00da023424f837506ee07e43a2874d0fce19cc23090319ac240be36f8d5e893f0bdc183849f19d11d3605d80bd0e9a1d143ba902f204538be105903120b209f41468e2f20b7345c02e8df39be602a279ecf3d06e938be0298e2ea0b3082c3b4902d048e0bdc3998cd302b240ec6745047851e09f2818c73319a606c407082e31eb9408e1058fe52003091c75cc2f706e9379675c8199010240c48238de51d3602d470e81d720020a348115001841601b4046827d1de6405c33990011f6d414e022840900fd413e02d80a8a08f055c0ad8e1d1d364106183903b83ce054a818ceb91d363fb4811c26b1d0940360cd904105014016231900188c23acc36f8eb09fff08541214ff5a05201fa704d02100f601147044fed851a1d927c8c20b1f220a346f680e120420104185c7030e0a40cc7e8830b05013e46105876504fa37b43b4902920413d761358d169e83015c85d4f3d855e1b82789c39d19d13c3e0ab87329e130e341f64efd83ce3bde076814c9d733ae46834ef3a04609f2171c20b051a406c171827c9d7309d474d4e8b80a60354717d0391be740c40564db18f5e12422d1c6430dad0b8e1058769205a091c35887550e564184036808d05c5127e7bd8fdb1eb90ece15780d285c7013437a822f046604442d182e30766170424f8fcc9a4317541e948038f92204a343c7cd0a6d136607381cf0e261c547fc874b028a07e417b821186ee0dd20ccce8b0102066469082111b620a440d9803f013a1c4c77490290ec201ec6f9815f016a38ba108c2111dd10d260ff848705750bfe814807a8493073c0d880410e8508461af87611be602d47178803030a3bf4108828d04d63ae2108c15f039e0924108870304ff103483a421181ce3fbc819880904fe09f435984d90692084417f821d0d0d200e0af805b1006))) (q (q (ReplayFast.packedGroup 6 0x37fe752815f1c9137e6105834705021dac3c183669bdb09c46f64df5a02a176c0bb4df388c23ac26f6cdff02ca3a6a6e5c4631cad37262ad8dc78d461b5a39bc4611ca9159604085650e6d363e2ae86d68e6f09c469d45658102065c0ab8d8f0aca099406c826f1e1e425c6e087371d8936e61d283a30d3936ae0468fe09b4b02341a390349b1f03644154d6184e23c0a6afcfd5217934ae1388e9a99f30d941e74ca39ef6319e17b81508e8309cc69d46638cc61b8223fc56303f5065e0cb8d2b1e050b1e10290711faa091a0cdc2d505d9065e6988081033611fc0cb8e6f05420dfc1318e5f20e20b1c38181cd20450b1e150808d00da41c438187e7204611840f58e7e832f0b1c0ed81cf0416023403687411b4a3ac401f807b0e063f9481990150502176c0cb86e90dbe0e2c75985e309023aaa3a0c2c701ae02440ed81cf01660734150873d1d6201cc403830b08ee3acc75585e308061bac80a42c7858e1d0262ec4610fcd1d0610587410acf0d1414042c780da02346af87030fce1c243a58fe51ef60bdc1388e9b058e33e46ff42c78542024406b845b100e016c05481af03f20ddc163837503d6159a403c07303ce034a2b3c05b100e070405681af0c8e1b5c6338c5d194607ec07385669abf41c413882671d8911fe23f808104e239ba3b2c03f081210f424fc07d20a2027a23fcde51a62066c105808d00da127c3a08281068e371c01f807b0e061c1438487e70e221d2c75281b3013e11fc0fd4741811a01b43b49017205240b47db807b20ea405422d8045007e0f7c2ed8dc91eca372a24fc0811a62066c3a08f210e821d9424f4d478c8618ea3b2c2930ec933e610580e1036237ca3a0c20b011a01b41a38dab050206bc3b49017203a40a48168fb720e201ec83a901508b601141ef85db1d9a3d94767449f84c63b220cdcd310102066c24f8740996f199c37046ef86fe0dd224fc273093e33a465b8d3a893f34ec1bf82a1011a341c67c849f06ea07ac6af84610ddd33e60da8d06996f079c150837f060e0dd23aac65d0c711cf60e781d71c3908be105808d00da402c8169000833734c4105808d00da020411780d901ae33e46a38d07196e37941a381b30e7a4034140819b03f6001480b870f1f6e11fc04f422f810208bc3a0ccf90acb09bc737422f9a62082c0408565045e1d046a3829720f11d0639b826504de3b12117c099041606bc0d990971a0e3a9402a834705021da47fc87550e823874859817504ca04bc74282e100920a5411745659a62082c046806d0102363c6f28db91a8e32dc683834720ca024439e828119d207ec3b5901700e616047f48fb7033e116c29985651abe07a47bf80d31aaa0a8c2368d609b7302046fa8d31010236e4029820b1ff641940708df904de37b46ff4df984de39026fac26f1b8136e61378f209b1f34c46c78db9196d363e10583f91b8e425c1a3805505021da47fc87411b1e37b60ba90ba9bcb07640e78ea49b7306bc81c80a91a0e016c0d88cd29b6b07ac1ba4dab83361c0c03d8005000e3fea0cdc347218e40cc0cd80150501367632386d69abb1b34298419b868e07640cd4d319dd234ae13880809a2f07ac1854c99826204e407882ec8ec316242484181871a0faa040c18101023c423acc0ed02a91d1e01b8f7c8e7707ec04f87338e221d1a040c18101023c0a38ec36507a5194601f81b30e85120623b90de86170abc7bb42e388ee05da0ccc5ad0c75028e395871281030604737819904160204148827d20c21c5c046806d1bca073c0d98f83014612047794081830239bc0c08dc11bca06640c0808105c634ec185815702ca057c6ff8e4107e7079c1a4c0ed029d0c2e0e7830b069239040f380ed07e602f438e8f3302f2053a1f9c20b00da03b402d808d200e02a405681af086a411479a83e71e6605e482e43e7881a162483a83e5a05607ea1a4c30b00b63fb40e78ec507ca02f405d871d1e660d2403d9075008a100c7928ef11e550d26046806d06910f96185805b039e0234036907d015202b40d7843507ca411403d90751e6a01142018f251e560f8e1cc831388ee3df2185c3f31bfd0b8e06a805305c6055c85d42e385c63a2c00280d51bca06640c080810e66060c18581cf1e660a3c105808d00da09f4779901b0ed2405c7fc8fb7028e194426e8f370dbe3cd2171c1811d160c2c0c081991bca0a3c171430b81aa1ccc0ba8e4085c701b404681cf041609f480b8fb708b61da47fc80e7028e1bc41f1838b1efa3caa0c0c08103020b8c7708e691dfe36e40458e95039e1cec69883e7007e0c2c6fc80b5062638ea185c3e706151cee6dc8e691d2a06cc39b82691d7d1cde14a8758861706dc070803f04160c2c03d42e3830202040cc876105c6399c6ce820b052209f43b490290e6e377c05a8e1704ea33e401f815f00f51cde0dc80470e6d0b8e1718c991b6a1cec0b2815f1bea02d471a473b807e06cc0e7873a9933082c68b803f1931345e1f98d7d016a363c0af8fed04d636aa171c2e304ea34aa1cfc43d013d0b8e0e7820b05c637b401e80051a2e0e7c7044d179bda00f40ab820b02b205847148cb719a6357414881b30eb2012c13e8d171a9a418417584cb0e2e04d40518037086a0f3a714c005007a082c0e7839f873e06cc6f9c345201937b60ab820b193232dc6f690411b1d) (ReplayFast.packedGroup 6 0x1484748467981fe0bd2328c2b10ce917b668d8ee507fe3b9a269cedb1dd2187477744b18a460fda018c3ad09a5009e01884b110da0d7442e88b3204622bc06280c30182009c049848d1bea22a22e5cd5f00fd12c64458e5e8063222c80f88690062408c258834f10ea3db442d8091005e007c049851f0a4a04c44388845020e05046e74249812e0244019801f0492114226cc107208112c643388828063219c018888282871aec380408781fe12ea018c031069e21d2018c88b10d240d426c856100621ad437083f70b9614a2040c0970126154c2a340318ac2222c828869f203e031406180c1004e025c0488033005e007c04a80310126055c0e181c71bea0e2408f81210aa60b7c25886b50dc21a741fb86790bda060c86f866f079e186c04084670286194427280871b7d194621c84371b15050e46d856311ad021e043806b0286139469c8625807e3faa26cd035035e222c4348377203e031406180c1004e0244019801f01261ad41fb838520b215fc6e28e730dc2172c2948157038637d40c183cf0c4a050c74f84d90ca23544676c04b073d18967108ced039e19422e5c69f012e02440178031012615740e486d70986132c095867708a20b7c34e86250b96192a82cc0910126154c0e35051818600c43078252a09b025c048864908a940d61a7904c90d30d3c4344867869e219a3aac63f0ea93ad64098ddb8f8212e243bc55f08a9219e434886710e221dc8264dd19bc2376c0d98d7490f3153475a48778d5a408c43c850b0d8e20743de903490cf21a4445901f20a241646e8887701262114433885b032a384c0a0887490cf024404981c90256219a82cd0510122024c1a8885b02420722828c55d209b0d4442d488b911641341978867869a219a81ac0910126071c0e1855301fe40d443b504d90da222e1a7832f06b2222a823c4690cb21f747c14eb5812e024c2b985469c47388c17d8eb4a06b127425d4dd1812e024c2a790349b9f373c6b381b31ba13e8e3598fa2a083126c27d84ba91070d3c441475f812200bc00f80930ebe070a81ac4a70a9140ce36a81c6a06317b434e502f8fde17023aac097012a1d52413c59d0b85087635683010d8e087441350238122024c2ac81c6a03f00bc06081548df71bec1f5501b80be02b2806c67f0d0613aa110c21f04421a72803c08d1f0540160738f10a003023c23387e69ff70cc47fbc12305e93fb60f181a69fc3155c22186d69fab10247934fa788f205da7c9c21305052a561aa8a949f2316747ad4f779eb21b122e3c59d0b8d3d0e21c84371af12a065cd835515013cee40f86209a4b19d437e8822954f2a9c1a98b0e8f071e0c1f54cbd80d6023c30e8cbd1ab6349466c804705220e4c10580df21153cde31e864308553cd601f8439013d3c8629a84149e3f018409a4f1d85fe1c4a78dd05101390ece02783b29e33025415380d29e2f037c0738d689e2b03ec0d64f138dda1c12788c06b1fed1c8e15a8723209509f6103828d04f93c3e33982ba9e17078407a81549d7f11c475f4f0383c60a9c1ba4eff81ae02b24c9ceff06960d441a789929dff3bfc4de835513213bfe1ab835d14653bce2cd85c29de3126c27a84ba9dc3166c80f4edd8ab2164276cc5590b2d0ce619c8ed7823e0bba76ac11f066a0bba767c5550dad3b362aa84ce827303bc0d34133827200840994ec9894e133a762c63f0dad3afe1d090de9d7317041eac7ed0ff50f361e6802507a93ac622283d49d4b017c222839b079d3a5634c85d89d23153c25384d09d171b0430c4e858f7a1fac2e08683097139fe35086d69cfb129c26a4e7586620bd2737c23d05e939a61e385d89ccf1a9436b4e658b5a18d23f1c7e30d8d397e16183889caf20743634e558d424062724c5b10b5e00ea71dc4a70a8538d609582f29c5304842684e1786760e22458c1850389207e40f87fa90f722c41a7887a9c1341343e8881f0d8d188e2ce86228a77127429d4dff80da1e748048fc92016004485e4df9811e11a43f34df58abe3e5c0698df38122071a6f6c05f01550dae1a3836a9bcb10bc219839b1edd377e38887969b970fb46b0d0ab00fd34c60dc809c9a5716cc31a4ca38ab2072a633c04507fe0fb43c1d0ab00f91dae3b58f1b08163c523b5c3ff080a3c5a39ec54d0aae06a401080aa8e6f014c0554733812615dc2b980d3005206a238dc09d0e6607ea2b2c0fb034d0de60ee82fb028906663208198832f069c0d580fd0a8502060408d611a62065c2b283791cba39bc0b28ddf02be385c05a8e7503a6055c076905d1cfe01b404687828bfb079c0a743798102065c69883790ac916ee021807e8acf16ec38d437986f2159c0f38d2b02be09c4720456786f237b4105806d011a17f439b80b51e6a3a6c0ea84611f0641842b3473785421cf4633815f1c821cdc3b54c67854237cc63345fd9bda055c82f837905421cf42fe8ca302be1dac7204ca38542319e74d876b86fe08ba2fed00502be1b7c6e543799bda01b404681571bca0de42fe80ed03d21dac7a1878388c23e0c7e48ca28ed7055c6338f3a8bfb37b41bc80cf1bca082c0368dff068e36941408769205a1dac0af845f1bea39322fbc5f70bfa1a723b5c20b068e0a043b587831c3a039c17d8ffb06ae3e9a1bcc157069237fc6f28df906f2082c1a382810ed61e0c70e82fb06d5)) (q (ReplayFast.packedGroup 6 0x211c2a88ca103ee21fc446c6590dad21fe06580c70afe15444054847805a007446e861307a120fe32b840d02e612240fb80cb018e01dc2978ca11c62430c2bf884911423e9241bc15f1d4d202e35086d70c92191446e47e58ba21b5a3c3c07700e6386c0ad8de28cb3191c481890511fe16746e786c88caf07dc32b851509fa23b232bc48f091205cc03880771ab2202c03a8d1f00e6339c24181f70196031c033802d1aae1f940ab818519a2341406f81d1106e149c2bf8533094e153c26a8ff320163edc39282f905f61e9c3c38d450dbe356c32b86590c3616841228fad09461bc420a80471aaa32d4222842c906f01c403b807319ce074406f8f10901701c403b8c3f011e022c41b883f1aaa33dc323854111911f9603b817300e2355c0f7c1f70a5d05ce24781f708020fec46289050d9220743de817311ca3e344754173880610040388173111a34f20b9c48f118a05cc19d8335108e0d4c44b417383ee123c462890508021b2441287390912237441f83fb0806120c03a8071217e07bc0b98d231a9e0f1c30c826b0bb63464102882f03a234220b9c1f7107e241436488250e7205cc0f7c07500e601c466f8ce502e20f1c0f7861904d6176c4698cdc82e707dc48286c9104a1f942ad86a30e7220fc03a8071101605cc0e8887f1a3a4064664c61904d6176c68988d3840a20ba43fc07111a621fc138826b19920a646624d4983ee149a469c185099614c2462c3fb080610040fb80cb018e01c44628d4f1a6e3544469857f03ee129c2a784d519570614297460b819600b430548d380e20fec20184010a4e353a468c393082923360eb90049193031c0148f6103512316016801d118a184c1e948c59176100406580c70d46231471888c70afd0cae03a80711a4601cc67586bd0db21aec36e8d6506563522463c54f0dad231645d84c71b8d230645e8cc3194e06cc66048bd917a32b40db8cf0917b06e40d88caa8b9308ac2e4488d87f6100c35180711a6e131c44686d7117700b400e86470ba20f42446c40307f601c469b84cb00e6338c66584f3091e07dc48286c9104a1f947ef90bf101705642c540a3813e028c088460b8c8e18fc21641f780e207dc366880b111a148c45d840307f634dc265889b217e182c42948bb8a461b348458fda911b01dc038802d003a223469c908521652236038802d003a100c1fd8e2490bf42cc69c48479176123c45e480b83ee1b2c366885f108e232429188c5118e23443f8880b119200b400e860f0c2e185446983d3091a2334460485f90be421c4464dcb8032001c6e549038c8e190c48148d180e601c43e08ef101fe0622467c59b0b81233646680cb018e01d403888cf1de6089413b82b10cea193432788d10dc23e3c2bf4fdf80e201cc0c44fdb8c2e42fc4234e25a10a34da667c5511ccd228642790bf0912191c424489d80ee227420184091c0d227603b807119a20fec667489b80e601c47ed488d911a0d34453485f83ee2284366869f0196031c03988c9113a231c0a08615119a39142bf84a70a9e1b5c42f889b1182123430b88d291372234039889b1c4a08ac437485f8dae217c0958fde90bf2324039885f03ea38627efc0c900e600b400e802b09aa0f4432188a710de0a1446882791c6504ee09e813b1fbd42ce20184091e45377e381879507d522de6ef809e914700b400e85d107a5228645081f686570bec45141f7a16642d445b8e311eda0cf419581f69c6301dc0388d6308063d220fbc07300e2183c30b90bf1c62430c6758d0903ee050417d8d490dbe359447450c380ee01cc2018e4f02be3ab285fc84f091e215a45bd0b3216a01cc4238f6d067a0cac45b889d1c3e050446350b99f7a41c285ad0ab21670d047b650878d720c8c8434c67871a319a746c07700ea01c4200840d1a3d359603b80711aca178c6ab4e3180ea01cc0388d231c62057c74650aba15642cc4738517118d42ce2808505119142ae427884709fa212a850c78b0779425e69e816119c53f6e6f08fdb199601cc038909582b2338a7edc0731bc201c46804de19bc2057c0b28dd29bc337840ad8e18829309347ed8148a1271904216509182be3a7a450c1570a51226e00e802b0c92090a0fbc8a103ee226a45bc8c9108e07dc45b508f8aa61b5a845c07700e601c471f8d3902be3a62429c853108e0f844254e959d2a0bb2843c07500e60b5418c50858c2a0f4a7d6c6af10063eb2840c7090f36100c1f5800900f91bae37590bc84471a5c34d8222a0ff03ec07881c4a0fb0784831c17d029d0e7e0ed81b70a6a0e7c8649062a0f70e341fe83ea93f327c427f89f8a0f3081485e507389223fd67fa87b2a0df11e486f5069888a41961cd842aa0c703840db819ca0b31af437150518a7e06b281ac5350341407e1d4869c9d7315047b34e218bc6023c570c20b105d27a60e38ca3135b03bc0d6497588ea18b41d4842c8fa71ff43e9493b86de0c941c24913927625d4489810b13d125d6082810d12e924ee49d89ad020e2b826e7c81d0fd617026dfc6611b171aec3704d5f89a2135c46dc4a907a1235e35c832b07ed22ce1dc88af8b3a1702454c5590b25222e1908faa91071af41b786e490eb0edc2e0487187723a12436c6d5038e0714434c05b0159219e212845690bb167475c861e90b70b6408d82f2908b193c2d0861e8e03) (ReplayFast.packedGroup 6 0xbac68a8051040a04ea455c88f069a22aa2efc07700ea16642ef860311d1227e03880771a0a01cc67381d1113e3514038807700e6339c06380290dbe20e46ad8463035a40940738cf6913f01c403b80751a3e01cc67380c9018e00a4015835f113e416445581ad19ee42641a3845d1a523554446c631050920de241807100ee0cac2b98d588907102419580e9111a01dc016801d11ca163424181850a4242cc1e988a31cfd120e0748077005a007424188472165120e074832b111a2394481858d090613cc41b86a30a3e212c36b88590d56100c361881d10361fac3e1900d0b8230ac428483780ee01cc014801d026a04c435282eb035e1b5c45184031c963b2c0e888369857192432288490916215a481c077005a007447b88eb1203100c74c48f788063a9a472c02d003a239475488f7108f132c1e98847079d23de0c28e9e91d7132c1e983cf030a211e324884691cb120c03b8073005200742018f471e5e3944265818503a204d409882eb035e20dc76948e1805a00741e98e55079d20de1f29070890700b4014801d02ae120c26583d3079e04c42f2c6a1090b19247b0448380ee01cc201883686570cac0fb80e90906121420180710bca224e1fd8d368bcb0cac0fb8cab01d10cae24284030bca121444681f711fa03a4039807111ca358c6758893098a238447a88e709c613a419586c3118b1a8c03b8075103a1fac46286030d3a198433282c911f623dc407848b0b3a23641e388f291c30f84473489380e223aa2f2c485111a07dc47e807111c2143c44985e511d70fec6a745e5911a07dc47e88e10a1e0eb42f24893911a07dc47e88e10a1e12141ff88e10bcb17943644485911a07dc47e807700e2121444988e10a1e35242f0c5e11aad224e47580e9090a2234449884f00ee01cc2048837906e392a475c0e911d607dc03b8071195634e2475c07700e223ac4728d5691d7121403b88e50bc310247a24485911a20ec074807700e601c424284cb0bc223946ab8f2d1e92393c13583951d5a430c0e888212136118c79f86df1e9512160fb88fd107601dc0398071005a007447083d30a1e149c6ab8f2d1c9e09ac1ca861311f612144108eac91cb22340fb88fd01d2146c427889382420494430835b1125178603b80751d1a3be21cac40d1da103a6446802d003a22741ca80e90b8b23641e8848b0bc103a61ca80e900ee01c466880731baa22342e2884f02be378a2e2c88d01d201dc0388cd11bfa103470686cd072a23f441d8409113a01d46f8806702ae23941e388e70b8a23ca472c07700e233442068e0d0d9a149a2f0c61311f50e56074807700e233442068e0d0812227462b8e0f00e637542c68de302be0e5c1ca807100ee33440398dd51c1a378c0af8dfd0d9a01d46f888590bc214b22f2c81d0f7a12fa2f0c83100ce0f1c42588510b8b1aac361881d10361fac3e1900d09d6171425184a5008608147899070872f01dc0388cd1081a383444e802d003a0f3c1e885211092122c309885681d3100c07443958a42225a074c07119ae23940388075198e01cc65f8ccb0196330c0e8890319aa227422f83fb0d9a03a41f084e309d20e541068089011e022c6538cd319821504834439580e2335466586cd00ea331c102820f01d633143f4881b0baa17143618900841b074441740eb841e083437c40e980e201d46638073197e019c41c88ed072a0e5c17d900b204a402400b80e901d60fbc2f285e118550e5e03888eb19b10e562f1900b20120fbc00b8397072a409417e82f918571b0c482c6f91035240e0b084df109523fe2008cd491cb01c4661807119ae01cc615818b11ca16342908897113923ae36f8ccc91cb13cc0398071197e074403a8cc719ae30ac44680cb018e01dc03381f71076239c2bf88fd0a4e0f8427184e907ba129c2a788f509aa1aec361881d0fd6231434e860305921b7c4078ccd041e0bec7e348c5875a16642e685c111e522362c0817290ff1e6c80482172016003c0a348478052007409a8131107f1a947b047a38f462092405c5410359196604590128caf0cd409b42ff9c7a057c74b41ef805a0074690417383ee01dc038817305fe34e420690b31e5a07bc6fe84838996149a0f7c2ff00e201cc07f818902e601c403b82ff1a7210340f78f2c85ff05cc03b807305fe223472842ff83ee123c24481730cae21fc41f88470a4e055c204840d0906032c0638077118a22747078de3098e15fc29986591016005c00280e71bba1504705841505fe1ea2405c0771bc6202c838826b1bd5202e29981d100ea01dc6f880670e063fbc8638379033a380c6ee86df0a8238446fc8e0a8cb31a8c03b81af11ca35ec0d98ddd0a82202c1e3865908a9239605c801d0156237622686d6918b07dc247848902e6195c43f883f108e149c25981570812031c05c80770052007402080df111a3abc7a384c1098e028c6e688c5035e06c40558e7b088a150c0d448c580ea01dc77d804102221cb43849020814706e4051488d8cae07dc247848902e621fc42385270d46102420680cb018e15fc253854f09aa202c1e3888c901700b400e880b07a122864508e5b036e368a450c1b90362366a423c409081a032c0638077194238c47a2857f108e3a442a8889791461b5a43fc0cb018e195c206883f030a38c42bf848f091205cc03b84091e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8422682851aaa32d4694845d008e0e42107c07100ee03a40398ce7041e0564682420f841e01c403b801b1a72416c2aa851f00e201dc61f86d705fa212424588571176182c6a584371aa90bf642c86ab00ee01c4064802b0c92190c428884310aa0a142ce8d2905263d6a107c4f300e201dc00d80e90196031c05c802d005200742908525041e16342a685570ab235640d483cf085602ac67b8d4b1aaa32d4027839e841f03a403880770036341461f80b9003a164c36b85611146352c10781af037202a465a420f81d2013c038807700e6339c0e8801b0b02037c03a8d1f00ce07ec3a4872b1ff20444408849b075e0be417e84eb0f8a1f244078825041e1b2442086f08683155c6ce41f383721cea051c0470145061634b84d4803701c403b80e91a7206141a0807100ee03a469c807319ce07cc6ab8d050f42161c41d846109c2139c0e880df00ea347c07f852711fa103c1d6804f0d86206c075801b11f6122c46c855b09aa1a5c3d186190bb620ba3d1c64904d6176200dc83b00ce19c400d861311e5006e1db83b1092a1ee400d47a180ee01c40398ce703e6355c07480ff0196031c6ac81f702e615fc29388fd094e153c35584d5075a103e36187a3081d07ce26e84fd0a0607dc47e418580e201dc0398ce72156355c29781f71a0a05642c3884e81d31e840f9807700e2227c0f980e8827701dc0388d0307f63412074c89d0276061407490d091570fec69648a584e233fa074c7a103e601dc03880e9113f224c69c40e9827603a42b081f30b2600a400e85550ab222740c28130913301cc03883fb19c9225e0af83e587ca01ea3d0c4090f41224614d80a08f43100c0f9813b01d201dc7918e070f4201dc79186cd1c0e06142b0852d0992164a3d0c6cd1955195e272884a872f0bdc41641f3803a00b40f983d10ba204ec1e7832b898e0e520f9c32b02760e5c26581f2872f03a41cb846b00e601c42018cbf09ca195c2c38cc28caf01c43d08656908f1bdc24a47a18112023c653844519a5195e0388073197e077c03387250fbe15c21cbc32b027603a403b8657072e161c6f1439780ee01c466886cd00e637540ef846100ea37c4033802d003a0e5c3d0900b0e4a40b43dc884707a210d424a86710c32176c13590bd040a37aa423c5d51bd620846f1439780ee01c4668846100e63754016801d1bc6057c42383d1072e175441d88211bd5211e03b80731baa01c4668815f03be158403384350aa2211c6bd84451c16150c80084a70e0607bc8388dea908f01dc0398dd500e233440af81df08c2019c044803f1f8641144234863840a091a423c2711bed1e8606580770112023c6bd90691c15195e195813b005a0074475432b827601dc038832b0996332c2018dfc86570cac470439589061b5a195c483027603a403b802d003a1b5426383cf0aae154422088c90656100c7958e6d0a6a23c42c38e98865701c436a802d003a131c1e784830aa2232422085571a7633cc29a88f10b0e340209dc39501d2158403b802d005200743d088470b2a0cac09d840d1d5a102486185871e8a213c26683cf0abe195a195c5610b2a1004201832a872b03a42b0839510c622442c7832a91231004431c07700e215840398d5719ce160c26e858f11cd0e563d08403081a01dc2b080731c9e118413583950b1e3ab42c3883b1041211e03b884708061034706484780ee01c447f8cd08f4301dc3d08403081a3cb2195c07300e23424675858709ca239a09dc07700e601c46828d570b12339c26e88e681d3218c20180e9065604ec431840d00ee10244238f4490c704ec19580e900ee01c44318d57080e211c6a5484d909a3f0a431c07108020fec6a78847908e165a426c843027e21ca423c02d003a133441bc557079d1e8603b80711a72100469e47718ea61dc237ac29b1f810f7e102829b1f8602841ef87130cef40b485e462b85220a6c68745df8cca1b8a241c02d003a1a8c35083d287230a447e1413b890603a4038802d003a04ec1c88d3f07f606144238d50872303a41958483027601c42c683fb072206142908c39112e34da1c8c071005a00742ef8391108e34da2efc07500e200b400e88471a390e4637a83910006117c05c807300e200742ef8ce51a061b340e8862b1a4e19dc66486490ba602b46898049196519de03886768deb01cc03883910bbe339468181d10d9a117c03880670c56349c04687e70e1e1bd43d08cc90cef19dc3058d531c4235323d0c0cb017201c4016801d0c92174c056842d1a2632cc6a682950872028237ac63f0c823322315c0c900e200ac142863f0c8218ac664808f1a99177e26588a28723399c014801d1b8e04d20f9c6cd030a14b209dc13b106e120c03880771a721b341958d0501d20614279852d0996352c0f9839111320d3445a43918d561b0c40d87c309d61284448834d115907ce03880771ab2031c0398ce703a201d468f8d39019202e4033812b05d61ccc68a8cf700a2081404580e703e61aac361882310361fd43e184eb0946128437886f5109a402c7e4814108c6093480685e683e72164431814103e6229418e88be8277120c03880771a721b344768837090601c403b8d391ab203a40c280751a3e01cc67384f300ce227c17e82f905f61b0c6a2881d10461e84207883910961b7c36e8d5b08c6177c40783911156) (ReplayFast.packedGroup 6 0x8144408843017221ca081c02b00360df406440b987c20f64355882f217a1b0c3ad881b104a1bb43e1873901ca05c40ea84ec809b16040398071005a00742908cdb07a60f3c0f785bf086a3374026827119c10136038807300ea337c102804d02ae117c05c8fe50636040a05cc07100e601d466f8205009a02e400e870f0e8a1d443d782fd0466125465482b3015206bc100410380ce3f9485e85db07c21f9441c86e9066a040c3d140c988062262015c01b080600aa063c55b09a900ae074802b018e056409d40c7818e083c00d8173019214ba0b9c0c7041e182c0b986cd10b105ce2c080c7106200ac10784f3003603a407f807700ea01c4360884b10a614b4274855509aa1b0c34986971046180c37e864d0cc2215c33a83fb02e6340a0fbc6490d4207ce2ab86d6834f127425c40c98cae07da015c0c7003603a4016801d0056056406483d11092214c245860510ad0326074802b02b20ebc0e8843501d603220b9c15902e504f60dd81fa81d7011c0f940c9841e182c36680c701920f1c29640c981d200ac0ac80c7041e182c3668859075e213c418801b08be100c279802d003a0f4c39983e109d2138c361881b04d603241c881d1090601d403888d311ba32ba064c07500e23434075820c8057031c107860b21a200ac00d8391090600b400e87a100e2100c656844d06f900ae00d845f0806031c10780e90c160324038802b0132011c0d390d11a0e10e409e8f750c860a141388cff04d60caa09ec07100ea33f4033802d003a0f4442485d519f604f4452432b80e2019c315884c834f032c107860b018e0cac0d3431b87b642f2065c0cb005a0074221909307a104f6102889107be1c4c09e831a834f120c451802d0132069c00e8787079d069e451802d003a0f3c7ba8d5c818f069c10780c70a42228c1bec391072905ce0e880df00ce0f741be81fe818f006c07484e7018e117c0ab80df00e21104683808f0f9205cc0ef84e51e211f2610781a70c16006c3668527098213cc47388fd07c213a427186c311ea1aec4624441803603a41d7883b02ae037c03381d107ba07fc1ab81fa818f069c107802d003a031c1e783d10a42006c22088d911aa13940b944418912122c47388fb07c2181447a40c78f92069c222820f09ce006c038802d003a031c0448cad075e20ec29083d310720f84304883c818f069c2228441086a139c305801b01d203fc06380710052214467f8cad08be20cc0ef81d71a1633c42a081cb035120ce023807100ce3f0c14d883290a3069c222843509ce055c07480df0036031c038806700520744428845f075e20441ee84e503f632ec0d788bd10ab15040d4485183a2055c0748047075e07ca419c26b19f520460e88f10834f006c273860b027607440ab80e901be019c0d383af03fe0f7419d8832834f01c427387c9003622ac09d837b06ee07440ab80e9018e00a41fd83af1a8620440fd81af0362069c67a4841a0964184803481183a2037c03880670e920f747fc808d011620446938cf5106f0bdc78143dd8e921d147fc87e707ba051a3f2c8df07c2238a3d1c88f07c22252107c01b080603a43d1801b02ba137c07f807300e2083a3d1c7a300e203a407f80730316342400d83fb075e353c42783910b2d1f26138860a8f4701c407481591a11182e07480ff1136182a3d0c7e507a11e1e22086d68e671484425460b89ce01c400d845f01d201cc67180df01fe032406380b900ce0624680883103a20ebc427860b1ff2051c2728d3f0e421d2c0fd81af03621ccc679460b80e201cc67181d100ce402a273c40300351386016801d0896139a207c1df09ca051a1f2c6150a4d087614d809c803701dc10e8e99003609c4749439f89660f3a00dc0e900ee087400d80c700520f940d7839f034e22821cfc0e9003608741f281af073d0f9603b80731c36037c07f878700ea3a2481087031fde0de475187050ea63f440208111096601d403b8e89005a0074015840911ee07bc1e98e830b7e0814119828d0e6a3a3a10ec0e90036010403b807500e60594270840f07ca02cc0e881d31c7e38b471c8409081a0ebc8108e4b1c9e1c0c38287090e1a1b347f28fd10ea61d2c3dc82010c1612cc088801501c6091c10e88fd0a422162305c07300ee01d4716802d003a07bc1e783d31c4e10d42df8205092a0acc11943e5803603a40b28041075e0f92207c4e1003603a4020807700e60ebc138840f1c7d0ebe2c083ae89d707443a144e1805206bc06380e9003610240d384e089cf131c1e744e1836206bc0b28077017201d40398067003a22847318e151cee02ac0e884451cf2023c22e8fbd204113761d78860881f074444b401b80ee01c4074801b1a0a13742c0807100ee01cc67381d101be05640a38ff90e92103a26ec07100ee01cc67380e9003634140e880df02b2051c7fc8749075e103e0fd81af03720e7c65a43af8b0e05ca1cfc0b9003a02a217ec1b9013d083e0c5884a803703a4038807700e6339c69c801b041e355c26e84071ab2352c1c8807500ee01c40398ce7187e03fc06480c70172007401586d704e2228c2e88d2f1abe190c7f0844d05fa0a146aa8cb503ba075c6948d4519ee0a4436f873310fa06bc65e4391805a00742aa883685fb01c403b8c3f01fe0324033801d00561b5c13888a30ba234bc6af84350c86)) (q (ReplayFast.packedGroup 6 0x235a288cb930a0e254a27bc97909ee144427d8be0883b3dd46f2841d1ef1339649a851b159d25c6287851b12e1338667084f90a26247a670ca7d0a0e2472603cb7d0a062e4a0c5cf0b031525e660389790a0a2f4a27bc96909ee25f2587cb0f12b605045d24cd98b3a21d20b7c3ff02dd335e78581c499a70a6c0814cd18ce6211a666c43720e533261cc83f48c3f167430f4cc7865e397a662c1411c8520e665982ec8f8f193c41c47c5a07e12522e3c5c7034d021e24d86b302821f1c27681930f8a07143de808699870ccc1c24cc1867a0e2265fc3bb07722ee2147c64f051d24862ae84d08b6b248428d8a6683df16d40f74cbd8f7612ea65dc3c109a932d632686e093d313fc4f44cb3846a08ec01d4caf8ac2104429b4cad8676397a655d03f092120163d2870e852708ec179428f851e20143f587f9104e0a4c5e847ed8fda2f42654c6c31eb2209a33ac7eb0f7a209c33a84ba8f8f1acc3e34c2b86aa249a3e3c1410f8d2f6635982cb10251f1e3e385388b8f21442e346878d0e1fa25cac831172a15fa429c0a701711f463e888528e9b01843a64a9b86b22a6a33ac0ff044a0bca1eac25906310a6611282ec851f167433a828f05320f545e8c59d0c412e567cf847b10612e2e2bd841f0a8d1f1e3e384ec95cf11cc2bf4acb86aa2a123e9c7d30c3d21f60a08779060120ee43e883a952f0d5454b4ac986aa248a563cdb921bd228e1dd88a2958707140e3805b026924ae4958bc50a02257a49bc93717ae13ec4b14a8b974a0d5454349e98d5638224dec64d0ac2222a4d4c0d1055215fc37349a786623b5a4cbc473085d25ee20883ad089d24de27b851112f524ae27e851712e1235624688d4920b12342448b8a920712342448bd085670acc33a48ff876a3e3247ec33b032123ee19d83848dff1ab437f81a691ef008c01c83ce91eb142c287851312c523ce79d86c491e32e5428a8b7c903f178c417453b91e6207c29d88f080eb23cc40f88e312f201d460348f391ee23d447948f7980630342818bc891eb13e42878bd691e72fbc27b8c1691e3301c27e8bd291db12342478acc91d711cc23a888a91d31684327862091cf239c49c850715cd098e1c28263070d239e28c84ff126d239649585011515238e28c84ff0a2a2582470c8e10a0e146c5eb48e192c6140c4bd41c9812602440e448df8d5a1aac58448c58aba231426748dd81a215fa46cc1111fa607ea46ac48914dd1f461ac835314a51f1e3e387d090fb0d4c43e48c981ae02a2462c4d5024214ba45fc1bf09a922f61ac8a56917714545ec48b59eb21b0a456c359132d080635f82009157019403084d4914b3ddc45748a3913622ba44fc49b113b0ee4459889b9bb61fc222cc55f08b112e61dd84b890cf219c361485790ae2b2244cc3bb1d0921ce43987f0912f0f8428186c710461fd42f3489585961ac437c48918d7e0c62447c2c30cf9222e35a86e0911313e44cd4881874e407a43ec35914b121ce3e084be90d70eec7c54867903a1f3c7a748658d6e180a430c35113511f8e3f1858a8f9321843e447ed8ff61fb4457486186a60d345984859806e009409a485786962aea429cab706962b1a015c5a10d5200aa428c7c10fe1211635d860288831aa42208844909f078407a81a8909b20743624817903a1b22286c50d102d14ee27f8515178912e624e853b1f3a12e2425ce851039212603283d290873f5469e47e18f9a1f8241ec3d9031d20ee8248aca90730f842f345c39efa180a1eac3d50b852056284850b13b91f9640a87e490672afc1a889ae90631ad4372481f8a12142c27a8be0902f142427a8960902b0d4c1ad834d13791f963f28357069626923f2c9a706a22aaa3e4cac306962ab23d1c55913d11e860ea8fdc8f0f07646d5475183b236921bec6ab06f90c2e048830a8e7b012444842498aae092239bc1db20691cce2a888668e53156439e46eb808e34c2367c465102d19860b287288caf00fc40a417388ba05ca258c1e510a90bf602382fc867f0cfc258462b81ea41f2305c32f1cdd18163208e648637079418d45c5823e222a2dbc2a50d9d139e02e8242872b178c1ca44e188f60aa406944c7898e0d341ac886a89bb042c82044c790ca0d3c444448386de4162220c81f0d8d0f7e79b863687bb057c84d43db9fae01f21ecc1530eb206421d7c475055218c433743959b961baa1c8c061026d0df627c849b09dd0cae2aa84d0820700fc081431b81fa4142185c07101aa0c2a10ec0d50e6d083e02a80ed02ea04c2106c4a70a89080634e836503df16dc01d4173871e10dc20a413b8be241ba081cf1b00f503a607a90368197190c2dc84230c69032602f80a880eb13ec28085071819013602c90ba805b1aa42cd8dcf0d8900ae48286c4803b178c85e401b803600ac00e840300e601c42008cea803b01cc038802b003600742018cda803b006c201804d0056006c07480ff00e601c4016801d00ea32a40dc80cb01920f3c26e84c70395032e074802b00e601c403a8ca90372013407f84dd0173157c0e540758056013400d80c9075e01d4016801d0b8901d6038802b00e630b400d80c909c22372033c1b904390136279807300e200ac305801b01d201d4033802d003a03242738cdf08be1b34026827119c2040c06585d119d20f44047844d04d632a466e80470536) (ReplayFast.packedGroup 6 0x23d61fd84031a9d145668588f50a3614544b94dd185da3eac030813094bb29741a58a48955741a41a78355155506de0db8dd09c333a7468081631c3141de1a58a38821b043483b89990216263283bc105020e2842086c91d120e043448a506986a60d641a68a32a0b710f421b8d7c9feb3fd473c505982fe30e2828c45f0b12100424b4eb180be1a843518eb0826f018c09b4e79886e39e223fc1d7042e3fa43a5814708fe0672824c40d092e420c03e4493a07e124a7d2c05f1f49411e7888453208b005c1f5504186aa0d5c4ca42f199660bc281bc12b0aba072225dc49b09f212ea6b0c6491ac1368618f8faa8ebb0244049875c9ac3156c1e384568a2333841aa85108fa7104c3e98536914300fc6b0487d8d6621f2061c8a11b41030606180c1004e0dd281ac0b7003e42ea810c1832175407e0d981faa027132c1e9500d9d7e1152803c039006e0b7a0c2c55b078e06146fb48b5916a22ba802c095012e0662801c0d701553fce0ea87429fbf0eec4574fdd8d421a2c344869f0c32096c3014c73880631ca210c4210c693f6e30186189faf100c6504fd58a1e144c4984fcd9f9a17027e3c27307113f061358c38916f38e421c88b69f5b1a7c351853a9f4b1a843518e049c53013c71448f38b42193c4794d8f8d46363a7c6c2c10711348618a831903ce34840a74e579d0a395a6ebc0231bad02be02d80ae9eef199444542019a1a08027b0ca57176209e459e4f5980d201ac0378ce69e9f161c0fe4f4b80d21c827a2c37b07e13bee77d9070918f1a8c46348d981be074446c4d9b80a6366a343c49d0b3a0eec2e084130d0d3666459850f116906de7a281b71b311d4e3ad902d0ea61dcc84e4f498aba13527a3c31f03353d160dc8d98872b11b41ca4f3f83a61c9272cc66f08f61b926f1cdc70dc937762ad84d68d0b1a142774da19af6378c0d98ddc9b3336840d88d98836f06dc72c4f3b808601f279bd09702d6057c7214f2f8d463b3a795c0e7028d3c8e11082829e3711cc2a090649e2711cc8324f0184e20e1a77dd07705693bc61c9846507d93b4e01f807c9da31ab43558b169d9700847574ec9943e3b061a68a469d7b07a40a94d97811a022c6cb4723840e0a343914eaf806e0f42756c039006e0b7c1b24ea982b235d2753c5db20f13a8e0d98049013d3a4e3c987189aa303d46a84e9180aa04d2747c15302a202ec746c02121753a266ff83ed1c4f004c00c882e8ec310043b0465b8c82389a237c46f0cb53a0e2a685730a8939fe3de84dc9cf70d6c5074e7988ba124a73bc34d146d045668a803b022a0bba190c32106de0e12737c12b1f5539b6239842a9cd304ac7484e658c86410a731c4290a85397e18e8faa9cb70c740cd4e558a6a3982728c1bf0351393e03490889c97117c26f907a9c7311941c983ea9c6303840e7819c8b0b16140ea90029c5b03d42584e29871a0ff425b83bc9c4f16b431b4e258cba18da106c54f0419388606f84a509d9387e72290911a7d1cc623682050e61386e2ae8e289c2b18c42164e1183f240ac03e4e0f8a161f8a706c33b031d194637e86509c171a6434883189c130b2437c4e0789363ec2701c2210509019e023806686d707641b54d3182b234c25c5c551171537de3248e68861707ac18547338c861cca67ac55319e937562a78ec8865b1ae41968dd49be701b485c4df183aa41126f5c08f208d21fe0358ff288a701ac43f445188a61b5422847318bc61cc400e4d3183a234c26f3c409008a01f23c1c07b000e42f2002c15f2102100c10b8809002e00143c1405780ae3ea219ccd1506713796581834f146136de2a68db69bc3018c7c481309bb71ad437082af10613766351852d192919b635d866d0dc5375629283f69b9f018c1e74dcd85b20bba6e5c3851b8f0dcc1b880d29b770dc437182a3070d36de2b985929b5b380469e815b1c8536ae0498df288af024404b84569b4b052c18c4d9b81aa02b26b2c1c31e1606222ffc5ff0d39216e1e5885a9ac7129c25581ac9abf072c0e380ef1e3d3576031813495db2b7c0d38aec91c709044714d5b86962822603cc0709f2143c5bf48e591ca2a4a6accde11a0242546654d57878a12a426a4d45812e35126aacd551e0236ec14a8ec09aab3554146829b1b6d35566d682911d7933d60d28cf49aa70a741414d5183c2053a6a6c1e101ea05326a4c1e3035935161cd803a9a4f349c5a6850f16bd349e2858d269a870d641a68a3e99d703441414cd599d6379c66a815f1bb134c606f81469a13142c4a34ceb9a1233ac0b28e1e9a1305640ad8d08874f0e9c2154d2f863217f418a48cd89ca2332696c9011a01238e7b18d1511c534a635f8d0d0d39238e08b82ee91c3238c4704d278a2a2d1a690c3191a3f03e434e465f8c76197c1414d1d822e00ea546c1a71519345616b82d90075216e1e2885a9a1b0b6c6864a8394e22a4c2848a829a1f07a40c74d0d85ba00ea685cd0b12be14645e44d0b8a26142c4b1485b8256216a1f3c16b07cd216e42d82f305ae00ea609c49b1825341e09582f49a0b068c0e2492b823e0bd2478c8f10a1e142c5c1450d8a1a24aa681c2df0d3933fe2ac904281e703c4079869c99fb15740e54cfb8aa6150a67bc0ef038d1d46105875099eb12bc2a24cf18ab21b5a288c51109f21444289895492f312b421648d789e6))) (q (q (ReplayFast.packedGroup 6 0x10641428d7115c23dec2ed82f70cde0dd43388377057e0aec6b944198c3616cc7b543978c5a3c5a117c5fb1ade0e5c6b8820b08b605ec6bb806d01ea35a404580f901ba003c2ff8d7b08ee11c423c8d810a9635f46c181db0a6a1874392846f20ce08bc3d584190c160d3457845ff8bf635bc1cb8d7108b601b407a8d69011603742ff8d8308f611d46c08d7d03b61c847f483450e6d17fe105845b01ea35a4010801d0bc61d8c570879f03b618bc6c0839308e635f21cbc17b1aee0e5c6ba830720f50e5e22d85fb1ade01b407a8d69011600847c1900b0e4a3f2480487ab072e360c2ff84711af6178c84d862f88b602fc1f688010802329c86490ba8bff03d46b4808b08b617ec6b7806d0e4a1eac1cb8035050a11be6be8d8308b6022c03687250f56402c8048f830fba186c30284190a6a360423b8d7b0bc60e4c32a83ed0916105a20cc45b006e008420d8419071e10d41e88d78872f116c01a847908f611d46bd8d811afa14d41c985fe82f717ec6b7806d01ea35a404580dd006a07640bd846f1fd218bc22d847908f611d43928d7b1b0235f43d585350e6e0e4c1a38397083518be2378fe902f603d46b485fb1ade03e407b8035189218bc2ed85f71af61d4436c8d708ea3076406e803704160d1c5709015034211943ad85331afa405c219861b05011b6633282848c5f00dc0bd8efb01ea35a404581d90bf635bc03680f701f235fc7c1906101ba00d431782851ae2082c3c3835d04f518be0368c490c361b6434e862f0ea13bee0bd80f51ad2022c0ec85fb1ade01b401b80f91afe1c943d5846f1fd2037401a8d811df635f429a8737068e35c4142861b1ed7106c1c98ebc9df735a477d8f17886610b42a885449df701b430d86310ea31d446b84ebda0de35ea6bfd06f0c03117c6bd446f82f603d46b481d90bf635bc036808b01f203dc624872108be11746bd8d7d0bee3afa1cbc61b050a35c20bdcd831afe03d46b4808b03b217ec6b7806d1df63e0c3ee803702f636041cb85e307ea35ea1cbc46f0c3618020bdcefb006e12046bd8d750bf635bc2f1806d01ea35a404581d9201640a480483971d7a055c0bd840521e2329a1cbc5fb1ade178c07a8d69011607641cb4efb88da11a477d4d7f8d7635fa300c0f51ad207642fd8d6f006a18026bfc5db1b0603d46b481d90bf635bc07c80f7006a312434e85b30c030a146b88f4315c117ee18480f901ee00d462482531afe35ec2fd86010d3935fe62480f901ee00d412983db049b360c1268ca70f43096c84345ffa1a6106a2fcc1cf1ad505160a290e11ad5114e20190e687b717e42ff437983aa3daa137c16b00f9073622983ea801f439c00790ed1af6033c20490dc801f003c22e8d7d21da422a007d0f51ad6003c653826f1aee079c0f181eb1ace35a478b8d81039a0de46bf81b50f410de60078ca72132003c65390ed1af6033c05d909e839b0de48428d6f039a02ec0ab8f4111a635b2137d0f5001e329c1bc8d6b21da35ec8428d6f00da073406780bb0e421d2c1ed8d6703d236042c3826f03fe055c84fcf7d004a42ea137c37b04dd0f6e8428d6f06f2073485b4379a1da35ec067808f1afa0e847be400f9ad642146b7909f0116000c0078d6903c2078c6b38d7702be0f6c1bc509fa1ea42146b781cd213d43d62ed90ed1af6033c0bb50f180fa00241f650eda1e2359c6b5845f03c235a404581cd210a35bc03687e70f5e07a46c0858721da329c2018491086a1c843ed80cf0ade14cc29a8d7d1c9e41940228d78a1db42146b7806d21e2359c22f81e11ad2022c0e6900b205a43d40be90ed05ee3a3a0c0c3fb030143d68788d671ad607a46c085871afe165420084db17ad43c622f90851ade01b40e68d6b21e213946c081eb03ca35dc6b48f1705f6022c805887f205a055c0af8ca721db42146b780bb1e8243b2879c2751d5143c66b5845f000a439a877cd7d0bb63afa876c8631ad943ae0af8d6aa1d3099c6b643dd87ba35aa873cd4f194d43961ce8d7aa1c7155426a4f4388da11a47a150e182be437e1268ca6a1b3436483650dd873a35e286dc1e702a943660218256a1af117486ac38f082d093612e8d74829335cc1388d74802b077403582fb0292402c812902d002a09320a4c00f002205227c2c67305560a9c6b78d71215635b480a8f85217d347e07b8d1e9df735f475f8d7a84230a341088efaa18713948614f6b88c23daa12bcd7504ae35b2869c61b050909a61348d6ca1a301c406c80d2a19f074c3f350cd811a402a865c5f11d7d422622f845d1e8742246bd4e3988be01bc05f847b08ea36046be808f1ad607542c387e720161ebc8048e3907f610046bc8d7f2132013271cc45f092238e47a184e509b601346b390c982fa35fa861c1551acd09be6b9826f1ae942fe14682b686130c246ba4ae1811a2b8285ccd71216b3c0c6b450aba12e424284ec5e308da402481683ed2137006400e5099830e35d284bc4030729425641782030416424e39a8d70a123329c134c2691ae9422e0428d7a8b97000c00885caa11302146be508788060e546b7908704ae35d2843cd73080619cc6b6804300fe1c2c3ba82b706aa0aea842c25f1ae942060f3907d82a635d4202c17b02fe329c2028d7ea0f735ac0e78f0b1ad140c600e8d7a9a9f09d46ba4d0b8bde40c2436c64710d9) (ReplayFast.packedGroup 6 0x814021807f04661d5c385414d82ae05320e6c45f03a2058420084df039a004c82341cd82c210040e884df0399085e22f83fb1e1105ee6bd8d6f02f635b410b8d83212e439a0bdc06f08b6004400790ab1b0611d423d8d7d1b02023c1c98453028a3e0c3f3900b1f921c0c80483eb21860bdc0bd9090842f11d46be847b1b02114c047845b1c72329c0218e4f028b07546b5413f8b5a176207ec5f11eca04ec3378619074a19042ec40f9829e359a014c08b035e3fb46b4401583a6005200ec399027500660ea9000802b0dec0ff4011802235ec22f8015003a360c1178019002235ec07c8d6701ba35ac0e880051e2243cc653401d802235ec07e8d6f0bc6006407c8d67050a007200ac01901fa35bc0088d7b01f2359c0148d830bc600546bb82a11f0a35ca014c01901fa35bc07c8d6701ba0abc1548d771ae2077417d90ac803303e46b3828501fa35bc0088d7b027e35dc00c82a7055e35c46c1808d0416207a00cc029045e00646c1402981f2359c0148141027e35dc0088d7b00d6402c814814501fa35bc01a8ae1212505161f0907521cd00a609f8d77005236040a286df1b0504fe0088d7b01f2359c07e8d6f00d60bec09f81451b0608bc8059029205a085c1f0886302f642446b6421781fa20b46b7414581fa35bc0088d7b0bc620b400cc0111af603f46b785e30c9a00a46c080191ad200dc046808f10f635c46be84730a8210cc3198844827f03f46b780291b0200646b480111af600dc068813f011a023c6b88d7d055215042198d830c66178c422887a827f03f46b780f91ace01ac805902d027e360c1548f7b1ae104fe0088d7b0bc6092a07ec0291b0203f41528d71055a360c046829f1ae603e46b3806b055635dc0ee87250f5604fc3f387451f061e148058ff901a203740078d6b06f6051478888091d520974653414583ba15fc2c081ff02820da209fc0191ad200446bd85330a821b3c6be40fd803235a407e80fb01f2359c06e8035189204fc0a28d8307b608bc12982f7050a40920a2c261194e00443d08d7a827f00446bd824d01f2359c134813f028201ac06e822f0e42085c0a24269a1be00446bd80f91ace037401a828104d20a160e88d6a850300446bd84030052360400c8d69006e003c04780031afa01f4239854108561c342bf84350f721604248426980d621fc392906d05ee1e7c00482530bb62002014c02904af42146b7422f806a02340478d71111a35f2014d0e701f2359c0ef80111af6139401a801d0bc6360c014808d011e35c46be802f85522232014c0f91ace077c0088d7b09ca03748758f10803b37fc71383ee8033007400c8d83210a35bc07c8d6703ae022c0088d7b01ba00bc00782a3005243446538d6b02be117c466887f1b020bec36f8d76805300646c180f91ace075c04580111af601ac22d847508f61c946be8d810f3e0e4c272845307d5007607c8d6703ae022c03580290e4a1f7c8428d6f003a0bec6bb80191b061b7c6c080111af603e46b384e503ae15c42c38d6a805303e46b390851ade007417d8d770032360c0088d7b08d61b7c6c0401d802235ec22f8d73003a35dc00c8d8301f2359c0eb808b002235ec06e8029005e40942728d811a2e06866a780da803b03e46b381d7011601ac00e8f830f0a0afc1b4401d8022180200cc0111af611b48428d6f0bc603e46b381d7011601ac7c187251f921e7c0d08269003a329c00c800707de05047f541a1802235ec23680f91ace075c04590851ade178c4164011845e00442fa8d6e802303e46b380370022077c1898d80802303e46b381a105f635dc11785db04ae0a0417b800f1aea00443778d728023004423c87468023095c11785db15c235c407c8d6703420bec6bb82f7050a4254008808b06ee42d2142c6731b05004684a82bb002219dc3b94281854e2b846b84257806e116c7be422f806e0fd20d0c03707ea1d1c23b8d8101f2359c22d81df08e235f4047806b1f063f242ed85f5049635ba0bdc07f000e091a07cc03704ae360c07c8ebd02f6095c6c182a31ae603d46b482af1aee0aa46b88347045e35d413a8ca70342055c20290751ad61c0c1bd877f06cd06860bd82571b060ab46b781a1055235c47bd82f7001e054a0d0c17b04ae360c1568d6f00da03d46b482af1aee0aa46b88347041608bc068808b01ba00dc3ad902d202e3f8c80582810342119430d828481f305ec12b8d83055a35bc1548d7104160abc6bb80d101ea35a407c80f71892176c2fb8d7b0ea2415c85e425782f6095c6b9829d053e35c46b783970eb610642ed901488330e5c3ad817b04ae35cc14f8d6f053a35c4105903102f60344853439781ea35a40bd82571ae60a846bb829d1ae20d1c14f8d6f041608bc06880dd006e405c7f182810342186c30e82858a6610cc6be4257850a35bc07a8d6902f60aac6bb82a51ae20d1c12b82bf86f635aa12bc72304ad09a62f188d304d10a167a1822f00da03d46b4808b201605ec0688037001e3df46bd85e3213a20b417b907c845f03d40edc5f91ad105ee01b822f02f63df46bd417b83b6360c0bd8d770bf635bc07a8d690bc611b42fc808b105a3a2417b908083b700bc014800f045e05ec6bb85fb1ade01b407a8d69011603e407b8037006a312436d86df0d3a36040ed83971afa119c80085351f061c943b78fc90f56)) (q (ReplayFast.packedGroup 6 0x3e2409b42f19d2e3a646808e811a5a0e3402882f092e71a54347869b1c0520ce419834d06b627324b8c0f721b508067be847707ea04ec6c5414b8296080249bc1cf203d1c862d987208613011418448f583a2409a474c08d1e95234623190ae8db3033436c48cd88ca2342446c43721ad1e1e2aa87868303117c0c0487f830620aa43ec55b1975218e0d88e3090a318fc71244fb8a9e38ea043c0891b2d01c627d808680af01c402b465f8c7e197a425c6ab112d170e35b85c2906f048467e46d986e226a227bc6d909ed20d62a98d04905b021422a41698a8205a240fc0611f5120260eb8f2a900f155c2cb41dd80d607747c147e180be0e6c22283d087e3346465c83f11a651f760f18f188bc3178420088f48bc31784203840d1a951eae094811903dd13b62cd84f909d91e861dd850b1cad1d4e42586c886c30d843cc46c791d619ba0b6c14102d9198e2bd866289db1d4c7c544bb89361aac28586c71c1e207440d87bd0f8612ec7c584ed1c42013c0e88159021e1cac82a479985a23e8a3c3c51f09a11e162908e1a8eff3494362474787f61d1a3abc50719891d4e42885c08ea3155c2c947478b36179a39bca1d069e2af2392cea11c8e057c6a04625811201a43124723840a0a6c0248752832f065c2a347218cca16dc31e46ef8d7a34ba36cc6d90a0625c236cc6d90a0e144c5e246d992be13e44b0450d8a1a24dc5e489730a0a300a367c55b099d19de03190128cab0d345064633a00e36e22fcc5f9141a0d3451a462f9d0e38ac0af8d1a8c5b09dc155c2ab04a50c8e191819a8bf317e4525834b146917e62fc83331cb617fc1768a35059218b448d892b0c0118b6279833314c6289c530849b01fe0e141af887d197918061a889948bff0ccc2fdc2ed0d2a0fda2fcc12b132a0d4451a433f8d6a0cfa2e5cd9b031109561b782548b170d34524413f8c8204fa2c2c5850b96162a2fbc2d1101d172e27a8a628b1729842c2c50909fa29f22b8c04b077a3a4c04f44eb82be058465c400588be0012238c1d103f511be0af84ea88db1aec2bb866b0dc1114e1ae83511491106601f80490096344a202cdb91ef90f76011803502610f6e1558db487af018c38e43c985d63c7a1d2c65d09050e5e19882ec86d31aec37243679e7a1b92184c40b0b0a40ac137416782ce09fc7e983b285f7119c79042f1849a117c6ef42c7838e016c0e242bf84f223a215dc3350aaa0494268869b095212ac17842af81de06a2152c05b01550a7e2c587e10a6d032e01c828305120aa4065429d866a24aa0a1c1eb02850a1632e86e285030f24063416d8d9205b439c882484ab0b5472d831d04aa0e0a134c34b1701097601b8025025d095e12b8107021626ba12bc9eb020a2b8a0b4c1e515cd058e0f281ac82bb36b40ae8dd302d2338a0aec16302ba332a119c5b30b5a186210ccf371c3108461e8820b80be072a0edc72b022106865b6834f151d05ee27c886a829b1a2436b4149869e2ada0a2ccd7031102c60778e5080ef384c0d98d8880e706e47a2402983c6070a008c05f1a89003e222901a800f42240398d671a9e329c87580731ace0a140a280071ade003c6a790d9194d003e0468d7104321cd2003c14500e6359c6a78ca7002205346b6817b0e121d2c00383771ad6074481380291041001e6a78ca7001e05346b68205000e02f40a2817b0e063f9412382f700ee05246b982111ae201cc6b380b11e0637cc0eb8d6882f705346b68d4f194e010c0398d6721d601ea0a6c26b1ae902c60398d671a9e329c046808b016235c46b488371fb105260a280731ace353c6538d6b03a23f646ba82f706fe0524046808b217105260398d67000e35ac0e880bf1a9e329c03487e71fd61c0c02290751af2100c872414584ae01cc6b38d7703ba353c1ee8ca680ef01cc6b38d4f21d6329a039c0730342001a039c011001e05540a7815705ee353c65380731ade0b1c87440738022003c1848154800f01cc6bd814d000e11dc0a28d80800f01cc6bd8149029a001c6b381dd1aee003c0eb8d69012601dc0ef8d811a2e360c3398f191ae2076c3858775217e35d41358d6c800f05ec0398d7b00ee42146b78d4f194e0044007815505ee076c3818fe51ef6091c1258d71000e176c04a8ebf1eca034c6be8d79055208cc6c141db80e635ec6a78ca720a643720a6c17b00e635ec8428d6f1a9e329c0a68d79008a102472785cb011e43ba0a6c0731af60e640398d7b1efa05ec0398d7b210a35bc2388d7d011e0fd42ed814d212a35da0a6c17b210a35bc6a78ca700d20044007882f105a001c17b82fb1fd605346b3417b9e86360c0398d7b01f317c47d3407387ae42146b78d4f194e003c84b817b0806117c6c180f91ae2025415480d300e6359c142883500d21f9c8058e4f0f321c0c816800720ea050412340f9a10a35bc6a78ca7212e360c1eb817b04ba35dc15780f9050a359c403809303b503e68428d6f0416023422f8d4f194e100c0348011001e1f9c80587990e0640b483a824702ae050407c425da10a35bc105808d08be353c653840300d20044007825d0fce402c381902d20ea091c0ab82fb01f109766a78ca7080642146b78011001e07746b3825d048e3f94381907502ae053a12ec1dd1ace0bdc83d424d880601fa119c40920b63fd41c7807f0c9e1c0c3d28416845f) (ReplayFast.packedGroup 6 0x2d4c6e2832f195219e47d84269863a2be435686a50c8620fc0f989bf1a4e2d347d886c301fe041c0dd881d128a1f8c3f58e750ac2089468f8ef316a105ee134861702f509a60bd826917722d145da82a716f618341ed849d177a2f0c5df859b0d520d145e083a50c9a120c2db8b1287b70b441668b13063a2b321d2c7ff0ff62f4413c8a5e868b2f0c5df86a9177a166c24e83a5162617dc40e8bb709f23eba153c34b168909a60bd826907b618345348cbf14d2170c1538bcf17a62f3435484ed09062c54168834489db2f3c2ce84130c9a187c3fd853d0c521f4a153c4ed17ee167424e83bb115e0a9c3f486a70d7a1be41688b1e89db127427688a3054e13e435e853717b513b61dd8bf309da2f722e1c63f0cba223a29bc3bb0b361aa42768fcd05a22c5a1edc2691be605ec30683db077614dc5c68b8709da2dfa29bc34b04d10f6e5c2826982f62d3c5a38b4b16ae0eec24e8e5104d22d4c20983db16a236fc6e28561034e3e7429b4269968e0e946e286ff15f105ee718826902f6188c2e18e188c531ffc2b082d111062c522e1c17b0c5219942e1826914c2188a343c90317911996134817b0c460d3c536462984d205ec534862396a62d3c5a38b4b0b870eec2098687137a21720bdc26902f62ee45e18b4517822ed45de849d0b3a0d2c1a68b7b159a0c7458986ad0bee21322dbc2d1005505ee134817b168e2f1c5e78bcb17a60d2c5be834d159e0c7458a82d10d5a0d161a2853d89422f121a2c59d0826203440987fd0faa188c1a28f56854f104c1dd853c82f709a41538a69077616dc5f48be7115e1fc43e0817b17a916de1348619054e29a41a783bb0d7629b4209853d8d0e32d442e43a99dfe0e1a153cb53169e2d2c5ab849d1b8a228a134c2a70d1a1a4c34b869b0a7a12e41348f770cca1c842db8db908ee170a134ce310a7a0ea4530853d07520a9c24c8629077609a473e8e7317ca13cc44d88ce84d339f413446298a7a29a41d4cb4f07522d1a29ec2a70d361a5c349868d0c32199429e87210c0636e46b3453d8d2614f437045b39132205a25cc693074e14f465b43db877618a2153c2a70c1e38c470782a71c060ea41dd83db17ca233c1a587f117021f0473984f31f162f521edc2a71cfa380a1d4c3bb16962d4446787f10f82069c2798e731ca10a9e15386d50c3216cc33289af1ece211412f825104b6362a153c2a707b61a7c35a88eb08560ea434e82c90c1e38c47078e2508221ac453483bb093a398c73984f30972069c0ca87bf0f761fbc3e688cf1ba614dc4ed8bed0ac222a2358c49d169e2d441dd859b119e3f343f886b10f822be446b81a687b70a9c30c85b31ece1994422825104be1aec04b8d1f08e61b8c72783da9c732d3c5ab8af9169a1ab43d04d8b8d76362c371838907b532fe5e38be917ca32fc2768bd4854f0a9c71d8e311c4a38e47018e0f1cfb0eec73e4e89869e29ba73ece631ce613cc0d387bf0fde233c5a8834f14d539ce35a8fa09cc7394472bc34f0696292a728ca3506aa2cc2727c01b1f1a372a71dc2a70c3238e62d986650c7938565a8862989da2d22153c2a71c2a1a7c7cf86290dad38c65a28e27869e297a70ac2a71c2938965a58e19869e299270ac6190bbf1aec2ef4e0f968e29861a78a609c0729a45a74dff935e18626f9c34b16f92e161a58b84854f0a9c6f986d11ed23c8a6f9d0430dae1a2c31a86650c31377e00d84af1cc600ea6e9cbf5091a2efa2b3c01b0acd2ade2b986e09073006c41c45018a022ada2c8c5730b2137165a484f9168d347e3328d8a9a3b0f04367427b80920a54103809d207a09ea437c01b024e3472432cd1f029d16de2d9863d0b6e219200dc01b10dd1f1e2d087c6914f3bfc0e5486f90de0d3c4534db5871a0ef26d6c38d0e6105b6283816c9b2f0cc41c24d89865e0e2265ac5611969360e24d85f69b0304ac71a869b1e9135fe0958e350d3613426becd010b0e34fa6bdcd7b05e501c62b080708fdb09e43f64679844a19e26bdc69b065535e60958f489aef153c73e42b38c9e0aca6bac12b19791dfe354864f0efd35ce3df859b205d35c60ea81fa9adf139474c4d6d82563d2434d82ee9ad70ee47e64d698d5a1dfa6b3c6bb046619946c583130c05353e36a8d12841b15ec1064d4b86763e32699c12506623eec73a4601869e1802692c66b0c3129a61a78a689a2718d431d82a91e4534164df8cfd86ba28d25adcb5b168a12345aa4b5b8912123c5ad4cd794820d744e34ccb86ba26fa2e5c1c503963c2c2e54cbd8aba135a65dc4631f7d32e61a68a38994f0e6405f8f7c8a7b14f423983a695e3161c5784c499d3e37140d98e728f03117421c8491207e02821b5cf5109a907660ec836b068e1e047f1819e895f12bc256803a98070cc41c04be1811a023c78648f388c619cc24b4391872204dc2ec46218d8a20743fc877f051a1882312c6a911e5056e0ad862496db11d470a44e1812a1382182c08b06092bc622e80191b612a0e0f1856494cf2a0c2c2c5850a1e142c5334ae78daa18ea570c35106ba28e2488c35d122114064708bef0a0225a22c2c58514fd0c761b7831d07092af634d84a9095632cc71a4ab791c225f45f08517182d21d62cd8874951f1af42b986e48107020c13b4a4987723ad250ec73d1ffa403a4d7c6651a5526a60328eba932b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc443581690dbe192c79185670c7921ae35a888b101a189c32546919cc60cf412744a781b61e82221c07106d2093c0948e631dfe33021d4c3a9087210dc6de43a99e4a10f46e04369849e398c038855d06d2129c25581c50636352441843698d6a15743518f490396017c1e88eff06ca0e1c1c4836f0666401a127c0710aba0ea43488119049e0da434984a710d50da67b480710d46398c1d48691025204ac2ae824f038e04843af811906d21b5c46283c1088600ec10d880d03ca06b42bd8f7d11461b8c1c382a30582034a451c6df0c3207bc422480d901a1b9244dc36f01821e82127c0711cc60ea4348811906d204a404880a511361a4c34b85471146093c46bcf010709093e731824f0f41228e3708d250fa5226e2ae86a30dae223e22688c486d3157435186d70c861c840e38db71a9206b4447857906d1223e6a481ad019a033c430c5790cde1b9a428cd49035a15e43724721a046029445485770af2034c3d082bd070d1a462ae86a30dae1a442ae8693094e12ac43081c48d2315747a4844d03950ea6038855d0d461b5c32583a9094e12a425c86190e42359a1d4c3a900e2398c2ae86a30dae192c34881210a5e04ac4478f6910a1223e49d8e628d231574108852f0396223c34986911e92375c02f87e120363bfc05e838705061b6c31e488f8aba071444784a709562182447c55d03963d246a5901a8423157426884d709520842435c1c710c3352418d86e4849f11dc36f8619049e2112406c4fb1a910ea673180711ed20ea21efcca31e92406c6db80bb10190ea6435855d0d461b5c3258861023204a444783a90986165a1d4c8a90af2408c2b38dbb1e461a741ef90071e2a0dbc1d4488f8ae62adc31384fa87bf408c2b388a90aee15e41ef8f150dbe0ea61d481c690d704ac430c8a90ae615e4406485d95ae24c42838ad090b715740958d7f197a0cac03288da8d8f222c6ed86c709f521462ae86a309a2133c0948ead07a11ffe35a888b1bb61ffc1b3484d84da051240fcd4d0389204e8038404901b157435186d7101a358c0e2480d8aba135465181c5089a017c75781ac8fff033c33743dd87ba0bca3eac2c10fa90dae1ad835d1419006e00d836a89c3006c27047fd8036372a257c01b095d1fee00d881e8fe7006c55e414b8036052a3d5c01b0f551f7600d87dc8577006c15d41ef803607ba008c01b00211fc600d8d288fc7006c72447d5803642c23e9c01b1bc51e8600d8dc68673006c19c4115803604523aac01b1a891bfe00d88e28d63006c68a46a78036216a346c01b1a1919fe00d8cb28cf3006c8524665803637d2331c01b1a2d194600d8f6281a7006c069403b803600ea2a3c01b1ea114de3fc87f28777099c33e428f851e394a162c3bb12b90a3e3668e40850b41044e8835d149509a62b98e8312f2151a038c5370c2e01c414285510a6e191c733825504d10a161348a61050a1804134428580e214dc14782850b2209a429d8a69069e09545388a5f14da298c18e83bb0b3a126c3558a2705a23ad2142c01b0aa6197431f87551d8a1a2433182851b8e0b1433e45918ae622a229bc26914c209a430085910a6e0a3c0bd80710caa09a41a78a6904aa29b4199831d1eda289c1688a630b3a126c35985290df224ac3f48225104d16462c88a6104d116462c8828f0a6e09a4332833d1eda13cc71383bb0ca22f7c43587bf0fde233c3078bf48ca30eec24686510f7e1fbc467860f17d919965f88bbd091a2faa328c86b091a2f5a29bc26907b609a474485371c0609a40388591051e14ec1a68a610cca0dbc241864d0ca21aac18e8ad08ccb3b441a786c3103a3a141d68f8f144e29b42ce85f70936298a2c8cdb700e114de1348a610a6e1644314cbc317f212345f745918a6e380c134853b069e16cc52f453780e215cc701826906a214dc45489dc8a6f15cc29b84f309f23b744eb45378ae616cc45489d2851f395c134c28f0c2e09a2147c269169e01c45aa82a7168e14dc5a28ccf0c860a3a29bc629077615342c88b4909e63e2c3df87ef119e14da134c07104d219943238ccf054d19960388b4f04d22d5c5a38b450cca2d1c1dd8b570ae636fc70a4665969a349c1a2c3bb0f4219fc340889b0b8109a65ab8b4f1ca209a41a246518d86208c328838684d309a415346558ae61d42134cb4704d2126c5a443459ca22d545a38071168a0d1444185730c5312345a64345969e0eec5ab8e3915f215cc356802d114a2d4468f8b5280e301c430b8344874b0e944df46238d2a1a6416b82850e6a21422dbc35113b901c670780710a7b3a245aa417b8abe3992038c17b068a14f40388255869e1952038c17b068a398c29e8333070a0dcc03886010abe16da038c3330d6a09547b6834f0c022994513891b0a52157c0388a628a7b2d3c51a853d199516de4d3811f1e2a071229ec55f1cca0a3e1478b5280e301c4454428f946a0a3c29bc60f16a113b61a68860874b0d6c55643459c1e398c0bd8e03068a0e941edc34f14e10e960bd8e631c060d141a78a65069a0d3c0bd8a0d063a12741a783a5144e0b443568a6d0c0216742fb86f9103a1fa4361882719c2089414e43a58d4a12741a88643107e07cc4d989d90d5a142c361881d0f9e17dc2cd89db135e32bc68f434596ae2d2c24e8269054f2ab41ac8a3484d30c7457c86ad04d2) (ReplayFast.packedGroup 6 0x250c28786c1025640dc2ae88dd09a214bc095860b206e0cbc4aa8cc714c1250e4a18a1f8c121be44e089cb1241286e0318c98939716fc340801a93832b844e0834f1331250e287832f0d82250c4e5852f131e26c63838dcd02a1263e4c7835d069e24244d887571385263e4c78351122e28ec3ab8a22931f263c4cd8757120d272e28789431343009c52d4943865e1afc16a82511f560c5418c811b0bf12486490835d069e272a490ca4506a22682287c7f3124213cc4c989db1daa1a6c70d850f116924863f989930e3a276c2e2829d10d628d411286ad19511a066cc8681113922d650f835520ed143e287801a8fe7264c38e89a3116a13cc288875d8eba04ac3f989208ceb167433a490b92160d444a149a38d7e0b54128831f1f560c5418c81170bf922d645a860910d51a9e81b86a6916b286c361881b0ef2207451a8993116a32a42ce83ad044a360452389a3069e2cd433a8b369347268c5288d831465291e4c98a1b116a0eb465482251b021674361881b0ef2207451a83550696268c51d86758936382433a471d8e3a29641a78b3e8e3b0d541a58a44850b291c142851b0e39291e1aa8357120e141c4cd4a1b8d561ab446f834b15f925ae1dc83b712d525563f9887d10dd1c76281895487af286c52642938d4a0f5c149871c8deb022437a4223844600ea51cc23b00c60bd2508c0a501710bfe81b82fe8cff180433f82f485030b5c30082810d61268e5278a3914fa0d8448e468582821a147d14115866a1ac408a48dd865e1a6c25584a9107122f642b8a11069e2ac242bc3591971090646e88bd10ad05160a2855f04811be666b834f1f65169e2d389cd069e268a2d3c35106ba291a251c6bb0dc20e141c4866b0582226a0a2c33b02890c0e3bc81410606081485e875b0dda169c25186f8848335946a580ac822b045401a8838847304ac6c08f49048208e2530c55909d9297e02e8efe94b70cbc52b432b82a21c1c255832a94af11b472748db831e236c86d4a55866a365c41e81e71c19286611d8ffa91b70644076818e8ebf1d7c46d46a98d5228624e4c94b069e248a4cfc9c9133e0d4452149c986ba0d3c4e449b7936e0d445804a4b83d60e1209cca8303c604e417742ff82560bfa520c34f167127464e8834f069a281a437c9bd047608d44374a3f86aa16124dec2ed05ea049c358486f90de1ac417745b7937a16da51aca3506aa0d2c5114a3595ee0d3c5124a0ba0d22aac6ad8a0a943f293c1a78b3494370d3c59943dd85ae0f7250cc6ab0d5a2c924d7c9a7135d08e611c8546941315740958d571afe134425586508b970cec2e549f995120d744fa49db847a0a72488c3c505ae18022e5c55d0242172a1b3c911123d068e42881a30ae60d9a4ebc9d706960d5452349d794b60d3c5a049a58c92333a4c8c5610b2926360d38af286b70d6c1a78351069a26321adc9a514120d6c4c849a586ba0d644d249d1953a0d64511486b94aa0d5443549bf86aa28b24dec34d06b229024d9c65b0332199c215413181e604c202ec05d00c2072a4d7ca1b069e2aea4d3c359069a290a4a2c94512f3287c1a78abe928b0d6476045b1847e08dc01d45af8b5e16c430045758aea164a498c23d1e8d240e360852691c734f470081651d3923761a9885691b7295c1a78b3c91b30d5c1aa899c91470d5c4fc486b869e2cea3c9c5c513251d7e1a5835514851cc618383188e4b015426a46c786aa28fa183c2d5060e053c07682ee8c0304b430046919faa3392343c2791e09180608d803a85bb0b746d245f986da053a193c36f064d16de55c834f14311526076831889db192c73344438d0e2ed21efc15911b10f6e2148634874b40dc3f94341823e0cd40c642ff8fe61342038c4f31db1006e00d861700e10886110828885e315fc1b342a787b62d5a108c5b716ad01c617f8255054e398c00d80711a66084417842a7854e180468282a780e2006c1a0825584aa0a9a1a0c5550d460d042c8812b07be071434984ab10a10aee29082ba84231a8c2ae812b0dae191c297821086eb0d7c3cc436989da0e92193c32707090cfe72c86e28037006c17fc35119f9006e00d82f18c0226fa127c69b1d9904a612781291f3d093e0f588dd06e904a635a86df1cb203345ca40a780be3bfa00dce63049e39cc12780710aba0da428f801b0996029c0e3812902d21142094c071049e157405381c700360da408c817b1062352430786c6814f01c4731824f067e006c095875f0aba0da435181290d6a130c7ff85f90996046421a86d709660294224871f05e241743488389070a1ff436f847704b6110c05382ff0c5e1c9469c8d371b5a344217fc15f05fe3a6c7408e991d4218bc1c78730814f029c6738ce919de337466f83930e610bc6038801b098606fc2ae83691cc61a8c36b84490a92093c19f871f014a04ac3af81290d6a3ffc2fc84cb0a3e10d4259888b1062220c3e9903b08f20cf41788443869e2512178ce1f08860bc46be8d3b19e614d45f142f182be35bc17844439eb2029c66d8af119d1029e17f804508861e4c386905280370da412786b500e2157435186d7039202e40e280a7089a112400d84d5006a203618d880c88870ef46da838f1c990da6731824f0d6a3e840388e63049e0cfc1b4812b0ebe04a408c86b50aba1a8c36b851f0986110c0e38691070a)) (q (ReplayFast.packedGroup 6 0x4065058171005a040409281ed0aaa148426b83c70d5a08b61d688a5045a23620f6c6ad024a155429084d7075a22940d2855509ae35ec2eb8f2e834b2364290885a8317366c0c54101805a05c450581ed1326049435686c5103a1eb481b81010472263c353855d11620eb41e283c70ca2184c0d281cb06960264142843f06aa104c51e41ed83da264a142cb5b16b1091e1d688a5048b091445d8c14848b140c00d42418b3a1fac407882705920a620b8c171132500c6018822505920bca018c59d0fd6203c4578499006108b681182ba82e300b411686ad0d8a20743e787eb02e200b41208245180e006c340886a848b00b40b886ad0d8a20743f587cf116a09062ac8785024214843808499038a32f40c983ad115e2ea44c8853882e305c4116802c84632904529422d93b6282a0b8c6ad02e223c4361881b103a282c43588b50cea2cdc1a78a5082e32e7c0b8422785020bba0b8c227170605c41188613045908c61e382390fa108b65d6848b171d05c60b88baa844f157435181ed0c2640641138905091e2e42113c90516f507b643581718d5a32a44528225075a3604505402d82e214440164171805a0a140f68171005a13cc3ae835506a624520f6c171123200b42798359125e1d744854171805a13cc0b8875d050905c6016851b0a0e1b04531835910b905be49a850b127104066b69037078a1bfa036c3d706960d5451b402d946a01b454581010fe61aa403686c310361f0c0168a8102de30ac35486c310361f0c3bc814106c20df45a983e10b5d05be3f98b0f17620df41f08b88820301b4364881d0e6e00b42e0406d946a04040b78a0b0fe63d4c41187f506960d54036816d13ae1f1c521406d94d6246c531806d14dd05be309816f0d5a006c6cc886a82df00b445a416d86aa0d2c51d410986ae0d544cc406d82823d4c40d877906c2209439c88230dfa1fd435685a1044e0acc312864f0bd201b41228841209607b43b4816d02e240a4020807e8203237c01686c3103a1fac0808b07160a22cc5858609160a2c2446f86c310461fd41238b0c820300b436088df0d86207429687eb0202143c1a18609003604241698b9311662e82084c9531166255a080c02d0d82237c361881d0a5a208c3fa87eb02022dfc5c98ba3116616845d0868505c208f43098ba70c9e08c42f38ec7080609d468c4101805a237c361881b0f86208c3fa810112a625644a8849b0b4200ac1f085eb05f20df2080c02d11be1b0c40d881d045a1a94360852d104a1ce43e1877910461fd43de814105a6097c1358241074a126c1be806f076221ec5c3816f01fe040408482f3167a3d8434d82c90d2a0b643cc830304420544711416f82de12f21d8c8df0d8620742d083e10bee2cc21d2cb99173a1f1c5be42418c260504361881b0f861de440e87eb04820df41d28b8711662eba1d2c3e1003509060a08b9717322df42ce8240845b1b04296834305a6254c4ac892f093608b2169c2d31d1e1d5a118c5a10c4a193c3bf82070c420ad43b8823085a71d5c38388e2853b0e946bc422d8b422252113c5a10ca60fa42f3402d87621aa436188230dfa00b41138b0516322c6c00d8a270566184c58e4227805a0ec435486c310461fd427784f10f92089c1168b09048f1f1c3098b10845b00b427887c907621aa436188230fea13bc113835315421f1c3098aa8844f1aa4361859f0b42208c3fa881d0fd62a8444388851546281c1f08827053a089c11685eb153a091c3ad86ed094a0b4c40747c9805a13bc55344f1805a13bc1d88aa506a62c32277c99307621aa4361881d0fd60e9409586831e920eb46f288af137e2c2a016c993005a1f24341801a805b264c1d886a9005a13bc2788a0a8d0b29441ac8ac489e31b0c40d87c30ef220743f583a502561a0c7a483ad115e255c5d78ba102821684120c3e1112e13c4342864d107500b6505802d048216844c983b10d521b0c40e87eb10360e9409586831e920eb44578acb07c2212c3268ac90f861de40a0868509e220ee1af85610dcd0906016899307621aa43618241103a1fac1d2812b0d063d241d688af152900b64c983b10d521b0c40d877910760e940958f49075a16bc0168683847a1a9a016c02d152d13be35486c310361f0c3bc895b161e2e945d883e10d0a13bc278835f0d06158444b864d0dcd16be60c898706c22dda0c2cdf71ac216bc0c249a3965a2ca459587c716451d1e327874685031a6c14045758a9a15d21a2c50b06891a9e3538239a06e08e24c7d037141125c62ae8d7e92ab0c344b8487d895221f207ec47901f9253616a8dd088ff039c23f494783aa31723b0c45f0ec1250e0ea8f4e8f8f1abc3e346ff8dfe26f22e0c3531736256c73f8ba48b3f0d4c1ac8a2487630634505429d8762167c2e0418d8a1e249c190818d0a1e009c4938d330d82296c29d418d924e143c699832f0d82250c76a811f053a26842938191031a09944b88c029287249c2878d33143d249e49382d50d7e143c19785f984a20c647d580ed0bf20c52493c50f124e13cc19789b1131e3b644704927924e268c4a149278a1e0cbc4aa86c1136214b44938947139618244e4894d069e2d9c3ab8afe929b2a143ab8a2c928f25341a78afb128e1d5c5ae494d94fa28ac3ab891c924f249c1a7894d16d61d5c5814927924e28c43ab8a8692ab) (ReplayFast.packedGroup 6 0x3f1c04d85551cce07b41278d3d0c32100c0a08f2c83db026c2aa8e6703da021c04281f508a2192c3be86090d2a0b8c7d386e083eb155404888dd09aa04b47c680a883db132c2e88fab0c96009c0da4087810e217a0dac4cb0782089a04dcd33013606960d2851709fa25f20d2c9810a0a305a08dc55b11ba1b3c26883c102360a0441c41a1881a100469c4153840a1c8c85e4141810a17c42f98f331e72187478280950d4a2374110409b865e34cc297809b0712123c5b782870d0e2a4a09cc333027213cc7dd85fe8273050409c81528283147c122413986663db42d38d3306660c744d8860f004e04541c288dd06e204e47e281a10282069432781ed0cde23ac1c4827304ce06d46ac41ed9e0e07b44cd8279138507b61a8835d147506964f9835116d105061c28fc506e2183c0d281ed028207d436f838904e6387c69684e502be34e20facf311e0e0f845808279145d07b671f8e131c8e0f8433786df11d60834722828f0a6a123c60e41a58c1e193c0d28141136d069632683851c66187472088eb0f420b0411c41a18c1e045469985a706ce06840d28909069e241a0d2c333063a009c1c2837111ba183c0d2866f11d60e241598267036b04b426582ed0d621a641d541a59e620f844cf41a18c9e267a0cac60105dd04561718fa7111501de03b811509e613dc091c3331ed9045608a8123032a08420cbc2d50d7e17e20cac32f022a048c0ca8a5b063a009a0cac52d0c3208f43058c99004a018c02a83f5055a3c9a091c1531382048c3078615032e0d9c37c88b30fd21fdc0ca89f313360afc4e14195820e06520cbc6b5066608c41c2835f1f8a185430789c1024626c424d81a1034a22744d18aff1652065c51641a5893605043598e33034a06d426c89c704f226720dac7bf0f761fd43bc879903d906962ce83b91c7a3f3416482928343126c44e81a51246260c4a581978a6e0afa0cac3b910e622ca091c12302a7185400d4123824627e419982310936054c0ca89b9139a0504359838505a20d7c180877b0f7a090447f8a0103ee278a0cac49b0462136444e87bb0ef20ccc30a8b73165a0dd41c241538936253c4a082d10d6622744c2860703ee2624153896e82470ccc11889b113d625dc5908c0516c205041c283730272384c0ca8c090a9a15cc32a819711d609a208ac32f070a14a4286809b1eda0dcc1b7813902a639c474e8e43024604540da89dc824725f460b81f513ed0456247898102822c9a04dcf6d1316306c18e89b1198a2cba03bc07701360cc41c48d9705420c841b98a55004e43442bb8594813701dc0d08d9706620e2408a801b13ba2d5c0fb82b3178629c47e2812304f2026c8018db2822b0cc4190811509e6068413281f708a6122c4f242a78b420ed475a42658c3209944778a5684cb0a9c24d82651376273c50186b305a216746b54265913a0992153c9ed06a22d8a132c35116e9045608a81a186620e2419685250bf6099452a407780ee149c29d833103422fbc4ff8c0d182e2dbc6128bfd09360e1444e8139184639c44d28195183d06860d0848f054d068619085270a760cc45fc8a05165e306c6088b79070a126c35982d1027239c40ca8c210342309c4d28489180106862ce8a48822b28141a88b7880ef0cc47b6833100ee3eec72d4087a166224a03bc33100ee05e41c2895505dd01de3078077010e27644fd89b513ce27bc4fe89c50b42193c35782d109360f8485440878c2a13cc00d848f05c101de30783310d6a13cc0ab82f900ee376c41886e1027219347d3866f018a02fc47586150036286408a8fc50152021c0d0818318923d6469681d503fe251c3a241a185de0bd434d8699044a152c1d583ad0576068444e85c718250aee53f8c0b0fda2d7a03bc60f05f21854171833102ae006c50c80271a960e147e280a90ffa04e4043845b07120b4c13982bb1eb201dc0e886f303fd0be62d38615091e006a170ca0113ea227c4f542d399860acc1c442bb8306340448083e308123a5a030c2ed05de01847b842b385ea04e480e81b6855b34f41ff8f2c85333eec17a424f8ba6174412782ec850b0b8c1d5424794360bd2122c33307ee1a5417786930bfe0ca42aa8ecd0236399c2ea8027046a19fc1e0864a8473391c3398e3684630ccc72d8e5f05aa1ae44a680ed07a908b6255880c83df1fac3fc88af12f6187a0f6cb730f8e2dc20d2c9850f8e260a0c5c1ef0fe105c615686e2805b00b451a416d8a4e3baa016c02d0e39042645a850b020308c41a586c680631a84847402d805a05c4505810109e600c40b6818b13b604220b6c02d02e2282c0808031034a0424016817114160404018816d0aae13cc08f81c51e160d020d2c16d09e61ab4092822d1bb905b627986c102da14ec0c5c125078e37720b6ca3f09e61ab409282471bb900c60b88101005a282c2798031031605b2084c35706aa2224084416d86ae0d548208503133500c60808171147e00c408084f31416263c4c94031820213cc50586ad02e21b1440e802d006206940c581090fd60d5c0b6418b8ab2047c651818b038900c651f84f30d5a1b1440e812503da228c2ce80311eb507b627986ad048a07b44b8416d89f205b44f041a5824a35ec0d281ed844a3e420b6cfdf13e104064c98a0b005a276c0b88a0b02021ab4362881b103a22d4435867502d9))) (q (q (ReplayFast.packedGroup 6 0x2112153c64303e50a660d38a768417082c2158ae6852f190c6e4420b8416065214ac52f0eb909161228a5c851f257c1628964850f343c41e4081810212bc2a24285838a091e12381ca84d30ba40cac2d9039606540e28247815a02ec0d64245869e0d545a142418ab2047c426892a8467366c0e5423197660d2c5bc422f847a04fa096c86f0b72032c09641978b72065a113c26d010d083621483aa836b06d41068c0e843308ec7fb420d876a0ee45ff41b5876e0ee45fd41a597fa18a20cac6b1019606520cbc63f0cbe18d20bbc061132503f60bb8ceb01f9065634c86b1025b108c6a34123876e0ee4539411b8996378203bc43717750186030832f05310186197807700c2047c0938f8d217501de03080770236048c0968333028214a47dd8333070a408c2af89bd05da1a6c34c8cff032a071c22684490c1e0a142c9419583c6195478a4141a06e06d46b6412380c2046c199812302820e242ac82f514be328a0a0c061024e046c09183331f760ccc1c2838905da33fc77f903303c6164478a412380c2046c09680770a521574199812b1ada28e44538268823701dc030832f0236408c2ac8389025a14b40958d6d039628e40da8efe8237149c699852e80ef048c0a08061065e01dc2af811b0baa0f0c82689bc8237331c0308141065e065476c81a500ee18640cb8a39004e046c702828f003501de0308195065e3b640d28141198e08344c785d51cb60bd407f8219030a25a44af807712c108660a08061131e065472d8f8902a20862106c13905fe0f320cdcd9109d6369a0a0c141126201840a081ed0282018419780270dfe009401c8d751db214ec2df819b047a182409f81f505123bfc12d8d3d1d8e3c146e1822f1dd5066e030832f1aea3b640cd41ed8c9220fa0cac11f11f905060308d75025a13dc1978230827315742af83cc825b047c1064061865e018204dc96712ba12344b1406180c234cc04d8f8d0281026e66380611a6604b4113809b1cb60bb417a89b1004e1334488811b0036165c10c81848137018404d812d03da089c1198a391a661a9411e82350272009c0ca88dd0736090417784d10d2a353a120c12d1472018404d81ed1a6608f409c8027046a06541cd88dd0c32099c11986a505d2342c120422789960a620f6c12d00c20a5417a84cb0bfd06860d0828e830b0a5c4bf848b12d904b604d8061030a08cc7dd82ed027e1a6c00d8619025a133c36a85e1010a17c4695412d85da0b5c17a812d1cb6009c0ca86950d3613247338fcf04ee354c15d83ab0c4e180a0c2c09b0c1e185414a8e5b05da1a6416b82d11aa60ab407ec085054d026e030809b0aaa3eec72d82ed05ea009c16b812d1cce065407e83c11222091432540fd9f76396c0138f8d01fa061423a87fc830b026c7dd8e5b004e018417a812d05da0b5c0ca8f8d1f9e09dc15e80fd03da02142aa8e670cf61a6c766851f0d321a543018619030a265c2c941ed8aea109c06940fd9f9e3eec13b82bd013601842aa82ed1cce19ec17a812d0d363b3428f8e5b004e0b5c0ca86990d2a0eac0f680fd0c120b8c3704211850e346a09cc61904b2089a04dc06101360bd409c8211099a399c33d83888423026c1768139042217fc34c869b00c2133c36a85d9003634cc0d288428423018417a8d330a5e1324821867b04d104e6030809b05da0b5c17a812d1cb6009c0ca8139122213341e084ec8273026c16985ff00c234cc0d282ed0d36133c36a86990bb208c204dccc7013604e4123409b80c234cc493860f04220184699860f034a249c04d41a5834a1402169c0611a6614bc09cc061027224820cac6b103290a5e244848f12dd069647081a481370ddc04d892080c301841978fc6848f08f430c42418c7a1cd41c140619b120cbc120806105860b0413383dd048e0bb417a813f0d2a1a646a98c99004a0a5c16986190bfe14a4661889b0cce15dc37042d38c1e14b4154c5e100350a5e042813b0c79090619782971cb60e5c16b824505520902168c60f03e90aa614b8e5b0552295215dc0850be218f2154c06114320a5c1cb82d905ae354c15982a90c32396c4d08526856704fc3aa819885530a5c50c832f072e0b5c6a982d90d3201843078615022a0aa4156c08700350aa61e687551a8d0a9e7d3863c852f0cbc7dd429584ce09a2149cbfd18021224612428f9e5a100c69e428788063b9a140c2a9050509e631b8639012e159a134c33307110916161860d03e908c6421801a8443018c1e9420d866208841c24061998e01820cdc53b1085063675b8daf052a3b6a098c2451a4501de7688e0680c32484352819b00c20cbc1368f8705ea1a5434c80550261018603b86c1033614b4118818d065e08f430580611932009403183f50bc20864106422f852e08ba132c5f30809091677a83ff1df1066e0cd83311f8d09061988388833701dc118833104820bd407f819b04ca365c52a84f31f1a226c2bb85930daa3a541d682450d910996198819b0d82149c127c8db0709091640e87bd097e2702120c23d046201da11cc2b50ee640a4816878284631b040c6861880ef0ddc03b406193620b54030422785aa1afc18a836d05aa1afc398422185de25540c4420d921a0d7448d4007808200fc00341f58c5a0e0a04dc07702720cbc04d41ed8c96232422841419e8242ec09682f48137) (ReplayFast.packedGroup 6 0x94639b8cd9155e24cc3cc8ada849b379466c8827145208ac54f4247995a09162968ed88483190c0a0842084770d7c2ef42358f4a36c2119ca77094229d208fc11f06b2239a117c96b051d08b63cc8abe84330b0415e802701a5082e67083590d2105266a181488103154c04041c9895234720a2c33b028906160178ffe827f27446b4894481a3285c50989e9142901c666c8fdf159d00c680388808047065403884830d7a0dbc011803105460b0c3048e588137072439b4095805e0d6a018cfcb00e1008e0188071004604fc1e2900507961a34105832506de1af4241888313660c5c7c081e909c100c6068802384161b0429d813f0046184c018820b075a00bc0c286c88047008c09f8f8911ee190404d805905660a0404a409b8d82082c038813f0c26149c01789951f120c940c8888320ba026a105c64104161a84767420b80e20dbc547802283c71a4c116407180e200bc4e8407180e200bc30981a5928a065c1a683591a86123451b419791da05220cac02f1415061640e87bd030a06541ac820b03c506561ac8218830b20743de8aed032e12340d240318c8200c2038c19500e206120cac02f032a08bc1a6835904aa122c51b41c986b20722117c6ad0d86208c11781951b6e1fd40178737046608d40d1802f08260d3c2208609157508d60178ae515a61f1c3048aee8467283c2458a0c84630d3c55a41959b6e08bc35686c3103a184c01782310e6e18240ca423186b23b22117c641030a1a8467842278d42190467842199522235453d420d869a28f2105c48d053229ca0f1ca8d14fd07261a68a44834b263457141a3941e0d3c55741498292285a0cbcad9034e2b720c2c613005e0614419419595ea2bcc5758aa90b4212842fb8abe830b00bc1b4848b030a22b44d5418586ba39ea0aec36b13b1026e0ae809a81a3190446340238c8204fc2d688f71f120344334802305060aca068c65b0c0a0a0c068906482ef07241444171823e2392095c12b0d7605c4335817714221f4a0bbc57d0a7e3e5c06941718dc21b8c2bd853f1f2e226a0a0c6690cce034a096c5191a1104ae1b8866c8253144c4a441278ac612ea08fc5b50a3213fc48f4117894e0e1a07ec0cd019e0dcc430406d8db23e4a017c02f0c1e04aa017c12b066e05dc01782d50d7217146d08323022e05c2017c02f02ee157c09583370c2a01847b686b5022a006c0a0883f00da047c09381170a52068c7cb81c721761134043406d80c204ac30b86a5005e05dc2af85a3066e3db40a086b505ea0bbc13682d903c614a4036883502aa0622036c1290ffd00be0368177030a00bc352812b0c2a185c3258cf10dae15740ca812b0c2a05dc352806d0c2e192c36b855d211e33c435a81851eda0184294820b1256047c10c80ad04da3592036c18500da188c11982ec80db065c096806d02ee061401780fd032b17140d240fd82ee06141138ed705ae1a6434a8219023e24ac0cb812d00da00bc03083cd048203f413681950aa6082c0568d64832b0b5c34c811f1b5606541068338844f065c096806d030a00bc0d2c22f0481065e096802f00c218540d2823082e30964697412d82ee15640c2812d032e045c0b8811f05aa1bbc12c8f4682e305dc0c28559025a1a946788197022e049c3208ec500da089c176869505ae21440b881c71b363bfc13b4227830a0f3400d8619022a089a0cbc2ef05ea08ec0ca406d82ee06140308d071ada1a0c11a823b0036065c4eb848b00d90906149801a847b18ec31a86691f2508be2948f6c841702ec05f82f082e3094c155817083db3d7c7e286e283c7068c0e241c985061cd433486e2832b07240ca412b80c204aa0d5cd49035a0794373418580c20cdc095c02f0489008e01280230cd2199c141842b0c7504060d581e303ca1b9204dc185013500be0808931020200bc0f681768213010c126402f820208f4030802d045e05dc34188f71f1200bc0938108805f08bc11e868311ee19042d6900505e61a5401786370e6a1b8a017c6a505e61a5434d8d13073600bc333908f041504261598755050619a4302410182021834123825102560b5408486a504b2090435e86ef1f3234820cbc3d11d961d540cb420d895e0832019c03307a6115a04ac279012a159c1ed803a84a3040431f865d0776091e7a3812b80c200b4080865d0c7e0eec09542338cba18fc1dd412b8202018401681090c460bb2041c08301a5040608081090466091c09580610a21091e080824180c21e4a119ce6f02ed04ae08082d5021205dc2e2812b0d7e0944448831503ce0c1a095c10105aa0424176822500c2205c3f5886b1de61d7a080c10100c200b408486a502ee1564120812d02560b12096c5590ae621e467a886f007200946ef4101821201840168177046604042af8dab025908ce030802d021208cc0bb855d025704ac683829d206e0bbc51c826884670184360802d0466190c2128dfe8467153c360810902ee04ac73481c504663c2c0c4852e8213042419a86c1052a04242aa831f054e0184016899302560a7481b8dd71d9607140d186951c6a08ec12385731bbd0a9e08483350d820a9c14ac29502ed0a9e030831f005a1a941534109863e018419a81090d4a0b16016886b116a0a9c03685110b650426030886b116a04243a983b900350406080886b116a0d1403642bb84be)) (q (ReplayFast.packedGroup 6 0x9cc0a28ce28467055c0fc82f703a2092c1398ce3061e346a116c6df0709086619d84770431075e0c7822d06761d020c7c233031e01e4193814582aa1d640108144831f0cec03c8189046608b40ab81af058241d4382871111f6090c0c78093037e1f54331823908ee3a6c79a8da3072a096c6cf418f848623ec0ab90750e0a1c44381822d035e063c36f8247049a075c120424d9e6a36520ebc23900d2075c6fc424786763a6a0c7c24311f6055c83a870d0f721c0c8638fef067601e40c784f303120474119822d0ac206bc1608091015a1f54331843508b611dc1238e5d1c3a3aac24881d701ce20240ce84e3053d091e19d80790312047416080ad02ae41d438187a50f2a0b0c74c8ea1086a0e4c77884170c9e14f2121c15720ea1c243a5833b035e0ddc0fc88f5039e384c0ab90750e121d2c0d7837711ea23ec3828711067601e40c48233045a0b0404981bf0faa198c23b8e411e6a364c6c6839504b6361a120cf351b0908e67598f351b5108ce19d8a4a845b0cec04b84730433292c3ea40838faa020a109c213005e2b42109c34d1691001e201800700f9057e0af8de6841701bc04784652015047e08f81ca83df34ec69f853519e507b6109802f0485066e27f886682e3204c7be414d88a20714054413f88ba10dc85141319c5e10d46cd412d9fde1e54272846b208a103a095c2a11f3d030e46084030185047e67b8e9082330974097868d0a9103a635c83f680a31a4c02840d19dce11ac77640c79bf60fec6fe40b5a1760134392409b873216c203ac881086101c61b6838480a31a5c34d8d20806700cc510834f158100ce1ac858a803f007c019403d80921cea01ac02f00e2025401a8721115236dc2bc87a2806b025401a86a300e200f41c382b10abe367402886bb027e1b8a028c095006a1a8c0388297007a009c2af8d9d1b1e1b0402880cd019e0cfc33786930dce079444781c680a30e1c14b86a30abe36746c787d5057a031c19f844d0d26231201ec09500e200d46c7837300ea047c01e86bb00e2025401a8d8f06e601d408f803d016a0e241b980271b1e01446b1809b018e09d408b409b8abe113445f405186e60dc42af81c50cca1eac33586e108ee0aea01ec0350d460254038855f1b3a1b2440e87eb1b1e0dcc03a835f052e12cc21a837701a2233c77980510b361aa441187f5103a026c074864f0efe1d1c01e85e71b6a0ad43ba879081d3206c3bc881d1d920d640988aa9045a2baa068c81b0ef2269c49e8aa515d21e6455d40b5812a01c401a8d8f06e616fc10c837f018e113405a84a308ee09cc15640b5812a01c405a8034818f157c05c81c70232358c0d6857b083e33ea05ac6a30abe367436085bf0c3101d62af8121106e07142268d63018d00f63fc8359051a2f4439b403591ae04b404a80710b7e00f41bf8035120609cc1274035816a0dcc10c837f0abe0ddc0d786c100ea0344226812b158600d4119852b04163c9c7388e9d01d23b1c13981cf1e6e01447088d3c825706bc36081bf0a56082c7008f271d3a390c027827308de34f2068c3730abe02e40e380ef1aba07bc0d640b586e6086422d82c106fe03042af8377035e1b5c7ca814d18c609040f6827304ce321461c8c6f011a010c4108c5b00ea055c3a181cf1e16318203acefd103d00f646b812d012a01c42af86c10b7e0e2470b81710da2190c323803d014a1134224889b025601d404a86c10b7e02d40e28ac310b200d47aa907f0a56066c2df85bd0d3a1b7436d83f508f902d604a80b50d8216fc0c981bf0a5603440cdc6bb0cd61b8423b827505510346360852b0d922074068827519a90346098824701a104c63fc83590e6e24b449f82bf127904ae052889b01822e2c2bd81bf19f604ac745403d8c863f14323855f1c2e0e2405a837306ee06bc36080b9038e357c42c80ef1d22357409a81ad007a07bc00d85310a2a35547be825f0c320fc409885db0ed608e47f3819a83df107c2284171825a1b0403a809500e2235c0608f9502e2157c0a6812d071202d436b824d014a226c0f686c10d922074128864d03de026a128c3770dc211cc23b852b19422f8462f8c69191a329403781d1197509362af8377035e1b0405c81c701de3a4409a803d0a6214546218c5f08de31a20b8c37302e20294120889a82e3157c0b880b884770474429423389ce357a0b7c16f0a26146456f4231846228520b8c1c701de357439981ac825b01c404a88a90ae615dc2bc8219070e226c05287a2825304b40948b5e80e3093404a807109e63b6436083590466172c0b8423389e63b642c2413f8c9a04fa038c24d046601c42df8095049a09446c7864b0b96274400d86c9103a0d6440d87790fd621d424582cb12522a2454d823b1f450946364881d1132215a126c1a300e225e42df848b0035091e1a6891684670d6473b40e984e6210a05ac0b501d20712038c5bf00e21a8c04a855d1d8a08cc656801b0c1a23844e886ad0d8620743f5824706b2094c66c8e76848f1cdc66c81a280e316fc36082330b8632b400d80750c1a274435686c3103a1fac0388359024622bc12940718fd61cdc038887115b108ce04a8cad05861b042df8559070e16441af801b048e1a8c7628ed90c1a13cc35486c3103a206c3f58779049a0944165835904a6167466c8233101d094e54c887514f1) (ReplayFast.packedGroup 6 0x23440cfc0f91ddd03760048ca71dcd002606a8daf01123a1c0508eeb0026067c7728009086a10e4774839b1e2606842998e610366073c1078863033a37bc06e80e71c5605d482e420f88be01bc7dc400988be3a1c06a8daf01423bac009806701761d843d987b120121e9c38882fd1bde083c00483eb09be38ac0ba8348841f03546d78e8705fa37bc05d809f048606bc0d9853303e30abc730419f9d0e03546d78067087a012c3b087b30f6240243c687111c9636d4714809f1c5612cc6f781af041d028600981991dce07c46d7819f01423b9421e80d91dbe019c1458eef11a21ec43888250851701bc22f843d04ba3a1c06c8edf0112433c3878250848f091c1df40a1833e3a1c0f88daf01120664773845f00de004c02c80a1086a10e4774839b1e2606841e785331cc2132c0e78def1f72218a050c19f01b23b7c0f88daf03323b9c033828b1d6e1cf438c87b911a20284777428b80ce175400d419f802607c40cc8ee71d0e04266d78d1b007e117c033810903da1c4c39f87490f521ecc0de8ee5033e124449b84350872099673082539e363ba20cfc5811f0214cc12184391dd2150473081b3039e07e41a5819e848702ec17e809f119a0a020dec1bd0ec907c6009806701aa346c0f690750026066477380d503da08e4772845f00ce1c0c385870d0eea1ee412184971d0e035c76f845f00de019c29e82411dc61b7c77781f11dd2184c3f041f180de37e40f88f0e8487004c0cc8e8701ae3b7c773845f00de019c3398eef04ba09061af837b219e0e0445c42399d0e035c76f80d51a363b9c22f806f00ce02fc05e804518ce01f42ed87030e1a40a43d287b9047219c43398eef0dbe19bc771861b03a643344468edb0c623ba211cce8708be01bc0338e79092e3ba42c081691cc2022c0e7900a83db3a1c1218d1a8333004c05f8c7d04ca0b8a009c01300333bb42c38e8680273bb41458ee7002636bc7438019011201bc2308067017e07544a3900b1f6e1ebc08490170922346c21a8439087a03647748ee51dbe0164129410980f2019c05d819880333bbc00c8edf01b201bc0844199a05208e2084ce870112019c05d89470e06090200cc08900de019c33983791d0d004e1458ee700de3bb403380d71dbe3a1c0098ee9011e0064777867306f1006677480d51a363bb4033810900323b92084c461008a333200ccee9011e3a1c0ea80d51a3601bc03380bf017a006441483790bb619c433781990035006602f8ee91d0e035400c81090baa07b2084cd1b02123ada00cc06f00321c0a009ce8703aa035c76f806f08c2019c63e82950922125c47984350ce23bbc14e8edb219a004c8048298853b2db41d785ef1101004e06b8edf00de02fc009838d1f6e3b9480b805f04a50a6603380d71dbe23cc7778461092210d44ba84970ce23a1c0ea80d51a3602fc05d8c7d07d6200427285db1c560ebc76d88e90fb615bc29983a708561a7401b86bd02a90a5674380d51a3601bc14a428b9dda019c0068daf01aa035c68d8edf053223cc1458eef1dd2007409f8ee48533346c0348e87052b118403387af052a0c140ab862f052f3544730429580d21ecc3d79029128e000c03e428b80ce23cc8658eee801b3a1c0448eed08c2019c05e82950f4a251c0348001001a346c06c8edf010a3ba421c8781082e0a6c148861b1d6e0a2c76d429580ce1ebc2488439052702147744067817e019c775840708023b94147c39d1dcd0a260358e2a850337bc13ec24b1dd1019e03380f900ce02fc777827d073a3b9213ec27d1dda118c2048d1b01b2035476f8daf1d0e19cc21e82510b0e1f1213ec46300ce02fc05d83e3010a3b947748f7d0812023c21b80371a36036406a90631d0e3b7c6d78e2b04a201ac0e8901080cf084477380d901aa01bc22f83fb1dbe36bc7438ee50112019c38882799f6e09a60e781d1023739843158e2a8143036476f806f08be3a1c06a8daf0112019c38790cf1dc6028408d425d8dbe3b8a12cc17d1c55028674381d50141094e1cd8b6d085a0f4476d861b0baa09f475b406780b2094421a84391dd20e6c03383cf099637ba128c73d04da3ada050c05901aa36bc0448e8701b23b7c22f806f04a23ba41cd80a102ae060c0be8def1c56037c03387130e1e3fe4867840f1dc6046e36f8eec80cf08b403385d51d6d028606a8daf01123a1c06c8edf04da3adc024829b0fce1c3c05086eb218a10d46f781af0235094606a8daf01b23b7c22f806f087209b475b804905363f0a127c1ed1db5093677283e31dcd092e0d781b31cc203bc42a42478b7e006a119cd1b1d0e02ec119424382ae18bc0b2905f1bdd090668d8e8704733b4c119c1570c5e05941a48dee845b0f4433b843505fa37ba10cce871a3618bc0b28ef71bdd07ae206907283af17541e641a18a8239b20c7c38f08760bec402809e828b060c089c4cb1ab900e61398219064e063c19d82c30582068404388fb03d600bc01381450cc606247ee81130242075c242867700720b7c7b4836483af0f3430a85d119e2149a0c7c1d7031e0cec1398d0083af063c19d81d704e634e410cc219064e009a0ebc1d7031e0cec0ab81af06ee08b411c8ef104661e6c3a581f903a609cc69a423984e635042f1825b1a3508ce0f5833b03ae063c0ab81af06ee3bc43cd879d0e963f2411981f903a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4006828300123b6a024cd511cc206cc0c78292802b03b408984091dc9004e03c81651bde3ed43174011805e04d2006ce611dc63bb40068ee500c6132c09a82e90d623adc1c5839b04f60fac7748edb0f2e14d44b987a70c36106a006c38d11420faa001c07902d63bac0f681651bde18bc034815700061c1c0f08e610116079c77180cd00b6024477681d501da0bdc16d82d50d1a04bc09a838b035e020426582831db60d1c0048b650a6a3ba41d08ee701a217b437d4009868e022c2b481d880071a6434a8144800302dc05d80030d2a3a1c0008daf01aa346c00681af0012055c0b282191bde0b5402d8118801300046d780d51a3601a40088eed001211840018067017641d43818f15060a3982006c001002636ba000c0111dda3a1c2c3846100ce022400684910f621ebc3888015013e00044a34015802a37bc7438009017606bc0d981f0801b10f40068ee4802b00447768e870b0e1184033804703720054772800d1956027a006c009017e10d421c90651dd100262998009001a39840248daf03663a1a024c01100061a6c299800d0a8a15447308009035e3a1c0d880af1bdd003600481af000602ec2b240099d0e004c6d780111dda118400180670b0e07540068ee312aa38ac00a8ee5009215b43ec87df1ff21d3c69881fb1bde18bc0b080091dd501260088eed017e13941474015887a32ac676400d80223bb40ea8587002636bc00180bb001a07ec4a1815706f63b7c06c862f01ee053a006c0111dda07542c3808908c21d1400687e700de3b9a009c0111dda1184001806701aa035c68d8edf1d0e01a400989551dc60dec4a182410e89004e0088eed1d0e161c06a8e2b0c5e11c43a490290029004600180671d0e03c40088ee50092346c1198de7008a1c0c3828709218e1c443a5809d1cc2004c6768e1103f636bc2c080d71f023b7c299837b033a3b8c0738056802700447728067009208cc68d8de70e1a1ee4384874b00063a1c07880131b5e035c76f80b11f02160447981ff1dde0dec12e40b1802636bc0088ee5009208cc11c8d1b1bce1c0c3d2853302e60a4a04ec0111dca01241198d1b1bce1c0c3d2809d000602ec07d81a9096202c2009c0111dca01241198d1b1bce1c0c3d2809d1d0e000c05d81b30026398477480fb035202862998172809302747438003017603546d780dd009102760088ee51d0e019c0d7809d0142036406a8edf1b5e40cc21e8ced08b21c643dc88d11dde1b7c771838106f62dea050c09d1cc206bc0088ee500063a1c07880671a3608cc6f380450eca1c0c3848e111b5e431c3a580d703f63b7c2c0837b1f023b8c2998955033a039c715409d835e004477280031d0e03c434a869b017a31f404e8d1b046601a46f38765205236bc11c80a51e463ae476d8ee908ba433204ec1af0093004477280031d0e03c434c869500ce02ec63e80d901aa3b7c6d7804b087a33b405087150e2e1c643a587750f72234477786df1dc60dec0fe81f90572055c243886505123f0a008c0031d0e03c40088d1b01b2035476f8daf0112012477583e31dce01bc22f8109001237bc02380a120220272084c00301760422024c0111a3603546d780031d0e02ec0248109835e03760d985651cc1012606e80111a3603546d780031d0e03c413f874f0f720424024839907363b9c77484390ec1042606e8e87000603c42c480111a3603546d780d91dbe028438d40f183a60744771805792aa38aa024c0d51b5e000c34a869b016e31f402480471d6e37bc078805681bb3a1c00186990d2a02ec63e815702c22194715401383720372008ce8702aa38ac0e88079046601a400183e31dce117c08480132052433476d821f0332023c0458ee91cc203ec0084199800601e474383e31dce01a40aa8e2b03a2117c11980132052433476d821f03321cd4771419980f23a1c1f18ee708be08cc03490cf0e0600520aac079046601a4743800300ce02ec4aa80f702aa3b8c16d81991bde01041f1807d1dce1c0c22f810900220736774808f219d066600180bb01ee055416a89551dc641747438067016e018c0bc868d1dd606640d78137078a006a0ccc1d307cd051663e815710ca18ba058c5330161028600186950d3602f463e8291014102c60b98ee881433c8c76d40159a36004e0339074801300bc07881448007092c77280a11dd6002468d820f1b5e3a1c0b5858901ae3b7c034801300ce02ec05b8c7d03323b9c22f80151dde19cc47981cd20921ebc71580030082010c86787e707b237bc75b8ee3039e03b41888e6106ca1fec29f80b0802b028477580091a363a1c0b5806720ea083c6d780a11dd6002468d8e8702d6162406b8edf00261c243a586df002a3b8a125c0a11dd6002468d820f1b5e3a1c0b58589002608e4121cde70e1a1ee409f8292846b1174774420f9d0e002468d803f01423bac00980670b1209bc0b587050e121c34388874b0f7224dc730820f1dca08d421a843904a508d603380bb05fa027c2488def08ba09f2107c0091a360284775803f00ce09bc38687b90e0a1c442c48013017610f4676813f05fa0a0206ec24b1bdd00260508eeb0026019c05d80d51b5e3a1c2c480dd1dca10f400481af037206cc6f78e6104960abc774853308ba08d40b9400981aa36bc06e8ee5087a002477380d91dbe019c67687190f72) (ReplayFast.packedGroup 6 0x1140c889d5000a37bc00081b9036236bc7308053015638b403c4045800a37bc0018d51121e06c47304011808a09ba002c095000a15642cb800300923b940088daf1d0e06fc73081cf000a16040d781fb0e9240a46f38d1b000221fa024c0111b5e3a1c0df8e61039e06bc0028581000607ec3a490290096012468d821120e901260258ee708be3a1c0028581000606bc000809b1dd6165420080491c5605d482f404b800a1564000804b1a36026c2cb404b802236bc74381bf1cc2073c0028581000606bc0fd87492052012c83a4051886a111411a8490809700446d78e87037e39840e780050b02000c0d781fb0e96103477584cb0101004600281af0b020044772804b1a363a1c028803f80063b4c01f87091dda1d2c6b8405191520f8c108404b9d0e00140088ee50002026c77580990ab206bc2c08003038e012c773840108be01247158175009901260e8847109be01243a2404b80c6019c09090ba8023004477581af0006000443f87651a3500461d680050ab231f427980551c56012c02b8d1b002205d41958051099d015e73080050b02000c2058ed30e121d2c49b8e868097015471580ed035e078474380571dce0ff41c6804b08763ba402d8d1b0612202c776405b82ea3542025c04b0006127c2b88d1b0966004202bce870126015471580ed009606bc0028581000631f402b8435013e1c543a581fb03aa074c7768ee308ee3c2c1f98955062204745638db90636062a02bce870126012c0d780050b02000c000843d013e1c3c38a87a50e9607ec05981d503a63bb477184771d721f743318ee909a6435202ac1af00aa1c546764055835e00142c080030e9611c474340498f2a3fbc1f58017028d00fe001803f1da61c1438487110e96027c79a8937086a0992008c0ed00aa05d4008404388ee05a40f28ee9014215fa002ce8700860124000887f1a36001482780031dca06f46d740498002010c43f8d1b009200147728003035e015c3b28dae80af015c0d7800100b606fc0e08e6100ee022c0e7853d2042000c68d80691bce1c0c384874b03f6121c3f3407790da410a024c0430092149a021c0491dd63db429d400580ee3b9c0028eeb00863bb426d84010425010e00280491dd614ec28680771dce1004109809d01d20a1a002c043086a01242948e8702f238ac0e880010136346c03b8ee7042200142728eed00363b9c00185d51d6e3cec38290290e22082c7748ea502d236bc7518e608087000404d8d1b009214a474381791c56149c27980771dce01bc03183ad01fe000c63e8dcf079a0e2c1cd8ee9011e1194108800509ca13a42718611088612fc3dd87cd03ae1b2c75b8cf900863cec16487030e0a3ad43ca87a50412200437685a101ce14e420d409b8306013203bc063009231f47028077013633242d580f30d6e14ec0b6409b805e04da03bc04900c60e641e78e050abe413403b804900c638142e6839918fa03cc2f983f480ef01240318e0507321bfc1e780771cc2022c21a8003026a02bc775809b02ea09cc7438615062638ac76f8a671dda01ac6f8409b81363adc7758399086a346c02183131dda11842c181ea815f01240d780771cc2000c00083e310fe05e47768d1b1c563a1c23f808193521c2400190711d6d01de024806780c6381404980ef0fc60e641e7864900ce157c0df86092019019e0318e0507320f3c324802f0721012600180491dd6019c77380af1c5602c403b8963024a04840ae407780ce3b9c03b839900923bac2c183131dd901de03b8d1b00923bac0338ee71dca0204001824280ef012477580671dce02bc71580b100d63a1c2c481d1119602ec77280b70742072403b8ee88177012477580671dce02bc71580b11d0e162446581d100d60e6405bc27302763b7c77788f308c61bda058c06b0002101c2068ee51a361314266826d04e6007405a8eb71dbe3bbc0908e8708c619cc2c481d10dea36bc6f68435088a211c0478ee8815f01247758001015e101c2068ee51a3613142668175016902be0248eeb00ce3b9c0588eed0b06000c4b18121010a02ba058c3e31baa3dfa057cee91dda13ec5f1884f1ca9019e0248eeb0802084c03381251d0e162456a834d1699027626f806702ea38aa040c5891d0d01e681c845080cf136c26f8eed20be38aa024c067086a0122033c4cb1dca015c259800300f2060c033407989963b9402b84b30006000441580679a3601146f387050f1636d41de8ee7071e0a4a02bc001081221fc68d404989963b94259800300020124773887f010a346c7748409008a379c21b838f00ad01262658ee5096600041fd838d009204840bc8183054a38ac7438d1b1b5e01140af843d00af42843824049800600044ae843d10d236ba001c0031d0d004e63e86d68013124c04f400382ae00040018d1b001238ac0ac80128013055c6a88008802720ac6f740098006346c0ab80010012004a00ac00100273a346f780011cc206c47a0871f1d6e36bc1398edf1e8a17f477140098006346c0ab80011055000e001807902ca37bc31781570011003621e8570801303b43778150800701e40b58eeb03da3bb40b28def0c5e03b40ab8c7d0d2a1a640018daf007e004c17b830d05b60b540898ee5002a012477380d1001a0a5c01f8eed03aa06cc0c780091dd1003606688648013025c0c98ee31dda)) (q (ReplayFast.packedGroup 6 0x36bc0db801680270b8c23b8f7d000a21f4022860f0a4d001e00380191b5d001e0098e87000e3b940028def0006000401b80cf08b611cc776801503aa161c0fd81af036208740558e611a3600846f381a90e0614cc3eb856e806f010c01b8d9b1a3500de22f80071dca0e34037803f008e158474380051bde013c20880031bce319c3818795218e060435780370b0205a4730808b01c2073c0d88661033a1d9c3748f4d09420b342d28f9a806f000c0038ee51bce1c243a5845f00de011c7438097000a37bc000804b00a639842a081a1085e00dc0a081aa80a7022c0e781b11eb9011e74380051bde000c77681d50b0e04f400ac0430e8a00fc00180071dca1d248148de71a3640247768e87000a060402d8053025a0054715403f800e3b941fd8042801f09cc76f4007800a37bc00780071b5d003e000800e802711242238012803300146f78007800e3a1a006c0051bde001e0dc8006801315541e64007807e3b7c00c8d1b001a002403280051bde001c0708e6101be38ac00185d5008e195c148824e808f346c032809318fa0844206839913523bac1fa8d511e1613040a5403f84ce002200cc26d0013002475b80051bde001c0708e610126037c715800d008e000c0008273009a3b7c0be829b218a3bac74387170b121c6c039877503aa3b8c15b8eed0cc6018a004c0091a36000c081400980ce346c0028def000e037c71580e11cc2078400680470132000c000818d0cf201ec38287111e6a3ba403b84731dda00fc7434007800a37bc0238003000e3bac00480810112346c00c8ed281130024042800d000e3bac0048081000a37bc02380031dce022421a808d02221c9c39790c70f96026c77684db0b06147204dc39b000a37bc0d0809a811b0024006839b011210d402c839e81133b9c22f80071dd6002404080051bde011c001809f0e261c6439587b90222124427a821281031004021c0851dcd00260038eeb001a00146f7804700063ba421c809f0e261c6439587b90222002468d8043080214247738f7304e6007476f80638ce63bba021c00d000600146f780471dd63ba421c80091a360164259809f0e321ee422e80990922160c27a8eed116e3b9c1cc848107a60f3c307864910ee2052004c40d093d001e0028def008e000c0048d1b000e3ba478e8f34800f002468d80051bde011c04c8003010a3b9c10880070033018c32b400989e600341d680051bde000c0008059009a3a1c0be8e2b002e3b9c22f80191dd20e6c00481d1008e03ac1ef8435073d002600485810b0e3bb40b48e6100861224246853c808701ac0028def008e196200cc45f00d6011c04484390726027c05187130e1e1cac7fc86f10f4a043c69882cf082e138c27485a91d69005e0068e87000201340be8e2b03a200146f7800307c63bb404285871dd210e4075400d800a37bc02380031dca1d946768d1b0e261cac00684071dd6005c136810f05ca3ada006cee519da1c3c3d287130e56000c3b28d1b087a00146f7804701320064775800d096612d400b810f01023b9c022808504263ba422881731776274c2b181c300863bb2040cced0e261e34804870f087a0224037838d0302085c1df86e90d5e08a41678ee0802f00146f780df01c2046a006cced0e261cac023800d002e044200ccced0e261cac25b83b3002e0032004c0051bde011c00180191dd600247728407096e33b40068713002e076a004c0191dd619c40028def008e00241cc80811dd210e422e809f0e321ee424a860d0b0612047764081810a002600c8eeb0ce200146f780471dce100422f800908723ba41cd8e8708be00146f780470802002421c8ee9086a000c2c490510f6a1d2c0fd893703aa39840d08eec803319c40028def008e020477380851dd210e422e809f0e1e1c643d287b9092a02341f18018811b16040428ee91dca05cc299801905c611dc0a1857e810319c40028def008e117c0408ee5087a0fec0044081810200146f7800300020134743817d1c56037c0e8808d1dd210e407580a30b0212cc30b8526811b00146f78081000201340be8e2b01be3a1c02c804700060e6c309822d07a61c4c25981da810319c40028def008e000c68d87651dca0204769849f0e061c3421a8439218e1ee477480851dce117c24b8581011a3bb40b4809b9e26398429988631d0d023640c8e868103000c68d87651dca08441cc820080ef021410840679a363adc0018cd31dbd00fe0028def0372161c01f40638e0a3f441ac810e80b713940298d511c55015e0028def00060004039837b1b5e07fc00781cd0e890156139800104da016485d80451dce084c0298eed00aa160400086df1dc6015c2bc84e080af3b7c75b845f00de3b6c103828d00ae124421a83cd004618545384057811a1ec43db87af202e1dd43f3904b06c60ad202acedf1dde19cc29e86130cfa191c1e6405389b6139412c8eea808b01141cc8cc908da3df2025c0051bde000c0f481e51c563a1c73081b108e101160228ee50b02000c743804b0486346a025c005010a012c715862b02fa0052025cee51dd210dc22e808f0b0200146f7800300d607440758daf207206bc7ae40499bce420c09f4045800a37bc77280011dd6011471580df1d0e16540e88167037206c46d78e6103ca1ca42cb40459db216547438ee51dd6101c0028def096e) (ReplayFast.packedGroup 6 0x5fc61d8015185901260208fc0808701047e0804107f630fc350869f0c3217c462384630bb6101c621802b1866008413b8c310092010c61681d1185d010600d802b0d421a8c2048403008231fc64083cd1f4a26a400e8435189a31ac6418673143901062018409008209ac64886a31352324a020c40d081200ac01086a10d3e1a8c13b8619008231cc6388c7507323e9400e83e3009208846258c7918ee3164629846303be056a020c5db08061034204869f0d4641e47f2870320e2055c020852d193901060ab869f0d4600c42968ca080631a8c35083cd0da61b44018401b80560084350869f0d4630dc63d801b0e063f9400c84090806322464589a90c323a9c636401b80421a8435180510b7601fc83a8c6d0082055c62a801b190d0146010905319121b4c35086a30da2100c1e68c8b00633e94416402b806217d4028825f0055014612f8c38809f00846458c9718ca3d1462840498d3e1a8c0bf852c80631a8434f86188043008401886d1010a1b4c024882d1f4a113a024c6a10d460f341388c91006b102400c403184e200ae649802788060062011c69f1bb100861388273187100660178254801f04cc761800f1bd1001e0038194801735cc7c54007806a00bc00385e506b5001e00580350d42013c01780231276001c32085ad047a12e4018821502ee26ca003c93b004e001c01a802300161a84027802b0aaa025402e8019042a0082015c0070d8202540158244800f00bc1ad8007005700d401182671c2d001e0058035004608dc11f802b06de030401082250c26001a010c6a1005e363c2ae85470bae173c26a80f31a05001e01780210d922074003819712f1001e3bb800705962742015c03504c6008a010c16f069a04a2005c095006a0084011800b0c261aec02782270ab2017407e80511dfe22a436e8386804300d40fb800b805e0d6c01a85e50046002c027806d0cb61b6c131400b812a00d402980490d7a1aec027802f06ee06bc2f289d1135e052445e80210e6e068c005834f1566049c55a400b942a284c209800a804300841a682cb06b212740158a4480a700bc01a835b0bca0692028c1c7135a072a027c04f006b00bc49d80350b6d00e601c8e16809f1a84027908f0129013e32485d30045012e00189ab020e2b62024c6451b1e0252023c68b0d423f6a00ac01503b9011600a90ce80870054469403f802a20ba01dc6cd010d00de118802186b2083200dc3c905d61d3200cc5590d261a6c03a801903c60b1a00cc4ab0ab23b642618284802f113481981cb01de044a00ac02f098d001e1a682e7117a042c003401384e2021a008c2a30255001e0178006801f244c1db83b9045e277c0828ad8801b1f045ec400b8d56066a003c00306b2245a002c71f023d000e48a834f12590006743800d1b5e002c77280010b0e1584001806b00d201bc7158d1b1dce1c7c0be859504e6007476f8eef0ce623e43068cc8800700042c380071dd2119c0ea808f000a37bc00181bb1eb9002e0068daf0002161c0038ee908ce07540478003086e012468d871f0016101c1fd8eeb1dce05f41398e2b1dbe01ac668819e801712443da874b07f207ea000c0071dd200042328ee708d2067a000c001001a36ba000c00f1dda004c0058ee5002a3b8c0078eeb1dda0f8c773806f03a6001c774808f000600042c48f3f1eba1ee40d780511bd9002e00a8ee303a6003c77580071dd2023c0028def00060eb425b80111a36005c035800b1c5600646d7801b004210d410e8cbd118500860038ee9071e00146f7804f00060ef43c4878f0f4a1cb420a81110a6606bc0d8884f1cc1006e00784071dd5006621d80a2802f003c7758407001e3bac00a8ee3000e3ba404781d30022346c1c780051bde12dc027900b0f1a0ef421a843b1b3636ba008c06908163ef40084015801e3bac0038ee9000a37bc0018001001a16246d780151a360104024840d04de3b94386805f0f720144056401584e6003c0068daf1dda004c00080910cc63bbc76f86730a7a184c00d40139dd6101c200824c801f3bb40038ee9011e00146f7800300263b9c0378465001e003410883fb1b5e09a4772871f04e609b40be8edf1d6e38ac06f80151dc60c2c777867310220f846f54015800e3ba40478057091e41ac867876e801f000c0028def1dda003c68d804100fa1c0c0038ee900263b9c232806f011e005471581d10fcd00567768015001a36bc02f80910426004c77380071dd211941c98003000a37bc0078d1b008201f4381879507da1abc03784f3011e000463e8017039e03c40e98e611dc603d4785866306223bbc1b285dd0076080c37480e301ca200c7104017800e3ba4232806f011e1f9a007c015000201640068daf002e003c0d780a8802f0004026852100a9003e0068daf002a09a40038ee900263b9c232806f011e005c73081e5003211ec777800f0ce604c200cc0071dd20e4c232806f011e000c2bf85331f6e3d743d38415091a04c200bc001009a00140c980171bda07143b683e50271005e2259039032600140e24015800e3ba40098ee708ca0e4c77280150e0a01bc04780031bce09e468d4015800a37bc02780071dd21e2c21b8246802700141f184771efa0e8c00990e30089004e171860f002611dc7be83a3004a000400283e30a4e14bc6bb8f491efe15fc055818903ca))) (q (q (ReplayFast.packedGroup 5 0xc6c2d6801e808f088408985ad004d00c605284510172116442c86431ef1000e00183590219004e30a80090a3e012400987510799004e01786b51116011c018833d0032004c1c44049805e22a43f2403188f200c2023c6b50dca00bc1b78a0a806f00bc0048525000613cc6db8015008a069c3df87ef0b9200da004c00900920104023404984ea3db2023c5e10031004e1398012808b147c45a404380760106307811480131854004403f8386058c18d8787218100de1aa89568013201c0048596800300043194031800205c2016c00103e500ae0008eac804f000407940238002086a010c0011fc1007e000869c803b000445581848037021c00c400d8936003426e4015805e00da000c01b003200042008407192600c46484001802a000413a801d02fa008a000c01d003e009c000801500421b4c350868b0d121a3c34f86a30da20f8c04280190c6a113c29681870712098418c802d036a3242013c0010d121b8200fc00100421b4433e80150d121a7c1308046803b005413a8c948003000400dc27500290006000801b01f2324a00dc69f00321a8c2008042800300640108c8700360054350869f0c32098413685db0be200046378c9302a6081422f8401189e00fc64a871f02fa318c0e88c5a80371b4c00d8c930be20b8c2c9401b802a006433885810da61a8435186d100de117c1fd8c91079a01641e984350b26318c1cd849508aa1ebc1858045191d005600a8019081a005400c801b00421b4433e8401080e30fc00e8c3c802b007c0138c3f003200541fd8c3c802b007c621802b0d421a8c8608015185a416482e40158d421a8c1e6801f0042006c368804100be3ac433e83d31f8230c4620845d004230dc015801b0ce2032c61a90bf0dbe1dd400a8c3a8083007c61486a10d460f3421a8021186e006c33886d30da211541cd8849143a30c200fc01f004f006c01086d101f219f200fc019003e102400c86a10d460f34020401f8032007c20480410031007e0138ca10d461a7c293801b00421b4433e86a30d421b4c00f8019005631940248c9f07363ac4110884901b6314462b8c730cc606e40274049805631942c0801b00421b4433e843500d219c422e8f730f5e011436f8c968087149c64a402b8056006c01086d10cfa006407c80491fae1b4c34f86a30085012601586d30d3e1a8c62180438b26149a020cc9b080630f2015c6d309e6163c7d6401b8032006c01580210d421a2434f86a3008230cc0218c3d079a10d402482771862186410285db217a054c3ad8763205a3f2461487a70f3e3e947588c3f008e310422f84010726082c46683ef188615ac622852d0dbe) (ReplayFast.packedGroup 4 0x7ba003c02304ed000e0178003000d005629981ac8027107c00a4011895a0052007c02f00560f4a006c02f000d002e0148386800f001c01940098a860052002cf291e4a14d47354003801200640108043002615dc2bc80090a4a40d4001801121a1000e30b86150082002c004852504da1b34010801f0026163400c851f005e00340638005001e244c00182570456122c025400d800a04ca005c0090d9a149438f8021003e004c2bb80190a3e13cc6db86b5005e18543078261005a002c063905f10b23a441c4842b004e01141d485991c1629d4507800d1451002e491891d123e2494091800a805b002429280130b1a147c017800502190086004851f003e18541e6401f8012004c2bb80190a3e14946db86b5005e092400f80bd002200b40998031075a0f8c064804d00423dd432481172182040482e80c30d9a356401b890680430084018c02d003e002428f80130b1a15dc00c85251b6e00ec7b7844f207200c201dc0bd00321ad43218101007e02142198025217600ea01fc02f0266006403c814d004a3df401d402d8012147c009858d00321494017802d000a010a018c085007500b600480130b1a149401780170059007e004851f0492004c2c685770af214946db86b5005e034c04a80a50062005c43b841d0736011c0e1803f1e2a)) (q (ReplayFast.packedGroup 3 0x185430783890476000435a8115001e09cc00d4005801a00e41c28389054205ec846823b0abe1ae4038826704b609cc16e90430016002400a9033089a11240024009818a004c00480110445002e1c4825b04ce01c41c282a10cca024c0414007801a000e0008e73000614a2000c00100c20d6a000c00d1ce61b342ae85231f1a000438f80b504e642ec415800b1ac63fc2000c00d127639cc00386cd0c1e1b2c030801b00020fd2003c00d0aba410c006860f1ce61b2c366855d0996130403085231f1a24ec026801d000e072c00b80a6803b0034739855d0ba21b2c260801c800f001c0fa401987ea006a002c005006a) (ReplayFast.packedGroup 2 0x178a0b001a0cf4017835b0712099c1c48273001a185400680070072055c001860f071200140d7800106ee0f3400d8ebf0752002401a8dbd1d2e3ca420c8ff2801334fc6888d011afa32c40ea803c800b003406b80ad20360094307801880070034001800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29053 : (runProg 6 (evenMask 217) (s29053,get4 s29053 0) p29053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s29053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z784 u8 8),Z5044,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u40 Z1823 40),Z5750,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2659,(R Z7133 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4246 u86 86),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1049 u23 23),(R Z5273 u86 86),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u40 Z2033 40),Z6422,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u57 Z2940 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z444,Z4686,Z444,Z444⟩,⟨(R Z1364 u28 28),(R Z5426 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R (R Z6783 u28 28) u80 80),Z2249,Z2249⟩,⟨Z3339,Z7639,Z3339,Z3339⟩⟩,⟨⟨Z586,Z4887,Z586,Z586⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5590 u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5206 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5835,Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7199 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z270 u8 8),Z4342,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u71 Z1163 71),(R Z5318 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7452 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z479,(R Z4777 u86 86),Z479,Z479⟩,⟨Z1423,Z5470,Z1423,Z1423⟩,⟨Z2281,Z6812,Z2281,Z2281⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4933 u86 86),Z625,Z625⟩,⟨(R u65 Z1698 65),(R Z5619 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R (R Z5229 u86 86) u93 93),Z910,Z910⟩,⟨Z1955,Z6006,Z1955,Z1955⟩,⟨(R u126 Z2803 126),(R Z7251 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4470 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R Z5338 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2164,Z6732,Z2164,Z2164⟩,⟨Z3071,Z7518,Z3071,Z3071⟩⟩,⟨⟨Z503,Z4810,Z503,Z503⟩,⟨(R u84 Z1440 84),(R Z5518 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z6847 u28 28),Z2336,Z2336⟩,⟨Z3446,Z7783,Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z4969 u93 93),Z696,Z696⟩,⟨Z1743,(R Z5659 u100 100),Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5248 u86 86) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6254 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u127 Z2856 127),(R Z7322 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4562,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨Z2202,Z6753,Z2202,Z2202⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7582,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z553,(R (R Z4840 u100 100) u107 107),Z553,Z553⟩,⟨Z1554,(R Z5548 u93 93),Z1554,Z1554⟩,⟨Z2401,Z6873,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R Z5003 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R Z5678 u100 100) u107 107),Z1773,Z1773⟩,⟨Z2629,(R (R Z7072 u28 28) u80 80),Z2629,Z2629⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R (R Z5194 u86 86) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z1831 40),Z5765,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7146,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4259 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5282 u86 86) u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u40 Z2041 40),Z6502,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2949 121),(R Z7416 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z455,(R Z4737 u93 93),Z455,Z455⟩,⟨Z1375,(R Z5434 u107 107),Z1375,Z1375⟩,⟨Z2253,(R Z6789 u80 80),Z2253,Z2253⟩,⟨Z3355,Z7654,Z3355,Z3355⟩⟩,⟨⟨(R Z593 u80 80),Z4895,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5594 u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2472 40),(R Z6907 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5211 u86 86),Z873,Z873⟩,⟨Z1914,Z5954,Z1914,Z1914⟩,⟨Z2749,Z7209,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u86 86),(R Z4380 u93 93),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1171 71),Z5324,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7465 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4781 u86 86),Z484,Z484⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R (R Z2290 u100 100) u107 107),Z6822,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3413,(R Z7745 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z647,(R Z4940 u100 100),Z647,Z647⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R Z6945 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5233 u86 86) u93 93),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z7259,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨Z2175,Z6737,Z2175,Z2175⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7533,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4819 u93 93),Z519,Z519⟩,⟨Z1464,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1464,Z1464⟩,⟨(R Z2346 u125 125),Z6852,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,Z7827,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),(R Z4974 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5665 u100 100),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7010,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4196 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5252 u86 86) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R Z6334 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2866 127),Z7347,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4602 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1322,(R Z5385 u107 107),Z1322,Z1322⟩,⟨Z2209,Z6758,Z2209,Z2209⟩,⟨Z3317,(R Z7591 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z561,(R Z4847 u100 100),Z561,Z561⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5554 u93 93) u107 107),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,Z3521⟩,⟨⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z5685 u100 100),Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R Z7085 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),(R Z5198 u86 86),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z7157,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4282,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5295 u86 86),Z1079,Z1079⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z6538 u28 28),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R u121 Z2955 121),(R Z7428 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z462,(R Z4742 u107 107),Z462,Z462⟩,⟨Z1386,Z5440,Z1386,Z1386⟩,⟨Z2257,(R Z6796 u28 28),Z2257,Z2257⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4923 u86 86) u93 93),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u1 Z1668 1),Z5605,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6913,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3895,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z886 u20 20),(R Z5218 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1922,Z5974,Z1922,Z1922⟩,⟨Z2761,Z7223,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),(R Z4403 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5330 u93 93),Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z6721 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),(R Z7476 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z488,(R Z4787 u100 100),Z488,Z488⟩,⟨Z1432,(R (R Z5509 u93 93) u100 100),Z1432,Z1432⟩,⟨(R Z2294 u100 100),Z6833,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3422,(R Z7753 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z4952 u93 93),Z653,Z653⟩,⟨Z1715,Z5643,Z1715,Z1715⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R (R Z5238 u86 86) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1972 u104 104),Z6074,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2831,Z7275,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),(R Z4498 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R Z5354 u100 100) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z6741,Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z7548,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4826 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5527 u93 93) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),Z6860,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩,⟨⟨(R u7 Z710 7),(R Z4979 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u100 100),(R Z5669 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2598 116),(R Z7038 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4216 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5256 u86 86) u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2016 71),Z6370,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R Z7358 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4622,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5393,Z1338,Z1338⟩,⟨Z2214,(R Z6764 u80 80),Z2214,Z2214⟩,⟨Z3321,Z7599,Z3321,Z3321⟩⟩,⟨⟨(R Z571 u28 28),(R Z4859 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u127 Z1588 127),(R Z5572 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6889,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3546⟩,⟨⟨Z768,(R Z5023 u107 107),Z768,Z768⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5695 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2645 116),Z7100,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5202 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z5807 u107 107),Z1895,Z1895⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z7192 u28 28) u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z247,Z4306,Z247,Z247⟩,⟨(R u30 Z1087 30),(R Z5303 u86 86),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4771 u86 86),Z473,Z473⟩,⟨Z1391,(R Z5449 u100 100),Z1391,Z1391⟩,⟨Z2261,Z6802,Z2261,Z2261⟩,⟨Z3380,Z7712,Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4927 u86 86),Z615,Z615⟩,⟨(R u65 Z1689 65),Z5612,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R Z5225 u86 86) u93 93),Z899,Z899⟩,⟨(R u40 Z1928 40),(R Z5990 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2769 u125 125),Z7241,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4423 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5334 u93 93),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6727,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7495,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z492,Z4792,Z492,Z492⟩,⟨Z1436,(R Z5514 u93 93),Z1436,Z1436⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6841 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,(R Z7765 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z663,Z4963,Z663,Z663⟩,⟨Z1726,(R Z5655 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z6986,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5243 u86 86),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1976 u104 104),Z6178,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2850 u23 23) u63 63),(R (R Z7297 u28 28) u80 80),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4526,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,Z6747,Z2193,Z2193⟩,⟨(R u127 Z3254 127),Z7556,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z547,Z4833,Z547,Z547⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5535 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2390 126),Z6866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R Z4995 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,(R (R Z5674 u100 100) u107 107),Z1767,Z1767⟩,⟨Z2611,Z7049,Z2611,Z2611⟩,Z3753⟩⟩,⟨⟨⟨Z141,(R Z4228 u86 86),Z141,Z141⟩,⟨Z1032,(R Z5264 u86 86),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z6398,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z7377,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4661,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5419 u93 93) u100 100),Z1355,Z1355⟩,⟨Z2245,Z6773,Z2245,Z2245⟩,⟨Z3327,Z7614,Z3327,Z3327⟩⟩,⟨⟨Z576,Z4866,Z576,Z576⟩,⟨(R u30 Z1609 30),(R Z5584 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u127 Z2437 127),Z6893,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3572⟩,⟨⟨(R Z779 u8 8),Z5036,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R Z1817 u107 107),(R Z5705 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z7122,Z2652,Z2652⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5045,Z811,Z811⟩,⟨(R u40 Z1825 40),(R Z5754 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2665,Z7138,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z184 84),(R Z4248 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5275 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u40 Z2035 40),Z6446,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z2945 57),(R Z7404 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z450,Z4710,Z450,Z450⟩,⟨(R Z1365 u28 28),(R Z5427 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R Z6785 u80 80),Z2250,Z2250⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z587,Z4889,Z587,Z587⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5591 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u40 Z2459 40),Z6900,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5208 u86 86) u93 93),Z859,Z859⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z7203,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u8 8),Z4350,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u71 Z1165 71),Z5321,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6662,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z480,(R Z4778 u86 86),Z480,Z480⟩,⟨Z1424,(R Z5475 u107 107),Z1424,Z1424⟩,⟨Z2284,Z6814,Z2284,Z2284⟩,⟨Z3388,(R Z7741 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z629,(R Z4934 u86 86),Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z5620 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),(R Z6939 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u86 86),(R (R Z5230 u86 86) u93 93),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨(R u126 Z2806 126),(R Z7253 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4473 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),(R Z5340 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,(R Z6733 u80 80),Z2166,Z2166⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7523 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4813 u93 93),Z512,Z512⟩,⟨Z1443,(R Z5519 u93 93),Z1443,Z1443⟩,⟨(R Z2342 u125 125),Z6848,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z7784,Z3447,Z3447⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4970 u93 93) u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1744,(R Z5661 u100 100),Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6997 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z6310 u28 28) u80 80),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u127 Z2859 127),Z7325,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4570,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1296,Z5379,Z1296,Z1296⟩,⟨Z2204,(R Z6754 u28 28),Z2204,Z2204⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7588 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z555,(R Z4842 u100 100),Z555,Z555⟩,⟨Z1556,(R Z5549 u93 93),Z1556,Z1556⟩,⟨Z2402,Z6878,Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u71 Z745 71),Z5009,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1776,(R Z5680 u100 100),Z1776,Z1776⟩,⟨Z2632,(R Z7075 u80 80),Z2632,Z2632⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5195 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5768,Z1833,Z1833⟩,⟨(R u116 Z2697 116),Z7152,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z5283 u86 86) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u40 Z2042 40),Z6506,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2951 121),(R Z7417 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,Z4738,Z456,Z456⟩,⟨Z1377,Z5437,Z1377,Z1377⟩,⟨Z2254,(R Z6790 u80 80),Z2254,Z2254⟩,⟨Z3357,Z7667,Z3357,Z3357⟩⟩,⟨⟨(R Z594 u80 80),Z4901,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1659,(R Z5595 u100 100),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6909,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5212 u86 86),Z882,Z882⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨Z2755,(R Z7217 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z295,(R (R Z4386 u93 93) u107 107),Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5327 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R Z7468 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,(R Z4782 u86 86),Z485,Z485⟩,⟨(R u84 Z1429 84),Z5495,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2291 u107 107),Z6823,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3415,(R Z7748 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z649 u93 93),Z4941,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z5632,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6953,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5235 u86 86) u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R Z2821 u86 86),Z7265,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4487 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5348,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,(R Z6738 u28 28),Z2177,Z2177⟩,⟨(R u116 Z3105 116),Z7539,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z522,(R Z4820 u93 93),Z522,Z522⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5524 u93 93) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2347 u125 125),Z6856,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,Z7829,Z3472,Z3472⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4975 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1758,(R Z5666 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2587 116),Z7016,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4199 u86 86) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5253 u86 86) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1995 7),Z6350,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),(R Z7354 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4610 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1328,(R Z5387 u107 107),Z1328,Z1328⟩,⟨Z2210,Z6760,Z2210,Z2210⟩,⟨Z3318,(R Z7593 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z564,Z4849,Z564,Z564⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5555 u93 93) u107 107),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2414,(R Z6886 u80 80),Z2414,Z2414⟩,Z3522⟩,⟨⟨(R u71 Z751 71),Z5018,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5687 u100 100),Z1787,Z1787⟩,⟨(R Z2637 u52 52),Z7088,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5199 u86 86) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5789 u107 107),Z1879,Z1879⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7178 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4286,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5296 u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z6542 u28 28),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u121 Z2956 121),(R Z7437 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z4745,Z467,Z467⟩,⟨Z1388,(R Z5443 u100 100),Z1388,Z1388⟩,⟨Z2258,Z6798,Z2258,Z2258⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4924 u86 86),Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5608 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6916,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3923,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R (R Z5222 u86 86) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨Z2764,(R Z7228 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4412 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R (R Z5331 u93 93) u107 107),Z1197,Z1197⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z7478 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z489,Z4788,Z489,Z489⟩,⟨Z1433,(R Z5510 u93 93),Z1433,Z1433⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,⟨Z3425,(R Z7755 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4954 u100 100),Z654,Z654⟩,⟨Z1720,Z5650,Z1720,Z1720⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5240 u86 86),Z969,Z969⟩,⟨(R Z1973 u104 104),Z6114,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2837,Z7279,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),(R Z4502 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),(R Z5355 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,Z6742,Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z7549,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z544 u107 107),Z4828,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5528 u93 93) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2384 126),Z6862,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R u7 Z713 7),(R Z4991 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u100 100),(R Z5670 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2599 116),(R Z7043 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4218 u86 86) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5258 u86 86),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2888 40),(R Z7359 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),Z5394,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z6769 u28 28),Z2242,Z2242⟩,⟨Z3322,Z7606,Z3322,Z3322⟩⟩,⟨⟨(R Z572 u28 28),Z4861,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u127 Z1589 127),(R Z5574 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2430 127),Z6890,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3547⟩,⟨⟨Z770,(R Z5024 u107 107),Z770,Z770⟩,⟨(R Z1814 u100 100),(R Z5698 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),Z7101,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5203 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5814 u107 107),Z1897,Z1897⟩,⟨Z2719,(R Z7195 u80 80),Z2719,Z2719⟩⟩,⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1088,(R Z5304 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R (R Z4772 u86 86) u100 100),Z476,Z476⟩,⟨Z1392,(R Z5450 u100 100),Z1392,Z1392⟩,⟨Z2262,(R Z6808 u28 28),Z2262,Z2262⟩,⟨Z3382,Z7714,Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R Z4928 u86 86) u107 107),Z620,Z620⟩,⟨(R u65 Z1692 65),Z5613,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z7242,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4442,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5335 u93 93),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6728,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7506,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z496,Z4793,Z496,Z496⟩,⟨(R u84 Z1437 84),(R Z5515 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6842 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7770,Z3441,Z3441⟩⟩,⟨⟨(R u30 Z664 30),Z4964,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,(R Z5656 u100 100),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6988,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5244 u86 86),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1977,(R Z6194 u28 28),Z1977,Z1977⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z7300 u80 80),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4528,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1276 121),(R Z5364 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6749 u80 80),Z2194,Z2194⟩,⟨(R u127 Z3255 127),(R Z7568 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z548,Z4834,Z548,Z548⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5539 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2391 126),Z6868,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R Z4997 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,(R (R Z5675 u100 100) u107 107),Z1768,Z1768⟩,⟨Z2613,(R Z7058 u28 28),Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4235 u86 86),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1044 u23 23),(R Z5265 u86 86),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2023 71),Z6406,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2917 116),Z7380,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4662,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5421 u93 93),Z1358,Z1358⟩,⟨Z2246,(R Z6779 u80 80),Z2246,Z2246⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨Z580,(R Z4869 u107 107),Z580,Z580⟩,⟨Z1614,(R Z5587 u100 100),Z1614,Z1614⟩,⟨(R u127 Z2441 127),Z6894,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3574⟩,⟨⟨(R Z780 u8 8),Z5037,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u40 Z1819 40),Z5715,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2655,(R Z7129 u28 28),Z2655,Z2655⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5758 u107 107),Z1827,Z1827⟩,⟨(R u116 Z2693 116),Z7139,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z189 u100 100),Z4253,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z5279 u86 86) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2036 40),(R Z6454 u28 28),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z2947 57),(R Z7405 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4722,Z452,Z452⟩,⟨Z1370,(R Z5431 u100 100),Z1370,Z1370⟩,⟨Z2251,(R Z6786 u80 80),Z2251,Z2251⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z588,Z4891,Z588,Z588⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5592 u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2461,(R Z6902 u80 80),Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5209 u86 86),Z864,Z864⟩,⟨Z1905,Z5850,Z1905,Z1905⟩,⟨Z2746,(R Z7205 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨(R u71 Z1167 71),Z5322,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6698,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7455 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z482,(R Z4779 u86 86),Z482,Z482⟩,⟨(R u84 Z1425 84),(R Z5476 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2287,Z6817,Z2287,Z2287⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4938 u93 93),Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z5621 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),(R Z6940 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R Z5231 u86 86) u93 93),Z932,Z932⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R u126 Z2809 126),(R Z7254 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4474 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5343 u107 107),Z1228,Z1228⟩,⟨Z2171,Z6734,Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7525 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4814 u93 93) u100 100),Z514,Z514⟩,⟨(R u30 Z1455 30),(R (R Z5521 u93 93) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2344 u125 125),Z6849,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,Z7799,Z3469,Z3469⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4972 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1746,(R (R Z5663 u100 100) u107 107),Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6998 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R (R Z5250 u86 86) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z6322 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),Z7326,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4578,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u30 Z1305 30),(R Z5382 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2207,Z6756,Z2207,Z2207⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7589 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z557,(R Z4843 u100 100),Z557,Z557⟩,⟨(R Z1574 u23 23),(R (R Z5551 u93 93) u107 107),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2403,Z6880,Z2403,Z2403⟩,Z3517⟩,⟨⟨(R u71 Z746 71),Z5010,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1777,(R Z5682 u100 100),Z1777,Z1777⟩,⟨Z2633,(R Z7076 u80 80),Z2633,Z2633⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R (R Z5196 u86 86) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1836 40),Z5772,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7154,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5285 u86 86),Z1077,Z1077⟩,⟨(R u40 Z2044 40),Z6518,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2952 121),(R Z7419 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,(R Z4739 u100 100),Z459,Z459⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨Z2255,Z6793,Z2255,Z2255⟩,⟨Z3359,Z7674,Z3359,Z3359⟩⟩,⟨⟨(R Z595 u80 80),(R Z4921 u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5596 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6910,Z2481,Z2481⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z5216 u86 86),Z883,Z883⟩,⟨Z1920,Z5962,Z1920,Z1920⟩,⟨Z2757,Z7220,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u86 86),(R Z4390 u93 93),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1174 71),(R (R Z5328 u93 93) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z6716 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z7470 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R Z4785 u93 93),Z486,Z486⟩,⟨Z1430,Z5496,Z1430,Z1430⟩,⟨(R (R Z2292 u100 100) u107 107),Z6831,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3417,(R Z7750 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u93 93),Z4946,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5635,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6955,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u23 23),(R Z5236 u86 86),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2825,Z7272,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4490 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5352 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z6739,Z2180,Z2180⟩,⟨(R u116 Z3117 116),Z7540,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z540,(R Z4822 u93 93),Z540,Z540⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5525 u93 93) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2377 126),Z6857,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3473⟩,⟨⟨Z705,(R Z4976 u93 93),Z705,Z705⟩,⟨(R Z1759 u100 100),(R Z5667 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2589 116),Z7019,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4200 u86 86) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5254 u86 86) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),(R Z7355 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4614 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),Z5390,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,⟨Z3319,(R Z7594 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z569 u28 28),Z4852,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1585,(R Z5566 u93 93),Z1585,Z1585⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,Z3524⟩,⟨⟨Z764,Z5019,Z764,Z764⟩,⟨Z1788,(R Z5688 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2640 116),Z7089,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5200 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5796 u107 107),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7181,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5298 u86 86),Z1082,Z1082⟩,⟨(R u40 (R Z2054 u8 8) 40),(R Z6554 u28 28),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R u121 Z2957 121),(R Z7438 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,(R Z4768 u86 86),Z469,Z469⟩,⟨Z1389,(R Z5444 u100 100),Z1389,Z1389⟩,⟨Z2259,Z6799,Z2259,Z2259⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4925 u86 86) u100 100),Z609,Z609⟩,⟨(R u1 Z1674 1),Z5610,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6917 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3927 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R Z2766 u125 125),Z7232,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4414 u93 93),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5332 u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2145,Z6724,Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7489,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z490,Z4789,Z490,Z490⟩,⟨(R u84 Z1434 84),(R Z5511 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2310,(R Z6839 u28 28),Z2310,Z2310⟩,⟨Z3427,(R Z7756 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u30 Z655 30),Z4959,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1723,(R Z5653 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z5241 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1974 u104 104),Z6126,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2848 u23 23),Z7280,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4518 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5356 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z6744,Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z7553,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4829 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5529 u93 93) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2386 126),Z6863,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨(R u7 Z714 7),(R Z4992 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u100 100),(R (R Z5672 u100 100) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2602 116),Z7046,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4220 u86 86) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5259 u86 86) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2019 71),Z6386,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7364,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),Z5409,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,Z6771,Z2243,Z2243⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩,⟨⟨Z574,Z4862,Z574,Z574⟩,⟨(R Z1600 u93 93),(R Z5575 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2431,(R Z6891 u28 28),Z2431,Z2431⟩,Z3550⟩,⟨⟨Z771,(R Z5026 u107 107),Z771,Z771⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5699 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2649 116),Z7112,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5204 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5818,Z1898,Z1898⟩,⟨Z2735,(R Z7196 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R Z268 u8 8),(R Z4322 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1158 71),(R Z5313 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7449 u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z477,(R Z4774 u86 86),Z477,Z477⟩,⟨Z1421,(R Z5451 u100 100),Z1421,Z1421⟩,⟨Z2264,Z6810,Z2264,Z2264⟩,⟨Z3384,Z7720,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4931 u86 86),Z621,Z621⟩,⟨(R u65 Z1694 65),Z5614,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,⟨(R u84 Z905 84),(R (R Z5227 u86 86) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1937 40),Z5998,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2771 u125 125),(R Z7249 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4458,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),(R Z5336 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2160 u58 58),Z6730,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7508,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z499,Z4794,Z499,Z499⟩,⟨(R u84 Z1438 84),(R Z5516 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,(R Z6844 u28 28),Z2332,Z2332⟩,⟨Z3443,Z7776,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z666 30),(R Z4966 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1734,(R Z5657 u100 100),Z1734,Z1734⟩,⟨Z2556,(R Z6993 u28 28),Z2556,Z2556⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5245 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6210,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u127 Z2853 127),(R Z7301 u80 80),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z387,Z4542,Z387,Z387⟩,⟨(R u121 Z1277 121),Z5365,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6750,Z2196,Z2196⟩,⟨(R u127 Z3256 127),Z7572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z550,(R Z4838 u100 100),Z550,Z550⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5542 u93 93) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2393 126),Z6870,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R Z5000 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R (R Z5676 u100 100) u107 107),Z1770,Z1770⟩,⟨Z2625,Z7061,Z2625,Z2625⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4238 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1046 u23 23),(R (R Z5268 u86 86) u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2024 u104 104),(R Z6410 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7384,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R Z5422 u93 93) u107 107),Z1361,Z1361⟩,⟨Z2247,(R Z6780 u80 80),Z2247,Z2247⟩,⟨Z3335,Z7619,Z3335,Z3335⟩⟩,⟨⟨Z581,(R Z4874 u107 107),Z581,Z581⟩,⟨(R u30 Z1620 30),(R Z5588 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 Z2443 127),Z6895,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3579⟩,⟨⟨(R Z782 u8 8),Z5039,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨Z2656,(R Z7130 u28 28),Z2656,Z2656⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5193 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1829 40),(R Z5759 u107 107),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2694 116),Z7145,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z194,Z4255,Z194,Z194⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5281 u86 86) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u40 Z2038 40),(R Z6494 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7413 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,(R Z4734 u86 86),Z453,Z453⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨Z2252,(R Z6787 u80 80),Z2252,Z2252⟩,⟨Z3353,(R Z7651 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z592,Z4894,Z592,Z592⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5593 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2463 40),Z6904,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z871,(R (R Z5210 u86 86) u100 100),Z871,Z871⟩,⟨Z1908,Z5860,Z1908,Z1908⟩,⟨Z2748,Z7208,Z2748,Z2748⟩⟩,⟨⟨Z291,(R (R Z4374 u93 93) u100 100),Z291,Z291⟩,⟨(R u71 Z1169 71),Z5323,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7461 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z483,(R Z4780 u86 86),Z483,Z483⟩,⟨Z1426,Z5492,Z1426,Z1426⟩,⟨(R (R Z2289 u100 100) u107 107),Z6821,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3412,(R Z7744 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z646 u93 93),Z4939,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5622 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z6942 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5232 u86 86) u93 93),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1959,Z6026,Z1959,Z1959⟩,⟨(R u126 Z2812 126),(R Z7256 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4478 u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u86 86),Z5345,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2173,Z6735,Z2173,Z2173⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7527 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R Z4816 u93 93),Z515,Z515⟩,⟨Z1461,(R (R Z5522 u93 93) u100 100),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z6850,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,Z7800,Z3470,Z3470⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4973 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1755,(R Z5664 u100 100),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z7003,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R Z4192 u86 86),Z88,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5251 u86 86) u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1992 7),(R Z6326 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),Z7337,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4594 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5383 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2208,Z6757,Z2208,Z2208⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7590 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z559,(R Z4846 u100 100),Z559,Z559⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5553 u93 93) u107 107),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2406,Z6884,Z2406,Z2406⟩,Z3519⟩,⟨⟨(R u71 Z748 71),Z5014,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5683 u100 100),Z1779,Z1779⟩,⟨(R Z2634 u52 52),(R Z7078 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z5197 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1842 u52 52),Z5777,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7155,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5292 u86 86),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u40 Z2047 40),(R Z6534 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2953 121),(R Z7427 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z461,Z4741,Z461,Z461⟩,⟨Z1384,Z5439,Z1384,Z1384⟩,⟨Z2256,Z6794,Z2256,Z2256⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩,⟨⟨(R Z597 u80 80),(R Z4922 u86 86),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6911,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z5217 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1921,(R Z5970 u80 80),Z1921,Z1921⟩,⟨Z2758,Z7221,Z2758,Z2758⟩⟩,⟨⟨(R Z298 u86 86),(R Z4396 u93 93),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1175 71),(R Z5329 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R Z7471 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z487,Z4786,Z487,Z487⟩,⟨(R u84 Z1431 84),Z5506,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6832,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3420,(R Z7751 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z652,Z4949,Z652,Z652⟩,⟨Z1714,Z5638,Z1714,Z1714⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4022,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z5237 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1971 u104 104),(R Z6062 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2826,Z7274,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R Z4494 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R Z5353 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2183,Z6740,Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z7546,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4823 u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5526 u93 93) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2380 126),Z6859,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3475⟩,⟨⟨(R u7 Z707 7),(R Z4977 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),(R Z5668 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2593,Z7037,Z2593,Z2593⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4206 u86 86) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5255 u86 86) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R Z7356 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),(R Z4616 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),Z5392,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2213,Z6763,Z2213,Z2213⟩,⟨Z3320,(R Z7596 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z570 u28 28),Z4856,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u127 Z1586 127),(R Z5570 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z6888,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3545⟩,⟨⟨Z765,(R Z5022 u107 107),Z765,Z765⟩,⟨Z1791,(R Z5691 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2644 116),(R Z7097 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5201 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5800 u107 107),Z1894,Z1894⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7182,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4302,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5299 u86 86),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z6574,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u121 Z2961 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R (R Z4770 u86 86) u93 93),Z472,Z472⟩,⟨Z1390,(R (R Z5445 u100 100) u107 107),Z1390,Z1390⟩,⟨Z2260,Z6800,Z2260,Z2260⟩,⟨Z3378,Z7708,Z3378,Z3378⟩⟩,⟨⟨Z611,(R Z4926 u86 86),Z611,Z611⟩,⟨(R u1 Z1675 1),Z5611,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6920,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R (R Z5224 u86 86) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z1925 40),Z5986,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2767 u125 125),(R Z7238 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5333 u93 93),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,(R Z4790 u107 107),Z491,Z491⟩,⟨(R u84 Z1435 84),(R (R Z5512 u93 93) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6840 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R Z7758 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨Z1724,(R (R Z5654 u100 100) u107 107),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z5242 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,Z6142,Z1975,Z1975⟩,⟨(R (R Z2849 u23 23) u63 63),Z7282,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4524,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5361 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z6745,Z2188,Z2188⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7554,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z546,Z4832,Z546,Z546⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5530 u93 93) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2388 126),Z6865,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3495⟩,⟨⟨(R u7 Z716 7),(R (R Z4993 u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5673 u100 100) u107 107),Z1765,Z1765⟩,⟨Z2605,Z7047,Z2605,Z2605⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5260 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2021 71),Z6390,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2905 116),Z7370,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4658,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5418 u93 93),Z1341,Z1341⟩,⟨Z2244,Z6772,Z2244,Z2244⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨Z575,Z4865,Z575,Z575⟩,⟨Z1606,(R Z5577 u93 93),Z1606,Z1606⟩,⟨(R u127 Z2435 127),Z6892,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3564⟩,⟨⟨Z777,(R Z5027 u107 107),Z777,Z777⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5703 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2651,Z7121,Z2651,Z2651⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5205 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7198 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4334 u107 107),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u71 Z1161 71),Z5316,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z6630,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7450 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z478,(R (R Z4775 u86 86) u107 107),Z478,Z478⟩,⟨(R u84 Z1422 84),(R Z5452 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2280,Z6811,Z2280,Z2280⟩,⟨Z3385,Z7722,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z4932 u86 86),Z623,Z623⟩,⟨(R u65 Z1695 65),(R Z5618 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R Z6933 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R (R Z5228 u86 86) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6002,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),(R Z7250 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R Z5337 u93 93),Z1217,Z1217⟩,⟨(R (R Z2162 u46 46) u58 58),Z6731,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,Z4796,Z500,Z500⟩,⟨Z1439,(R Z5517 u93 93),Z1439,Z1439⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,⟨Z3445,Z7778,Z3445,Z3445⟩⟩,⟨⟨Z683,(R (R Z4967 u93 93) u100 100),Z683,Z683⟩,⟨Z1735,(R Z5658 u100 100),Z1735,Z1735⟩,⟨Z2560,(R Z6994 u28 28),Z2560,Z2560⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4074 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5247 u86 86) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6218,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2855,Z7314,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),(R Z4554 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),Z5375,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2198,Z6751,Z2198,Z2198⟩,⟨(R u127 Z3257 127),(R Z7578 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z551,(R Z4839 u100 100),Z551,Z551⟩,⟨Z1553,(R Z5544 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6871,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R (R Z5677 u100 100) u107 107),Z1771,Z1771⟩,⟨Z2626,Z7062,Z2626,Z2626⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4242 u86 86),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1047 u23 23),(R Z5270 u86 86),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u40 Z2032 40),Z6418,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u57 Z2939 57),Z7385,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4682,Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5425 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R Z6782 u80 80),Z2248,Z2248⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨Z582,Z4886,Z582,Z582⟩,⟨Z1637,(R (R Z5589 u100 100) u107 107),Z1637,Z1637⟩,⟨(R Z2449 u107 107),Z6897,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3606⟩,⟨⟨(R Z783 u8 8),Z5040,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨Z2657,(R Z7131 u28 28),Z2657,Z2657⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29053 ok29053)
