import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s16992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976068271767592) (lf 90117) (lf 90117)) (node (lf 1053944578930204834) (lf 8634112170965712289876) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1761367) (lf 7969930296323065118788) (lf 1761367) (lf 1761367)) (lf 3309881)) (node (node (lf 112709673787525) (lf 1053941275965177908) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362510377) (lf 1103469879702585366) (lf 4362510377) (lf 4362510377)) (lf 1826911) (lf 123154362794024)) (node (node (lf 84022336846697872777953286) (lf 123151745351734) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 112163408068740) (lf 7305586267904576503816) (lf 112163408068740) (lf 112163408068740)) (lf 62129453998121) (lf 7084360455804573614104)) (node (node (lf 87046201075363972919787536) (lf 1008911877701107776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 990906280989769868) (lf 8560262104693537964044) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023603) (lf 1080949679992897564))) (node (node (node (lf 1597587) (lf 1080990361923141672) (lf 1597587) (lf 1597587)) (node (lf 1564847) (lf 1144040757645852772) (lf 1564847) (lf 1564847)) (node (lf 9076798001593970114710) (lf 8560289163674697580624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244369)) (node (node (lf 1695879) (lf 864790092555223092) (lf 1695879) (lf 1695879)) (node (lf 1414164371814563866) (lf 1103496268653133856) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1585320401457315872) (lf 112159246352438)) (node (node (lf 1677893641) (lf 116556286296118) (lf 1677893641) (lf 1677893641)) (node (lf 8486466157489704943750) (lf 8781397851398063046664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 925803) (lf 1008889885857742872)) (node (node (lf 12013838499) (lf 1053958868151468104) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 7453367393773962166294) (lf 16040730831) (lf 16040730831)) (lf 7986667575) (lf 963869282075574312))) (node (node (node (lf 13221601413) (lf 7527136367765052981292) (lf 13221601413) (lf 13221601413)) (node (lf 131954281660588) (lf 1103472077786349576) (lf 131954281660588) (lf 131954281660588)) (lf 48933972287513) (lf 3391859)) (node (node (lf 14027071633) (lf 963869283015376948) (lf 14027071633) (lf 14027071633)) (node (lf 106115691405487) (lf 1103496269324222506) (lf 106115691405487) (lf 106115691405487)) (lf 7047258181) (lf 963886877550231636)) (node (node (lf 972865490711134356) (lf 1144046255204073526) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57729259970569) (lf 7969885227341442498568) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090855) (lf 8855446045267516456984)) (node (node (lf 98967590576260) (lf 131948912345160) (lf 98967590576260) (lf 98967590576260)) (node (lf 132505178595533) (lf 7674593222366639472676) (lf 132505178595533) (lf 132505178595533)) (lf 140203706269886) (lf 128649974431784))) (node (node (node (lf 79791760533807327459983364) (lf 1008900882584829996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1098977826827436180) (lf 1103486371706159116) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14161633435) (lf 3506559)) (node (node (lf 99516071190675) (lf 1080962874669400116) (lf 99516071190675) (lf 99516071190675)) (node (lf 14161584323) (lf 1103509466014089296) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 702645111464624152)) (node (node (lf 121506572230805) (lf 1053944575440011322) (lf 121506572230805) (lf 121506572230805)) (node (lf 15772278987) (lf 8559964867118130970636) (lf 15772278987) (lf 15772278987)) (lf 8855513644349823500462) (lf 9371756723147742019612)) (node (node (lf 2751766537) (lf 1053954470105088076) (lf 2751766537) (lf 2751766537)) (node (lf 1761491) (lf 8560262118987189125158) (lf 1761491) (lf 1761491)) (lf 3244303) (lf 1144019866924613672)))) (node (node (node (node (lf 548875) (lf 116554944118824) (lf 548875) (lf 548875)) (node (lf 11611234469) (lf 117655798054998) (lf 11611234469) (lf 11611234469)) (node (lf 119311441748119) (lf 7674755370644922777670) (lf 119311441748119) (lf 119311441748119)) (lf 3309887)) (node (node (lf 774704907479523460) (lf 8264979113515059462196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120606761) (lf 1103489670912180246) (lf 8120606761) (lf 8120606761)) (lf 17114603743) (lf 139647037456424)) (node (node (lf 83573018345606) (lf 8053653558) (lf 83573018345606) (lf 83573018345606)) (node (lf 98530627489893313900199942) (lf 8560009900915381501960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1908966) (lf 810731502521712664)) (node (node (lf 123708011454621) (lf 1053947873974894656) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 7969714097152671875092) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450) (lf 94561624227880))) (node (node (node (lf 872488965) (lf 139646433427496) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 131949449314404) (lf 16040452267) (lf 16040452267)) (lf 66526426882133) (lf 3424597)) (node (node (lf 1140957193) (lf 1008905279020531764) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 1103489671851704356) (lf 105015911211163) (lf 105015911211163)) (lf 1013431976714764496) (lf 9060515894)) (node (node (lf 5972893705) (lf 117655797940278) (lf 5972893705) (lf 5972893705)) (node (lf 40136939708425) (lf 8560054936911655288840) (lf 40136939708425) (lf 40136939708425)) (lf 925797) (lf 83570937364504)) (node (node (lf 15235080355) (lf 1008923970718318664) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8560226081394077073430) (lf 14966972615) (lf 14966972615)) (lf 139654554501334) (lf 1053941275965161512))) (node (node (node (lf 1105927) (lf 1008900880974020652) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1103489669972656136) (lf 1466419) (lf 1466419)) (lf 66526963769369) (lf 3408249)) (node (node (lf 10134659219) (lf 1008905279289163828) (lf 10134659219) (lf 10134659219)) (node (lf 139650863194298) (lf 1103496270666399806) (lf 139650863194298) (lf 139650863194298)) (lf 57731273252903) (lf 116557293224020)) (node (node (lf 1269787) (lf 864793391090106426) (lf 1269787) (lf 1269787)) (node (lf 57730333745161) (lf 8560199052099731406856) (lf 57730333745161) (lf 57730333745161)) (lf 140203907735783) (lf 1080947481506611224)) (node (node (lf 88859811120685952419553286) (lf 1080990361923141704) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353681) (lf 8560054953404329705510) (lf 132506252353681) (lf 132506252353681)) (lf 3178761) (lf 1008908577555300392))) (node (node (node (lf 684626317392527492) (lf 1053936878858616876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3691307031) (lf 1103500665357533196) (lf 3691307031) (lf 3691307031)) (lf 120960373571738) (lf 83571944390680)) (node (node (lf 99516339658901) (lf 102261292744758) (lf 99516339658901) (lf 99516339658901)) (node (lf 15235342531) (lf 1103512766159634536) (lf 15235342531) (lf 15235342531)) (lf 62129454243881) (lf 83566507917336)) (node (node (lf 990878240020267148) (lf 1008911876090298432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921925) (lf 7969714092754625363980) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 837755300651417628)) (node (node (lf 1400875) (lf 1053954471044661324) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 8560172049193664806954) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293463) (lf 123151745351720)))) (node (node (node (node (lf 1106053) (lf 117655797940264) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 1080987063388242016) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415255) (lf 8560226107782356140102) (lf 135804250415255) (lf 135804250415255)) (lf 3227975)) (node (node (lf 253969) (lf 864790089333997620) (lf 253969) (lf 253969)) (node (lf 8120705049) (lf 1103509462121775126) (lf 8120705049) (lf 8120705049)) (lf 14967038159) (lf 98965106638900)) (node (node (lf 1253401) (lf 112156897542198) (lf 1253401) (lf 1253401)) (node (lf 118211393151171) (lf 6272640657369000624136) (lf 118211393151171) (lf 118211393151171)) (lf 61030076604459) (lf 83567715991576)) (node (node (lf 123708011454609) (lf 1035940071326974024) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302214727) (lf 8560009908611962896406) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 1053936877918584872))) (node (node (node (lf 1409392645) (lf 8633886968994110799916) (lf 1409392645) (lf 1409392645)) (node (lf 12953444525) (lf 1144040757646000230) (lf 12953444525) (lf 12953444525)) (lf 53332287348761) (lf 3318163)) (node (node (lf 5435957257) (lf 918833286741590068) (lf 5435957257) (lf 5435957257)) (node (lf 102816283967642) (lf 1103503965503078436) (lf 102816283967642) (lf 102816283967642)) (lf 1013430876934635680) (lf 139647037456438)) (node (node (lf 88520954929289) (lf 126450683117622) (lf 88520954929289) (lf 88520954929289)) (node (lf 57730333745223) (lf 7305793433487435923464) (lf 57730333745223) (lf 57730333745223)) (lf 827437) (lf 7896161310237346398232)) (node (node (lf 55528357437477) (lf 117655797940296) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 8560262112390119358490) (lf 1712209) (lf 1712209)) (lf 69826438225983) (lf 105557411676200))) (node (node (node (lf 581639) (lf 94566053642284) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 1103509461182251016) (lf 12148170915) (lf 12148170915)) (lf 123709622493337) (lf 3506553)) (node (node (lf 12013723795) (lf 1053941275965554740) (lf 12013723795) (lf 12013723795)) (node (lf 12953575585) (lf 1103500669115629636) (lf 12953575585) (lf 12953575585)) (lf 131407143297191) (lf 131950455947364)) (node (node (lf 102265051635858) (lf 102261292859450) (lf 102265051635858) (lf 102265051635858)) (node (lf 99740291179273090748661770) (lf 8560262102494514708488) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203907735727) (lf 1053928081825529884)) (node (node (lf 1035923583015338118) (lf 128650914381896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670224) (lf 7969876236634862157862) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293449) (lf 918839882200645672))) (node (node (node (lf 106507) (lf 837768490630168628) (lf 106507) (lf 106507)) (node (lf 3691421721) (lf 1103469879568367636) (lf 3691421721) (lf 3691421721)) (lf 1810637) (lf 85770967646236)) (node (node (lf 99516339626117) (lf 954868679756480566) (lf 99516339626117) (lf 99516339626117)) (node (lf 46734143692867) (lf 7674476113383164837896) (lf 46734143692867) (lf 46734143692867)) (lf 66528037642341) (lf 963853888912687128)) (node (node (lf 6375612447) (lf 105561169920064) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 7231889365801174908940) (lf 44535388872717) (lf 44535388872717)) (lf 132507124957392) (lf 1053928081825792028)) (node (node (lf 129204361732267) (lf 963886875201421396) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237781) (lf 8560289142783976652842) (lf 121510599237781) (lf 121510599237781)) (lf 3277089) (lf 131948912115752)))) (node (node (node (node (lf 1204359) (lf 128649974808616) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 1144037459111116896) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 8191291228506517274698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457353)) (node (node (lf 1187975) (lf 8265006135112823734324) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 1103472079396962336) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 1053941277911760948)) (node (node (lf 1677910025) (lf 963886874261880886) (lf 1677910025) (lf 1677910025)) (node (lf 963883583311200390) (lf 7453232278088559411208) (lf 963883583311200390) (lf 963883583311200390)) (lf 130857656139978) (lf 83570937217048)) (node (node (lf 2617548835) (lf 1144026463994478664) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 8560036930209727168534) (lf 7449731143) (lf 7449731143)) (lf 8523800663) (lf 864790088797028392))) (node (node (node (lf 11074084997) (lf 1053936877918666796) (lf 11074084997) (lf 11074084997)) (node (lf 16174817453) (lf 1103463281693196296) (lf 16174817453) (lf 16174817453)) (lf 53332287332425) (lf 3285391)) (node (node (lf 10805715081) (lf 8265096207105371308084) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956087) (lf 1103509463195516966) (lf 69823350956087) (lf 69823350956087)) (lf 15504007363) (lf 116557292929096)) (node (node (lf 119307817394325) (lf 126451891093558) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729796874309) (lf 8560172030501967134728) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574827) (lf 954846691940007960)) (node (node (lf 99517413499013) (lf 123153356161096) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192777) (lf 8560172043696106668064) (lf 62128917192777) (lf 62128917192777)) (lf 140204310257855) (lf 117653515976744))) (node (node (node (lf 1630343) (lf 9371864818334892130348) (lf 1630343) (lf 1630343)) (node (lf 3557072917) (lf 1103466580496564236) (lf 3557072917) (lf 3557072917)) (lf 123159866687640) (lf 3359103)) (node (node (lf 29139004497941) (lf 8855473082258443518004) (lf 29139004497941) (lf 29139004497941)) (node (lf 5033730115) (lf 1103509465343000646) (lf 5033730115) (lf 5033730115)) (lf 9076843046387410583718) (lf 131950456012912)) (node (node (lf 15944730714125) (lf 963872582892437562) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980291) (lf 7969660049559096819724) (lf 13758980291) (lf 13758980291)) (lf 140203773452495) (lf 810733699665920028)) (node (node (lf 2751782949) (lf 139646433427528) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 8781541983078813581350) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 1035933474257109032))) (node (node (node (lf 42334217805837) (lf 954862082686631988) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120705079) (lf 1103490770289606676) (lf 8120705079) (lf 8120705079)) (lf 15101304989) (lf 9060286504)) (node (node (lf 7822122132367603810436) (lf 1080969471201902646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042086981) (lf 7969660047360073564168) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738601) (lf 83570937102360)) (node (node (lf 6375858207) (lf 918839885153534016) (lf 6375858207) (lf 6375858207)) (node (lf 121510062301381) (lf 8560172032700990390284) (lf 121510062301381) (lf 121510062301381)) (lf 2007251) (lf 8855392004271011168284)) (node (node (lf 129205167022243) (lf 9371954912317672259668) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002018649834406036) (lf 7674737355146901635140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309863) (lf 1008918473160097832))))) (node (node (node (node (node (lf 155653) (lf 112158239719464) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 8855491114249139077204) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 52232641372183) (lf 8560226106682844512324) (lf 52232641372183) (lf 52232641372183)) (lf 3391803)) (node (node (lf 112711552868493) (lf 1080962874132054068) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362510361) (lf 1103472078725873686) (lf 4362510361) (lf 4362510361)) (lf 69825498701911) (lf 9060515880)) (node (node (lf 84023517438318590189256710) (lf 6711476278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 116561454579844) (lf 7969669054559328321544) (lf 116561454579844) (lf 116561454579844)) (lf 66527500509225) (lf 810731500642664472)) (node (node (lf 88521223381137) (lf 1053947873035321408) (lf 88521223381137) (lf 88521223381137)) (node (lf 990904631520952460) (lf 5903633724897170210836) (lf 990904631520952460) (lf 990904631520952460)) (lf 1859795) (lf 85769960849436))) (node (node (node (lf 1597603) (lf 126451891093544) (lf 1597603) (lf 1597603)) (node (lf 1958063) (lf 1080992560946430052) (lf 1958063) (lf 1958063)) (node (lf 1777753) (lf 8560289168072744091736) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 1695919) (lf 9371810779537410097204) (lf 1695919) (lf 1695919)) (node (lf 1414162721943142426) (lf 1103500666699710496) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1585320401054597152) (lf 116557292929078)) (node (node (lf 5972893717) (lf 1008923970718318646) (lf 5972893717) (lf 5972893717)) (node (lf 44535120453701) (lf 7231889363602151653384) (lf 44535120453701) (lf 44535120453701)) (lf 876645) (lf 83569595187224)) (node (node (lf 15235063971) (lf 1080980466318344264) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 7674728322658879438870) (lf 13893198023) (lf 13893198023)) (lf 17114783975) (lf 1008905279020367912))) (node (node (node (lf 11074183301) (lf 864785694508711980) (lf 11074183301) (lf 11074183301)) (node (lf 131953073684624) (lf 1103473177297993736) (lf 131953073684624) (lf 131953073684624)) (lf 66526426865689) (lf 3506547)) (node (node (lf 1712273) (lf 8855401024664405458996) (lf 1712273) (lf 1712273)) (node (lf 140200686117051) (lf 1103509463463952426) (lf 140200686117051) (lf 140200686117051)) (lf 1892455) (lf 1008922873824018516)) (node (node (lf 972861642219094152) (lf 139646433427510) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333810761) (lf 8560181037701221892104) (lf 57730333810761) (lf 57730333810761)) (lf 140203907735787) (lf 1008889887468552216)) (node (node (lf 56628540153895) (lf 8053882952) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353741) (lf 8560036937906308562980) (lf 132506252353741) (lf 132506252353741)) (lf 3227907) (lf 131948911968296))) (node (node (node (lf 79791760605864921497911300) (lf 1053936877919043628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134152566636692) (lf 1103489670241091596) (lf 134152566636692) (lf 134152566636692)) (lf 122060556353738) (lf 83571943735320)) (node (node (lf 117108257235091) (lf 1144013269855305780) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235326147) (lf 1103503968992739416) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 8633778871607937433624)) (node (node (lf 121506840682645) (lf 1144016568390189114) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772246211) (lf 7969687071156861091852) (lf 15772246211) (lf 15772246211)) (lf 9372026984762365821102) (lf 85766739247132)) (node (node (lf 7046766629) (lf 1080976068271964236) (lf 7046766629) (lf 7046766629)) (node (lf 1728707) (lf 8560289140584953397286) (lf 1728707) (lf 1728707)) (lf 3162391) (lf 112155286896680)))) (node (node (node (node (lf 286739) (lf 1053958868151468072) (lf 286739) (lf 286739)) (node (lf 11611234445) (lf 1035945570093285462) (lf 11611234445) (lf 11611234445)) (node (lf 122610110881943) (lf 7969903275824812474438) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 918820095555379332) (lf 837768493448773684) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120606745) (lf 1103490770423824406) (lf 8120606745) (lf 8120606745)) (lf 123710025162959) (lf 810742499986800684)) (node (node (lf 963853893275631750) (lf 139646433034294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217785703672605851654) (lf 6125057697579801018376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16108036326) (lf 8855247886883911794712)) (node (node (lf 106113677861009) (lf 1080969471739166784) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436465223) (lf 8560027921910960783380) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 94562832187432))) (node (node (node (lf 1409359877) (lf 810742494550982700) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1144046255204073572) (lf 12819226791) (lf 12819226791)) (lf 48934106603545) (lf 3473749)) (node (node (lf 2214731789) (lf 98962757976116) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454634) (lf 1103490771363348516) (lf 104466155454634) (lf 104466155454634)) (lf 1013431976714764448) (lf 126452897726518)) (node (node (lf 88520954929301) (lf 123152013983798) (lf 88520954929301) (lf 88520954929301)) (node (lf 48933703852103) (lf 8781415865796572561416) (lf 48933703852103) (lf 48933703852103)) (lf 925773) (lf 1143997876692123672)) (node (node (lf 12013887651) (lf 117654455763016) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 8560262110191096102934) (lf 16040714439) (lf 16040714439)) (lf 1693419988264484952) (lf 1080962874132037672))) (node (node (node (lf 73735) (lf 94564711465004) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1103490769484300296) (lf 3959857203) (lf 3959857203)) (lf 66526426767385) (lf 3424633)) (node (node (lf 10403094675) (lf 8634085131775761973300) (lf 10403094675) (lf 10403094675)) (node (lf 139650863194286) (lf 1103512763341062206) (lf 139650863194286) (lf 139650863194286)) (lf 61029808136231) (lf 1008923973335646294)) (node (node (lf 10537361555) (lf 954865381221662778) (lf 10537361555) (lf 10537361555)) (node (lf 99135754527527676485877828) (lf 7969930263337716285448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192058063) (lf 85765531172892)) (node (node (lf 88859811120685952352403462) (lf 126451891093576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670284) (lf 7969849215037097885734) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211529) (lf 102261292744744))) (node (node (node (lf 79174032212100) (lf 9371999926323713490988) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307581975) (lf 1103503963892465676) (lf 34638307581975) (lf 34638307581975)) (lf 122059885199514) (lf 85770967105564)) (node (node (lf 117108525703317) (lf 102262634922038) (lf 117108525703317) (lf 117108525703317)) (node (lf 14161633475) (lf 6124949611188743929864) (lf 14161633475) (lf 14161633475)) (lf 66527500755017) (lf 864774695634141208)) (node (node (lf 990879889489035404) (lf 105559827742784) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436448843) (lf 8560009903114404757516) (lf 5436448843) (lf 5436448843)) (lf 16175194345) (lf 864776898415689756)) (node (node (lf 58827831877675) (lf 9371999943915899535436) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 7969885246033140170794) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326231) (lf 6711476264)))) (node (node (node (node (lf 1204357) (lf 1080987063388209192) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 123153356193888) (lf 4228243499) (lf 4228243499)) (node (lf 122609976533143) (lf 8560262136579375169606) (lf 122609976533143) (lf 122609976533143)) (lf 3260743)) (node (node (lf 385041) (lf 7527136372163099492404) (lf 385041) (lf 385041)) (node (lf 8120508441) (lf 1103469879971020826) (lf 8120508441) (lf 8120508441)) (lf 17114587351) (lf 864790093561856052)) (node (node (lf 1677910037) (lf 1035940071326974006) (lf 1677910037) (lf 1677910037)) (node (lf 127007486173379) (lf 7010510420318724866056) (lf 127007486173379) (lf 127007486173379)) (lf 131407411962059) (lf 83569595039768)) (node (node (lf 864779649611399312) (lf 1053954470104891464) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 6375989323) (lf 8560027923010472411158) (lf 6375989323) (lf 6375989323)) (lf 8121147479) (lf 94566053412904))) (node (node (node (lf 4630618117) (lf 810742498980167724) (lf 4630618117) (lf 4630618117)) (node (lf 16174669997) (lf 1080992561483350122) (lf 16174669997) (lf 16174669997)) (lf 66526426882121) (lf 3440993)) (node (node (lf 9731940489) (lf 8633995059783214399540) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1103509463061299236) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 105562176782400)) (node (node (lf 119307817394327) (lf 128649974808630) (lf 119307817394327) (lf 119307817394327)) (node (lf 48933166964745) (lf 7453367386077380771848) (lf 48933166964745) (lf 48933166964745)) (lf 630829) (lf 8265096191712208519192)) (node (node (lf 55528894308389) (lf 1144031961552699464) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395977) (lf 8560027928508030550048) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884563640382) (lf 4832280616))) (node (node (node (lf 1122439) (lf 918828888695078956) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 1103512759717183496) (lf 12148170899) (lf 12148170899)) (lf 123159866687700) (lf 3187075)) (node (node (lf 12013756563) (lf 1080962874132430900) (lf 12013756563) (lf 12013756563)) (node (lf 12953567392) (lf 1103509465208782916) (lf 12953567392) (lf 12953567392)) (lf 9076870068535266394310) (lf 9060679780)) (node (node (lf 1286173) (lf 1080966172667084858) (lf 1286173) (lf 1286173)) (node (lf 12175328513094859710474) (lf 8781623031379431981064) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 140203773485287) (lf 85769960357916)) (node (node (lf 126455045701766) (lf 1144042956669141064) (lf 126455045701766) (lf 126455045701766)) (node (lf 1080987069898653840) (lf 8560172046994641551398) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3326217) (lf 963875879145439272))) (node (node (node (lf 352267) (lf 864790088797044788) (lf 352267) (lf 352267)) (node (lf 8120623157) (lf 1103473178103300116) (lf 8120623157) (lf 8120623157)) (lf 1810589) (lf 98965106622504)) (node (node (lf 117110136348821) (lf 963875879145439286) (lf 117110136348821) (lf 117110136348821)) (node (lf 46734412161093) (lf 8559919828922833928200) (lf 46734412161093) (lf 46734412161093)) (lf 62129454227529) (lf 83569594925080)) (node (node (lf 4228112411) (lf 1144019866924679232) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 1666396739890462770) (lf 85769960620060)) (node (node (lf 102815948431523) (lf 8634040113371674230868) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 8781695107665167712298) (lf 119311307415701) (lf 119311307415701)) (lf 3162407) (lf 8053653544)))) (node (node (node (node (lf 1335431) (lf 131948912345128) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 1053968763756265572) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 8560262138778398425162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162443)) (node (node (lf 1433745) (lf 864790091213045812) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 1103473178908606496) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 98965107179572)) (node (node (lf 5972893719) (lf 1008922871206674486) (lf 5972893719) (lf 5972893719)) (node (lf 1035941177349128326) (lf 7674593206973476683784) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946) (lf 864774699392434200)) (node (node (lf 2886000675) (lf 963886874261880904) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 7969849206241004863510) (lf 14027448523) (lf 14027448523)) (lf 8523800631) (lf 98960878764072))) (node (node (node (lf 13221568645) (lf 94566053494828) (lf 13221568645) (lf 13221568645)) (node (lf 16174653585) (lf 1103464381204840456) (lf 16174653585) (lf 16174653585)) (lf 66526963769429) (lf 3309935)) (node (node (lf 1187977) (lf 954862083760619572) (lf 1187977) (lf 1187977)) (node (lf 69823216705591) (lf 1103486373719425066) (lf 69823216705591) (lf 69823216705591)) (lf 15504007331) (lf 117656804573256)) (node (node (lf 119307817394313) (lf 1144040757645852726) (lf 119307817394313) (lf 119307817394313)) (node (lf 44535120437257) (lf 8781532959386884407304) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574823) (lf 8265105198911463276568)) (node (node (lf 98967590576290) (lf 1144037459110920264) (lf 98967590576290) (lf 98967590576290)) (node (lf 101553310987325458780586000) (lf 8560181050895361425440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271902) (lf 123151745204264))) (node (node (node (lf 1122313) (lf 8265096202707324796972) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 1103469879031496716) (lf 99517816152213) (lf 99517816152213)) (lf 123159866671256) (lf 3383707)) (node (node (lf 46731190542357) (lf 8855491096656953032756) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 1103512763877933126) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266164902) (lf 702645107438092312)) (node (node (lf 18143888187405) (lf 1008908579166224442) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206375243971) (lf 7231799293808627335180) (lf 129206375243971) (lf 129206375243971)) (lf 140203773452463) (lf 7896017197248293535772)) (node (node (lf 22542605918217) (lf 8486457149184428113996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 8560199068592405823526) (lf 1745107) (lf 1745107)) (lf 3326221) (lf 1053947873035026472))) (node (node (node (lf 80999653353768227677749252) (lf 963869282075590708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691323417) (lf 1103496267847827476) (lf 3691323417) (lf 3691323417)) (lf 14832804045) (lf 112159246352424)) (node (node (lf 7822230220957885309074) (lf 105561169854518) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 117111747289283) (lf 8559955857719852957704) (lf 117111747289283) (lf 117111747289283)) (lf 57731139051561) (lf 774702702415675416)) (node (node (lf 1318945) (lf 8265096213702441074752) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 7674737324360576057356) (lf 114912724033677) (lf 114912724033677)) (lf 2007219) (lf 954848890963263516)) (node (node (lf 837765199746654370) (lf 1053958868151599188) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9002984002601856041108) (lf 7969885260326791331908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326251) (lf 112156897542184))))) (node (node (node (node (node (lf 286725) (lf 963886874261880872) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1144030862041350228) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 8560262135479863541828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440955)) (node (node (lf 95118293049477) (lf 98964100005940) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120705077) (lf 1103473178237517846) (lf 8120705077) (lf 8120705077)) (lf 15101321431) (lf 126452897726504)) (node (node (lf 84023517546404981246148614) (lf 128649974579254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 116561924366468) (lf 8559964864919107715080) (lf 116561924366468) (lf 116561924366468)) (lf 16108036326) (lf 7822230218754297856024)) (node (node (lf 106113677893785) (lf 105561170149440) (lf 106113677893785) (lf 106113677893785)) (node (lf 990906280989720716) (lf 7969669061156398088212) (lf 990906280989720716) (lf 990906280989720716)) (lf 1859763) (lf 1053928082765594652))) (node (node (node (lf 873787397950718084) (lf 128650914381864) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745452199) (lf 128650914381924) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 8781695132953935151192) (lf 53332287348821) (lf 53332287348821)) (lf 3375445)) (node (node (lf 113261375783046) (lf 918833285130944564) (lf 113261375783046) (lf 113261375783046)) (node (lf 11584834533905444192282) (lf 1103509462792863776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123710025179297) (lf 117656804573238)) (node (node (lf 2214797321) (lf 117654455762998) (lf 2214797321) (lf 2214797321)) (node (lf 48933166964805) (lf 7305676339897124077576) (lf 48933166964805) (lf 48933166964805)) (lf 876621) (lf 1053925882802536472)) (node (node (lf 11476983971) (lf 116556286296136) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 8560172038198548529174) (lf 14966972619) (lf 14966972619)) (lf 17114783959) (lf 98962757812264))) (node (node (node (lf 13221666949) (lf 918828887084433452) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660560) (lf 1103475376321282056) (lf 131954281660560) (lf 131954281660560)) (lf 66526963769417) (lf 3252619)) (node (node (lf 1543675923) (lf 963869284357554228) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117039) (lf 1103489673596534846) (lf 140200686117039) (lf 140200686117039)) (lf 61029942616135) (lf 116557293060180)) (node (node (lf 972865490711134344) (lf 8265006138411358617658) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 48933703852041) (lf 8781541966586139164680) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831) (lf 83570937593880)) (node (node (lf 30239724199971) (lf 139646433263688) (lf 30239724199971) (lf 30239724199971)) (node (lf 123709085556881) (lf 8560262117887677497380) (lf 123709085556881) (lf 123709085556881)) (lf 3318163) (lf 8053506088))) (node (node (node (lf 79791760605869319544422404) (lf 94566053871660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228309031) (lf 1103490769752735756) (lf 4228309031) (lf 4228309031)) (lf 122060556353690) (lf 810731504870522904)) (node (node (lf 99516339626131) (lf 918836583665713206) (lf 99516339626131) (lf 99516339626131)) (node (lf 13624729795) (lf 1103509466550960216) (lf 13624729795) (lf 13624729795)) (lf 57731273498665) (lf 702645112806801432)) (node (node (lf 990879889489084564) (lf 918839882200711232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053955576194228418) (lf 7305631306099873546252) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 9372026984762097385646) (lf 963856087936057372)) (node (node (lf 57727112224777) (lf 112158239916108) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728659) (lf 8781695105466144456742) (lf 1728659) (lf 1728659)) (lf 3227927) (lf 116553870278696)))) (node (node (node (node (lf 548883) (lf 116556286296104) (lf 548883) (lf 548883)) (node (lf 11611185293) (lf 1144031961552978006) (lf 11611185293) (lf 11611185293)) (node (lf 135804250415303) (lf 8191264204709729747014) (lf 135804250415303) (lf 135804250415303)) (lf 3162439)) (node (node (lf 918828891648401540) (lf 8633913994989921583156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362412057) (lf 1103496267982045206) (lf 4362412057) (lf 4362412057)) (lf 140202833862871) (lf 94567060504620)) (node (node (lf 117657945956486) (lf 954875276826345526) (lf 117657945956486) (lf 117657945956486)) (node (lf 98531217821735768226848774) (lf 7674584199774221926408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1966313) (lf 810731503863889944)) (node (node (lf 123705863905425) (lf 1144019866925072448) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376005711) (lf 8560226080294565445652) (lf 6376005711) (lf 6376005711)) (lf 2007221) (lf 918828887084204072))) (node (node (node (lf 2483101701) (lf 810742495758942252) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1053968764695822438) (lf 16040452263) (lf 16040452263)) (lf 53332287348809) (lf 3490133)) (node (node (lf 5435957261) (lf 1080962874132201524) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454618) (lf 1103496268921569316) (lf 104466155454618) (lf 104466155454618)) (lf 1013431976714698912) (lf 128651921014838)) (node (node (lf 84122774184073) (lf 1053965465221333046) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729796874311) (lf 7969849198544423469064) (lf 57729796874311) (lf 57729796874311)) (lf 925741) (lf 8265060162915189489688)) (node (node (lf 15235113123) (lf 1053959967663112264) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 7969714100451206758426) (lf 16040845519) (lf 16040845519)) (lf 2007261) (lf 98964099989544))) (node (node (node (lf 188423) (lf 1053936877918814252) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 1103500665089097736) (lf 3959873587) (lf 3959873587)) (lf 119311441764505) (lf 3449251)) (node (node (lf 12013707411) (lf 1008905280631341108) (lf 12013707411) (lf 12013707411)) (node (lf 139650796044462) (lf 1103490773510832196) (lf 139650796044462) (lf 139650796044462)) (lf 131407143526599) (lf 123154362990688)) (node (node (lf 12550643867) (lf 963872580610621498) (lf 12550643867) (lf 12550643867)) (node (lf 99135754527527676485861384) (lf 8560226073697495678984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507192058031) (lf 85766739132444)) (node (node (lf 127005338427555) (lf 1144040757645852744) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229322190992) (lf 8560145025396877279270) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227913) (lf 102262634922024))) (node (node (node (lf 83572078723204) (lf 1080958476622889004) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362526773) (lf 1103509461450686476) (lf 4362526773) (lf 4362526773)) (lf 1843421) (lf 85770967482396)) (node (node (lf 99516071190661) (lf 105557948629046) (lf 99516071190661) (lf 99516071190661)) (node (lf 15235375299) (lf 7231754255613330292744) (lf 15235375299) (lf 15235375299)) (lf 66527500754985) (lf 83567715876888)) (node (node (lf 2214846491) (lf 1053947873035092032) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 8560027917512914272268) (lf 44535388921869) (lf 44535388921869)) (lf 16175194321) (lf 1008892084880998428)) (node (node (lf 90068884532267569981440010) (lf 1080976068808933452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522401300) (lf 8781541985277836836906) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3440925) (lf 126450682888232)))) (node (node (node (node (lf 1335429) (lf 123153356161064) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 8855491120846208843872) (lf 7449468971) (lf 7449468971)) (node (lf 135804116066455) (lf 8781623065464292442182) (lf 135804116066455) (lf 135804116066455)) (lf 3293511)) (node (node (lf 385055) (lf 7822284277342989189172) (lf 385055) (lf 385055)) (node (lf 11511056562061215858712) (lf 1103472078994309146) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 17114587343) (lf 963869285364187188)) (node (node (lf 18143619768329) (lf 1080976068271767606) (lf 18143619768329) (lf 18143619768329)) (node (lf 127008023044291) (lf 7231871349203642138632) (lf 127008023044291) (lf 127008023044291)) (lf 131407411765419) (lf 1053925882802389016)) (node (node (lf 1008894837687255184) (lf 1080976068271767624) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7449731147) (lf 7305658333195195957270) (lf 7449731147) (lf 7449731147)) (lf 8121147447) (lf 98959670804520))) (node (node (node (lf 9463472261) (lf 94562832269356) (lf 9463472261) (lf 9463472261)) (node (lf 16174817455) (lf 1144042956669255786) (lf 16174817455) (lf 16174817455)) (lf 48934106505241) (lf 3490145)) (node (node (lf 1187981) (lf 918833288083767348) (lf 1187981) (lf 1187981)) (node (lf 35738356244535) (lf 1103486373450989606) (lf 35738356244535) (lf 35738356244535)) (lf 7181475939) (lf 1053947874981527616)) (node (node (lf 119307280507017) (lf 131948912345142) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259986953) (lf 7674728314962298044424) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 954846690597830680)) (node (node (lf 55528894341157) (lf 123152013983816) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843418185) (lf 7305658338692754096160) (lf 62127843418185) (lf 62127843418185)) (lf 1720444884563509310) (lf 112155286749224))) (node (node (node (lf 1237127) (lf 8633995055385167888428) (lf 1237127) (lf 1237127)) (node (lf 12550824099) (lf 1103463281961631756) (lf 12550824099) (lf 12550824099)) (lf 1008925627905638552) (lf 3219847)) (node (node (lf 14161240211) (lf 98964100382772) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1103496271203270726) (lf 1597507) (lf 1597507)) (lf 9076870068535266394278) (lf 1080992562489983082)) (node (node (lf 18143888236565) (lf 8265096210403906191418) (lf 18143888236565) (lf 18143888236565)) (node (lf 12175328513094792527882) (lf 8560289124092278980616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140203773485263) (lf 810733698457960476)) (node (node (lf 126455515504774) (lf 131949449314376) (lf 126455515504774) (lf 126455515504774)) (node (lf 1728595) (lf 7453376409769309945894) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 1008911876090232872))) (node (node (node (lf 614411) (lf 98960878780468) (lf 614411) (lf 614411)) (node (lf 4362526761) (lf 1103486372243030036) (lf 4362526761) (lf 4362526761)) (lf 15101305045) (lf 9060139048)) (node (node (lf 117110136283269) (lf 105559827677238) (lf 117110136283269) (lf 117110136283269)) (node (lf 55530505183301) (lf 5534689829625983565832) (lf 55530505183301) (lf 55530505183301)) (lf 62129454227497) (lf 1053925882802274328)) (node (node (lf 4228112407) (lf 918839883811356736) (lf 4228112407) (lf 4228112407)) (node (lf 121510062301387) (lf 7674611223571009454092) (lf 121510062301387) (lf 121510062301387)) (lf 2023669) (lf 954848889621086236)) (node (node (lf 129204227498147) (lf 963886876543598676) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510330671253) (lf 8560262132181328658494) (lf 121510330671253) (lf 121510330671253)) (lf 3227943) (lf 954875276826345512)))) (node (node (node (node (lf 1597575) (lf 8053882920) (lf 1597575) (lf 1597575)) (node (lf 1433771) (lf 1080990361923141732) (lf 1433771) (lf 1433771)) (node (lf 9076770979996205891734) (lf 8560289160376162697290) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195211)) (node (node (lf 1695889) (lf 8633941016587685855284) (lf 1695889) (lf 1695889)) (node (lf 1414164371814629418) (lf 1103486373048336416) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690018337) (lf 105562176487478)) (node (node (lf 18143619751945) (lf 116554944118838) (lf 18143619751945) (lf 18143619751945)) (node (lf 1035945575395639430) (lf 7969741112153366380552) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130857655943338) (lf 954846689523990552)) (node (node (lf 11208532131) (lf 1008922871206674504) (lf 11208532131) (lf 11208532131)) (node (lf 14027448519) (lf 8560145016600784257046) (lf 14027448519) (lf 14027448519)) (lf 7986798679) (lf 918833285130780712))) (node (node (node (lf 10000375941) (lf 837764096744439852) (lf 10000375941) (lf 10000375941)) (node (lf 16174817425) (lf 1103466580228128776) (lf 16174817425) (lf 16174817425)) (lf 53332287332377) (lf 3482023)) (node (node (lf 14026940553) (lf 8634031088580233429044) (lf 14026940553) (lf 14026940553)) (node (lf 96111964126363120197550110) (lf 1103489672254357546) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15772442819) (lf 9060679752)) (node (node (lf 720660063086346376) (lf 128650914381878) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57730333745221) (lf 7453376393276635529224) (lf 57730333745221) (lf 57730333745221)) (lf 69826438324327) (lf 8634040080386325397528)) (node (node (lf 94569074278532) (lf 126450683117640) (lf 94569074278532) (lf 94569074278532)) (node (lf 101553901350691461298487312) (lf 8560226086891635212320) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140204243271870) (lf 6711328808))) (node (node (node (lf 40134926082057) (lf 954857687056285740) (lf 40134926082057) (lf 40134926082057)) (node (lf 134152566751396) (lf 1103472078054785036) (lf 134152566751396) (lf 134152566751396)) (lf 14832722075) (lf 3408255)) (node (node (lf 46732801155093) (lf 1053941276905127988) (lf 46732801155093) (lf 46732801155093)) (node (lf 13356277955) (lf 1103509465611436106) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 6346382606463792283672)) (node (node (lf 1279039888305635348) (lf 1080966172667314234) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15772262603) (lf 7453160222693544607756) (lf 15772262603) (lf 15772262603)) (lf 9372026984762366017742) (lf 810733701544968220)) (node (node (lf 2751782921) (lf 954875279242330188) (lf 2751782921) (lf 2751782921)) (node (lf 14295916739) (lf 7969930279830390702118) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 1080969471201902632))) (node (node (node (lf 81000833945388945089052676) (lf 1008905279020384308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120623145) (lf 1103500665894404116) (lf 8120623145) (lf 8120623145)) (lf 14832803997) (lf 116557292929064)) (node (node (lf 7822230220957683957892) (lf 112155286896694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 116561924366530) (lf 5903633718300100444168) (lf 116561924366530) (lf 116561924366530)) (lf 66528037642313) (lf 774702706844860440)) (node (node (lf 53330676293661) (lf 954868682172563520) (lf 53330676293661) (lf 53330676293661)) (node (lf 990906280989769924) (lf 8560181039900245147660) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023651) (lf 1008892086491807772)) (node (node (lf 1053937981860438178) (lf 1080980466318475348) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9003002017000365523092) (lf 8560181070686570725444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178809) (lf 1035940071326973992))))) (node (node (node (node (node (lf 548869) (lf 1008922871206674472) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1008923972329013334) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 8781695121958818873412) (lf 119311441748167) (lf 119311441748167)) (lf 3244351)) (node (node (lf 112711552966797) (lf 1144013269854765108) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557105689) (lf 1103486372377247766) (lf 3557105689) (lf 3557105689)) (lf 15101321423) (lf 9060679720)) (node (node (lf 84023517546408279848181766) (lf 131948912115766) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1630279) (lf 7969714090555602108424) (lf 1630279) (lf 1630279)) (lf 16108036326) (lf 7896017195049270280216)) (node (node (lf 123705863938201) (lf 1035933475465379904) (lf 123705863938201) (lf 123705863938201)) (node (lf 1695823) (lf 7969687075554907602964) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 810742494416699432))) (node (node (node (lf 1089541) (lf 131949449314344) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1144042956669141092) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 8781695136252470034526) (lf 48934106603593) (lf 48934106603593)) (lf 3391829)) (node (node (lf 1187857) (lf 954862082686779444) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 1103486373316771876) (lf 105015911276699) (lf 105015911276699)) (lf 123709890961617) (lf 123154362794038)) (node (node (lf 5972959257) (lf 1035945568885194806) (lf 5972959257) (lf 5972959257)) (node (lf 57729259987013) (lf 7969759126551875895304) (lf 57729259987013) (lf 57729259987013)) (lf 876589) (lf 1080947480969412632)) (node (node (lf 12013854883) (lf 1144030862041055304) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 7674755344256643710998) (lf 16040714443) (lf 16040714443)) (lf 16577781975) (lf 1035926877187244072))) (node (node (node (lf 13221798021) (lf 954857684640268332) (lf 13221798021) (lf 13221798021)) (node (lf 131954281644176) (lf 1103486371437723656) (lf 131954281644176) (lf 131954281644176)) (lf 53332287234073) (lf 3375481)) (node (node (lf 1812127763) (lf 9371909858729212428340) (lf 1812127763) (lf 1812127763)) (node (lf 105565935583406) (lf 1103492972131467326) (lf 105565935583406) (lf 105565935583406)) (lf 61029942616103) (lf 1053958870097805396)) (node (node (lf 972865490711117960) (lf 8633941019886220738618) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 57729796874249) (lf 7674755336560062316552) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090799) (lf 1053925883742339096)) (node (node (lf 88858040197222780681601030) (lf 1053968763756265544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178579089) (lf 7305676356389798494246) (lf 132505178579089) (lf 132505178579089)) (lf 3514795) (lf 918836583665713192))) (node (node (node (lf 684626317392527492) (lf 1035922480349102124) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228309015) (lf 1103496267310956556) (lf 4228309015) (lf 4228309015)) (lf 122060556288154) (lf 83571943850008)) (node (node (lf 117110136283283) (lf 1008908577555300406) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 1103509466953613406) (lf 14161600707) (lf 14161600707)) (lf 66528037642343) (lf 810731499300388888)) (node (node (lf 990879889489084556) (lf 954868679756546112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (lf 9372022478413690945710) (lf 85769960472604)) (node (node (lf 7046766601) (lf 8855491109851092566092) (lf 7046766601) (lf 7046766601)) (node (lf 48933972254741) (lf 7305793452179133595690) (lf 48933972254741) (lf 48933972254741)) (lf 3277079) (lf 117653516124200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718318632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119165653132) (lf 1053965465221365856) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 7969930297422576746566) (lf 119311441649815) (lf 119311441649815)) (lf 3211591)) (node (node (lf 918828892453732493) (lf 837768494790950964) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120705065) (lf 1103500666028621846) (lf 8120705065) (lf 8120705065)) (lf 140202833862863) (lf 94567060668460)) (node (node (lf 117657878806662) (lf 963882476215304246) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217821735768159698950) (lf 8560027915313891016712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925227) (lf 864774695634255896)) (node (node (lf 123708011454617) (lf 112156897542216) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449747535) (lf 7969714098252183502870) (lf 7449747535) (lf 7449747535)) (lf 8523817079) (lf 94564711235624))) (node (node (node (lf 4630585349) (lf 810742497637990444) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 1080990362460094566) (lf 16040583343) (lf 16040583343)) (lf 66526963769431) (lf 3359063)) (node (node (lf 2214731785) (lf 98964100153396) (lf 2214731785) (lf 2214731785)) (node (lf 104466155389082) (lf 1103500666968145956) (lf 104466155389082) (lf 104466155389082)) (lf 1013431976446263456) (lf 9060679734)) (node (node (lf 119307280507029) (lf 123153356161078) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535120453641) (lf 8560145008904202862600) (lf 44535120453641) (lf 44535120453641)) (lf 827469) (lf 8855355973274968883224)) (node (node (lf 29140078370853) (lf 1080981565829988424) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297862) (lf 8560172040397571784730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1999068) (lf 1144013269854748712))) (node (node (node (lf 319495) (lf 1080958476085690412) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 1103503963624030216) (lf 12550840499) (lf 12550840499)) (lf 123709622509721) (lf 3473785)) (node (node (lf 10403111059) (lf 1035926877187637300) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 1103496271069052996) (lf 1581121) (lf 1581121)) (lf 135805726941383) (lf 128651921014884)) (node (node (lf 12550627475) (lf 1008908577555415098) (lf 12550627475) (lf 12550627475)) (node (lf 12175202411205714526218) (lf 8191327221019652587528) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140203907735759) (lf 954848888546983964)) (node (node (lf 95668720124038) (lf 1080992560946430024) (lf 95668720124038) (lf 95668720124038)) (node (lf 1080978823360118928) (lf 7305793449980110340134) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260681) (lf 105557948629032))) (node (node (node (lf 83572548509830) (lf 1144008871808794668) (lf 83572548509830) (lf 83572548509830)) (node (lf 3691421737) (lf 1103464382010146836) (lf 3691421737) (lf 3691421737)) (lf 1810645) (lf 1053928083772227612)) (node (node (lf 117110136316053) (lf 918839882200645686) (lf 117110136316053) (lf 117110136316053)) (node (lf 1613893) (lf 7453115184498247565320) (lf 1613893) (lf 1613893)) (lf 57731273269289) (lf 954846689523728408)) (node (node (lf 2214846487) (lf 1080969471201968192) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 8560036924712169029644) (lf 42336231399437) (lf 42336231399437)) (lf 16175145169) (lf 85768618442780)) (node (node (lf 102816082665643) (lf 8265105231896812109908) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237829) (lf 8560262121186212380714) (lf 121510599237829) (lf 121510599237829)) (lf 3244321) (lf 128649974579240)))) (node (node (node (node (lf 1597573) (lf 126450683117608) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 1053965466160939104) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 8560289158177139441734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 7896071253637961613364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11511308769137906745368) (lf 1103486372645683226) (lf 11511308769137906745368) (lf 11511308769137906745368)) (lf 140202699579599) (lf 98965107015732)) (node (node (lf 2214797335) (lf 112158239719478) (lf 2214797335) (lf 2214797335)) (node (lf 127008023109831) (lf 7305658325498614562824) (lf 127008023109831) (lf 127008023109831)) (lf 129207851638955) (lf 1080947480969265176)) (node (node (lf 1008911880453062800) (lf 112158239719496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989319) (lf 7969741119849947774998) (lf 6375989319) (lf 6375989319)) (lf 8523800679) (lf 837768490630152232))) (node (node (node (lf 10000343173) (lf 94564711317548) (lf 10000343173) (lf 10000343173)) (node (lf 12953428113) (lf 1144046255204139120) (lf 12953428113) (lf 12953428113)) (lf 66526426882073) (lf 3514795)) (node (node (lf 14026940557) (lf 7896161325630509187124) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956091) (lf 1103500667102363686) (lf 69823350956091) (lf 69823350956091)) (lf 15772475619) (lf 105562176946240)) (node (node (lf 88520954912905) (lf 8053882934) (lf 88520954912905) (lf 88520954912905)) (node (lf 48933703852101) (lf 7969876220142187741192) (lf 48933703852101) (lf 48933703852101)) (lf 62129856929895) (lf 8634031073187070640152)) (node (node (lf 99517413499043) (lf 1080987063388209224) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 8560036935707285307424) (lf 62128917192781) (lf 62128917192781)) (lf 140204310388927) (lf 116553870131240))) (node (node (node (lf 1368199) (lf 918828890037256236) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 1103464381473275916) (lf 1482805) (lf 1482805)) (lf 119311374647448) (lf 3416479)) (node (node (lf 1220629) (lf 1144013269855141940) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1103500669249847366) (lf 4765294659) (lf 4765294659)) (lf 8781695141208057757862) (lf 128651921129578)) (node (node (lf 18143888236557) (lf 954865383637680186) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893214411) (lf 8781695088973470040072) (lf 13893214411) (lf 13893214411)) (lf 140203773485231) (lf 6862999529118679597084)) (node (node (lf 1035923583015338118) (lf 1144046255204073544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 8560181054193896308774) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 105559827677224))) (node (node (node (lf 1155085) (lf 918833285130797108) (lf 1155085) (lf 1155085)) (node (lf 4362526745) (lf 1103489670777962516) (lf 4362526745) (lf 4362526745)) (lf 15101305037) (lf 105562176487464)) (node (node (lf 6641530511650192507012) (lf 1053947873035026486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 55531042054213) (lf 5903624711100845686792) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 1080947480969150488)) (node (node (lf 6375596055) (lf 8633995066380284166208) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082829) (lf 7674728317161321299980) (lf 114912724082829) (lf 114912724082829)) (lf 2007267) (lf 8634031075386093895708)) (node (node (lf 129205167038635) (lf 1008922872817385556) (lf 129205167038635) (lf 129205167038635)) (node (lf 9003002018649834406084) (lf 8781695118660283990078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260711) (lf 963882476215304232)))) (node (node (node (node (lf 1335443) (lf 1053968763756265512) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 126451891093604) (lf 1433767) (lf 1433767)) (node (lf 9076798002144061472918) (lf 8560262142076933308496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3342667)) (node (node (lf 1433735) (lf 8855301945472603127860) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629402) (lf 1103489671583268896) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332689952801) (lf 9060286518)) (node (node (lf 2214797333) (lf 1053958868151468086) (lf 2214797333) (lf 2214797333)) (node (lf 1035945575865442438) (lf 8560036922513145774088) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207784521898) (lf 963853888912949272)) (node (node (lf 11476967587) (lf 116554944118856) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 7305793441184017317910) (lf 14966989007) (lf 14966989007)) (lf 7986798647) (lf 954862082686615592))) (node (node (node (lf 11074117765) (lf 864785691287486508) (lf 11074117765) (lf 11074117765)) (node (lf 105564794618000) (lf 1103469878763061256) (lf 105564794618000) (lf 105564794618000)) (lf 66526426865737) (lf 3359091)) (node (node (lf 1319057) (lf 954862085102796852) (lf 1319057) (lf 1319057)) (node (lf 96114251527134608588390430) (lf 1103490771766001706) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15772442787) (lf 112159246712908)) (node (node (lf 7969714099905612644488) (lf 131949449314358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 48933166948361) (lf 7674737322161552801800) (lf 48933166948361) (lf 48933166948361)) (lf 110620845065368920025317422) (lf 963853891194765336)) (node (node (lf 98967120789636) (lf 128649974808648) (lf 98967120789636) (lf 98967120789636)) (node (lf 101553901350691461298454544) (lf 8560262115688654241824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204243140798) (lf 126450682740776))) (node (node (node (lf 79790579942186610048679940) (lf 963864886311043116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134152566751380) (lf 1103473177566429196) (lf 134152566751380) (lf 134152566751380)) (lf 14966939803) (lf 3441023)) (node (node (lf 46732801187861) (lf 9371999930721760002100) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624713411) (lf 1103500669920936016) (lf 13624713411) (lf 13624713411)) (lf 1908841) (lf 702645109585575960)) (node (node (lf 88521223397525) (lf 102262635266106) (lf 88521223397525) (lf 88521223397525)) (node (lf 13893198019) (lf 7674521151578461880332) (lf 13893198019) (lf 13893198019)) (lf 9372026984762366017710) (lf 810733702887145500)) (node (node (lf 7046766631) (lf 1035940071327170636) (lf 7046766631) (lf 7046766631)) (node (lf 14295916691) (lf 8560226090190170095654) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 105561169854504))) (node (node (node (lf 81000834017446539126980612) (lf 98962757828660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120623129) (lf 1103503964429336596) (lf 8120623129) (lf 8120623129)) (lf 14832738461) (lf 117656804573224)) (node (node (lf 7822230220957885309060) (lf 116553870278710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 954875284410613892) (lf 6124994647185017716744) (lf 954875284410613892) (lf 954875284410613892)) (lf 66528037642281) (lf 810731499434704920)) (node (node (lf 87045020344130017658339344) (lf 963875881427320896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 936861435992506508) (lf 8560226075896518934540) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635) (lf 1053928081826021404)) (node (node (lf 1053944579064430763) (lf 116556286427220) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9003002018649834291348) (lf 8560199085085080240196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277113) (lf 1053954470104891432))))))
set_option maxRecDepth 524288 in
private def p16992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc28c4ceb88f205aa185c02f06520c2c674c5df00c1339e067815099cb16942de4ce384ce0402670c0d3049e054266fc0bb19bb00ec6234cdb87c211b4242846282bf032c0af815098fb06ec0de825104bd3066056803306e201fa06ac15101aa118a32dc0450cb5303625f8c7c981330341c683971811303660c838b1819133626684cf0b1133662c685ae99af11ec6394cd588fa16ba173c2e905ce16220b1c1630b5d179e23b837c818f09ac06385e7009d0b8617082fe99a7153c2dd4cd187ea16ba246c5a5091a16fa667c4790b5d33362a1851c999701540524cc98a3e16140d1825f037d32ee1108cba998f03e407f80cd04b932f616b83088a8b15140524cb98192043a0bfc02902ae05fa628c22f18a1323625b84d898c30ea418c45f78bee32e262bc39d0799311616e82fe987f315c0de46538ca60b1a32dc3f30605195e1d58c3e8ca708bc2dd45f78bee17c414a4645845e0292059c0b3188d190e0b68155005605fa320c0b706f6023231fc2dd06050b8e090805e85c30b8c17085888c7b169424685ba8c1b01c430644198832106a31dc0ed18890eee05883ba8c73137c630463780b232f231ac16f0cad071e0388c8c826f0d1409b40638096018a02fc04b00bd0196025806480c3012c030404f809e071a03fc07100fd0c2e028830a80f701c403d435180ea0d42184c05106110c3e028830e861b014418641cb809e072a0e4c04f0391040e0268102820b01340824107809a041a080c04d02010d3e03a834e86a701d41a9407d80e201f20f6c07303d90d5603a8354801f191400746318ca6190230dc6530c3518b631b86348c4718dc31646198c7a186215ec65b0579182e30586228c0318c431d45ff8c6218022f8c6390bfd170e31c85f08ae7190c2b942bd8c7e15ca007c5c3001d05fe057804b02fd05ce14d817304260af265cc04f1971329e02b8ca69877016461d42618b1a09820e7c057039d074e02b81d283a3015c0e843f98b160fe218dc0590635042602a8108821f0154087406f80a601ba085c05502150ffe2c583fe87f7162c1fd43f78b160fda1fec58b07f9097e2c6825e84c71634131431d80b20c7218fc059063d0c6602c831898b7163462d4c5585ca31520ebc05703ad019e01a80b300cd05fe0bf805e990b01540958c8498fb12f4012400b84ca002a063c173009e09ac063432180b20c82304c5430b81181e31886088017085c0278173001617d463e400584d200122fac5f50c8a181a30fc60b0c3d331601080130605330e01c8c4a998306740de406b8176015c0358ca6997f0ea426e4cbd81860e740524cbb81860e7c052406b802a01aa647c135082d1836647807e821b01540864131826202ec02a806e8bbf18342e44097812e18742ef4cb9842231f232ac60f0c3b195430e4611843a02922f0c21d1969177604b85dd0bc2194c32285c90c2201840038308996f015c65b43bb86760eea65bc21f014932d605f80a4996714dc4e94cb1813a09120eac05703a93236014807e990708ec05246578096045408146218b9a1882320c5dd012d17e632b86410ae5002e14d82bc800b012c64686310bf2071c00580051905323602585d10bd2323230bc60b0c2d323e64780968bdf088c2b8417f8bde05fa657c5cd0bb1031e063810098ef015c63b4cad843a080a655c65d0c07195c3014c4980a600dc62445db8c46182c2ed4c91816a08346484ca9834a089410147779952036406e877699531cdc06f86e2994f087c0e74ca5884204cc20b4ca380aa32122e3c5c70c5931de10f8c7699430f4c25046278cae189a64fc24b053d32762cc84830b69326e12682bb053d326629987fe8cb3196c32c8c6e992f0e840524c95806e01b2649c03900d917be2f785cd8c8a17322ebc6550bad324601f8088991f177432985d480d300dc0344c8d80be000c0804c8b8072311a644c39b014931fe63f80968bcb19142f24c7f8bca19142f045e38ca6178a63dc05f012e31ec2e445f398fe17ca033c05300cd1836329860c990f08841664c85819204222f3c5e70c7217da641c10100be32062f18c7f8ca617222e2c5c50bf1070611381fe837706ec00a81c098fb066c0e34c7b8ca6177263cc057045631de0ce81ce985b163c2d98c2d0b5530f601d8c3c98eb15242de41a9834e06a42c445c78b8e1942639c58b0b5d31c62c884eb0b5531be2c785b498db315c0124c6b8b3616d2326c58b049e03bc12f45ed8bda18a632686288c5f189432d862e84ab0ab4157825503f9192e11e8235014918ce11281fc87a7192c326863287970f2c04e83d298d3109c1eb83e8834306840cf82b098cf067c632c22703f9318e16182ac80db014c036425d8b1a0972630cc6116960cb45a04c61826e2d341988b3e98bf02740ca413786860cac5a1406980a602e409b806898bb18e42f34c5b849e097262cc0a10049315e0d081a30b1110662d3841900b20e8c18d4c5580b20e8c18c4c538ae2088c628c3ad0149313e09c845a989b032407c4c4b80a6312605d806a988f014c0354c4581c206dc0124c438b461412620c2230ac9107e20f857f083130fe02c82dd063530f602980bd00d530ee1ce8318987315e461bc47f0b5d30d611481fe986706940fd4c318af230be23b85ae985b191c615c65b0cb1075e0d2822503ad30a613c828f0f85) (ReplayFast.packedGroup 6 0x2b82306c367002203f446e83730c86235c02c805700a6012446f803301be19c4139866a806729fc53a8a7714e629e451c81790066085c1cb80a90c19237e02b805514c2295452b8a5f01be09ac33548dd968e0e1246bc6c904e61a8a465c5210a462842464c8c90a46232a0f7c1ef014916ce15d8c9b195616ca45ec2271a4a006405248bb8a42148c4fe488d940614a44fd46c79176148c45e46c58d8e148c36247018e1a1c0413c86fe91170a1436946d5850a260a368ca330a522892367c6cf0a42148c36846cf8d9e14a436a48878452158a150c8dd0542163c2ca88868543236c46e85ab0c92180c446852311160a8446b488d911a0a8446f48dd91aa148c46e48db913a148c44d46938d261a6c13c86908f5323743d4827d11011a6621c843b115d1a5e34b88d10a42234a34bc5290a46236a321c6970a461a62202c5930809001e0588006800b077400241cb82ea072a031c0b100c5031e10b80c687630ec465942e380560b8a2f9c3351a8917766a78d508abf088465a411d823a190a04ac4730129075609d855e838f0ae463540b38152071a01ac035016507261128c32820308740fe4095829a119a049c1891a65002610f81d480031774000800906a502462c284d880bf09a408c81dd018a00ac0498101012a02440e485f300bd024e01581dd0bd231742e285cf0392024c171462f849e0ab2086c10d1972051a027c19903b2013a202c3d7080a10a431747758eea279c295852913c1279e3ba8a230a5e279a3bac5210ee9101621483d7080901f603e8b691759359e23a83f895eb048c57a4d4789e6359a659c32f1ab927364e38cb31399271e29d8539138d13a627484e709fe1fb2274c7f309d2272a31ccd470c71352e05d8244826f351c5a6813716a11dbe455899f01be1dba6a3cd4b1a8d197e06f865e9ad3359c4e184ff0fd5359e28084fd1039359617c82f70fc501ee014807a9ac7067c0de4d6187b6119225dc4bb00492e1616e8c3a96c70ac41664633834a18ca03dc0a900f6017a2afc0b900dd12f609280af00bd0d6e25e835b0a3115762ae80a30abd2be602080888d972be408c8b848d8710ac218843713ed18c605d806e8bcb1794361842f0d81179621d84290d9517562bc85750841071625385ae80fb056c0aa8b62806311440c9400f806201c4062816f00fa02ac2ec85d50bca003c31881c50201357e0bb8403020535766ae833b068230426aecbf9068e2ff26adc34115993566238838097db08641088bec80fb056c055807c9aaf016402b85a709b135161968d4481ef006400880fd08a203da6aac5870b0210826a9c331067a2cc26a8cd5117f60d245fe4d51867e0d046094d4f86520cd41998c049a9b2b5419d8acc9a970ccc1978335183d35265a1832516712d1e00e80110b160c0a578cb4706de2bc26a3cd47068a0d1c6094d47981e0d246084d45864e2cd26a1c5830afa107226dc58d186d135e26d857d09ad31ee0148c7a9a830d7428c434f85b60d3a69fc0d702f604f269ec47119b134e6197832d16a90c2e16b830a95fb046c57e4b83822e2bd257bcafd02262bda346c125024204645c1468b87e216ba11fc209047d199669c868b035e06cc3464613847206f2143c2870c26198c13786648c2709c413d8672850f199c33a82870d21001e2e78613065e0c240038060800b04640024d3b88e605aa671cc59063506a60d481ce93c705d4062811319c50336066801504a203da095c12b021506460c883c509591dd6292852313c51cd611b80a48dc334ec39a86e101ba1dd239ac0d901be1cd269dc7090eba036c45d4d399a721a0c0d786969a7306d40d886728a93152469bc5a30b7534d62c885aa9a6711e42564c7587c2118c63f84209747163c2d54b5f831e0b4a5adc5a318e905fe0bf8b5f06d22d6a0bfc36d06de2e8a0b6c16d02fd15ce17c83e98ae6188c1f445ff857617fa317c62f07d534c6014805e8bff120463545d18bfe1742697c02900c232bc0e345c78b8e0faa5b4c15916d134ae10f8d2a9a5b20243fa82f50fc906ae0d581ad0b1134ae0ce81d09a5303b41314d2585520542674c3ab063d196610e851903f9186e10e8209033e07ea2fac22105a20b1a1cac6590c8d0d4e674830880c70e2c197806306190afe1ca8511015a0db403e85d50c360d4a03dccaf00f5084e11380a48397084c0cd826b039617d415f4d0d819e043a63fc3a31a19041e0b78c7f020d091e1548227058d0906123809b0481058e0b182d288ff11fc043816a9a47348c69287ad1a4f13d446a4d2589fe13c43d24d2391c21eac27c88d29a4332ec2584b9784ce2e5a68fc3d7084a0faa32fc3d70cbd347625086618c5a198232fc425193a0fac314865e9a3703a412f4d1989f216aa68bc0ef04bd345623a85ae9a270f8423240ff8196054207dc0ff002603ea688c5390b65343e11382ca87ef0f6c1fb4d0d85ca0c6a182c4b1095632ec16942fd85fa005c1824d0b88de0f6c1fc42a1856e0a82684c24f04c1341e127825e9a0b0f641fd4d038c520fb2680c1f7056133fe0c482d299fb11c41ae846299f711cc0a6846499f30f6c2314c838466320a67bc5750b5d33d62a880a499e707dc28d42a3849e0aaa125c24b054533c60cf81fc99df03cc13145b98b720ab21e4c39f079202922efc47108d1018e2ef806299db)) (q (ReplayFast.packedGroup 6 0x281a216c9f5085a269245dc70d110a09dc45048b3849e03cc12f4027804e2282458c21d016a090a39ac73511452256224842f088a1c7a39dc73b086e112c4d4473b8e4210cc39d4255855a160412a486390d6218a447c2c305a521ae167887104da0a0c38c486390e223ec138871a90b31f1414088fa84ab0b0c12a82af045216f23b8c2c30b7d1d863b085250a4e21623b0c86b0a6627aa35ac6b50a4e1484436409f8ee2027a370c4d909aa1b561d583188d6b28cc29688688bc304e416944fd8bc213c427e89be8bc3288c27b89ce8bb3176443186b510c6176437088630bc2176411c86d48bc3176443185e08d67162c66a45d990c617643b0409f813e26022ecc5d910c61aca446c28f0f411b5e1588c650559176600085d90dad1c4e14587128bb3335c11c85d8911709cc14487bc90e30a14139828b0e1d1b5e36b886399ae0002418c343067a0cc45fc482f8b0a0aaa3f0c27f10e5185613f87088c03180430a47d5839e13723d7c2f715511e8e3d2827d10fd1dc614287708daf0a1436b46298c52263239ac28f0f5d1b5639a86d48f3b09cc41a47978aea15dc2694785850a1d9a3bfc445114d11862308588800300043bc87850efe289429888688eff1e5c298877e8f2f09cc499478580021e143cb4799878612b23cbc5230a4e21923c2c0010ef2148c2938273106d1de63bc88310a6223423bcc5230ef11e060c784aa8eff09cc41c47798a4e20ba3bbc5d90bc31784298852f10a91786431853313c1176629285230a4e214a07bc5d9117e03dc4be45d98bc217623b8c2890fa91b863708a248ec3149429189e48daf148c36b475d84fa1e623abc28110051d3e14487d08d9f0a3c3ce400184720002362c39b06c9000636280010d9e1cd629187350a5e25da39ac523050a1b8629789e88d9f1b1400086cf13060a1451246cf8d9e1b5e29289748d9f0a1429289e48d8f169c26946c580021acc35ac8d10a5e22ca359c5250a4622c207bc26d1241027e1408814804f1eb413a8884800300041ab8471004e08e42d7857b0556320c04f82ca804f11c41ab80f70586009c6414697990a107a349c50309d6205a338c39b095119be13982890f850f4e25083d30b55190e27884f313a1085e13c890280671a4c10b86b704e61a72013c643004e00cc291888a8c730a1414487e08c530a0441446058a4626122f0c28504e623c2150c2850541176644a827910f1003e007889a82cf059c44c44c1829205a21e2c5a309b90e5e21d843f13750d6621d843f136d0bbe29d84e718590b5e06083d0849714e429e89c8840710bc222899a826f18e409b41ef8f4609f443e4167851e1e8a07bccf70b7d00061ac835708e2000407b8167072e021c10e861104060f1426041678bb20d5c238808701ee059c16b839703de184405f80c308fe0e1406b85e105de05240f486291176232c0248605049518a6291852112b917b6291895e8bc30bbc0a481e90da217842f686290495181621d8d030c0918a63028629111a183621d83ec8bc30a144a3416782ce0e5c2f045d983de1a5a260c0150981043608681448b9b223c3cb827d10e10b5e07b835705ae0e5e00d809f04050b5e10e8734842f0a1413686ae83df0d5c07b8cad0036320a07bc471029a30e42324001800203da0c8c9c7139d05e623885ae81ef11c423285790b5d019629c8c2c8093148c16b400f84f221fa000c001001d00ce14286d6800300041ab85cc80030d5c00086cf08e21762000c19108e216bc3068357078612a4256823b02f6108c154814903de064c024805300aa015c02c80f70d8a0444019806501be29fc53a8a6f14e629e451c8a7b02f2085c1cb840301620ca4000419188e216bc2ba846106ae06440f7805500b2108436783c30cdb12a4256818f08ad18361ab860d0b9b17340a880190c21183623883570c8617660f783c5017e12b2007c00f0bb117b650785291429176646485d90a46284c139892a8bb3285c139892c89830c0c1c24107809a041a1b9c43908761dca16bc5211451057621c843b138503f613e86fe814f09cc14582890dd1019606f83ed0bda0572019c66d0a4619ba013c6b30a461ad2007c20b08e20d5c1ac8367004e17640538373001e33dc2e688bd07a2176407e8ce70472065c36383d1195216bc306831908a608146238033027e0192007c0270bb2029c1b98357041611c41ac836719ee003a150c27311e9003e2e683d10bb203f445e8ce708c208e40cb82a1098232a42d7860d0632114c5688a7d14d22b5c55b8ae3151e2a8c06e805105ae0e5c007460d8b5e15dc6548c750ade15b426a44c1884610640f242a183d216fc46d85cd032e32a467381490b5e1a64150817d0ec21d5c3ae8759056e0bdc56242a1953e2a745408a9b04d60a84260887e80672954537804d0065176600981508b9b026c101801f02a103f606580fc83cb10e421d84251361029e1058471070a0d6418140658eee148c3704027841611c41ab8359040a053c15481f30b5e18340f780250186009c0538367040a0e140228047007602fc11d850d0cd6348c338807f0bb2173446b877100ca1d3c3bd84ff0ef1019606c815b154228fc54c81e5068e01923b8c50d0cd6037c3b885210a461e023b8c77f0ee213dc3c248d794fe29ec24f8a708ce3299c535849f14b519ae5528ae7093e) (ReplayFast.packedGroup 6 0xa7615d824d0539118623082b0904312dc4d0447d88fa0ff22f3c3c30bcd205e2a08cec89d30e7418f415582aa2a4c0ad8a5882ab05640aa8a5a860b158c6468564836b015418240bd817a30ec00b8c4682af2d645c38157171104962748124836320743d681b50f2506be0d781b111a913a627488211036139c40b482189c213c441044e989da13e427f8a1c824b04943f9881d09e6209a092c12513aa049e27d8a28824b14042744117822e04940938b0283f72c9c5928331165106ae0d581fa85530aa406a447588ea31ca030c02900c10a7e126829e8c03047c0bd868d170508960d28225039d033e067810a86430e8c17283208a7f131418786010a7d177e1ae85de956f11b42448464819303240854671890e19c4231489384f209cc449492b9256215a552c8db004a038412f4aa189720c5426c492b90a613dc42242ed8b06119423482ed125521862c38581083510f642e8861087a1bf254fc4b709a92a761b18462910f011c4a74309833a073a0ffc39105b60c220d6c1ff03f606b428c45158a2a221a54dc5430a352a3e2378d6081d7015402980ea8b7316042bf814d0b7233ea075c18501d604f253fc329180529ee2228ca118e129e650b869b0d5e09bc3434a7781be0fb250bca170d2209f43394a178512283e13986748d9b169402c805507c2124c210468180b201542c28d430272097a2f2c6810bca1b32353c3d70b8f171c2d545e584fa1a9a268c4010bca1b2421286cc83a313440e840078716001a1c9c481072518d62398a0e87ef11b450b414b88e6052a1a9c46f07ed04ae064812a822b0824664402f867600bc030400d822a001c1978c5d0c6a0034001835294eb08dc11880a4943311b450c4a738b1a333a538c5a30ab616f247bc0ef14d11f0647b828f0f810bfe02282fe94df043c535c25304bd03060608c9694d311446b34a5f8a9e33d252bca390b7a0b4c52ac223196928e616280a49433122425644a182fa12824f4ca19146614ac4f44a198a4214944f64395872a2e8a4fbc9f705160a4c3cf49f78e0a0a2437749ef813602742b1498d8bba2cdc4f78b50917327dc20d48b5862e152c363486387360f322dac5b511710ad615a898c83b72f145a881db17c1080e10188628e1f0a4c38747578eae22d23a7c74f1125285e2428d129343150428d473d89ae268462a414b82961cf2465c9a11195285610e82230a35284610e81fa8d971b2c0908113160525560678108929f0b7c01248fb91f6253c21f895491f710ec47d4a0585121f92081c0c502050e4e1c98c0893b30eac21048d78b0e097a2dac8d7088a2762146c5b518d60a322b3c22f0acd27de1d4831a856b258c15a894293e7108c20f81e493df0c9c5a049d991fe240421d890889471fcc406843910290ae615c84a2935b256c2418958912b0b7446d473b912a1cea4c0c811050225fa4bbc2890fa523ee222894a91bb305c69c8c20908f212421d884691b7094412980248c830104320441190a2218421c885c881310442048588911b0e7c1e64721960a100c5a141d1845a0742224c7210e3a11244ce4721888610ec390473597de2fd414d8bb08c730a1444644a392920aec47d442d8766128a0b3c8dd085a25dc4fb409f813e059a314c7350c7218a21cbc9ad072e236a4b4c0e904c51dfe34c877f050a09b445cc8b912411dfe3bf897112fa10e44c0477f8efe10fc21d8968935b2764502843914310a362cb893884ef26b4146827504ee1be2146c719051a1f124d6c8fb0fbe09ec38d4291852209e414786e885730ae415b88ea91c7163c4f74859830602923aec50112e11cd639a88e282cf059c466473d87ca1192013c70110b2009a380c7010eb91cde16080a4886b0a144164427884e10d2215ca151422110421589b08e6310fc2258730884f1cdc39e84270e4926862d384d48e6f110421589ac886b27cc39b8435134128564fa8739086a2692508c729084e1cfa4a0c26f04e21be246cc109083921c62c7859512811f8627084f111b1080e438820305221f82507c14d08d1280e04d82ca836706d40d9879293fb0b7418e49fb89ee13e427887f093f3088416549eb85f227aa246c2c3091927be2cc859b125127ae17b89968e2714c441946158312223a150c2a10e2621fa150c2730c29003e150800e93cf169c2c484bb897212ea4f0c2fb07f90c0602383011177008c0de486390c622ea434c869139321942938a2490d314c42918868938f34742da49bb896617e24dbc043198126a661b87769307070c5ef497b845a06a24bbc44713491c3e13e870e92eb168c2de495d849e346a4a3c0d704bd24b61588d0f05591586111856084ab0b0c12a492b874a0d92478c2f318d1237646e842c91bf10ec21f84430e411d7646f82790eb9237e3ca828f10e5237621e84411371236e4fc8445134d22e64978439121122a6490826f10191ede14482730f6d1dfe46d897a8d331a6445788cd087222fa34cc8a90d321dfa454c8a9087e22e246dc44512cd235e48d843f120122f6380885990b209b413787de8e030a1414482730f6110b63a1872908721ce2101c8630e01079645e81e5040610b2468cc1f177e127c61146c3917a079444a87390d8627d245ec8d711a222f246bc9ef13ee10cc4ce48d1885210fc4d448cb8632135a464c05500a6050a45ec9b9084e))) (q (q (ReplayFast.packedGroup 6 0x2acc5488a51018a04140588c5d0b9e001c01787e715b107462c5858d0e72116c06f86e50312080a0cec32f15b101be091804f00c6056405f819d027601ba0cec063051209cc1458123009e060c0ac858b033a2b8452880b105c617242e985e30c161c1454881330816103c22d8ae715b212641c6832f077e14a4391419d80c60a2414282730516067427b87bc833b162c2c687e50f9e1bb40c2848a82b309645728adf155e330c52681e702420d1c2a687490dd9040e3f088cf09ce234a031c123009e060c05f858d00c61eb446a81590206113c09d88af119a13ec5708a51077207840ee832f11c22acc55c8ad90ae206740e841038b1a1eb4386827b1109018e2c6810300c60a1c294858d06161e92143c70b05261eaa031c5710b1a080c11c81bb017e0a1c559806300de2942185c2930e110a862c684ff0f490a1e2c68203050e0a8432584e109f2152c3d341598b1a0562081c0bf0b1a040c0accae50bde348a081c58d004e04ec22781330b16163416881850792040c13e81730f4a1e6c10f81cf09ee0bdc00a802306062b4a081c3c90b1a1e5443e815910fe13e45708a5107720784441810315650bc61428976853718e444b404f809e060e2c68183118a06d643d827d0f41060e0c1858b036a0756494826f102106d61398285123223cc06f81850ec9060e2c681830e0e1cfc14486f0830706d42c680dd118a0a4c3d0417383aa2ad41348a8682b321d406f8762806702fc2ba858d0af20b441108033014a0b2c24b89d90b75013e2c68027009e04fe2b5850c820708e40dd40638242078412c86e6809f048c027802b02062b7c0c1858d0a12143426182390c9606ec18b8aaf15ae078403141038246013c090802b07920b4405f85770aea162c2bc8173053604fc09981850a1214341b984c3046a08e426e84210faa089465b83a5002a008c1c380890606056418581030bd6317430b85cf05e22b5415f8acc85e3001c186830f05e22b3a14dc12100560b4405f85770aea162c2bc829b02660614284850d06e6130c11a823909ba10843ea8225196e0e9400a8023070e0224181815904ce0c2e3348a8b151202c4185429b8b1a0a6c137827d0e190a6e2c686e7014e1be20eac26704ca2a1209fc58d0dfe1ba41448718809f0b44167813f03aa013c0b9c17305360dce02c85090a1a0c5c325429b8aee15d410dc4dd0a1105ce168857b0b16089410f81cf0556007c0a88189030a116a027ca470aea16f42bd858d055a28f4027822518ee2914520829b04b21732027ca53043615dc2ba8a4304ca013c2f489e31476102c2078a4f149613742d884cb1275013e13286070b8a05cc0278a450c36290209fc5750af229340c18131083a106c1d4864b0a19048e091813f087a0dca1e4c58b0b1a0f2445488be8793162c3db858b0b1a21e413e879e86e71d242c5858d0d320dcc1e447498b1a06140134743996e1352382c0c5020919a62b78a8c887b04fc091818f07cf1634013413f8246108c06b813f028d05d610681ba827f048c06b813f02e906d62c5858d100a27d414488b682eb108c0a085ad0b1616340ba81b50d320f262da826f04e6203209fc13f0846035c2d683e7006a05ac1b984b1187a2b4c21180d70b5a00d4286816b06e615bc25843738b16163434c80df06e61df421f876c86ef15bc28641238246108c2d6858b0b1a1c1439c870d0cd2037c372820306ee1d0c40481890e9212c425582d304420f221bbc37709321d142c582390a6210f2404c5290e891c162c5858d10121c1421f87029013162c2c689f7087e0a2437643778e8a08be2948748816f0ddc05b839b079d030611780c08fd3062425547e795a6011c31f476d933a037c3b641758b16163407b410382ea040a15fc0b1005d056654b8abb14c22b2c5648ac702b20afa3c1c49719a517be2b885ef030615d42bc8c53014a0eac20b463f8b1618fa3bdc52f132d1dbe4e1874d8a52275206cc58b0b1a22fc39c80d90ef5104e0c28146830715d42bc805500b2107209fc13f07ce202209fc13f0306104c408843f0fcd104e2098a0909f626c2209c43f09f226aa0c1c58b13e227d209fc423101204fc209843f0876110c2a681830dd91536404858d091513fe27087a689171e6c06f874c8307035c0c187e8882704fc21188090b1a1eb406f875301ba1be406b87f3087220540c1c187082504fe211880909be04fc27284f909f613d406b85770aea163435e88af1396275406e80df0e521dcc20981830882122c36384d5062e32da245c54d018111062f785710a962162209c5ad02d600d40a3413f8846202406b85ad0b16163409f8441087e10e41a48d470e8a23545098a2901be1e0c0c38ceb096200d41e182fd149104fe4e184231012035c2d6858b0b1a10ec27684ff0886122c54984130e4626d43b7818702d600d409f4a93884616b42c5858d0e4626d43b781870955122e26f842301ae16b42bb85750b1616342bc841d082e015439189b5137a1dbc4e0848b09a6061c0b5854d014a02dc25848098b16202454989ff0a06267a549c58b09f213ec4d248098b16202440684f70fc927c62c589f109f2201252dc4b70a3507e60fb81f9037906a60d484dc94b308ac63c81a7839e069c12e41a9845606a252ac25104b926861d68a5480a3168c2a984d4809b012c02680511601) (ReplayFast.packedGroup 6 0x19865fc834516610ad615a8bfa8943198425042ef85760bba36dc4791a4233fa36bc4790fd11b2e0c38d328d331a640c68a5f0b7615d4617469988ee1e6215ac2b5181d1a5634a8a2f0a7a28ca34ac5390a7628b2346ca31146e14dc51a466b80e2012c0548c7a871b0e841c64669814a12542aa841a8ca7154c676463f8a3e14641148564886f10dc2198730886f18fc21b8443133518fe38e84290e3d18e60a686d68c63148c42645e98bd216fa30bc2c30bd21dc2305c2bb107917e612685f88c0f124c300c3e119f9177e22585830bbd1536606851e89ff153427f45ef80461b822f5c6f70a521bca2e3c3d70b26171a006c38b0019123e2d1848f0ab216ea2f4c2d3134216f22e9c05911290db659a836d166517160bf8ba08b87170c2e287fa8b930b9c18c401f802a007c07c422b84560b1a2e2cd2d0b860bcc3f545c39aca34b22d8c6530b7d05a6021803f02d115360ef81d48a8b242413688ae89ff07540ee81d9161d13ce2d1850889e30d7466644d3897e112a009c01f002606f2264c1f7041d129623685ae893f150c2de44978a8e151201cc0430072050a245cb4f16a616c459642b586160cec5a04117822e0ad2235c1f70a3d112e1ae851e889306e407a826088831b2c08d812915e910f62ae8565074e147a1b9c21d06e508fe10e823e883b16bc1e7847707a1102e061840a883716ec2be85188817088c64b4407802e312a1f5c19f041207f21dfc323197900160578004871b15b41e843738412090a187c0bf19950c3600b86d486170c2c59b832f18010c2e19183291695059e0b3844911be112c222873285c7010c07c42b9881a101c2c442b5856a2c1c08c8b8e856b04a457e42a185720ad2143caad15520dc452e4283891e334a0ccc0a91a5d031e0cc80c684b325ac10bc217138508362c68239004d0106020863e84070b7c18141ef8a822a7a0f1c009044a20820eac1d51786079c58541d583c2078c58f40d381a605420e8c531107d06d62978844833b266429789c483071a343008af683030cbc1918b3882eb0ce46074173802a008c181415787ae10a41f5407d80fa055a0b5c5810b0a134a0b2c4df066a35720aac4c9168902462c0809082830c9c58a41239622144459040dd87c211aa06cc357090e118a045c1f7041e00ae05a808a800300041e4400789ba315428c4001800e048c015800104b20374139828901be1ee406b85ad01621d2c06c87ba824314c442140dd8792000406f82590056001c09180d70b5a075405880dd04de1d9c06c892e81bb02c42d68753102a03660b580dd15322abc556849f156200d406c40dd8b1a05d2017c53110750006017858d000222842c688d50a52238411c8712816316b422784b0809f1c4c46a4001800200be16783e6800300ac003858d005e02c406e802705a6088405d80530aea15e405280010b76013c1d58c8e800302ec169805300020b4c05d80530b5a12b42c68c8703de1cdc3358d230ae217bc09a804e8003321c39b85ad0b1616342bc846306c2000428640dd8b1a06d2058c5ad000e00bc256802b01ae162c0a3813d08a6163420780b101ba04840a088ab09f21e6a0a0c58d09ee140c3d241218b1a1e8c2c68579024214bc291887719fa2202090c58d04fa1e6c13e858d023a143411c811f8a621e1a08eca51033a2b8206ec2210b5a12b42ba858d1136226444882cb09ee16ec33585290ad6227a058c58d0af20b4c44d88730a5e148c4498cfd113900be01580070246035c01780b1028e0366205813c8163163405880cf85a6009a058c0bb00a612042bb85750b1a0acc11080b11136314405284970752228c1ca84df09f2134c15040b18176014c0588c8709221cda058c497147100be01580070246035c2c6889705a602c40a0802f027902c6110858d01ae16b42bc8d0d02ca1d6c0aa80b519960e94234402f84420acc2c686950902162c05d80a5005e0e54463848f08a500be2c6869509be00ba015c0070056048408f8631147d00be629802e805703642c6802b00cf03f4373402b81b2001c015828904b2035c2d6858b0b1a27dc06f86db02d6019c0ba8a4080570364144800701ae16b42c5858d005627dc0dd80df041a05ac36d402b8056016c06c8289050a09cc12c800702462a645578aad023a02bc25e8a950162173c067840b0b862ac424f81710301036600380d70b5a163406e870d0e8a096406c816b00ce07440c181731559074606b85ad0b1a1c3406c816b0e8a05cc5204183800e03742c6870d04b2060c19d872883071634386858b01ae16b406c816b0e8a14c437e847f041a0bf45544173841a056629886fc81bb001c0898121023e2a0451f80dd04b2324c54c40dd82462a8c2d6858b0b1a231420584ad08b5036606c80dd01be1b92082ccaf0165031629488d4816329040588a8280df09fc39340638aea15e4652404f814215d42bc8c5113b100ce22b818f08a500be2c688c109e2230a003c123009e018c0ac858b00de001c08880dd0506116c4be80d9094a024a003c06f0246013c0c1806302b209642c5858d000e00bc099840b0e72116c10180df01261b92017c03302e631dc5418267154d001e0378123009e018c0ac825903a204cc09d80070d5e00ba058c2e3018a3204082402f8b16242449b892109c613cc06f8939127e11043b3400795c2)) (q (ReplayFast.packedGroup 6 0x192431386510c5a193c30c8055069a34f433d401d8b1e16542c883c48023004400dc0190d0d004633b805900a60074008801b14f20fe43c185e508ee0c0c4c68500803714042da844f0bca00640bd85b50846285c00c805900ae19d439d801b04ba02443cf8685090213ac1ca86cd0d11006e50b858d003219dc050809900b2014c00e801100361a0c0de865b09ee08e420e81808b6b285c2da861388da33622dac01907a2114a280c0190cf11346507867288ef111421d86b888eb11dc66c43d384fe19d21e8c6830a5e335c33d417b80a6015409e817b0286108c33a82730ce6097c340879f09020f4453d84df0d810f462408a7b07a6163c2ca83c58d620f1435541bf8cee0154029818f027900661e880190ade184a00cc1bf0bca006435e847509a20ecc23886be89a319dc1e8823900ae014c008801b09a22c6c0ec81bd1619134602b8011003607840ee81bd17810f460df85e500321af4050809900ae0f4436c83b90a0213440ee850d17bd134600c86bd0db214040df85e50772026405083d100a614345a6447599b2006434d826f0d5d06fe23a81bf003211d436c84770a561afa23ac0190cee11d423b86bf0a6608e434744758cee006435e801d00221b4c3cc823908ea33642d786c9060619943d741bf80ae014c008801b0a1a13fc66c81be8033199c26880190867113c3c1401984fa1a9400c84d10cee063c13e805300aa04f406b84330b261a7c35185030d4d134600c86670b6a100426884530b26179402b805304fa232406b86a31a3e188c32885ab03ce077c58e45b58d76199c00c827d0b6a1b3435843c5878a1aa22dac5e504fa1a8c14486910d3e140c2da80551746192432786510c4e1864316834d1a7a1a8200cc0190cce03ac35dc27d0d4903ae22686bb1a15006600c84510ccd006633385e5085e164c33b805500a6006453c827d01d619340778151027a05ec34f850307a6120454747a59a0e04e4447477d8efa09823ccccd90f311e8664382d28f3f016402a8d548ccf09f433347998022006c0df46678d5e0a4c333478781f20982309c67700ae014c008801b0c2613fa228c4510f0719dc02a8053031e05123a4c24f0e9111f6079847c8efb161c1fe46c19aae1a1235dc0ef14f11ab607988d708f919de3568676887f19fc0ab867c88671aec21f84330d811aee35d84290d711ab635686770d5e09d434346ad84f20a3c33a46a98d52148c356473b80b2015c02a80530e76099c1328aff066a2e5239dc05700aa1ade133826517311a7639d8bcc8cef1a7435b827d0ced1db61eb83e8878b016402b84b70aa60f12272c2290eed045608a8d170b0e03bc131846f0dfa0ff2271c4e309ca287c27d89ca89cb13bc27289c289c71fcc40e84e3104506060c08b4d14fe304237ec04718f90ffe66185f5027904560778d1704a60ffc13181b9004a045417285870dfa08e43be41159a2e161c077825307fe098c0dc80250dfa161432681150472186c28d8774860b2f240ee8b28822b08dc11880ef04c6345c2c383fb04a60ffc0dc80250dfa193408a8645059a08e42aa8774822b162c0b58d2b0b0208e42f483050aba0e9c08a416b8b0a16042c384d912f605aa1fdc2390a190fe607788c901de098c68b858707f60fe423d825307fe1db444387828f0b26fc293884a8453146428f822903551e0e02381bd0efb04543ba476d808e184a3b3c27d0f950ec613e87c683030ec40c08b428ecb239429788e887ff094468b40b9817204ec66e83fe8c87297c51c8ce48bb709cc48344fd915609cc48144f589fa28943218a32877b162c0f28ae4824f049c4fd8d691382140c40d4127877a27540938826877b351c6b484f50fe505d62dd82cc80ff0c9c0ba4075980a304c1918c1e80e70ef42ed807e80e301cc038807516e51d8e3b1876512fe09f43e9476584f209d440847638f7224a414788f28b1316243adc3e507c600922e2c5c5126e1ef414788f48b8b171440e875784ea26122e2c27d04f21f5a0bfc17f0b8a2d741b88ba68eab1d5c4bc474f885210ec4074721931624fc13a8826897f09f447c42a78e422d520fac4bf03ea146a069c2a701a51d2e4c889db05ee277a3a4c2c305551cfe6038be90a222ffa24ec43f087621220bbc17102ee2e4224dc49d177a126c468473b84d22e7224ec49d11a11ce62be851a8e672194294886c8d2b030c1e8443188021cec4dc84310e511a3634a868c8cab02bc0548b64869f0d3c32a81fe878711dc1e1873187021c4e05a8712888f1cec39f89b1088e281a38fc5810b0a1352389c38115f20df2385c70b13ca14cc432470b8a6214bc42b470991ea1c1e29788ee8e0b1e143aa46cf815234c2306c7fb0a522002250c81d130a0a0446a442d8e9e0a1436741c78942071a20cc3e108c60f846898ce708310d3617983b3069a10b4306805b1a7d1bfe4b588ab050a270a068c0d1021d19c60a88468877f238c2d0894283030cb40c0439188da19c21a7c391069d0e36061838c87170e2c1df420b841622c237ec47b13c1036623680d880a312dc028406181520182096c12d19451be62d38aa08a2b0e9c28a46f188de33e221bc5a50f050a36637828c885710dc21546e584e62502349c4f70d25198662a8b8507010c2e0218c6c856b0ad4185833306560c9459a42b5856a198419f8337167d) (ReplayFast.packedGroup 6 0x25340a5c3f7090a336c20c8ce705ca107a042c423134e0e5c221842908da052c3958085136507a622883a51746192405b8ba30c92180c29780fb19360a740a481e90a5226542ef82a8816f180c4e0890319360a740a481e907f2177c2754065824e019421182c3083a01942118443085207d41ac8727016e26ba0fac52904b1019622884730072019429489d7120e21c45d1852f057619244ca83950c06120464d829d029207a425a846480cb00e44e289c10a5a01920a5c3c512150216242878080cb2e8c324860308e62704481884b049a0aec1778065185a0e544de89bf0a6a120452d81f5029607a41a682a5010a03c426040b7830e03a42428cdb19d602dc25743a58072271429489d685870b0c0b3818501d225a466181468587062430886d6822709e42804039874a07c42988039022606d423d8cd90835044e089823905860e964e180390a5e335c4cb42c380720e94161896a874b09e41b8c28f0f650be627689bc858714bc66b896484d7169424985be84cf09cc456426184c209fc13e86ec84c31c4414987b283fb09ec48441f18862240a0cbc3d90bf104661fe877d07be0f740dc81b70049044e01c8cd707f1037e08c811315f500c60188196803b05fc08c801d15e20da41b88aee81b72d4408c8baa807307c406f80db134a07f401c860683fb036c4d2871d05261f9206dc1f101be036c16181d1847a0ef427884950b81007e00f8260824b13e427087ec81d710dc2f240db83e2037c06d812501d60792092c1f101be03ac06d845303e2037c16185e90b02168c6218c63024a2fd46868bab04ce240c07dc529120d00e616187a5007216942f440398586093c3a4862f04ba34344478d07041200e40cf821d0316038401281fd06c6188a075c5a50c2d036e0f880df091a036c0e8842a81b7037c0f881d103e2037c135861501d6123422b80fb05f2036c53e8c2e85f31dcc3ac828b0dbd09ae1e980eb03e2037c4e188ab05161c8c0e8c18f111d03ae2c68c2f01d50156244805481d7037c0f8848d05862d7c22b842b0c5e2554075874905fa14340938225180a2f845fa8bab05f209ac47e40eb9386240c13f872281bf03ac4b880df01d625ac268852f12ca148c4b683a503a100460088a568b1300442c4462d80221d6a30bc0110c2d04560088114861700441854623802219a2060c0110181184600886da8bd300442f4460980221a622a6c0110a9912ee00884ba8bf300444f344978022125a2f2c0110c8516ee0088c888b6b0044443440b8022102a2d8c0110c89157e0088a748a8b004451c454380222a92278c01114bd11de00889a088cf00444a7444d80221cda225c01111b5111e008861084270044109443f8022157a21ac01119750ef6008864a850b004431d40a580220292012c0110049085e3bd89c281d713440f88285042e1514298852301d610d42a18cf303ee16142be8ccd0562117c2dd42179a7a085a142c43f042f085c1de852f050a265a1dec21709a207c4127858d077a06d42d781f71a02117466640df912209cc47640db81be036c381443393aa265c1b685e513710aa62918529139d07c615481f100b211c466c8433088e148c3d482890fdd10ce15481f1089601644df85270865112e15481f100b2112c69e85b480b3004402c8c830359112e0f8843f9a7a1bfa0d6c54306ba13c46a081ad0afa089e113849e83e307c4154843f047206d2047c0b5011d10fe21f898e83e309641de82a904b207c40da40598022028c04e8058836b14c40da41f18a86112c30485bb0e7207c4163444b8022125464143bd8a5e1132123c4930b6106fe2a18489003206fc304857f1536091c55b40d581aa119a154c2a90e9a0aa41de847708961254008853114ea213a225c3bd08960aa42388523139e16bc2bc8cfc88ef0ef4154847712dd12d62ef83d5139e12d42fc4607940a229a1e9c52907a5112e1de83d387a626521dec529055327043118471055214844df85af06ba181c3298453024a14141de42a9938212242388521137e0d740df8cfd08ce112c2bf8c39055216fa311c3d3131d17961db8c00849309244a345db8a6220d22a4c53110a1106e3ce882c82bb05744da43a599b2106c008823b0a1215245ad881710420e94109441b8a86106c1ba85708b8f14c431845b58a4603aa228c45112a1160e29485db1159144e4d18529133d1406294896e89d714a44e08521137d134612c852912de14a44ea84778a520a3c3f844518a52254a226c5231325111e29189d0887f14cc219c239109510c613e87ea883700442a185710836146465d857d093d0a1614288a4883b259c13c88fe87f30f4c4ca8529131d0f4e295852f138102060408d5887a307dc417846a878b09e44b9436d934a27ac4e1434d80221d6c54e8024837f11b424485830afa118c289801882f7004460640eb92da1ea414289d0814311346854099832e043202cc3610cd1015e218844680ab1dc4029c575094900761b68aec8037168c00cc4890b75004600880190d0e0f4c33140118036004426f80570bca007400c867f085e164c2d586490c4e014c06b843f01de1342029c057003a006402a805307a2114c0a140578032004426f801b003a06fc06b87830846114433f85c70cf9007621980eb003219f400c86790bca29e400d801109be10ec00c801d0b56)))) (q (q (q (ReplayFast.packedGroup 6 0xa560ee85f7052a17c42e786cf16e20cec5ba42b5806e08e402181cb0ade0ad421dc61308a5109e108821916550ffe265874a87d70fac134826517350fae5cb8bca806f00dc10fccc309f9068e65381da806f00dc10f84270346143427a83730e8e1bd413e871486e7032406d430594de050a10fc1a3006e087c12e826318b610ec128850d09ea031c280421f834600dc27a850d001604320e5c8bb0605066608783fe82bf30145a8898d067613a460f40618a22309201bc03700c2148422140b3964e2c745818b2d0916072a030c0610956330c030c03706b2018462d826304ba094428680b3018f04440c7813902be04ac0f28bb117562d445e281e105a2329c5fa80c717c102ce13180ed04ba09440888359059e329c05984ff0a020bf401585c316be2ee45bc8b3901a605b45d740b388ea1402030c03706b21434059800b831e114c0f28b51031604441678c9105a20dcc1518bf517de03fc5d880610486087c5f081dd001501860f2845317022d442c68205037201842d7830305fa0de416e8367026e0662059c1a3021901860f28b8116a2018460285cb0bae30640598c1f06ce0f2a0d1c4f708a500de28681a304c60c1466384570856032401b83eb095d0c160d1826301da312c182409197562f8413484648023160438f809100220c4c2b143058346143412e8251194e13fc18241a39986068c25780c90856115c28683eb824e036a0d1c50d0346062c0c781e508a6049c1688373054603fc39a85ec8347044466181a3099e2d7c110843b07d63244093850d1a560b3c2c6825708ea071417e821702ca315467484ba899f330c28043058a4620720d1c50d024e04446488c770a022d7c21d822101a20fac12d804301c2068c23a82fd0609068e0de82430046068c04e86e11196168c4f74305859e163412b81b708ea0714182821702ca315426784bb89c61342182c30509761362030c1e508a630145c08b51057e018460f85dd0a070e7434a450188a6043227ecc4904c50c161738c590b91048e18284d103be048a27cc1e703ba2f5c1978bde89c7059462a830509c6174414b430583ce07741828be50a222f6a27bc4750ee9067601c819c81a3097c068813c8353129c0088d37075206a2260c2690bed092e4e6824a8247048c58c418189a213dc19384c082cb05940c044f796462cec2888b3289832cf45a28511164912f614b85f10b9e12f436784c089d70114023826289c71b3c271833b068e2de2271cb7f06822dda270c347066a2dea268cb49165214445ab44c196ce0cbc5b244bf8bba352225acc2717e2144460e44b1992a324c13140cd98ee329c12e80cd04c512be29187448497092c4eb44ab8176098c0768c46894f028c166449d84ba097c0218c4c891b247c40581c31401042e0858262832306444e94487890e1f0413c848704fa1f6a07fcce101fd121e29185c4890b112c12e448388b62362222cc79044a0a8a079ccef01e61bf435643bf8e2a149c37d4125824a138a057c593077d0036057800c87330e6429f44118822211c24e844510b5042e0228cc681930324535810a80231564008446597de17dc5f0445184fa19bc441444388a209fc22144518f860a4c38b444384fa1bda1b2c02106c910ee0c7810c885f30a425f87dc885310bc214891a885f10ec2178918886f14e451044298852248a089c24f0226341a0b5c57b02d510c621b83bc883b1d443c880790ffd0f762c883dc87a7171427084f907a5106e0118021002e06f43c3441981a603fe07f825e87fb097413180f108950fe61fc88370a4620e21fcc5270a6224ca1fbc24f18b633c415543ef84ba097c171c01305c5007e128801e87bf0a2441543dd8b26165449343d38f7e09e43ec43c5926209cc46743a5874a2114292884c874b149c2998992832f162c0cb416582ca17cc5988339167d0a461d2829104fe1ec21d2c6eb04f21ba21cac39504e609fc3734397889607a412f43958f2a0a2c374437184e61de21b0c2730f650d7e2b88b8509ad0d66093835906be08e42e2435f86be0d661b0878506c2140c1ac436189ee171a1afc4f701f608e403743599032149c3c7434d8086341a17cc54b062e135a041c08307010bbe16e86e085cb063c16984ab086a12c212cc74f04b10b0e376801d0fc50aee1f785ae85530f1c1e080a4854b008c00b81bc824b1a4c092869305f21faa14ec54b077907be1ed846f0ce2032c23441c9904207bc11c81c884cf15042b84259900a10bc40341e981ea07a20fac4a70ae107c60c685b083d3039c0124093890e118c06c809306be0d8436241b58ab61564052415d8906271a089c28504b903ee089890704fa1fc2032c0b7138615240328239016e24244b882750fe502de032806f016e09cc0ae88ab047203ea0aec0b704fa05742978d3d0fc5057621880b79206019405b806e829720d4293890481f714c40da8d3d105902de11c85da80df01bc13c827d0f9d01be1b888ec80cb1dbc032858309f9019605b806501f6045403781138a5207c207dc0b7022607c205bc0fb03e10216112873c80cb1dbc03284fd01f6099c032852909f901963b781270a2601940f481f5007202142c78423085202dc2948359135e11b40a540b788462704481815d016e26ac15d846d0cba121466d84191a220d8c4df41f58846252c47d842908da) (ReplayFast.packedGroup 6 0x2e005811509620042044c0db0252046c582405789d60b7c1cb404781961d041da872c8023002c2c6801104c616bc1f883f506a500ce2a08006802300440198057008e0c040de8d6309a5015e0058033008e00442c680571a2a022468540338016163468a803280af002c07381b70b6a05ec23581ee806f09843f982610e5209840fe40118016335c0088776803b007409182c2803b264c00e87248023002c2c680370472004468a825d04a2098c07a8c5b072e0224285835300ca27f417d83cb026d0046005803704ba094413180f5072e08e41188237194e143400840378016034411c8037037206dc00581150a0e02cc1a9812513fa015c09b80f90795015e01c80570aba3094125819081f30bec1cb40d18b1a3452065c3b307721cba059c00b0113045422c4037836e002c2c6823107f6345401b808904be073c2c0858505de05aa044c58d19a100de0058033822a11641a9401f828a2c5c2628b208017087c0058033003e02242158457006e042c12e8c5b04c616040328cc70392263400b831c8113007c01980cb001608e401b861b1042022422b8ce90ada02ca044c51b0b0a0fba00fc03301a2007c00580370472097462d856b14220222068c033001600dc11c856b05c6341c12f861b0113161428d4033801600dc167858d022200cc08780ed01a2057c12e8c5b0472043416985870b021614128841908a608f465381c90452150c23a808909fe049416f85c302950346005810f01c203b401b8239047a125c02840c796aa07745f14033806e002c019825d04c6316c129825101da08e42b58a1100b900ce0688033018e0c12068c0d1018f08e42b5804301c201466b1805c801714340058051003e10ac22b81270346316c085837300ca301437782f70de5014600582cf022209741318c5b04a203b42868127018e329c27f850108ea2d7c17e802b0b8610640a5400b80a2002c065c0cb006d002e286800b022e00dc02880cb849e341c02180f9019607e4158412b8f1614cc3f140ab89f2077c05541178b1a0434252845281a703ec064c9970a662142048c43d0a350146286809108560144019812716a20dcc2f581dd18ee2f82048c0510a1a002e093800a80a3014406980c9022e1434215812716a20b3c12b861b18ee02440ee8be081a7014408640b3826e0192028c50d08ae114c06880e100862d7c159861b006e11d42c6812705fa014417e84530846071402e853519d205940ce8c2d042d01760bd851a80a30344021861b00ba330402887a080bb096c2c68a5b00ba0714266807d82ca019202ec4b7050a0bac28f4037816612c403e8c5b006e02cc03e801f0472329c03e80d3016600dc11e801f040210ac22b806500ba04ac09b815505ba27f436a835e82ab04dc62a81390b860dfc2b8830d011104e66028c01068e2cda095c58d0ada16bc095898d073a0c7c38f813880bb076c27d835912be2894432874503d6017459340d38166055401b858d047a08d42d7846d01a50116022830282ab01f405980370b1a0b4c12e8c5b04c608f42b580cd0b0e16042c28cc7002e142426e81a9063101f60598c9300f904e620d8c3a80fb01f4059803704720b4463b80c908ae10ac1f583bf05c61102069cc5f014901f609c825f0b0200dc68382d301a6324405980c9030608e403e83bd0506321a03ec4550d8601f437185270db904e601b80b304b608e41f740b3843e02cc01b858d027205540afc25d04a2043c0768c5b0a86031c092816b06260ef20aac239021a114c617877682972ee45d78b7902da2ce209cc139021f03440c7810e827302cc01b80430296063c09c81e50472055411a8cc107ee05bc0e5812502be01920b7c3bd046a152c26b86370ae10556168814b821a00dc11e82d308a6052c0aa816f03020e9c2a28566830300dc11c83c3074905be01b82d30472114c0aa825b029633a42c680b3038a010c0b2820307860b84014c5b70b51000e0148003185a1d820aac58d006e114c05981c50ae1052e01b80b30472114c4db80430b1a071414e814a801b00341c98c09071230820a5c4d703ea12b41d481bd00460c62006c02903ba2f7c5eb8be3176e2e64201800c820f16bc2b6812306ea218a055cb17065a2c6a014cb1f16522c245798b05054e08440558269020d000e27c84bd052e000c01485fd0bc6138446e8b611abe2df20a2c4c702a9025e03880a9066a2e545da8bd917aa2f1c32a816f012d02a60388b6f17c62edc5ed8bc917ca02a40b880978a220d5410a80968283052c0c08141091a06640a285c30ffe1d443c8807915d9066659c8b4316ae0bcc1ff4141963e050458b414b829607742e1817f066a2f9c2608b9e82ff1cfc5fe8c070996207a0a5c14b066a0d045e7414b97a60ca45eb414589f613bc50d40b3843e02ca095c37905f902ce059803704c603b412e82510a8616142c0856b194e0ef410d83130a1102ce0598d0704be094c0cc8b5f021f114c18240b3816604bc095810c81af010c61f40b3806e08e40598c7701ae063c168813903ca0fac0a540b381c2043c05940d788760512059c0370ad615bc63b82390086072c15a8c5519b2324418380d7046a33c408882cf04ae0a540c782d102720ef40f283a90a12130c059817f17a20cec5ee4295828a11b4229417f86fe077414a826902fe200c3fa84050fed)) (q (ReplayFast.packedGroup 6 0x341c62d850d02ce116c0268127088a2d445f0808703ba2e0403d8ca30111001600e80030016007c0c2811501d2043409e847f0a1a103c1e58004803f000c2c68c370d66013200ec01f003a000c015825f01e2358c11a800b086216340b18cd902c22d8a015c01d0016000c218824f077a129c1698185003a007c15283bd0b0a16042c380130086002c084802b116a116c45c848280570074001824f0b0e163411a8581035616142b584db0a361dda00ec01f0086000c005802b1a36097c07881cb003a14340af8036807f195c09b402b803e16342c385810b0a093c128825b037a007437e803f00560dfc272402b803e31dc2c2824f04b6007437e804702aa0a94001800b18fe1434465806502be00ac09140478a1a01f2021c0f30005007e001800b0b1a316c131801f08620ef42538162803f000c12e826301ca0ff462d896919de002c2c0858700ca059c22d84830a06007c18a850501f1000e3098002803b055434a40118a522072001cd3d000500360288420801303ec3b7400585fa01f2001c003001a0074008800904be098c00580050372011c2254011803a000c00680110086002402680e1000a002c0db8ce3008f0c442af400980120bf406d40118a160044030401d801a000c00585a7003a098c12f8c770b0a013428684d502d6088c1d5802b02860c3c0a3402b8756088c005840f027a02fc052401d80160034001850d00c2004463b804304b61be4026801d00ca044c069401d8016000c1e5858d029604a43ba401184ba13fc1288ca6801b000c023800d04c6341c12f861b0b0a004463f851f0ee9004600680470006097c1298581022a033400583d90b1a036c15d88d8801b000c023850b022a03341e5800b024e00742c0824f04a2096c03281e909fe003416e811b02462f7c5a68c03081e02cc1348010803b000c07a802b01ce011c2858115019a0f2c005858d04ba012c63f8005041206dc67182e705ba0c4417485a5081a1054620863f02460072002c1550009012e0018047022a03342c68cd101b5011e08a80cd0006002c261804b04be14340b5825f1a0e0f2c0938065003e3414207813901be011c5c68bdf00be2d32025c00b000603d4073804b04b6065a025c00b04ba0944286804b03d101861e5812705fa170c08b811b180501460978416809b116c0b3810a80970c540b5400d81ce0f6446c83f301b50016152831a800708f411c800b000a01341de800305a60654006831707460ea4188804b190a313c07680e105fe218462c825d033e1424151812300c900361de823d00060b4c0ca804d00161244006825f0b0e1604652400d990a313c20f4003877a002c001831707561424065400380160ef4248823d001608e407583bd190e341c0268235021e0184028811114b20b441598387000a023c12b83af0a6a15ac24b854b19e2000c0978137025600340388359019101c624d80c6801b26e413e8900800701c44f98003025600340f38359132e1dcc4848851139601e40e18aea800701c400180ab0019000e167814100050146127849100a1018611e800b01d6321c6838235021e010c127806116c6117466c4061847207e4633405188b6127420f404d847a002c075858d022a0ef462f82d3190e341c651804d07460ea4378404d89221a2c20f404b84c6341c12f85850c36147c3bb401f89d6174a002c23d0016315c1e6888d07360014168819501ba03fc68385e10d2d001611e83cd070e0e6c2b7838d111a16342d78c57001608e4075808f046a1004167825705a6321c52c810f0532093c68382f9008605b4088811501c201441f08cf101ae15f4025840901520bfc16a801f00c2013404b81dd020e00140a0c3590f2614cc4014005896a05dc0a0866b16d600145b04141843208445f9410799321e4200fc2d3190e0a6411e83cd070e0e6c2b7838d18ae08e40478569003e041c0a08b1f162e2c845888215073105060c081df165102a60268141024a05fc0b7404b847a0f341c3839b0ade0e344468c570472023c0a282ff05aa060c02580618256041c0c8404b809601840ee81e701510186025817100c202a20b8c35906920cd44128beb1816144460a4061833201841998bbb182e2df40b8866a80c3018420e8b8083332fb410c83331849060e11e83cd070e0e6c2b7838d18ae08e4047801f020e060c0c8c9930a6621320c1c1fb03022c7c58e8331162d0606213819b03da17ec30f835503be2d2200fc18106b2007c411418195e6134420e4145828a04940b7804b02ff05fc0548bd305b22f6a0bfc1dd0b8605fa0b7caf316722d245a1836f069d05b6651816d07e2116a0b6cc57111a107a0afc15f08b6048a085c50d0215057e1ec847c80c3306c0308bee82ab028c04e8242829704dc6228123824603e41a4833d06862cd20a2c98d0bba354c25f413981662c12094c5a7096e0ae426c410b87960bf408540db824a14241e5816501f6045c48480db1306272a091c0f902460cfc19b8b4c82472ce41a28c028237046c1d983b91001046e40983b50ff1042e07c810a822f03ec3f9410f98b60b32086c0e90825042e07d83cb086503e609c80f906720cec5a840f996960d0460f40db93aa265c1db89b880173364239800a81a31e4c27d8864819715c411a8636810b150440b8085104102ce5d4833b174900463de82f50f69) (ReplayFast.packedGroup 6 0x8342d7408b926e022c078810c82170084001809982160262086c5231279042e0108003021a09c4085827b0f590436085802101b724dc298883b0472036a085c10b04fe0a2c00f887e8217000c010409981321c343728718807b05d42bf803c8213007c469406780ce1c32083c23f0085039e46680e710290336066825e8137026c111874281cb0afc31080e4814f007c05340c782220132054c823018e02a44c34061829e0182063ca1f020e08e406341078a5228ba063c0c7143d00fe01f81228087093c02140ad815a260446241058d6e1a72081c1bb156603fe0d880ff035e06cc41940ff903a06bc43240fd81fa0a241b040fd92121fcc13788ae81f7077c0f38b1281f3182c41d40f58fbe1f3415b882881e7003401340f181d224fc04180eb81d620ea076c57b056103ae298893681d314a449b40e784de24ba072c38906d20eea070c0a31961010e02182210545037e1d0856481bb0eb465f400f801e128206cc53b144d035e233838081a71e4c1408842819714c43c940c985fa0592063c53110cd02e662a8661070502de01a8c4700760e12057c1e10099025e297808680cb0364052405f80be1462023c3a907561702017c4950ab234da00fc047005e007a023c003008e00be01780651a7a1c02032c239005e019469e837107f201960178d3d0106019413e8273023d019601780831a7a14c4032408388e20d740bc85771a82151c24b82a9010501961ef87888027004c04b402f802600bc009852f00ca1f42056c2f105350146081827300a1029e44587a2808f14a403940138006004c02382890191011e00980730a521e8a009c239008e004c144827d10ee14bc43f4099814e0e5414980fc812710040574087885a1d52034c0690171021622681c0807b11e404980a4802700f4009407b889e1e02039c4510f8609cc3d5405d815a01ca026c1050d9d011e001804c807b14bc298878c803b137c042812680271e3c29987fa801b004c2d2801d049e163401e83e10926011c158814f00ba341c00682e702250176127858d12aa316c683842105ce0c2a023c03d0196007201ec0130b4a00742c683e1016e035c62d40138006004a014c3a1073e1702009c01d049e1634009825d029a11cc2dc82b1034205a42c4862d0c6a145c61b807b0c71004e69e803d00ba00a430980c7002608ec66180468027004c043405d8026121c4f4403d80260262014c01d0026121c326827680270074127858d002634040a78179007a06e4014403d807a3422009c01d018e004c1a68028800f12dc0034029803a093c2c681f902f60aac28f805d08c2154c01440cd81c203b401240cb8412316a063cc5b003902de683801d803a11cc66c40b392b6255c21289588157155c2aa80a4815309d449c409781561714059827d0e0d008613b8291051e1c3a00ec01d0b4a0084218824680ff0b1453840798c0a262202bc0570e42015c29480ca80cb09e43da402f851e09f4384401d803a01940178b5b0466000c163402f805e007403c8048805f007401780798b4612dc2a9851b044a001a032c003003a168c03c80651042026203cc01d00f2121c35a40798aa612dc286807e803b000c00e80791a7a121c0544079803a025c3098d3d090e01e42f68960812f11bc66c405983a634ac52a402f8006121a00ec58d003a12940108059000600bc04b8079015324dc045c52f122d01e62e280c7049a01e4297827512f101e64118811101a022c03c8802805f00bc010801d00b2163425280cd01a610a405b80a901ba0f7468c852f0c92191c489890f0c4e12cc1eb815704920af206ec52f121902de21489110f7a24c4492891d09da34d4324862711e202da069c0d3049a0f7406e80df04fa039411c83d281cb14bc2d587f70ffa19241eb89ba81bf09f429787f481bb09f413c82390fad03360108059019a1d9429783b0819b1d9c3b24021804234f40154021819a34f401040cd84fa34f4064c0c90199036e294893e81a709f412c40cd903614ac3fd4021804224d4295891080af171400fc529085d007600f858704a60944017846f003a19c402b8118819720743ab8936803f00bc1ed801f089209740db8396819314bc30640c7818e24a42ce8938818f167c2d08a0a805f000c0174089903a148c412402f8482031c03880c9035a022401789c88193090438580c7890e06b4026c0ab009a1712059c52f0fa102ae14785c504f202a629787b4805f09d40174099890e21a204bc7cd11d609d44a4408b84b2205440884251019022624388250a4e1e4a043c48704ed01fe2d1897504561352024c0490da10196032822700fd00de01b836c80ff0b1c24f407d8a5e25e203dc4730b72053415882ed03e6162203cc4b307ae15ca03ac36502a101c6090898480cb30d40e085bc807b022c01e84c880c300941b1854c803b00740f4405f875a18fa028c93509ce24c2026c52f0a622102021c2cb055500160028732805700ac0218a2880970134418804b18060cac5fe404d80ea01fc600832d17f5012e19b83251821011e2298098808714a429789ec806f00dc4ff82f305ee279201bc2f505ee2772015c52b0a522792010c52f0a52245200fc02108de0d8c338401d86c607ba005c537086d001629685311451000e0018cc309fa000e0018a73003a08e400e82050006054c002895d1166))) (q (q (ReplayFast.packedGroup 6 0xddc561406d86ee2aca01bc58b0027004c01b40639556081c55f40459552081c55e40118aee15d4028820d048a03841108223013616f4008400b8b1a029a000c0010012163405383c9103a002c02782f7003a294466f8ad2803b0f9c004858d014e01b440e400b8b1a029c00585770039000600585770b1a029c000801d824e0074106886880030f2402780090b1a029c40e82f707ce018c16880670802162c0388307008a000405880e709460fb431586190a620d2c3c983b9041a01ba022c00b00e20c5418b83c9009e00242c680a7103a0bdc031822107ce0b4402d80670b16030c1bb8ccb008a2b4a038c06300ce0f9c00585ad0aee01c41bb84350d8e01ec1c64071809e00242c680a7103a0f9c02d811d00db0fec065406387ce0b4c05f800b0aee15d40318317014a0ef4286809a80c70f9c2ba806705a6002400585770b1a018c23b879709ba14340f180a7011101a605380ff155901962d680b680bf29041a08aa880170194282800a80a3163408140118d1a2ba2005c0650b1a002400580110031002e2c6800b00ea0f12005c0650b1a007c0288577014201940058a150122017c28a8ae903ae2ae42658c7f15b1017e05080650aee002c50a850f080215d42bc805f0c7e2b7428c838701be0eac57085d515b2105c16d80690c1e18741b5835080d32b6457081ff07160474569803b026a01b2005c06501420d642ae8ae900d2002c03a8a1a8017028403a800b143901a605080690a7a14dc00f8a2a80d3028400f80d91445019e2c6809880cb08342c681bb0a1204945598059814e03fa02ac0f11279014e004881c809f00240324033896e00ca01fc821024900260278003009e0024023827d04f6016401f81cd00ce014c2c284b90199014e023827d04ea00fc0048225045a146c03c403f809e002418481a6806300bc24281b70a8500be0dc8d2880130024034850c801301a4004802f04810026023800904d207640ef806904fa00fc01884ff172604c4096826300a600d4107405397162ecc1058b6d02b634ec3af4031841200bc013802f00a600340178047001209940ef806904fa041402a812d1a96097c111858517ee146c38f868c801300bc018805b03aa011c13e8275007e01c4018805b03aa01a41208209008e09f413a803f001201544508043054100c60178027001a00bc03e8b1f008e09f4018812d1a0e0b241508bcc80630034017807d163e011c08282c9140600c2017c003005d01f6034804704fa00fc03e8003008e09f403482750eba262a03ecd2700e501c602988a080d3013c0018069008e09f413a89850a462624041807c80d3011c13e827500e1014e00682c91406041a027c047007e09f413a802f1141011e04580470097000c05340478b8a007c045403f84ae22f4017c0a7005e08e402780a704de036a017c0a7003200bc13780c4805f029c0744029801a029c0068027047200a400680eb04de013a014c00d004e08e405380cb10390066039805300dd002607980c90182062c01780090a160744079400980d20064006802704d6114c06480c1031600bc03f8029008e12542e084f10012012c01f407f863e0ef416b80090102012e66f804a805f01fc01780a480d3003401385e90182032400680270316168c03480ed015613c42b0406988de0034064802704d6168c06080cf031601a400c85c1092a0ef416b8009010204cc2af8cb7024a029c0dd810509fe1f12067c18b09e616f427881b50a15032600680988183003406740a38b3616ca033c745045e019c38d874504720562033c0a310d6019a051c00304ed028600680a6813b027401080ef001d02760508020801f021c297800e812b1f7c3a9817d1029024e47180931419020609b89fd02450116022813c80eb007c054406f80de1f743e18279104d01ce08488e080df000c039882680cb01bc00180fd0f35015607d8b2f03ba2f32029c26f127d00c66458c5a8037006c018895a80371f24001801a8063222413988e68037251413a88e680330064247801b0ab6029405f80c3143100660188053003100c6018809c807b2b6401cc32915a500c60188039007a00e402a8030807b003401e81bf091211b400c857f08c62adc2ec82c7014600842ec8609030e01d202ac03d0a9e07c40104039807a00c424485c10a9e154404080a4806300f4244846d017e01542fa843f0442025431e80190afe16e42318065072200c40c983210b7600e204ac03d091211b406083a701da0eac2548463012a30c40c98039827600e428280c880ab02fc244846d0b7e17042bf822308c60e9c052403d807a063c085403d807a122450c809d00aa170204ec40b143101560618544807b122402a846d014602740868a19073600a41d0803d01a90436244805508da062406a83a705a21702076c495074e1bc2037c06f0fe502060c6802080c311c40878061010233642ec845f0225020607682a9021e11c466c80810582009a076c10f00c2043407684710e6102062d7857b055501861ae85df09a614740308547092e0aa404040ed829a03b44d4411381da16ba087c10f06ba11c40898cd9021a045412a8026822b11c4087835d022616bc1ab857b055a084c11e892c8227117c2d7858d0bb1043e23885af021e044c6ac410f821e044e1e083c7088d043e2bc8635021a11c4389410d88e2) (ReplayFast.packedGroup 6 0xd7403c400b8016001603080050055001e2378670800b08e402985310065000e01c801b004e006400180170472001414c800d00be00440298523005a027c07b877f0026001c01e8a770cbe189402a80ad185617fc300401b8032000c00b8239000a014c291802d0042011c017803106ba008c1ad853508e2013c00f4019801a01ca00bc011000a000c00680530a4600b4298804d00961044003835d102e01a4259859708e200643b683e9006e0f5430084690902052414c806b007e005c1464019849a00fa002c01100a614c400c80050089006600680030472000400c801300750066006800304720004020801b006a010c029804900b6148c0168025003a071a001c07d00ae000c00c400d805201f40068018804b000402e80490b32016c00d806500e205f402f89c6803f020423483e50049002e2e6807700b5000600589f9003e07dc1e882af08ba0002030c47100010016002806100c5003e66b802b001e018a01ec07b007900e60048075007100ce004803281030f8c1b1846880ff11cc000407380120142027c149014500d621c804e804f01cc0138239006a14c4029407380e601f6294805280f709b438240158a62005401a40758a5e014a007c2390139002e00580610472003a005c0750472002a03ac1f700e901e6291802c80ef09b40214075805a148c029402d801200b200ac01501a5014e00a805280ab005402a4071802a26b200cc015003101be00a809280db005404a406b802a03e2034c0150151019e00a80f480cb0054059402b802a00aa002c0150009018e00a870a80bf0054150405d802a256202dc0151291016600a881480a30054414404d802a2172025c01510dd012600a8962808b005441e4043802a23aa020c01512ad00fe00a883a807b00543b5403b802a1da201cc015100500de00a885e806b00544194033802a1e4a016c0151049007e00a8048803b1204300401799560a7a000c0010b5d005600f804b0b89004e0008c3680230004617400b801a010a003c2f7009d000600080070026013c0928127041a15041ac80d08003001c09f8001001601ac5284001801600042bb857500220074370840714a10046003800b000233a42848ad914a200d4205803a800f002c000858d000e14240928a5115d202ec6238015002e074c18e8ab915b2132c05380a8800f004400580010aea16341bb850d041a06ec0168007008a16340dd80bb19be00d40328036805b0044286820d00d616340dd800b0089004600580010aee15d42c684d50f2e315428c806b14a2049c1ac820d037603fc520400b805a00042bb85750066030c1bb8c3b09d20e74011800b079e15b465384d48017162c000804f005a00cc5c2837700be0104229839d09d2030c62a85770aea179c005809b0485002e016800100660ddc62a858b009e2e1402f804108a6179c09385ad0172082c2bb851f073a030c005855f002100ce000802d18aa16b401c8033017100e601e8039000200b462a805b0026013c2c582fd00a2048c0888453093200fc093820d125500fe56e8ae101ca2b4a01ec039000200b462a858b06ce0bf401e820d024e2b74570836915a500f62c5836705fa16340dd803f00ee00f201cc001005a31542d6858b0b1a1434284820d102e06ec01c80b905fa00de01b803d80b20a1a01bc01310a6148c42a402d8026013c000858b0b1a00dc01e8ad51a9a0d1c1a282fd15b22b5c1b3850d08a615a4106856b093206ec56d8aab007e0e3c016805c807b00dc009804f0002162c2c6832f06660cd41948ae115be2b3c286845705fa08340888367037600fc0578aac806f0ddc004805b0026013c000858b006e0bf41b3803d15b20474199837b15ca29b40638456807b162c17e83670026013c000834706920cd456b8ad508ae0dec088804d14c900de02d80370079004e2c682050376004a02fc349067e2b4a028c04f0002162c215845700832b441a08ae4806f00dc6ad8a4a806f0c9c19a8a48806701041be40138066162c01b80510176337c01a80650026298a028c205006600dc01f858d008b0164520403f809e00042d6858b0072299c197833b14ca298c05c82fc80731634034804f0b1a0cbc19d8345007201645554039816a00042d6858b18aa01041be8ad1011a023c2298457002e318436540378066081402780010b1a0ddc01b8039008a049c01f856d06b21e5c07f8b85017a017a022c20506ee01b201cc377009e0004274812515b229b401a86410072294201bc3770b1a0144061821d048615b41bb80010aee15d43cb84d518aa069432c4033840a163401b821d0066030c1bb8045048615b43cb8051824a0142019c037040a00042c580630a1a14240198205000216b42c5858d001603fc557802700ce0b940f2403388a6115c00085ad0aee15d42c5858d004e08943368b5f047a00cc06e808480c7081401b806300db1634028c0a700a1018e00085770aea137c093812504ce040431985ee808b087431b403b809e16b42c58ae114a20c8c56982fd198a05cc01d80d6806f01dc02780010b5a162c01b82fd0172018c036833519be0112036c5ad000201dc2c5803705fa02e4031804f19be0114197806d040e2acc1bb8aac80db2b0c1bb8ac0808b29141038a40806f01dc02780010b5a011401b80b900c60c9c02280770b5a00dc1c2806d040e)) (q (ReplayFast.packedGroup 2 0x2c000801480070014006829900be00243148053001e000c1ed8005004229a40718007001a00240298011012d003e001800f000a02b404f8c9d0cba180c2978027010e327c0a480128013000c007806f000a0084004864d01de1d8c028806707b6342c47b842300da057402c401380060f6c23d84690023) (ReplayFast.packedGroup 0 0x7f001a002402980050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16992 : (runProg 6 (evenMask 217) (s16992,get4 s16992 0) p16992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h91 h94 h100 h109 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s16992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5145 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u69 69),Z5779,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2189,Z7808,Z2189,Z2189⟩,Z3586⟩,⟨⟨Z286,(R Z5323 u91 91),Z286,Z286⟩,⟨(R u28 Z1405 28),Z6174,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2401,(R Z4162 u84 84)⟩,⟨⟨Z514,(R (R Z5447 u91 91) u100 100),Z514,Z514⟩,⟨(R (R Z1761 u100 100) u114 114),Z6757,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2685,Z4786⟩,⟨⟨Z783,(R Z5636 u124 124),Z783,Z783⟩,⟨(R Z1974 u118 118),Z7032,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2957 121),(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5184 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5856 u114 114),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2241,Z7846,Z2241,Z2241⟩,Z3691⟩,⟨⟨(R u71 Z329 71),(R Z5350 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6330,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2477 u46 46) u64 64),(R Z4326 u91 91)⟩,⟨⟨(R u28 Z560 28),(R (R Z5471 u91 91) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1817,Z6817,Z1817,Z1817⟩,(R u62 (R u54 Z2774 54) 62),(R Z4842 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5668 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),Z7266,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57),(R Z5079 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5974,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,Z2257,Z3835⟩,⟨⟨(R u71 Z369 71),(R Z5384 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1581,Z6474,Z1581,Z1581⟩,(R u54 Z2572 54),Z4554⟩,⟨⟨(R Z595 u92 92),(R Z5507 u91 91),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1834,Z6865,Z1834,Z1834⟩,Z2852,Z4886⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R (R Z5695 u100 100) u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z2059,Z7496,Z2059,Z2059⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5098 u84 84) u91 91)⟩⟩,⟨⟨⟨Z163,(R Z5296 u124 124),Z163,Z163⟩,⟨(R Z1339 u94 94),Z6066,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u109 Z2339 109),Z3885⟩,⟨⟨Z469,(R Z5415 u124 124),Z469,Z469⟩,⟨(R u65 Z1694 65),Z6682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,(R Z4745 u114 114)⟩,⟨⟨Z685,(R Z5582 u124 124),Z685,Z685⟩,⟨(R u109 Z1911 109),Z6915,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2874,Z4951⟩,⟨⟨(R u28 Z984 28),(R Z5739 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7628,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3385,(R Z5126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5151 u84 84) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1103 88),(R (R Z5805 u114 114) u124 124),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2219,Z7818,Z2219,Z2219⟩,Z3611⟩,⟨⟨(R Z294 u69 69),Z5333,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z1409 28),Z6202,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u109 Z2430 109),(R Z4186 u84 84)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5452 u91 91) u100 100) u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1787,Z6791,Z1787,Z1787⟩,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R Z4793 u114 114)⟩,⟨⟨Z800,(R Z5648 u124 124),Z800,Z800⟩,⟨(R u7 Z1981 7),Z7078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z5058 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5192 u84 84) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R Z5860 u114 114) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2245,Z3710⟩,⟨⟨(R u7 Z335 7),(R Z5356 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z6370,Z1487,Z1487⟩,(R Z2501 u128 128),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u28 Z566 28),(R (R Z5479 u91 91) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1822,Z6827,Z1822,Z1822⟩,(R u62 (R u54 Z2783 54) 62),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5673 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z7285,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3069 u91 91) u124 124),(R Z5084 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5251 u100 100),Z88,Z88⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,Z2261,Z3859⟩,⟨⟨(R u65 Z415 65),(R Z5397 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z6582,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,Z2623,(R Z4582 u124 124)⟩,⟨⟨Z599,(R Z5519 u124 124),Z599,Z599⟩,⟨Z1838,Z6872,Z1838,Z1838⟩,Z2856,(R Z4901 u124 124)⟩,⟨⟨Z942,(R Z5699 u100 100),Z942,Z942⟩,⟨Z2076,Z7576,Z2076,Z2076⟩,Z3351,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5308 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z1349 28),Z6086,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R u109 Z2346 109) u125 125),(R Z4042 u124 124)⟩,⟨⟨Z478,(R (R Z5425 u91 91) u114 114),Z478,Z478⟩,⟨(R u65 Z1701 65),Z6710,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2673,(R (R Z4753 u84 84) u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z5591 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1925,Z6942,Z1925,Z1925⟩,Z2878,(R Z4977 u124 124)⟩,⟨⟨Z1023,(R Z5748 u124 124),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z7665,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3428,(R (R Z5131 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5163 u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),(R Z5840 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2225,Z7825,Z2225,Z2225⟩,Z3645⟩,⟨⟨(R u7 Z304 7),(R Z5340 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1413 28),Z6226,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u109 Z2438 109),(R Z4254 u91 91)⟩,⟨⟨Z546,(R (R Z5458 u91 91) u114 114),Z546,Z546⟩,⟨Z1802,Z6806,Z1802,Z1802⟩,Z2735,(R (R Z4801 u91 91) u100 100)⟩,⟨⟨Z804,(R Z5658 u100 100),Z804,Z804⟩,⟨(R u7 Z1990 7),Z7200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5204,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1210 88),(R Z5868 u124 124),(R u88 Z1210 88),(R u88 Z1210 88)⟩,Z2249,Z3756⟩,⟨⟨(R u7 Z341 7),(R Z5367 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6390,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2506 u128 128),(R Z4366 u91 91)⟩,⟨⟨Z577,(R (R Z5494 u91 91) u114 114),Z577,Z577⟩,⟨Z1826,Z6856,Z1826,Z1826⟩,(R u62 (R u54 Z2790 54) 62),Z4859⟩,⟨⟨Z877,(R (R Z5678 u100 100) u124 124),Z877,Z877⟩,⟨Z2030,Z7393,Z2030,Z2030⟩,Z3231,(R (R Z5089 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5256 u100 100) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1270 121),Z6022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2281,Z3863⟩,⟨⟨(R u65 Z427 65),(R Z5404 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 Z1640 88),Z6614,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2658,(R Z4682 u114 114)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5526 u100 100) u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1894,Z6879,Z1894,Z1894⟩,Z2860,(R Z4917 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5703 u100 100) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2081 u100 100),Z7608,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3357,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5313 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1397 28),Z6110,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 (R u109 Z2382 109) 126),(R Z4114 u124 124)⟩,⟨⟨Z483,(R Z5433 u91 91),Z483,Z483⟩,⟨Z1714,Z6726,Z1714,Z1714⟩,Z2677,(R Z4759 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5596 u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z6974,Z1937,Z1937⟩,(R (R Z2925 u118 118) u128 128),(R Z4998 u100 100)⟩,⟨⟨Z1053,(R Z5755 u114 114),Z1053,Z1053⟩,⟨Z2175,Z7685,Z2175,Z2175⟩,Z3472,(R (R Z5135 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5179 u84 84) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),(R Z5852 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,Z7834,Z2237,Z2237⟩,Z3656⟩,⟨⟨(R u71 Z319 71),Z5345,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,Z6294,Z1447,Z1447⟩,Z2454,Z4298⟩,⟨⟨(R u28 Z554 28),(R Z5464 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1813 u100 100),Z6812,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4811 u91 91) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5662 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z7225,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3030 57),(R Z5075 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5218 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1223 88),Z5958,(R u88 Z1223 88),(R u88 Z1223 88)⟩,Z2253,Z3823⟩,⟨⟨(R u71 Z365 71),Z5375,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1560,Z6442,Z1560,Z1560⟩,(R u121 Z2547 121),(R Z4474 u100 100)⟩,⟨⟨Z585,(R (R Z5501 u91 91) u124 124),Z585,Z585⟩,⟨Z1830,Z6861,Z1830,Z1830⟩,Z2827,(R Z4866 u124 124)⟩,⟨⟨Z907,(R (R Z5691 u100 100) u124 124),Z907,Z907⟩,⟨Z2047,Z7466,Z2047,Z2047⟩,Z3256,(R (R Z5093 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5267,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z1302 28),Z6038,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2293 u100 100) u124 124),Z3880⟩,⟨⟨Z452,Z5409,Z452,Z452⟩,⟨(R u1 Z1666 1),Z6646,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2663,(R Z4722 u124 124)⟩,⟨⟨Z657,(R Z5557 u124 124),Z657,Z657⟩,⟨(R u109 Z1902 109),Z6897,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2868,(R Z4940 u100 100)⟩,⟨⟨(R u28 Z972 28),(R (R Z5707 u100 100) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),Z7617,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375,(R Z5122 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5317 u91 91),Z267,Z267⟩,⟨(R u28 Z1401 28),Z6142,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u126 Z2390 126),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z488,(R Z5440 u91 91),Z488,Z488⟩,⟨Z1729,Z6744,Z1729,Z1729⟩,Z2681,(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5606 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1961,Z7014,Z1961,Z1961⟩,(R u121 Z2952 121),Z5018⟩,⟨⟨Z1067,Z5773,Z1067,Z1067⟩,⟨Z2185,Z7798,Z2185,Z2185⟩,Z3505,(R Z5141 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5146 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u69 69),Z5783,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2207,Z7810,Z2207,Z2207⟩,Z3591⟩,⟨⟨Z289,(R Z5324 u91 91),Z289,Z289⟩,⟨(R u28 Z1406 28),Z6178,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2407,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨Z515,(R (R (R Z5448 u91 91) u100 100) u114 114),Z515,Z515⟩,⟨(R (R Z1762 u100 100) u114 114),Z6760,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2686,(R Z4787 u100 100)⟩,⟨⟨Z795,(R Z5639 u114 114),Z795,Z795⟩,⟨(R Z1975 u118 118),Z7038,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2961 121),(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5185 u84 84) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5857 u114 114),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2242,Z7849,Z2242,Z2242⟩,Z3696⟩,⟨⟨(R u71 Z332 71),Z5351,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6334,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2480 u46 46) u64 64),(R Z4330 u91 91)⟩,⟨⟨(R u28 Z562 28),(R Z5474 u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1819,Z6821,Z1819,Z1819⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5669 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),Z7267,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121),(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5245 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5978,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,Z2258,Z3840⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5387,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1583,Z6486,Z1583,Z1583⟩,Z2613,Z4562⟩,⟨⟨(R Z596 u92 92),(R (R Z5508 u91 91) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1835,Z6867,Z1835,Z1835⟩,Z2853,(R Z4887 u124 124)⟩,⟨⟨Z926,(R (R (R Z5696 u100 100) u114 114) u124 124),Z926,Z926⟩,⟨Z2070,Z7499,Z2070,Z2070⟩,Z3321,(R (R Z5099 u84 84) u91 91)⟩⟩,⟨⟨⟨Z164,(R Z5299 u114 114),Z164,Z164⟩,⟨(R (R Z1340 u92 92) u94 94),Z6070,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R u109 Z2342 109) u125 125),(R Z3978 u84 84)⟩,⟨⟨Z470,(R Z5417 u124 124),Z470,Z470⟩,⟨(R u65 Z1695 65),Z6690,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,Z4747⟩,⟨⟨Z691,(R Z5586 u124 124),Z691,Z691⟩,⟨(R u109 Z1914 109),Z6928,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2875,(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R u28 Z985 28),(R Z5740 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7630,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3422,(R (R Z5127 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5153 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1105 88),(R Z5809 u124 124),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2222,Z7819,Z2222,Z2222⟩,Z3613⟩,⟨⟨(R Z295 u69 69),(R Z5334 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1410 28),Z6206,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2432,Z4190⟩,⟨⟨(R Z541 u79 79),(R (R Z5453 u91 91) u100 100),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1788,Z6793,Z1788,Z1788⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4796⟩,⟨⟨Z801,(R Z5650 u124 124),Z801,Z801⟩,⟨(R u7 Z1984 7),Z7093,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5193 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5861 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2246,Z3712⟩,⟨⟨(R u7 Z336 7),(R (R Z5357 u100 100) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6374,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2503 u128 128),(R Z4350 u91 91)⟩,⟨⟨Z573,(R (R Z5488 u91 91) u114 114),Z573,Z573⟩,⟨Z1823,Z6828,Z1823,Z1823⟩,(R u62 (R u54 Z2786 54) 62),(R Z4848 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5674 u100 100) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),Z7288,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3092 u58 58) u64 64),(R Z5085 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5252 u100 100) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2262,Z3860⟩,⟨⟨(R u65 Z418 65),Z5399,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1604 u79 79) u91 91),Z6598,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,Z2632,Z4594⟩,⟨⟨(R u109 Z632 109),(R Z5522 u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1839,Z6874,Z1839,Z1839⟩,Z2857,(R (R Z4906 u84 84) u91 91)⟩,⟨⟨Z943,(R (R Z5700 u100 100) u124 124),Z943,Z943⟩,⟨(R Z2077 u100 100),Z7601,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3352,(R (R Z5109 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5309,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1358,Z6090,Z1358,Z1358⟩,(R (R u109 Z2347 109) u125 125),(R Z4062 u91 91)⟩,⟨⟨Z479,(R (R Z5429 u91 91) u124 124),Z479,Z479⟩,⟨(R u65 Z1703 65),Z6718,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2674,(R Z4755 u84 84)⟩,⟨⟨(R Z704 u94 94),(R (R Z5592 u100 100) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u54 Z1927 54),Z6944,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u88 Z2911 88),(R Z4989 u124 124)⟩,⟨⟨Z1032,Z5749,Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),Z7669,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3430,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5175 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2233,Z7828,Z2233,Z2233⟩,Z3647⟩,⟨⟨(R u7 Z305 7),Z5341,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1414 28),Z6234,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 Z2439 109),Z4262⟩,⟨⟨(R u28 Z549 28),(R Z5459 u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1803,Z6809,Z1803,Z1803⟩,Z2757,(R (R Z4807 u91 91) u114 114)⟩,⟨⟨(R Z805 u79 79),(R Z5659 u100 100),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u7 Z1992 7),Z7213,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57),(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5206 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1212 88),(R Z5869 u124 124),(R u88 Z1212 88),(R u88 Z1212 88)⟩,Z2250,Z3760⟩,⟨⟨(R u71 Z361 71),Z5369,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z6394,Z1553,Z1553⟩,(R u57 Z2509 57),(R Z4446 u114 114)⟩,⟨⟨Z579,(R (R Z5495 u91 91) u114 114),Z579,Z579⟩,⟨Z1827,Z6857,Z1827,Z1827⟩,(R u62 (R u54 Z2792 54) 62),Z4861⟩,⟨⟨Z879,(R Z5679 u100 100),Z879,Z879⟩,⟨Z2041,Z7409,Z2041,Z2041⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z5090 u84 84) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5262 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1271 121),Z6026,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2289 u100 100) u124 124),Z3866⟩,⟨⟨(R u65 Z430 65),(R Z5405 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6622,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2660,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z652,(R Z5529 u100 100),Z652,Z652⟩,⟨(R Z1895 u45 45),Z6880,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2862,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5704 u100 100),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2082 u100 100),Z7610,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3359,(R Z5118 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5314 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1398 28),Z6118,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 (R u109 Z2384 109) 126),(R Z4126 u84 84)⟩,⟨⟨Z485,(R Z5434 u91 91),Z485,Z485⟩,⟨Z1723,Z6729,Z1723,Z1723⟩,Z2678,(R (R Z4762 u84 84) u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z5597 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1054,Z5757,Z1054,Z1054⟩,⟨Z2177,Z7687,Z2177,Z2177⟩,Z3498,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5180 u84 84) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1149 7),(R Z5853 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,Z7838,Z2238,Z2238⟩,Z3661⟩,⟨⟨(R u71 Z321 71),(R Z5346 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,Z6298,Z1461,Z1461⟩,Z2459,(R Z4306 u124 124)⟩,⟨⟨(R u28 Z556 28),(R Z5466 u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1814 u100 100),Z6813,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2767 u118 118) u125 125),(R Z4836 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5663 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z7261,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3031 57),(R (R Z5076 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5220 u91 91) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1224 88),Z5962,(R u88 Z1224 88),(R u88 Z1224 88)⟩,Z2254,Z3824⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5376 u114 114),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1566,Z6458,Z1566,Z1566⟩,(R u121 Z2548 121),(R Z4478 u100 100)⟩,⟨⟨Z590,(R Z5502 u91 91),Z590,Z590⟩,⟨Z1831,Z6862,Z1831,Z1831⟩,Z2830,Z4869⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z5692 u100 100),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z2052,Z7472,Z2052,Z2052⟩,(R (R Z3258 u125 125) u128 128),(R (R Z5095 u84 84) u91 91)⟩⟩,⟨⟨⟨Z141,Z5270,Z141,Z141⟩,⟨Z1322,Z6042,Z1322,Z1322⟩,(R (R Z2294 u100 100) u124 124),Z3881⟩,⟨⟨Z453,Z5412,Z453,Z453⟩,⟨(R u1 Z1672 1),Z6650,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2664,(R Z4733 u84 84)⟩,⟨⟨Z663,(R Z5570 u124 124),Z663,Z663⟩,⟨Z1903,Z6909,Z1903,Z1903⟩,Z2869,Z4943⟩,⟨⟨Z973,Z5712,Z973,Z973⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7621,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3380,(R Z5123 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5318 u91 91),Z268,Z268⟩,⟨(R u28 Z1402 28),Z6150,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u126 Z2391 126),(R Z4146 u84 84)⟩,⟨⟨Z489,(R (R Z5441 u91 91) u124 124),Z489,Z489⟩,⟨Z1743,Z6746,Z1743,Z1743⟩,Z2682,(R Z4769 u91 91)⟩,⟨⟨Z758,Z5610,Z758,Z758⟩,⟨Z1963,Z7017,Z1963,Z1963⟩,(R u121 Z2953 121),(R Z5019 u124 124)⟩,⟨⟨(R Z1070 u69 69),(R Z5775 u114 114),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2186,Z7799,Z2186,Z2186⟩,Z3525,(R (R Z5142 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5148 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5788 u124 124),Z1076,Z1076⟩,⟨Z2213,Z7813,Z2213,Z2213⟩,Z3593⟩,⟨⟨Z290,(R (R Z5325 u91 91) u124 124),Z290,Z290⟩,⟨(R u28 Z1407 28),Z6182,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u109 Z2428 109),(R Z4170 u84 84)⟩,⟨⟨Z517,(R (R Z5450 u91 91) u100 100),Z517,Z517⟩,⟨(R (R Z1764 u100 100) u114 114),Z6762,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z4789⟩,⟨⟨Z796,(R (R Z5641 u114 114) u124 124),Z796,Z796⟩,⟨(R Z1976 u118 118),Z7049,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2962 121),(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5188 u84 84) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1167 71),(R (R Z5858 u114 114) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z7851,Z2243,Z2243⟩,Z3707⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5352 u100 100),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1473 u61 61),Z6342,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2487,(R Z4334 u91 91)⟩,⟨⟨(R u28 Z563 28),(R (R Z5475 u91 91) u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1820,Z6822,Z1820,Z1820⟩,(R u62 (R u54 Z2780 54) 62),(R Z4845 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5670 u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z7270,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3056 121),(R (R Z5082 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5247 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5982,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2259,Z3854⟩,⟨⟨(R u1 Z389 1),(R Z5388 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1588,Z6570,Z1588,Z1588⟩,Z2619,(R Z4566 u114 114)⟩,⟨⟨(R Z597 u92 92),Z5514,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1836,Z6868,Z1836,Z1836⟩,Z2854,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z928,(R (R Z5697 u100 100) u114 114),Z928,Z928⟩,⟨Z2071,Z7562,Z2071,Z2071⟩,Z3326,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5301 u114 114) u124 124),Z165,Z165⟩,⟨(R u28 Z1346 28),Z6074,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R u109 Z2344 109) u125 125),Z3986⟩,⟨⟨Z472,(R Z5420 u91 91),Z472,Z472⟩,⟨(R u65 Z1698 65),Z6694,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2670,(R Z4749 u124 124)⟩,⟨⟨(R Z701 u94 94),(R Z5587 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1920 u69 69),Z6939,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2876,(R Z4957 u91 91)⟩,⟨⟨Z986,(R (R Z5741 u114 114) u124 124),Z986,Z986⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7632,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3425,(R (R Z5128 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5155 u84 84) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1114 88),(R Z5816 u124 124),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2223,Z7820,Z2223,Z2223⟩,Z3642⟩,⟨⟨(R Z296 u69 69),Z5336,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1411 28),Z6214,(R u28 Z1411 28),(R u28 Z1411 28)⟩,Z2433,(R Z4230 u114 114)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5454 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1790,Z6801,Z1790,Z1790⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R Z4797 u124 124)⟩,⟨⟨Z802,(R Z5652 u124 124),Z802,Z802⟩,⟨(R u7 Z1986 7),Z7165,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5196 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R Z5864 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2247,Z3713⟩,⟨⟨(R u7 Z338 7),(R Z5360 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6382,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2504 u128 128),(R Z4354 u91 91)⟩,⟨⟨Z574,(R Z5490 u91 91),Z574,Z574⟩,⟨Z1824,Z6852,Z1824,Z1824⟩,(R u62 (R u54 Z2787 54) 62),Z4852⟩,⟨⟨(R u65 Z856 65),(R Z5676 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z7303,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126),(R (R Z5086 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5254 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z6014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2272,Z3861⟩,⟨⟨(R u65 Z421 65),(R Z5401 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6602,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2651,(R Z4666 u124 124)⟩,⟨⟨(R u109 Z635 109),(R Z5523 u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1844,Z6876,Z1844,Z1844⟩,Z2858,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z956,(R Z5701 u100 100),Z956,Z956⟩,⟨(R Z2078 u100 100),Z7603,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3353,(R (R Z5113 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5310 u124 124),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 Z1395 28),Z6094,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 (R u109 Z2377 109) 126),(R Z4098 u114 114)⟩,⟨⟨Z480,(R (R Z5431 u91 91) u100 100),Z480,Z480⟩,⟨(R u65 Z1704 65),Z6723,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2675,(R (R Z4756 u84 84) u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5594 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z6957,Z1928,Z1928⟩,(R u88 Z2914 88),(R Z4995 u100 100)⟩,⟨⟨Z1049,(R Z5750 u124 124),Z1049,Z1049⟩,⟨(R (R Z2162 u46 46) u58 58),Z7672,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3454,(R (R Z5133 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5176 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z5847,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2235,Z7829,Z2235,Z2235⟩,Z3649⟩,⟨⟨(R u7 Z314 7),Z5342,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1415 28),Z6238,(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u109 Z2441 109),Z4278⟩,⟨⟨Z551,(R Z5461 u91 91),Z551,Z551⟩,⟨Z1805,Z6810,Z1805,Z1805⟩,Z2761,(R Z4809 u91 91)⟩,⟨⟨(R Z806 u79 79),(R Z5660 u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u7 Z1993 7),Z7220,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57),(R (R Z5073 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5210 u91 91) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1217 88),(R Z5871 u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2251,Z3762⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5371 u124 124),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1554,Z6414,Z1554,Z1554⟩,(R u57 Z2512 57),Z4454⟩,⟨⟨Z581,(R (R Z5496 u91 91) u114 114),Z581,Z581⟩,⟨Z1828,Z6858,Z1828,Z1828⟩,Z2825,(R Z4862 u114 114)⟩,⟨⟨Z882,(R (R Z5687 u100 100) u114 114),Z882,Z882⟩,⟨Z2042,Z7416,Z2042,Z2042⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5091 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5264,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1279 121),Z6030,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2290 u100 100),Z3868⟩,⟨⟨(R u65 Z431 65),(R (R Z5406 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,Z6634,Z1659,Z1659⟩,Z2661,Z4710⟩,⟨⟨Z653,Z5544,Z653,Z653⟩,⟨(R Z1897 u45 45),Z6881,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2865,(R Z4937 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5705 u100 100) u124 124),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2083,Z7612,Z2083,Z2083⟩,Z3372,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5315 u91 91) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1399 28),Z6134,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u126 Z2386 126),(R (R Z4130 u84 84) u91 91)⟩,⟨⟨Z486,(R (R Z5437 u91 91) u114 114),Z486,Z486⟩,⟨Z1724,Z6731,Z1724,Z1724⟩,Z2679,(R Z4764 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5602 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1952,Z6977,Z1952,Z1952⟩,(R u121 Z2949 121),(R Z5015 u114 114)⟩,⟨⟨Z1056,(R Z5759 u124 124),Z1056,Z1056⟩,⟨Z2180,Z7792,Z2180,Z2180⟩,Z3501,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5854 u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2239,Z7840,Z2239,Z2239⟩,Z3663⟩,⟨⟨(R u71 Z322 71),Z5348,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6314,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2461,(R Z4318 u91 91)⟩,⟨⟨Z557,(R (R Z5467 u91 91) u114 114),Z557,Z557⟩,⟨(R Z1815 u100 100),Z6814,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2769 u118 118) u125 125),(R Z4839 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5665 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2010 71),Z7263,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57),(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5233 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1228 88),Z5966,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2255,Z3830⟩,⟨⟨(R u71 Z367 71),Z5378,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1574,Z6462,Z1574,Z1574⟩,(R u121 Z2550 121),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R Z593 u92 92),(R (R Z5504 u91 91) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1832,Z6863,Z1832,Z1832⟩,Z2836,Z4872⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5693 u100 100) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2054,Z7481,Z2054,Z2054⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z5096 u84 84) u91 91) u114 114)⟩⟩,⟨⟨⟨Z161,(R Z5275 u124 124),Z161,Z161⟩,⟨(R (R Z1336 u92 92) u94 94),Z6046,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u109 Z2330 109),Z3882⟩,⟨⟨Z456,(R Z5413 u124 124),Z456,Z456⟩,⟨(R u65 Z1689 65),Z6666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z4734⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5574 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u109 Z1905 109),Z6911,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2872,(R Z4946 u114 114)⟩,⟨⟨(R u28 Z978 28),(R Z5715 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2117 121),Z7623,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R Z5124 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5320 u91 91),Z269,Z269⟩,⟨(R u28 Z1403 28),Z6154,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u126 Z2393 126),(R Z4150 u84 84)⟩,⟨⟨Z491,(R (R Z5443 u91 91) u100 100),Z491,Z491⟩,⟨(R (R Z1759 u100 100) u114 114),Z6749,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2683,(R Z4782 u124 124)⟩,⟨⟨Z774,(R Z5615 u124 124),Z774,Z774⟩,⟨(R Z1971 u118 118),Z7020,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2955 121),(R Z5040 u124 124)⟩,⟨⟨(R Z1072 u69 69),(R Z5776 u114 114),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2187,Z7801,Z2187,Z2187⟩,Z3581,(R Z5143 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5150 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R Z5800 u124 124),Z1082,Z1082⟩,⟨Z2217,Z7817,Z2217,Z2217⟩,Z3609⟩,⟨⟨Z293,(R Z5326 u91 91),Z293,Z293⟩,⟨(R u28 Z1408 28),Z6198,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u109 Z2429 109),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z518,(R (R Z5451 u91 91) u100 100),Z518,Z518⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),Z4790⟩,⟨⟨Z797,(R Z5645 u124 124),Z797,Z797⟩,⟨Z1977,Z7064,Z1977,Z1977⟩,(R u121 Z2963 121),(R Z5057 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5190 u84 84) u124 124),Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5859 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z7852,Z2244,Z2244⟩,Z3708⟩,⟨⟨Z334,(R Z5353 u100 100),Z334,Z334⟩,⟨Z1485,Z6366,Z1485,Z1485⟩,Z2491,(R Z4342 u91 91)⟩,⟨⟨(R u28 Z565 28),(R Z5476 u91 91),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1821,Z6825,Z1821,Z1821⟩,(R u62 (R u54 Z2781 54) 62),(R Z4846 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5671 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),Z7278,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121),(R Z5083 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5248 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5994,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,Z2260,Z3858⟩,⟨⟨(R u1 Z398 1),Z5389,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6578,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,Z2620,Z4574⟩,⟨⟨(R Z598 u92 92),Z5517,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,Z2855,(R Z4899 u124 124)⟩,⟨⟨Z938,(R Z5698 u100 100),Z938,Z938⟩,⟨Z2072,Z7571,Z2072,Z2072⟩,Z3337,(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5305 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 Z1347 28),Z6082,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R u109 Z2345 109) u125 125),(R Z3990 u91 91)⟩,⟨⟨Z476,(R Z5424 u91 91),Z476,Z476⟩,⟨(R u65 Z1700 65),Z6702,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2671,(R Z4752 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z5588 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1924,Z6941,Z1924,Z1924⟩,Z2877,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨(R u28 Z990 28),Z5747,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2151,Z7660,Z2151,Z2151⟩,Z3427,(R (R Z5129 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5158 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5839 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2224,Z7823,Z2224,Z2224⟩,Z3644⟩,⟨⟨(R Z297 u69 69),(R Z5338 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z1412 28),Z6218,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2435,(R Z4246 u124 124)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5455 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1791,Z6804,Z1791,Z1791⟩,Z2719,(R Z4800 u91 91)⟩,⟨⟨Z803,(R (R Z5657 u100 100) u114 114),Z803,Z803⟩,⟨(R u7 Z1987 7),Z7198,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57),(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5202 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5866 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2248,Z3716⟩,⟨⟨(R u7 Z339 7),(R (R Z5361 u100 100) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6386,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2505 u128 128),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z576,(R (R Z5492 u91 91) u124 124),Z576,Z576⟩,⟨Z1825,Z6854,Z1825,Z1825⟩,(R u62 (R u54 Z2789 54) 62),Z4856⟩,⟨⟨Z875,(R Z5677 u100 100),Z875,Z875⟩,⟨Z2024,Z7375,Z2024,Z2024⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z5087 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5255 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1268 121),Z6018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2275,Z3862⟩,⟨⟨(R u65 Z424 65),(R Z5403 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z6610,Z1606,Z1606⟩,Z2656,(R Z4678 u114 114)⟩,⟨⟨(R u109 Z644 109),(R Z5525 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1893 u45 45),Z6878,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2859,(R Z4911 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5702 u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2079 u100 100),Z7605,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3355,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5312 u124 124),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 Z1396 28),Z6102,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 (R u109 Z2380 109) 126),Z4106⟩,⟨⟨Z482,(R Z5432 u91 91),Z482,Z482⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,Z2676,(R Z4758 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5595 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z6969,Z1931,Z1931⟩,(R u88 Z2923 88),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨Z1051,Z5754,Z1051,Z1051⟩,⟨Z2173,Z7683,Z2173,Z2173⟩,Z3471,(R (R Z5134 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5178 u84 84) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z5848 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,Z7830,Z2236,Z2236⟩,Z3651⟩,⟨⟨(R u7 Z317 7),Z5343,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1420 28),Z6258,(R u28 Z1420 28),(R u28 Z1420 28)⟩,Z2444,(R Z4290 u114 114)⟩,⟨⟨(R u28 Z552 28),(R (R Z5462 u91 91) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1808,Z6811,Z1808,Z1808⟩,Z2764,(R Z4810 u91 91)⟩,⟨⟨(R Z808 u79 79),(R (R Z5661 u100 100) u124 124),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u7 Z1995 7),Z7223,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57),(R Z5074 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5216 u91 91) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1222 88),(R Z5872 u124 124),(R u88 Z1222 88),(R u88 Z1222 88)⟩,Z2252,Z3763⟩,⟨⟨(R u71 Z364 71),Z5373,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1557,Z6434,Z1557,Z1557⟩,(R u121 Z2544 121),(R Z4462 u124 124)⟩,⟨⟨Z583,(R (R (R Z5497 u91 91) u114 114) u124 124),Z583,Z583⟩,⟨Z1829,Z6859,Z1829,Z1829⟩,Z2826,Z4864⟩,⟨⟨Z895,(R Z5690 u100 100),Z895,Z895⟩,⟨Z2044,Z7421,Z2044,Z2044⟩,Z3255,(R (R Z5092 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5266 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1288,Z6034,Z1288,Z1288⟩,(R (R Z2292 u100 100) u124 124),Z3875⟩,⟨⟨Z440,(R Z5407 u114 114),Z440,Z440⟩,⟨(R u1 Z1663 1),Z6638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2662,(R Z4714 u124 124)⟩,⟨⟨Z654,(R Z5549 u124 124),Z654,Z654⟩,⟨(R u109 Z1899 109),Z6883,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2866,Z4938⟩,⟨⟨(R Z969 u91 91),(R Z5706 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2086 57),Z7616,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5316 u91 91),Z247,Z247⟩,⟨(R u28 Z1400 28),Z6138,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u126 Z2388 126),(R Z4138 u84 84)⟩,⟨⟨Z487,(R Z5439 u91 91),Z487,Z487⟩,⟨Z1726,Z6733,Z1726,Z1726⟩,Z2680,(R Z4765 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5604,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1954,Z7011,Z1954,Z1954⟩,(R u121 Z2951 121),Z5017⟩,⟨⟨Z1058,(R Z5772 u124 124),Z1058,Z1058⟩,⟨Z2183,Z7796,Z2183,Z2183⟩,Z3503,(R Z5139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5183 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5855 u114 114) u124 124),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2240,Z7844,Z2240,Z2240⟩,Z3670⟩,⟨⟨(R u71 Z328 71),Z5349,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6318,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2463,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u28 Z558 28),(R Z5469 u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1816 u100 100),Z6816,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R Z4840 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5666 u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),Z7265,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57),(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5235 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5970,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,Z2256,Z3833⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z5380 u124 124),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1578,Z6466,Z1578,Z1578⟩,(R u121 Z2551 121),(R Z4546 u124 124)⟩,⟨⟨Z594,(R (R Z5506 u91 91) u124 124),Z594,Z594⟩,⟨Z1833,Z6864,Z1833,Z1833⟩,Z2848,(R Z4874 u124 124)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z5694 u100 100) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z2055,Z7484,Z2055,Z2055⟩,(R (R Z3260 u125 125) u128 128),(R (R Z5097 u84 84) u91 91)⟩⟩,⟨⟨⟨Z162,(R Z5283 u124 124),Z162,Z162⟩,⟨(R (R Z1337 u92 92) u94 94),Z6050,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u109 Z2336 109),Z3883⟩,⟨⟨Z459,Z5414,Z459,Z459⟩,⟨(R u65 Z1692 65),Z6674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2666,(R Z4739 u100 100)⟩,⟨⟨Z679,(R (R Z5575 u114 114) u124 124),Z679,Z679⟩,⟨(R u109 Z1908 109),Z6912,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2873,(R Z4950 u124 124)⟩,⟨⟨(R u28 Z979 28),(R Z5738 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2119 121),Z7625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5321 u91 91) u114 114),Z270,Z270⟩,⟨(R u28 Z1404 28),Z6158,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u126 Z2394 126),(R Z4154 u84 84)⟩,⟨⟨Z492,(R (R Z5444 u91 91) u100 100),Z492,Z492⟩,⟨(R Z1760 u100 100),Z6751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2684,(R Z4784 u91 91)⟩,⟨⟨Z779,(R Z5623 u124 124),Z779,Z779⟩,⟨(R Z1973 u118 118),Z7029,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2956 121),(R Z5043 u114 114)⟩,⟨⟨(R Z1073 u69 69),(R (R Z5777 u114 114) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2188,Z7806,Z2188,Z2188⟩,Z3585,(R Z5144 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16992 ok16992)
