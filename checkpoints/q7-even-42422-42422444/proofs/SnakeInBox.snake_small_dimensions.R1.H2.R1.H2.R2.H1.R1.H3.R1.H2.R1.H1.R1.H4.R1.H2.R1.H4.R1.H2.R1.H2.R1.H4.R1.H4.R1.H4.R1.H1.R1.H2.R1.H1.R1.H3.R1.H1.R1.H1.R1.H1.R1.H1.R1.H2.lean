import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 2214846487) (lf 981877084186689576) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 1035940071327137868) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1603345245797105732)) (node (node (lf 221195) (lf 819740903416971292) (lf 221195) (lf 221195)) (node (lf 88859811120682653817520134) (lf 98964100153396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 127556637384774) (lf 113813212455107) (lf 113813212455107)) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 126453166309478) (lf 10805715081) (lf 10805715081)) (node (lf 11812577450) (lf 117660227125306) (lf 11812577450) (lf 11812577450)) (node (lf 114912791199888) (lf 7453160222693544607756) (lf 114912791199888) (lf 114912791199888)) (lf 1958111)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482930) (lf 125358687682646) (lf 1482930) (lf 1482930)) (node (lf 51133398212635) (lf 127554757885994) (lf 51133398212635) (lf 51133398212635)) (lf 3260715))) (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 12819095703) (lf 11543314476) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1026937271326900308) (lf 13624729795) (lf 13624729795)) (lf 128108608643271)) (node (node (lf 95118293049477) (lf 12080734260) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 1035926877858742324) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (lf 202317723467824)) (node (node (lf 12013723795) (lf 8412535036313332006936) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8043699252721969889338) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 127557845483532) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 88520954929289) (lf 8486457122796149047324) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 130856380121156) (lf 6241869901) (lf 6241869901)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 725166411895472272) (lf 918828890037256236) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630279) (lf 119854821277786) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862)) (node (node (lf 647199) (lf 14228217940) (lf 647199) (lf 647199)) (node (lf 127555161366694) (lf 128655075131446) (lf 127555161366694) (lf 127555161366694)) (node (lf 7449747535) (lf 7305766411889671651336) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 117108525670547) (lf 8412670144302153367576) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 1053944574903140410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 7674755344256643710998) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 85769960947740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606761) (lf 116554675683400) (lf 8120606761) (lf 8120606761)) (lf 12913153249393488019486) (lf 3293511))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 55528357404707) (lf 12080185396) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489704943750) (lf 128650914431082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962059)) (node (node (lf 1695919) (lf 983051) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 8486457137089800208438) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 2023639)) (node (node (lf 7822230220957683957892) (lf 810733701276532764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 13690994764) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 972881983854592032) (lf 135804653068439) (lf 135804653068439)) (lf 3490077)) (node (node (lf 18143888236565) (lf 117659019165736) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 1053968763756265544) (lf 105015911211163) (lf 105015911211163)) (lf 1859683) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 4228112411) (lf 1053934679835361320) (lf 4228112411) (lf 4228112411)) (node (lf 1432179319744348190) (lf 8634112166567665778764) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 15571132642)) (node (node (lf 1269899) (lf 11274616839) (lf 1269899) (lf 1269899)) (node (lf 127004935774371) (lf 918833288083767348) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206375243971) (lf 130856380227694) (lf 129206375243971) (lf 129206375243971)) (lf 16040943847)) (node (node (lf 14027071633) (lf 8486204919017992585240) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7453178237092054122508) (lf 1728595) (lf 1728595)) (lf 16577847487)) (node (node (lf 7896026205551489900678) (lf 126454307012636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 14362280022) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 127555160539184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 119858310889516) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 116556286525524) (lf 15235375299) (lf 15235375299)) (lf 131407277777063)) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 12249052438445024641036) (lf 7674539163777948139528) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 954865383637680186) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879364) (lf 720657308803399700) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3211529)) (node (node (lf 119307817394325) (lf 963856090218020892) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 128658296356966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321693) (lf 972891882009526342) (lf 6510321693) (lf 6510321693)) (lf 3162431))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 88521156264080) (lf 94566053838892) (lf 88521156264080) (lf 88521156264080)) (node (lf 98530627489893313900199942) (lf 1053962167626055770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608659625)) (node (node (lf 1187975) (lf 14630838362) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 981884780365283382) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 936823494653018120) (lf 6375989319) (lf 6375989319)) (lf 991349)) (node (node (lf 117108525703317) (lf 8486484142194890063896) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409704) (lf 14227767368) (lf 97318457409704) (lf 97318457409704)) (node (lf 122610110882003) (lf 7305631313796454940698) (lf 122610110882003) (lf 122610110882003)) (lf 3277079)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 116556286296136) (lf 1531963) (lf 1531963)) (lf 122610245099679) (lf 3457353))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338053) (lf 119858847760436) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 118757994176544) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139978)) (node (node (lf 2214731789) (lf 954875280517398604) (lf 2214731789) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 963870383869182006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 6272559594774731063308) (lf 62127843434569) (lf 62127843434569)) (lf 16577650871)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 13691125836) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1044949473497317408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277089)) (node (node (lf 33537319477261) (lf 126455112319016) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466155389082) (lf 7896161338824648720460) (lf 104466155389082) (lf 104466155389082)) (lf 6913024035) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 6375858207) (lf 819749695013699628) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 8412679184486756958292) (lf 12819325087) (lf 12819325087)) (lf 1892455)) (node (node (lf 42334217805837) (lf 837764098019508268) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059360931) (lf 954862085102796852) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314768067) (lf 5903588682303826657288) (lf 129207314768067) (lf 129207314768067)) (lf 16040943791)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 918836583665827898) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 118756651335692) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 2214797335) (lf 85768350007324) (lf 2214797335) (lf 2214797335)) (node (lf 3691307031) (lf 128657491050586) (lf 3691307031) (lf 3691307031)) (node (lf 120410684874907) (lf 7674737351848366751806) (lf 120410684874907) (lf 120410684874907)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 128654404042796) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 1026938370838528086) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526567)) (node (node (lf 139275) (lf 12483354682) (lf 139275) (lf 139275)) (node (lf 26940786647049) (lf 12214403126) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260748) (lf 7674566185375712411656) (lf 114362968260748) (lf 114362968260748)) (lf 1007667)) (node (node (lf 46731190542357) (lf 10201333784) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 8412697184591615311930) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509764628) (lf 127557845549076) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326217)) (node (node (lf 972865490711134356) (lf 981870488727535644) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9076653868811560468630) (lf 983152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1071984267951456326) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 81373256810629) (lf 3506547) (lf 81373256810629) (lf 81373256810629)) (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 126451891093600) (lf 118211393151171) (lf 118211393151171)) (lf 15638249640)) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 7822338321638029361206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1044943974328483848) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 99516339626117) (lf 6862945485923151052828) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318323159184) (lf 15301640264) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110881943) (lf 7674701303260138422298) (lf 122610110881943) (lf 122610110881943)) (lf 3244315)) (node (node (lf 120409073901723) (lf 819747499211669544) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 1026940568519524424) (lf 34638576050203) (lf 34638576050203)) (lf 14967038111) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 88255274414891845003001860) (lf 128654940913716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829174317131) (lf 15570264100) (lf 58829174317131) (lf 58829174317131)) (lf 1071985919098699946)) (node (node (lf 5435957257) (lf 116557561659476) (lf 5435957257) (lf 5435957257)) (node (lf 33538393350187) (lf 100063611977782) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 7305577262904345001996) (lf 62128917192781) (lf 62128917192781)) (lf 1007675)) (node (node (lf 84023517546404981246148614) (lf 819740900531290140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 14227865684) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 118760543928356) (lf 119311441764505) (lf 119311441764505)) (lf 3162407)) (node (node (lf 86322065875085) (lf 918826688061177896) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 8634031101774372962380) (lf 4094124077) (lf 4094124077)) (lf 15369789603) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 8633895976193365557292) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1026937269984690260) (lf 1597507) (lf 1597507)) (lf 13208400242012121219142)) (node (node (lf 112709673787525) (lf 837768496066019380) (lf 112709673787525) (lf 112709673787525)) (node (lf 8486285992611741450374) (lf 981883682867068980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 972854494452875272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856716849)) (node (node (lf 10403094675) (lf 8633886957998994522136) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 1026922976333332538) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 127552744620044) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 2214797321) (lf 8633995046589074866204) (lf 2214797321) (lf 2214797321)) (node (lf 65425170161703) (lf 15435874400) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410617757850) (lf 127556905418820) (lf 120410617757850) (lf 120410617757850)) (lf 3178809))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 10625756950164884619280) (lf 954857684640268332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 1053959968602800214) (lf 55531042086981) (lf 55531042086981)) (lf 131407143297191)) (node (node (lf 253963) (lf 1105992) (lf 253963) (lf 253963)) (node (lf 128104984289447) (lf 119858981978166) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 972868788104249352) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586)) (node (node (lf 86321931657363) (lf 10201464856) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 102262635233338) (lf 62125695672361) (lf 62125695672361)) (node (lf 14497259668) (lf 909809593067536406) (lf 14497259668) (lf 14497259668)) (lf 3211535)) (node (node (lf 32437673631771) (lf 85769423945756) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691323417) (lf 1035940071326974024) (lf 3691323417) (lf 3691323417)) (node (lf 53332690001999) (lf 130857454731374) (lf 53332690001999) (lf 53332690001999)) (lf 3162439))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 819754096281436212) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 1053967665184194660) (lf 963883583311200390) (lf 963883583311200390)) (lf 58830516477995)) (node (node (lf 1433735) (lf 1106032) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 8486421108292781178934) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 1044949471886704648) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 983112) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 972888580521803802) (lf 122609976631447) (lf 122609976631447)) (lf 3375389)) (node (node (lf 8043618172539944263818) (lf 837761897721184296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178124558541550600218) (lf 8053850184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585320401457348688) (lf 3440973))) (node (node (node (lf 756688309476966532) (lf 10200743943) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 56628540153895) (lf 954862082686779444) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 118759067967536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856929839)) (node (node (lf 9731940489) (lf 9329115232) (lf 9731940489) (lf 9731940489)) (node (lf 33538393350157) (lf 100063612108854) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901283135817486237712) (lf 8191020978444014092300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1711434936395464764)) (node (node (lf 100615985504407) (lf 8633913981795782049820) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074901) (lf 14227996756) (lf 4094074901) (lf 4094074901)) (node (lf 119311374647448) (lf 118758396428326) (lf 119311374647448) (lf 119311374647448)) (lf 3309863)) (node (node (lf 86321998758028) (lf 918826691014000680) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094009373) (lf 963882478497087564) (lf 4094009373) (lf 4094009373)) (lf 15772442819) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 4228128799) (lf 981877085797302312) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849198) (lf 112157703012428) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1603345245797105700)) (node (node (lf 352267) (lf 10470088732) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 8043699249423435006004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 118761215451216) (lf 120410416455883) (lf 120410416455883)) (lf 13503521126143666798638)) (node (node (lf 11879456905) (lf 128652189565034) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 119859250413626) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 7674521151578461880332) (lf 114912791199888) (lf 114912791199888)) (lf 1958079)) (node (node (lf 6715326495144419672198) (lf 119857237147676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148162708) (lf 126458199326806) (lf 12148162708) (lf 12148162708)) (node (lf 52232909840411) (lf 1044943976610185258) (lf 52232909840411) (lf 52232909840411)) (lf 3309867))) (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (lf 128108608643239)) (node (node (lf 112710479093893) (lf 981883684142137396) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 1035926878395613236) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 7674521149379438624776) (lf 44535388872717) (lf 44535388872717)) (lf 974965)) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 918836586618650682) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 693635711039127572) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 119307817394327) (lf 8634031075386093895708) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322663) (lf 128658162139236) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 127558247759940) (lf 6241869853) (lf 6241869853)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 88521290514584) (lf 963864885774172204) (lf 88521290514584) (lf 88521290514584)) (node (lf 56630687899719) (lf 1026940569861783642) (lf 56630687899719) (lf 56630687899719)) (lf 9076843046387410583718)) (node (node (lf 647215) (lf 14362001415) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 12214730806) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5302214727) (lf 7674701293364533772296) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 117110136283283) (lf 8486457120597125791768) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795094032) (lf 1053944575440011322) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104422856248672326) (lf 1044949472826228758) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 6862963506918730334248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120606745) (lf 1026937269984591944) (lf 8120606745) (lf 8120606745)) (lf 12913148743045081579550) (lf 3342663))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 112162266251316) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 666609718516678668) (lf 44535120453701) (lf 44535120453701)) (lf 131407411962027)) (node (node (lf 7600842271574581133446) (lf 1138808) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 954863184614424630) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 5903624713299868942348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023607)) (node (node (lf 7822230220957885309060) (lf 8486313007608072929308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 125358016593996) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 891800691847757856) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 18143888236557) (lf 119858042454056) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 126451354222664) (lf 102816351084699) (lf 102816351084699)) (lf 6913040483) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 6375596059) (lf 98967589650476) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1035940072535146572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15571132642)) (node (node (lf 1400971) (lf 11274616843) (lf 1400971) (lf 1400971)) (node (lf 100617059377319) (lf 954862083492184116) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 127558247997534) (lf 129207314784459) (lf 129207314784459)) (lf 131407411994831)) (node (node (lf 14027202705) (lf 8633778871607937433624) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 128655343566906) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 972862191302819852) (lf 5839167571) (lf 5839167571)) (lf 16577716415)) (node (node (lf 7896026205551422750854) (lf 128653330300956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405335) (lf 14630518874) (lf 3691405335) (lf 3691405335)) (node (lf 104576584816600607743361050) (lf 891817184522174526) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 53328528793629) (lf 11543511084) (lf 53328528793629) (lf 53328528793629)) (node (lf 1017928978064261315) (lf 981902374564741206) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 135805324288199)) (node (node (lf 7526974222789667537028) (lf 12214255627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663433) (lf 7822257256844736544822) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493409292) (lf 972862191034384392) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 974899)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 963872582355566650) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 7305631310497920057364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3227913)) (node (node (lf 119307280490633) (lf 8486484144393913319452) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 15435956326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 1044949476047454278) (lf 6241820749) (lf 6241820749)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 1026915281094344748) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 119854821408858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638249700)) (node (node (lf 1302673) (lf 14630871130) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 100062001168438) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 118756383162376) (lf 7449731143) (lf 7449731143)) (lf 958565)) (node (node (lf 99516071190661) (lf 1035911485232824344) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 14362001480) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748167) (lf 972865490777276442) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 102814874558611) (lf 810740299956912168) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399003) (lf 1026938369496236104) (lf 34638710399003) (lf 34638710399003)) (lf 14967070927) (lf 3490121))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 12080382004) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154308) (lf 118757994225696) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 130857656139946)) (node (node (lf 5435957261) (lf 981896878281670732) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 981884780768084022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 6493920523659648335884) (lf 62128917192783) (lf 62128917192783)) (lf 206716307161204)) (node (node (lf 47832447000599) (lf 7527091322972686172188) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 13691191372) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 127557845647392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293473)) (node (node (lf 85837127663781805736280084) (lf 128654135607336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816283967642) (lf 8043735291414593568844) (lf 102816283967642) (lf 102816283967642)) (lf 15504023779) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 10805829787) (lf 7527091331768779194412) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 963886876543598676) (lf 12819292335) (lf 12819292335)) (lf 56631493189671)) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875298467) (lf 963869284357554228) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 630578719186059272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911055)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 954865381221662778) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 7674638245168773726220) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 1677910025) (lf 7822338307344378200092) (lf 1677910025) (lf 1677910025)) (node (lf 34638307680295) (lf 14630649946) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489244874) (lf 1044949475510583358) (lf 122060489244874) (lf 122060489244874)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 53328528777233) (lf 11543642156) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505183301) (lf 8634112172065223917654) (lf 55530505183301) (lf 55530505183301)) (lf 127008828350631)) (node (node (lf 253969) (lf 12483387450) (lf 253969) (lf 253969)) (node (lf 2751766537) (lf 112162400469046) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 972865489569316872) (lf 114362968260748) (lf 114362968260748)) (lf 811091)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 8634058113476532584506) (lf 1450033) (lf 1450033)) (node (lf 14497259730) (lf 972865490508840982) (lf 14497259730) (lf 14497259730)) (lf 3195149)) (node (node (lf 972865490711134344) (lf 1026906483659112476) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691421737) (lf 954875276826345544) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 127557845991498) (lf 53332690034775) (lf 53332690034775)) (lf 3547567))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 819754093060210740) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 128650914381920) (lf 127007486173379) (lf 127007486173379)) (lf 15638233256)) (node (node (lf 1433739) (lf 15436144742) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 8043699250522946633782) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 7674755336560062316552) (lf 14966989007) (lf 14966989007)) (lf 8121147495)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 15435874376) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 972881983451938842) (lf 135804250415303) (lf 135804250415303)) (lf 3277083)) (node (node (lf 120409073868947) (lf 102265856147496) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 1035947767908483144) (lf 32439015923739) (lf 32439015923739)) (lf 1004422578034032798) (lf 3260747))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 12080513076) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 127554489901094) (lf 58829979623499) (lf 58829979623499)) (lf 1957999)) (node (node (lf 3288604689) (lf 117657073287254) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8486529194683838267446) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7453151215494289850380) (lf 62128917192777) (lf 62128917192777)) (lf 1007709)) (node (node (lf 84023517546408279848181766) (lf 8412535038512355262492) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 125358553464916) (lf 3557187621) (lf 3557187621)) (node (lf 14564376788) (lf 15571025956) (lf 14564376788) (lf 14564376788)) (lf 3211559)) (node (node (lf 720662262378037388) (lf 954855485617012776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 954875278705459276) (lf 4094124061) (lf 4094124061)) (lf 15772475619) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 10671579287) (lf 819749698234925100) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1035944469373648980) (lf 4765294659) (lf 4765294659)) (lf 13208400242012121219110)) (node (node (lf 95118293082253) (lf 12080021511) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322021408760414342) (lf 1035926877187604532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 5682263782215928414216) (lf 1679437) (lf 1679437)) (lf 202317723713616)) (node (node (lf 12013707411) (lf 810731503863889944) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 1035930175722291258) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1044943974596919308) (lf 14295916691) (lf 14295916691)) (lf 3252619)) (node (node (lf 88520954929301) (lf 918820093944234012) (lf 88520954929301) (lf 88520954929301)) (node (lf 65425170161687) (lf 15704342624) (lf 65425170161687) (lf 65425170161687)) (node (lf 999919527894007962) (lf 118761215098948) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227961))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 981879282807144492) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412128261) (lf 117655798153302) (lf 46734412128261) (lf 46734412128261)) (lf 135805189808295)) (node (node (lf 385035) (lf 1138760) (lf 385035) (lf 385035)) (node (lf 128104447402121) (lf 12214599734) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 1044926382142177288) (lf 5436465227) (lf 5436465227)) (lf 2023651)) (node (node (lf 99516071190675) (lf 10201530392) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 8634103149472806371386) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 936831191234412566) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 32437539397651) (lf 85769960816668) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120623145) (lf 112157702848584) (lf 8120623145) (lf 8120623145)) (lf 53332690001951) (lf 3211591))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 102266661453876) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 125352379547748) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13355992209000575549514)) (node (node (lf 1695879) (lf 1138800) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 8043735279319965663286) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 127557845450760) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 7822122132367603810436) (lf 98966515908636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405331) (lf 116561923440716) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1044949473094664218) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 11274879016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178115550791936065562) (lf 1035953265466703944) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401457348640) (lf 3457357))) (node (node (node (lf 756688309946753158) (lf 10201653272) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 56628540203047) (lf 963869282075738164) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 118760007491646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856897103)) (node (node (lf 10805715085) (lf 125352379449351) (lf 10805715085) (lf 10805715085)) (node (lf 11068316684945203691532) (lf 12482838586) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 101553901350691461298487312) (lf 1044916486805815308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023663)) (node (node (lf 118208171548823) (lf 10469572636) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557072917) (lf 14228062292) (lf 3557072917) (lf 3557072917)) (node (lf 14564376728) (lf 127554489450534) (lf 14564376728) (lf 14564376728)) (lf 3326247)) (node (node (lf 87971467526284) (lf 954855486422417448) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 981896875395989580) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 6375612447) (lf 1026913082071089192) (lf 6375612447) (lf 6375612447)) (node (lf 1432179320012849182) (lf 112158239883340) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 13134604253569890156580)) (node (node (lf 614411) (lf 10470121500) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8486421107193269551156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 127557308473424) (lf 129206509478091) (lf 129206509478091)) (lf 13503521126143398363182)) (node (node (lf 14026940553) (lf 9329115248) (lf 14026940553) (lf 14026940553)) (node (lf 11611226252) (lf 12483035194) (lf 11611226252) (lf 11611226252)) (node (lf 14027440272) (lf 693631312992616460) (lf 14027440272) (lf 14027440272)) (lf 1827007)) (node (node (lf 7895918115861830975622) (lf 10469769244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148162708) (lf 128657222615126) (lf 12148162708) (lf 12148162708)) (node (lf 50033349713947) (lf 127557845729322) (lf 50033349713947) (lf 50033349713947)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1035944470581657684) (lf 15235342531) (lf 15235342531)) (lf 135805726957799)) (node (node (lf 112711552835717) (lf 98965375615028) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751782949) (lf 1053941276905127988) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493458500) (lf 972859992011096072) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1007735)) (node (node (lf 12013756563) (lf 8633913979596758794264) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 119307280507017) (lf 954848890426392604) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 15301738596) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 130857453862980) (lf 6510321749) (lf 6510321749)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 88521290514576) (lf 963864886311043116) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687883331) (lf 8634112174264247173210) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266164902)) (node (node (lf 81605370723245044590002182) (lf 14362402902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127554691580040) (lf 12214796342) (lf 127554691580040) (lf 127554691580040)) (node (lf 6375989323) (lf 972881982243979272) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 86321931657349) (lf 8634031073187070640152) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526761) (lf 102262635364410) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 127557845565462) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 94569274638376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120508441) (lf 1035944469373550664) (lf 8120508441) (lf 8120508441)) (lf 122610245099727) (lf 3408201))) (node (node (node (lf 22541666164741) (lf 3375485) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357437477) (lf 116560312827956) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 666609718919331852) (lf 40136939708425) (lf 40136939708425)) (lf 131407411765419)) (node (node (lf 1187857) (lf 128652189450312) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 963870382258569270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 666609713080860684) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 1237015) (lf 8633886960198017777692) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 126457528238156) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 936836688792551456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178785)) (node (node (lf 15944730714125) (lf 11275075624) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 126451891093576) (lf 104466155454634) (lf 104466155454634)) (lf 7181475939) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 810742498980167724) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 1053954471044661324) (lf 12819325111) (lf 12819325111)) (lf 1876194)) (node (node (lf 1663115) (lf 11275427880) (lf 1663115) (lf 1663115)) (node (lf 127005338443943) (lf 8486457135990288580660) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461699) (lf 5460866824533992112136) (lf 129206509461699) (lf 129206509461699)) (lf 131407411994799)) (node (node (lf 7674638256168252833928) (lf 702645112806801432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 12483166266) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 720652910756888588) (lf 6107603027) (lf 6107603027)) (lf 16040845503)) (node (node (lf 1253401) (lf 10469900316) (lf 1253401) (lf 1253401)) (node (lf 4228309031) (lf 125358956118106) (lf 4228309031) (lf 4228309031)) (node (lf 122610245066955) (lf 936853181466968126) (lf 122610245066955) (lf 122610245066955)) (lf 3260721))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 53328528793625) (lf 125355869110316) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412128323) (lf 1026938369496318038) (lf 46734412128323) (lf 46734412128323)) (lf 128108608413863)) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751782921) (lf 8043618185729653817398) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 720650711733633032) (lf 114912724082829) (lf 114912724082829)) (lf 1007715)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 963872582892437562) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 972865490374623252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260681)) (node (node (lf 119307817394313) (lf 8634058096983858167836) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 15436021862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 999917877820375110) (lf 6241820701) (lf 6241820701)) (lf 3277119))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 1035922480349102124) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 125352379449440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 128108541542568)) (node (node (lf 1433745) (lf 1106016) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 1035927976699035702) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 127552476184584) (lf 7449862223) (lf 7449862223)) (lf 958549)) (node (node (lf 117108257235077) (lf 83570937692184) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318457409680) (lf 14630469704) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748119) (lf 972868789312208922) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 120407060603027) (lf 6863008542915004121128) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064422427) (lf 117655261069384) (lf 33539064422427) (lf 33539064422427)) (lf 14967070879) (lf 3162443))) (node (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 55528357404677) (lf 125356405981236) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477224663142137864) (lf 127554087247904) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 130857655943338)) (node (node (lf 2214731785) (lf 112159514951756) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 7010429357724455305228) (lf 53331750395977) (lf 53331750395977)) (lf 1007723)) (node (node (lf 84022336846697872777953286) (lf 7822239228152575868956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 127554489204772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178789)) (node (node (lf 85837127663780156267462668) (lf 11275206696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 855786745484361882) (lf 954875277631717452) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772459235) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 10805829783) (lf 8043600165833586163756) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 981901273442500692) (lf 12819292319) (lf 12819292319)) (lf 61029808136231)) (node (node (lf 81000834017446539126980612) (lf 963864887586111532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 981883681256456244) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 7453115184498247565320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911023)) (node (node (lf 1812127763) (lf 810731502253277208) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 981886979388538938) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 972881982512414732) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 18143619751945) (lf 8043699236229295472668) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307680279) (lf 14630715482) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489244826) (lf 118760543928388) (lf 122060489244826) (lf 122060489244826)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528744465) (lf 11543707692) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042054213) (lf 1035945570093285462) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941383)) (node (node (lf 385041) (lf 981886982677020730) (lf 385041) (lf 385041)) (node (lf 3288670217) (lf 116560447045686) (lf 3288670217) (lf 3288670217)) (node (lf 13758972044) (lf 74771354386440) (lf 13758972044) (lf 13758972044)) (lf 811059)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 981886981401952314) (lf 62125695688749) (lf 62125695688749)) (node (lf 118761551708308) (lf 1044926383081701398) (lf 118761551708308) (lf 118761551708308)) (lf 3244301)) (node (node (lf 972865490711117960) (lf 1035913683048071196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421721) (lf 981896874993221704) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034767) (lf 127557846040656) (lf 53332690034767) (lf 53332690034767)) (lf 3178821))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 7896026217641687826484) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8053981280) (lf 127008023044291) (lf 127008023044291)) (lf 1925227)) (node (node (lf 1695883) (lf 15435874315) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 918834385984782390) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 1044946173351772168) (lf 16040730831) (lf 16040730831)) (lf 8121147479)) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 15704342600) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 127553684144154) (lf 119311441649815) (lf 119311441649815)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 8043618178033072422952) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665770) (lf 119854821228616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332689952801) (lf 3342667))) (node (node (node (lf 684626317392527492) (lf 1138695) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56627600613411) (lf 12080578612) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979639883) (lf 936845487368699952) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929895)) (node (node (lf 5436088337) (lf 119856096346202) (lf 5436088337) (lf 5436088337)) (node (lf 33538124898341) (lf 1026920778652483638) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 7674512144379207122956) (lf 62128917192721) (lf 62128917192721)) (lf 1007677)) (node (node (lf 84023517546408279781031942) (lf 819740902141902876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 126458065109076) (lf 3557187605) (lf 3557187605)) (node (lf 119311374647448) (lf 1044931881713664038) (lf 119311374647448) (lf 119311374647448)) (lf 3227943)) (node (node (lf 87971467575444) (lf 92367030386728) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094074925) (lf 954875279242330188) (lf 4094074925) (lf 4094074925)) (lf 15504007363) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 102266124582956) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 116555749523540) (lf 5033730115) (lf 5033730115)) (lf 13208400238163494748198)) (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707362447494) (lf 98964100350004) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 5903624711100845686792) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713584)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 102262098165818) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 972891878117212172) (lf 14698602707) (lf 14698602707)) (lf 3285391)) (node (node (lf 84122774184073) (lf 8043735265026314502172) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 917600) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 127557308121156) (lf 6510321755) (lf 6510321755)) (lf 3309881))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 1026915279751938092) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926090784102505085681668) (lf 1053962166686449754) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266394310)) (node (node (lf 385031) (lf 13691347020) (lf 385031) (lf 385031)) (node (lf 128104984289417) (lf 125356540198966) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1044928581165465608) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215841098488869093392) (lf 1026922977675739194) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470535) (lf 127553415708694) (lf 52232641470535) (lf 52232641470535)) (lf 3260687)) (node (node (lf 50031738724379) (lf 1026906485001322524) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623129) (lf 112158239719496) (lf 8120623129) (lf 8120623129)) (lf 105784551419033653416149022) (lf 3227975))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 1017911383730471075) (lf 8043618184630142189620) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1035945575395639430) (lf 1053968764695822438) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13355992209000575549482)) (node (node (lf 1433759) (lf 983047) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 954863183003811894) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1071984263790706696) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 7822230220957885309074) (lf 7822230220953321111580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 127557845598234) (lf 135804653068487) (lf 135804653068487)) (lf 3440925)) (node (node (lf 8043618172539877081226) (lf 112161460944936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 125351842578504) (lf 105015911276715) (lf 105015911276715)) (lf 12986944728738600452128) (lf 3490125))) (node (node (node (lf 1138699) (lf 10200743947) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 981883680853655604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 14496522308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856897071)) (node (node (lf 11879456909) (lf 125352379449355) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440332) (lf 8781316788803793485836) (lf 14027440332) (lf 14027440332)) (lf 2023647)) (node (node (lf 118209782161559) (lf 112160655638556) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661720085) (lf 119861129461846) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564360344) (lf 972891879862042662) (lf 14564360344) (lf 14564360344)) (lf 3162411)) (node (node (lf 1302559) (lf 954855488033030184) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 981896877006602316) (lf 34638576148527) (lf 34638576148527)) (lf 1876069) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 2080595991) (lf 1035920281325846568) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012783646) (lf 1026932873280389196) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1603345245796859940)) (node (node (lf 1155211) (lf 85771236081692) (lf 1155211) (lf 1155211)) (node (lf 100616656707747) (lf 918833287546896436) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410282221763) (lf 15571026043) (lf 120410282221763) (lf 120410282221763)) (lf 13503516619794991923246)) (node (node (lf 11879587985) (lf 85772107743256) (lf 11879587985) (lf 11879587985)) (node (lf 11812577420) (lf 125356808634426) (lf 11812577420) (lf 11812577420)) (node (lf 14027423888) (lf 7305604284502109274124) (lf 14027423888) (lf 14027423888)) (lf 16577847519)) (node (node (lf 7896026202252887867526) (lf 125354795368476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482900) (lf 14362214486) (lf 1482900) (lf 1482900)) (node (lf 104576584825608357357961290) (lf 118759067516976) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 117659287601196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1053958869091172436) (lf 14161633475) (lf 14161633475)) (lf 131407277777095)) (node (node (lf 112711552966797) (lf 12214255623) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 98964100481076) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 5903651732698609958920) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 974947)) (node (node (lf 14161240211) (lf 10201137176) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 8634031091878768312378) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 972862191839690772) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 88520954912905) (lf 954848890963263516) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 15301804132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 1044946177512521798) (lf 6510321741) (lf 6510321741)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 88521290481808) (lf 981879284820557868) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 1035947769116541018) (lf 56630687948871) (lf 56630687948871)) (lf 9076870067985174806694)) (node (node (lf 1187979) (lf 14362435670) (lf 1187979) (lf 1187979)) (node (lf 127555161366664) (lf 963870381587365942) (lf 127555161366664) (lf 127555161366664)) (node (lf 7449731147) (lf 909801896486141960) (lf 7449731147) (lf 7449731147)) (lf 135255098540210)) (node (node (lf 99516339658901) (lf 954846691940007960) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 13690830920) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104419007622332438) (lf 720660607338283034) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927)) (node (node (lf 102815008792731) (lf 774711502937882664) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405152774043533336) (lf 116555749425224) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 14967070935) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528894308389) (lf 117659824472116) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 936825696562053132) (lf 44535120453641) (lf 44535120453641)) (lf 129207851638955)) (node (node (lf 1140957193) (lf 9329115208) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 8486466144289054965814) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412361) (lf 6124985642184786214924) (lf 53331750412361) (lf 53331750412361)) (lf 16577781943)) (node (node (lf 30238650343447) (lf 810733702887145500) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 128656551526476) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 7674737335355692335136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244321)) (node (node (lf 18143888187405) (lf 125355600674856) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 8053981256) (lf 104466155454618) (lf 104466155454618)) (lf 7181492323) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 112158240014412) (lf 12819325103) (lf 12819325103)) (lf 1900773)) (node (node (lf 1155085) (lf 810742500255236140) (lf 1155085) (lf 1155085)) (node (lf 127005875314855) (lf 8634031088580233429044) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 5682227753418909384712) (lf 129207314800843) (lf 129207314800843)) (lf 16040943823)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 12483231802) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 7305631306099873546252) (lf 6107619411) (lf 6107619411)) (lf 135255903944894)) (node (node (lf 18143619768329) (lf 10469965852) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309015) (lf 126458467762266) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 127556100063294) (lf 122610245001371) (lf 122610245001371)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 18143888220177) (lf 126455380754476) (lf 18143888220177) (lf 18143888220177)) (node (lf 55531042021443) (lf 117655798022230) (lf 55531042021443) (lf 55531042021443)) (lf 131407143526599)) (node (node (lf 7527046286980775231620) (lf 100064887046198) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670245) (lf 837769594302578742) (lf 3288670245) (lf 3288670245)) (node (lf 13960323274) (lf 7305631303900850290696) (lf 13960323274) (lf 13960323274)) (lf 1007699)) (node (node (lf 29139004497941) (lf 119856968712216) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 981886979791339578) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 7674755343157132083220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293449)) (node (node (lf 720660063086346376) (lf 981870488190664732) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 15704457322) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 127557845958726) (lf 6241755165) (lf 6241755165)) (lf 3309887))) (node (node (node (lf 10000375941) (lf 3473779) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 1053936878858616876) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1053968763756265568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108541542568)) (node (node (lf 1695889) (lf 1138784) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 100063611781174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 972886380290555912) (lf 14027448523) (lf 14027448523)) (lf 958517)) (node (node (lf 117110136316053) (lf 6346436651858344083484) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457376912) (lf 786504) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881991) (lf 972870988335497242) (lf 122610110881991) (lf 122610110881991)) (lf 3195163)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 119853210615880) (lf 34638576115755) (lf 34638576115755)) (lf 14967038159) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 14496522276) (lf 1663051) (lf 1663051)) (lf 129207784521898)) (node (node (lf 3288473609) (lf 981901276328181844) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 1026920777310273590) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 666609715228344332) (lf 62127843418185) (lf 62127843418185)) (lf 1007707)) (node (node (lf 84023517438318590189256710) (lf 8043600157037493141532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 119860995244116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 127555160375332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173)) (node (node (lf 88521223397517) (lf 11275272232) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124085) (lf 8486457149184428113996) (lf 4094124085) (lf 4094124085)) (lf 15369789635) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 12819112095) (lf 819749696624312364) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 981901275053113428) (lf 860289795624386718) (lf 860289795624386718)) (lf 65427854647335)) (node (node (lf 81000834017453136196747268) (lf 94567329103916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6715398561535624495238) (lf 8634058110177997701172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478226456714) (lf 7674476113383164837896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 8486313005409049673752) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 102261024423994) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 118756651597836) (lf 14698586323) (lf 14698586323)) (lf 3219847)) (node (node (lf 2214797333) (lf 8412634117704157593628) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 15301640288) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 127556636950596) (lf 122060489179290) (lf 122060489179290)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 10625473221738958618640) (lf 918828887084433452) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734143692805) (lf 1053959968065929302) (lf 46734143692805) (lf 46734143692805)) (lf 135805726941351)) (node (node (lf 647185) (lf 102263910498362) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 117659958689846) (lf 97318121824393) (lf 97318121824393)) (node (lf 13960323212) (lf 127552475922440) (lf 13960323212) (lf 13960323212)) (lf 679987)) (node (node (lf 46732801122309) (lf 128653061865496) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695688745) (lf 1035930175722487866) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295908500) (lf 891795194289618966) (lf 14295908500) (lf 14295908500)) (lf 3162383)) (node (node (lf 1269787) (lf 1053928081825988636) (lf 1269787) (lf 1269787)) (node (lf 8120623157) (lf 1026932871938015304) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034719) (lf 1044957173300052048) (lf 53332690034719) (lf 53332690034719)) (lf 3227973))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 819754094670823476) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 1035953266674679908) (lf 127008023109831) (lf 127008023109831)) (lf 61030076604459)) (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 8412634131997808754742) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 972891877848776712) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 117110136283269) (lf 756690505747988508) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 917576) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 972886381498515482) (lf 122609976631495) (lf 122609976631495)) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 8633913988392851816488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 126450683084872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332555735073) (lf 3391821))) (node (node (node (lf 756683911430455428) (lf 9060286475) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 56628003282983) (lf 918833285130944564) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 936845487771353136) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929871)) (node (node (lf 5436219409) (lf 119856096542810) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350181) (lf 1035927977907241014) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553310987325458780586000) (lf 972858892767887372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 761917)) (node (node (lf 100615582834835) (lf 102265050841116) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074917) (lf 128657088397396) (lf 4094074917) (lf 4094074917)) (node (lf 119311374647448) (lf 1044939578295173158) (lf 119311374647448) (lf 119311374647448)) (lf 3260711)) (node (node (lf 87971467575436) (lf 8043699242826365239336) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074909) (lf 8412679180088710447180) (lf 4094074909) (lf 4094074909)) (lf 15504007331) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8043618180232095678508) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 116556286394452) (lf 5033746499) (lf 5033746499)) (lf 131407277777123)) (node (node (lf 112711552868493) (lf 12080021515) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 1026919679140855860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 675614715459846152) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 7527091320773662916632) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 102262635036730) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1044949472155140108) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 119307280507029) (lf 8412670146501176623132) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617327796375) (lf 983136) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 15571025988) (lf 6241869909) (lf 6241869909)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 725166411895472272) (lf 94566053642284) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 119854284406874) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266394278)) (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (node (lf 96768366002312) (lf 126456051843126) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 855758700554993672) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 99516339626131) (lf 8412634115505134338072) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 1035930176930496570) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317907527) (lf 7674737329858134196246) (lf 65427317907527) (lf 65427317907527)) (lf 3293455)) (node (node (lf 50031738740763) (lf 1035913684256079900) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557105689) (lf 981901273039798344) (lf 3557105689) (lf 3557105689)) (lf 12913153249393756454942) (lf 3260743))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 837768494790950964) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575865442438) (lf 126451891175526) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13355992207350703931434)) (node (node (lf 1695903) (lf 1106040) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 8412670160794827784246) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 7822230218758660702340) (lf 8043591149838238384156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 119860458373196) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1071975468905644058) (lf 122609976533143) (lf 122609976533143)) (lf 3473693)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 125352379449416) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401323032608) (lf 3178833))) (node (node (node (lf 106507) (lf 10201686040) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 1035926877187407924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 118760544362566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61030076833839)) (node (node (lf 14026940557) (lf 125353654681700) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470540) (lf 116560715481146) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 675616914483101708) (lf 114912791199888) (lf 114912791199888)) (lf 2023615)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 14362083414) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 127557845696550) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 2214846491) (lf 963862687287787560) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 1026932871938179148) (lf 34638576148511) (lf 34638576148511)) (lf 55531981545509) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p33354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2a03bc05b00ed3bc610a80e29d3f138476a4dd99d3e0b422c2c08b1bb116062c285811bb51cf626e8646818b1cf40624eef87762c3a776c103004a007c39d4eeb89a2038a773c50b1bb53b2e085874789a6038a39ac0191d961cd239dc2bd00ed1cde02980c500a61cdc39d886110a61c9c3a380671dce05b2774c69909f13b9e1508389052d3b960418e949dc71ee4393471f80a6021438f8ece928b017c4a24ee192ca08e2763c41f1d8d39c673880c49c8f0c4c7234edf8b5e376a76ec10b1db51f3e43187ce9db7022c18f80e2892f023424b4ed9855a3b5e02980c50e6e2184393806b000e3b0273bc0c51cee05ba3dec0c50e6e1cec43088530e4e1ef403480090891126604684989dab017c19080e29da708240408115072e3a5204ac03701293b3e25d8053083e3b3a768c0531d9f119c2254ecd9d9a0312728ce5101893b3639d872b00d51d063a080c49d97214c38c4ec980a6063c0b74ec78cae11fa762c72b0fc10e6e177833c872b0e6c1ca8dda951f063c5474ec38e6e0312760ce4b04fd3ade75b80c4909721a442586b89d7f014c153803b00cd3af6395878a9c8339040364ebb831e03b4155830d0ef1396606580dd069d1de60298e83100e1de413e8013000e3962741c0530e5e1d2c7414e719ce20a0a75cc0c508123ade39e87ad90721eb272ec0c51cba08e238bc019018a1c5c38a4783900e1e0a75ac05d044615440c247b790a61eda3e1c7b10f851ce639c80c49d670f4438ec0c50e3a0702758ce99046d3abe3958734859b0f441664ead8b3a143c2d985889d57020c16647a190d21e82547c05301da080411b816d12cb39ec3b349458c5a117a48cc13516ed242e4858919151e04c44b2490b921604bc09989a29217251409a890a9d530c8414b4e0d8df2215c43488668e4b1c943f647f990d21fe242cc85b10b11cfe39f80c48fcf21a43f3477d8efa383419e4ea785160ea2752c28f07513a8e26a80e29d43013403c4e9f818a1c5c3bf4e9d90c21df274dc2510c2a0a123bac8530ee93a663b3872b90a61caa74bc18f046d3a5602a80c51cee05d2749c78706851e7e439879e9d230424123473390c61cca721ce43067d376e35c86f91bb62122744c6031ca71ae472988149ceb218c3bf4e719cea1dd23b8c0571d111c86025804d03f11c7e3e180c50e421d02389c7710ef21c4c38f87270f8239c2747c73b018939c6738806a9d1b214c3de4e8b8ef2201c3e04e8984a209fa743c41f0a82113a742c1931cd91c6e02a80ef056a064c06287370e761c4c38d87270e8e3a0e033800502d91e2643187889d03023473fc4cf01c539f673b80c49ce739cc0624e7b90a61d1a73cc0f31c8939de3a38e7590a61cea739c73d1c0a05b23c7c71f0f1d39c6004844a8e8721843a14e6f80aa00ec076818f1cdb019c720c0c51c821c9a3a9c8390ea5395672a87709cd7081c0b64e6980b601d2733c8610ee101ce02d80728e9f218c3a747b990c21ee2732c0c50e3b1d3c38bc8630e71002e0e1874f0ea61c5c38e87390fa6031400584789cc7020c1858e6181e6397a728ce510e7d397e11b80c51cbb39043b241d98112076272dc11703051d263a488390eed39660b680671caf1d0c72ac8610e4d394e43988489c93022c7244df9811a37e2022c37b008a09ba728c27d1c9f1c7c3bc4e4d9c2215ba415c8691055392e3bc80c50e3e1cfa724c32905cd391e128827c9c8b0cf4721c0c50f0e3906430873680f3016c03c48438d3a1c8e39188429c7f139425741dd8112077271ec4f31c2d38ee12a82570d8d1c96392885e9c7305f41d64e37813a12da71ac6d30dd507ae0de81ea8f2321a43c84e33828e38b2718c6d90886150a716c35d0705177637c85dd1c5a219a717c35f070538b6434880c9c5705240fa4e298a2a15c4713c1490a6938961af814f0705213642686b88ebb1d743f4c85b0fd11e963ff88130f49388e3f287f790e61fda710c5891c3f1ae43fd885b10991fc643987f09c3b0f9c1f4836b05c91e4e42d87929c37096c19582e48f6b1b740b585448e230ca41714513864e0b9221ec50d0a2610f400c87b510c21c4270cc48b095d385e37585d90a0f216442d880e89fb13f406785069c2b1b3428585289c27157c2ab81289bd310846f44e11811a135c21084989c1f045c0ac4e0d90c21e1a1a0c30f0682101c3c38e0b90c21ea2120c0cf01be0902704c06108b61b9422c4e078f7e381641c87488c57116c310c6210c561b1a701c35f0701380606a80db006937fe36586071bfb1be440c885b10d5159e372856700c2135c22d4dfb80c2135c22c4df989b212626fbc101042a068411f4df589c2038a6f9c6bb0d8215a26f8c2190ba513ee25d84fa9003040402d81ad00e906a60d4857c8493218440042438492032c1214def89a614126f6c0dd048937ae083834c9bd3023426b84928adb15b435e85669bcf13442824de580b6041403a4de389a211626f0c6c50701377e2c38ddd8df21fdc6edc87310c9376619582e69baf094c1714dd590ae205e43488169ba71b1435e828f0759374637785a108e6162a6e7c6391b8937362ce85889b97047409381f49b93049c0eb4dc78a32146c01a4dc584a60c9c14f4dc38b3a1bbc2d9850f0b0d37062768dba9b7f169c25246eb8d921baa6dec4ef09e630126ddc44308d5) (ReplayFast.packedGroup 6 0x3ec6374817d07553ebe16d83ea9f5b17b43344fab8916164a7d4c80d0bb13e9e374817d0ae215a27d2c1cf0b293e8e3f4852a9f43054c29b4f9f8be217bc01a4f9d904221927cdc52b025607ec25b822909ca177a7ccc5170b253dee2cf8f7a9f2f05541c24f95826a07b27c9c79f0eb13e4616d866a9f1f21941ab879f07b53e3670686ea9f170b6c1f24f898fb61ff27c3c35707b53e16042807f1efd3e0e0aa83869f0321644164f7f89e2129a7bec5e50cbd3dee286858a8ebf1f6c3af4f798dc21c3a7bbc0570f823a347278e8f001e09fa7bac085098e204a7b9c08701f6038a7b8c61b1093209c4244d1381e2039c0778d129edf112c771cee300d53db610c81090e8d3dae02a854110b6381c0ba4f69861e10027b3c5f30cd1102e187840a9ecb00f4232844b1ec73b8c0344f61809602aa7afc11f1df117162e28f5d8a3a164a7adc21b023e07527acc38f02d93d5e1018e5a9eab08341cb816c9dfb060c0c585510369394604080570632082472846358bf63bf2317c62f0c6a1b1a7a9c3971e093d46191834c9e9f109421186c69e9b1f0c2244eb381060c547594dd981060c541e88dd89e970ab47234f4989a2116a7a3c7771e8b1eb42044f438a2a14ca7a0c8330ff6161a79fc50d0b0d3cf61268ebf1caa09f279dc4df08b53ce61ae83809e6f042c1a74f3580ba08840714f338446060a798c01b00ed3cbe2f686089e5b0c941a54f2b854201da203c7ad080d3ca61c68e469de301747784f278afe0712792c3d104120702791c769046d3c8619182251d9537d61128df482b7056c0b1811b07013c7e2f9866e9e3b040c7344f1b8836112278cc72310913ac6110805d1d613c5e308845a9e2b00747344f13806e078c72d4df5866237d2788c74905053b1676284f69e1f0e447354f0d86ae0f52785c55f08b13c2626884fe9e0f153c22c4ed390261d0439387c300d600242244ed18a8205d2764c389082d3b1e395806a9d87106c2254ec1822e060a75dc3911d37391c3a48e6a9d171fd435c4e8781f201da738c3c9082d39be395806c8efb020c177824f0ef937360338e571cd536fe43588110bb121ce3ee886a875f063c73543a7874e1afc1d748719d16112a437c7ad1e091cde02f873680170214005477d86161df2436c0571d81144602b8e70887b144421e462b80c218aa38fc4c30e3d1c4e02c871290d3080473745678ace15a2166c0830599219e0428ec690c70c64769486180b23a6a42dc4c51d0d1cee030873a90a70804764484d84023aea422c4bd1da1025603f809480d7014c035406780a6019a034c05300d101b6029806c8cbf1bb432f465d8dda197232dc6ed0cb5161e37785868c0b1b2c30241c18102070213ec05704f9025e03f8096859f020c16741c38102070a0e2c0810389112e02c844a812701fc049447b810a11ea224c0590891113e02c844e889b0164226428180ae0a02142c057050909fe02b827e8507015c141417580aa05d20b7c05502dd05c602a817082e701540b9416d80aa05b223cc08508f111f6042847c907713c46df437f8d9e0dfa296c6cd0a5914c636685308a5f1b34297452b8d9a14aa168c08305a111fe042847e87ab1bc41ea458b8dde162a2c4c6ef0b1120e63778dcc87b71bc41ed43d98de20f621ebc6f107ad14a636685288c0f1b2c30346018d961802301c6cb0c0520ce42d884c904b216c41247f390b61fca3e3c85b0f8d206642d8818905f21a443347d790d21f5a3adc8690eb5006642980188f37214c3cd481390c23b0a3e6c86110651ece43087cc8f4f1ecc3d347978f661e5a3b1c7b30ec5204640988108fff204c3ff47f590261fd23f6c8130fd91f7640987dc8f97204c3e5476190261d82414c845105d209e42288268fb721143ed47c9908a1f2240dc84510351c664398718904321cc414480990e620823d8c7b110111f8e3d887e2900f201c41d479d900e1e72402c83910091da641c87688e2b218c38a476f90c61dba37cc8710df121ae43786f890cf219c37c486590ca1be2428c86d0df1213e43586f88d73214435c4849909e1ae238cc8490d71006638c80188e2b1c5400c4e5b81da014c72d4f0587a2082418a84009c8f015c7234e6b822a0154735494589a22512754c05f1d513ab63778eac9c37022c70d45138116144a388c08b0e21378e0308de29e0704146f34f01821237ba249c08d092502be04380ae815b021c0564dcf80be373a14bc05f052d12560468494853f017c14f429b80be0a6a14cc05f05310a7602f829c85d7022c17542e381160b8a172c08b05c90b9e04582e69baf022c6eb42e981160ba222dc06108b5060e02e8182831301740c4418b80ba062a03dc05b00f502ae04380aa8153021c054418780ba061a0c2c05d030937260448dc883af02240eb41d5811207520edc08903b51176030845c88bf018422f445980c211626fdc4211bf5371602f8dc49dff012c07c8e689d630cc47514e5b9d62019a3bec77d059d066e10a805d0336396a77ec5f900691ea639388610f5210223c2c8450f093bee2f6866e9df3017410a81a103053bde187878981e60cf23bfc7890efd01d602e81a1020201d24b2c965046d3ade011803108b5102e75b840a88c3018423047ab9cf61eaa77ac51d0b311ebe40387ae8ef30e443bc47d58f621f52779c089043e)) (q (ReplayFast.packedGroup 6 0x43762fb8034a1b7169481950d9883a127423c50d78c4e3cea289c2530a25435618c838d0a213ff60738ffd00cd434e080807aa1a30664076806692cb08044b28f58a19f17e42448668a19b041c12350cb811a01741d2839f1c761b1c2148034a1930b6c18050c78d761b0415c8e3b218b0c8414c4271849a09f4138876f0ee5430e0408115040e1c5a84dc103213543060108458a117185484541ef83de02aa85fc59f0a1a14a2669c24d19a53fee7fd85dea17b15fc2e950bb8b1e075a812ceab0f06409285cce07089d42de11485de996315040b74caf9b2e11a46d54cad995a32c42318cae9947118c65150b5872e2132392c7250dd542ce3a687b10b8142862328d9ea12b0944436477186261dc279ec2a71e79334e1519094992f334c2508c96a11f073c8474d658dc6428268ac59f1a29358e6b184671ac942c638c8854a15f1efc7468e051d1e00340b750ad8d821aec2b550ab8ca61944854c5eb0c1935263e787728c8b178c30046418c8a1aec3204d0f8022113a683cd071a9207946874d0783ce078468350a78e8605b280fc5150a6d329e2458668993b0e5c18c8e7c9937029c25b4c91840e407a647cc8f193a32340f18c9a991f323c64881e5194d323e0f381e1191d429613586069edf005c0038f6e9c63142c7184f6588363d92851c2850e9205d2850c05f00ba10341b283b0a13f3f2c1c0509da0ae3ea2745c6d91d1638c2405c50b1c6217643f8880aa1370af403d5099803e0a5a84bc72d0f7e119c224800900d13da61018f68a12b0c34436477983261de2389c71304fd424e36086c504b94246175908f86ca0f9a846c24d21170c6c13f4ec79d8e1f823dbc7b70fa14226700845aa10f17cc33850858d1617cc31e4e5f8406397a841ce3b052d42062c181c4a0ff081c08a8174a0fb147c83dc4290d8d41e61898284a0ef08340ba45c58906171283ac4db0cc210a424a507390a220a432d507190521ff2837c46f0cb541b602e81850052038a835c05f053200ac071506990ae205c3004e218b461bbc1ac81bd1c41419e28a90658dd21b1a831c43520c31794300505f82fa1ba482ec51d0b263f4c2b7505b8866180282cc2171ff1415e2d29055886a3f0a293c6b30a4e1812829c83f0d41414624584b4a09f12943ee881ca09b21443ed84aaa0971ba42b2504986c6050c1c250478b4e21cc41d50458cea179c32d50438332177a820c08d01163c7a81fc12b070d40f6199869ca057021c04583049f3b1b6c2f38dda9e2713bc34d4d038bc61b2c6ed4cff9e26340c24e8cfe9e27127c2508d3a9bef13c46df4d619ff6176a6afc08d010e12d235cc6b91ab31fb42944d578a561fb435c4d53829e0e1a6a7c12b03f135362f286029a9711cc32d4d2788e6161a68ac50d0a55342e046808919891fbe3cb87ee998b145c2cc4cab806e019a30fc61f0d8d00fe01f88e291972144391869a9087210c428488590a2206c3004875905219720cdcf9d0cb901f637883f1205500fe0688029030600fc0cf8387207d00fe06880290316236c46580d1033640f445980d3082e00fc06880c7048a331201fc885005203440c1818d011602240de88751a9e354c6fb831507fe034c046808700fa00ac0448d271ab2342c65583bb071a00fc02980e700ce3534393829f1eea204c6af84c30c72355a662c881037a21d604380891a4e352c0f38d0a833703440698417119e00a40688183033a066c095818b207a22cc81f814f115a236c43a88ca91b702340448ef490eb0634046808700fa02242ce8cc507fa0ffc44281bd118221d46a58cab1ab2342c28683bb046600dc033852b11b61c9c3f388132036203427585d8998b021c82081bf1ac2345466283bb1e2541060448d52a07f22b41db88a0a07b021c044903b033607e281dc087011207da81cc7250a5540de043808903f13e8e7d1884ea06b3f2429450338d921bac42b9031902e20bc3568602a05f0c9c1298298a05b395c0b6502b859621943cf83d4a053096412d86c6a04f1b1c12d83eaa04b020c185873ea047131c20f8615089d408630a844ca03f045473b501d9fb2126280dc085098a204a80cc14b070d405e07e82fd0159405610e83e103a9404e083821701c54046083821901c5403e26f845e884b147c2ae84250d8d403628e8fa4a017179430250099ff2038c04483eaa00f127c24e8ceea00b1c8c42e4f639ec61122801c10901f633d2771c4bd08ce3b8c226500188ce11327ffc639053d3ff675780929ff720444354ff981160ca40714111822204546704e7780aa39da7fbc5f50dce1b1a3bfc30b067a1dfc7554ff58616093c17782ce9fe703840678ff185323fbe00f80769fdb1a641a14feb8436047c0c54fe98a9e3f9e26e845e9fa7135c7e94e7d840239f40b94fe5843a0f8419484168ebf0f8438843518ebe07b21a4c351019a0d227f1c0a703f53f862f186029fbf142c2954fdd90122052744c5e31d113f6e0a383829fb314742ca4163823207520aec163003a05727ebc6f90f4e0f627eac5170a653f4e210845a9fa320644164fcf814e0c1a7e6c8510e461a827e5c6c30c193f263f6886a9f8f145c29a4fc586be0faa7e1c7e7102e180435985289f83145c29b4fbf814e073c0fc4fbd82fa3eee374856e9f731ba41d54fb790a220a432f4fb58a2a14d27d9c48b0b31) (ReplayFast.packedGroup 6 0x47ba924c365081a1b8c8e6524789e20244253524584d637fa921c5430fe71fcc3fd52418622391291fc6d31f1948f60c1856ea4770f0c49b49ad8b5216744d65239973616745c8523787ea28ba91ac3f5145548561fa826b242948ce91985a10b3a3012919cc410b4e2ff2918c7930d6a0dfa917c1490af547368e683e4a45b0fd451a522b8dce48a62fb86c6a44f013c07e80a8a44b489462085a3137548962ce85a91361488e28983e4952b0fac1f3832905c9257e4af89610b462a524afc59d0b52257a910c3b70786247290fc4ed0bb12d7e5af8b610b422e2a5afc59d0b4e2d7a90ecdd50dd526164c1859d1309486e1b290669f1b1b247c652198d860f9290bc5a30b522e2a90ac84f241b1e4c906837ea417482c5cf4e0d9c1a38d2909c3c31265484637286c6a3b30a3c8ec520f877a2942906c12b0a6d482e2d4898ea40f481c4cd85a71375481e2d785a91809265e90385a70b52265a904d20916c216bc4c252098b4e16a44be520797fe16bc4d95205a3ee0b928fdc59f23f5480e6ac9060a40310d48318d599ab220728ffc50d1857142c61551fd84d6099c4e251c9a392256a8eac3f723a90e2e2d98dc30ff61fcc419838b0a8947ee21c8e22a33b467437551f9826614aa8fbc5f10c1947d621c9034a3e710d429451f182560dfa8f7c50d206947b60538304a3d70edc50b4a15876e28528f4c4391f85471614791c486eb0dd46ed51cb87ea472a5fdc59f0b5616945fd51e78a8233e28f2c01f1d51478e1db8a0ea3c321744138618a3bf0d5436d8718a3bb073c2ca91db8d8218328ecc36523af1b9c1d645918b221b1a81ac6cd206947561fa8958a3a716944c2415f813a07dc0af81f8a3a314748e7c6e902fa15a28e6c513220541ee213907a94270edc50951cb84d6468a8e4c3f91415471e1fa8a24a38b1b9c88151c396e216a44bf51c1a3822d6c2d7897ea38316ac2d6897ca37f2dec8ded17f14c91ade40e881f0f2e1fb435b837ea3770f044f249eb93d629c28dcc43116b11ade35b852ea36f03fc05551b5876e2aca825ca51077627227ddcfbb209605f42be51b3858e3d8418351b190b238d28d7c3c113b946b629281d30b2946ae04783069f933f242984ff786ca3fda8d4c42109ae12528d3c6c507cd46961f2821d03ad468e37685e5234337f430150738dda1794839519f8dc21b1a8cec8570ff2370a8cdc4cf0a0946663728646a32f0f0c49851958d7618328c9c499099e12da2edc2311ff5141e2ed85070dd544ce8998a70a31f463c53051918d921b2c54f518f87de2bea8c6c8df076e22a28c5c67516e946261f78b0ca30f1fe47d4518587de2c3a8c1c8291ef946061e1892aa2ff0edc55a492f878624ba8bec3b7157145e636b8ac0804f009c8bc45278a6214a41bd8526a2f708ec071415f847a057a8bcc0db093144ae20691789f37215c42f87e710223e6a88dd11b225545e6371870ea2ef14bc8bac7ed103945ce36f8646a2e310a4306516f85d6096c306516d8d821aec2b2516b8bd6192431e51698756459e10d811f03ad45960848504a2c71a9c375516187ee263a8afc5e3110945762798ffaa2b70d4c1f351599056455e41f869aa2ab1794880515387ee26328a8c3190ef1453e01a836d1ef714843634e238a1a3dec7118528a29b14840bf8fbaa29710d47e188569f0f0fbc7c35149804a036417551478a0a326a8a2c4430c31450e21a8e14a2831164323513f90be1baa89ec6cf026a3e8a89dc6c90d9a2a4289cc21301c544de1998306a26b0fdc4c24e7d80aa39f27dbc6ed1f6d3f467e88602a26344c428249eb975e0f044f5513387ee262a898c10b060d44be42b86eaa25b0bac18f8306a257296c1f9895aa25329941fb897ea24f1b2c88e512589e63f32891cba722430edc55e511f84a60c9c1754f8f87de3e3a88ec6ed0bca3eda7c7c6f11f1d446e1f783f712ed3e4e7c981eca2330edc56051178426091277ec2231df93ace1048eb29bb308246ec509781e2425a3bcc2ad0ef13fb607b8fec9dc703c47714f438ae23d0a7b5c20f1ed51c7e078871e8a8f1b542a34caf89ca32ba0f5c3f303d542868508daea103082c84050218996408288ac10b1e11404e19190129eb308347ac42cd862a0b32433c4c310cd218618b886090b7016442d50d989764362869c1ad21a542ee10f90ba9fff0cbc7ff51118b4a3f7a39dc1030e7502560738094a18f188c8634e8780963a1a70dc6631c35375e1938dd6a21b443488880aca2273f0424b424183460902888c01f00420b940708494a21f1854389510d819a033c17280330929442e19580e2a21313c42ec51078d9e1bc41f78850a20b073c870510386ca0ea2880c2670c0543fe1328fe0a1fb0c8414e47bd8f7a000c0088f62a1f70e448784f6f9ede0a0287cc6c30c8543de1418e5500cd3d5e72b8068832b1b141d64039832a00e47ab50f585de3bda879c4db0656199434b47139ede1c4a878c24d054a09f283cc25120f143be370851d0b8e1592876c5c71fb143ae1f78912a1d32bfc1f9897e932b167c4ca500b8872402a2a3c50b0a8d26562d685ab1329439e1fb83f9141932be2338caea1cb29841e1892697c330242198be09ffb00dc7fe4965832204540f180e912c9438e126831904f93d8607c8f60a1c3145c2ca50df843e058a0f5c5a303d5))) (q (q (ReplayFast.packedGroup 6 0x1baa86dc5a50d9609ac1fa90db239645e20afc1cf249a1b2c5388a5514ce1bb42f2850b0dd6477442b8a6310960d4c0af4a77922a169470186cb17122ebc51a8a750a161bb42f283f5206a21ac42784390ffe4adc5b58ac506ca49340af81b71d5a2e5248ace032585057e0e792a7122a49ec1f583e7152a144c208801f04b6057c53b52c396f62db45328a2525832ddc95fc6d504d64af63758dd51a992fee3f38bfa977710e421a8bba8fe7143c3f952a98fda42fa3f9c7f30b113e267c484a4804b073c28b80250b323e84954527b805e49ea91ad23514d54aee40c8fe0a5730d5436592b70a12483295bc3550dba20ca95ac1b703e91f2e3e5881ca56716cc2a1515b836e456a7e8c4f11ff50bc62f2869d05e20bdc7e892b09bbb377475642fb84d60bea958c5e50cb94abe2ce882ea55b0fd45165027a04e2a52955c6ed1bfa4182954c48724e94276279909ca2af415c8ab520394c229c45348a6d14ca10d42ce850d240521d642885e510e9186e2f386db0cea09e430d4025a54e245454a83eb07ce007c012802f065240a420880e30a2e057a953c5cb0906165a3f9c7f30a894a9626d907b093141c6838865aa54709ac7f052a1836e3ab2662c1cf19894a7e23984a4a53b073c945529b8d96472a4a0cadf128205ac608528f9d5a1fdc40a52059e9e11828f5c6cb2345477621c9202a37313bc25240279c06009a8dacfdb126145c67ed892a9c7f0eec48e4a839506176260ac51f233d300e2378e3e97f72bac2954bed8fee1622575c12b07052a0e4088846907b13c42768b568f6b143c2d987b48d3f13c434f48098c360be6404883c85bb16ac6014027804e0be40e791dd05ba1b142cc91711433136424a42dd85ba0faa392c6d50e4a3852509c4311c29284627285b10bb121ce5fd8bec85f321cc0138a6b05f229a45418a6314c21434509847314e10be643982f914c921ce924802723d62fec4398aeb07ea28445238a4f148228fc50ac50d08e6284e21884ed182a14a2508c3f5142a0fd45fd8a13076e14345088a19086213b4239928f182b12943ed87ea95d747ac5fd8aeb172a2dac8dc91ee95d72fec8be91b523de0edc565c431156121ce5758c15159630145ec8c53086221ca565cc15159547ae17c917e95d70fd48f58a4895972fec367886b0fda0edc56a8acb15d610c485f42dd952a0b74902529983ea07e407d80ac9ba314346e84c158dde1bb461e4bed97da169c2ce8bea97db2fb42d08c14a52f1aa481a500d8b8e403294ac6490c1545fe8bf8b7aa52748b453a5291876629d2947d0bf0a5216945754ae18dae1b4c57050aba156183a943c0210146464a93ec3391f9949be1b583e4988316942cf8c40a4d343945ac52598b4a167c5c543b3a39a2b141d989eea39b0f041db89cea30f0f044874027804e073c8ee8e378e0a3f2c1f34e238782277a70ec59f1c4529f693a83e494ef009412e82dd01c5295e2ce8c16922b02240158a94894f042471b40d98b3a129a013c0d90192009a06cc0d90bde183206cd193122a021c05186bf0dfe03641f24915a326476c04380a3246649f2013c0db004e141425740d9a40a036416e927c894f3ab42d9918685f329f417c8517220a171c91742f9a4de473470e8a771c52245453a8a83250e29cc52886d714d21bac7c6885710ba29c43eb872314c613c423986a1094e0be45054915953a295c1de891494ef49bc70e91cd14ee29aa552c5e70cea197253bca8314ee2a9454c8a81154e2a249348a9294ef29545418a7314e229dc92c8e3ca50f1bbc3768a9694ab1b5c36a8a549c3b47349438e1d203e050471486e10a2a12bc25a809d0a0a037c2e784d124793876943851524de4734535901f028238a481d8e111c3a16c453a91cd24de29cc534859d14a21b5c946ce3d14c1393636b8f8c9c3b1b842b78e4d030603742088e1ca4b3299c2d98a68a45f14cc917853694fb0d7c7cb4a77950629dc53d925914f94a2e93683e72513085c0fa5287a50a15ec927528582924a0e8ed85369507169c2ce8a82a5030f9c1f4808b24e949fe044808b07d140ee06380d1048e40ea93ed275006a49ee0e58a94a4f3033c2e9487390e6310293bca471d5a291293ac36b06da00d2937d26f0a2e073c29b8149249a0ed2939c6d70daa2ada886ce1d07d20334886824703ed49c629b8149076949be8ed8537029247341dad221076a2b12726c1c703e2060c72684b4a4db07d40fc80fb048d49662789258a4d71bbc3768c4897231bbc3768b90a4d313cc92cc47324b1499e2d3859d15a50ed61da893aa327464c25a5265899e1262931c4b5244703fc28251cd86ca1034371924d07ca071c91182e5239a40a2911c40d06ca0f941d880e1065644ac91185d324c3154429952238a2a4982572c6d50dae2b921d8c365081a1b8c91183b0a4c31b141f283e7043e481492fc0e10ba5473636286bd081a473292ec3652256103437183e51c361b1a92dc40d075537de2d38df6a4670dac2f886c690e71b3c9198c55180a29245ec847307ea13bc43984a4a4b316cc8c38dc2a4af1b9c14785eb0c9218fa752c6e71d4949565cf83b71575494e321863f24a3137c22c524fa3b614ca6a7caeb0b422b523c2c36523990bee367884f10a21e4c3c2837f05f6023c6a7524d86ca10341f3524b86ca10341f251ef8dde) (ReplayFast.packedGroup 6 0x12ba97dc17f0ad641942b452f982ee0eb297bc3b711594bd65c7859d17314bce35e86bf025103e6373828f24a502b607c80aca5e3167c2d588eaa59f032c11e92cea5df4954535438b922a0e2a8f7c59f23dd4bb636186bb07554bae143825c8e531d3c39446378c6e1b1a945d27525154ba628b851b03b94b9e81b814920754a2e6e3928b00694b9610981dc8b93236c2e48034a5c700d40e59280a5c3147c21552df86ca0bd21dcd18707714b764e792db877a243a71fc3c51c7d4b6653083c113b546be8d78a62a5af146429b4f7b8dca3dea7d4c82f0b623ea296ac08901160faa969d2d3183e169c5fa52d38b4a16ac60252d1828a0142967c1dd03ed4b3651285a514554b2e2d285de8c1317bc30451a3839a468a964c31f064a19aa963c31f05c54b1616583d4a587086c0c252bf95620ef449352b98436047c0c14f0d87de3c32167c657059d4ad62138492a52314dc3628382a51b0eb41d48221030942c636286c3216144ee367913aa30f461c48983c51391419626e845a98570d7483245c98a4a07342e48a190b3117262c98595092a0734700415f82be30ac60b41c98b9207242ca528ba39e05040e5812903ea068c945527b8dce4854363527794ce49c61e089e09c47388c532526182461b1a92ec6e91ef5491609f8034a45b0d841b18034a42b0d9c90a522181be116a90ac369006913fe26984fea41f0cbc14c52038b4e13b42ef51b5a36a29aa8e7cdc7006a050429a456d82fa473c2b6851f08b5478e05384b2a39b05f41d351cb828e0e1a7c7c6c5075136ee3678f8e8f7b13bc6dd43bf80b21ef21dcca7513de0efc49d411d958a27bc1dc893a8237046c08e86c6a37b033c06f8246a2f708f48bd51878786461a8ddc3c113d946d68dd8b9e9bb309446ec517989da45e263acc751f99468e2928594a2fb412c94851798862366a8b8c5ed0c19412e8e6904aa2b7141425b512187ea491288cc435255534ee286859f17d934de372863e993f34ec64f84671a6d44362b58f330ac943761fa8a20a1b7179482d4915a442245232fc2c90cbd430e0e785988cbf11bc32f42c38c960b0a4e3c26b04ce271a858c42b24e9409e2f2865aa04b4464538435b86b61c5a7d2c50d0a162df223bc43908ed3b9e33a914497db2fb44324e399ca63f822a2c411038e0f9a23bc43517790ed621c843517690bee36e8ee682bf14342878c12804f19d4178402585f6009c012815f06ca0d7c1d8d12114d90bee92482fb02be009c012912085f70094013854514d9057e0138ba7004b38e417d835f14d60bec012815f07620d9488c43b1804a2eba0afc02505f60d7c5384025804a0ec417d836502be38a41da836506be2944714835f077a244a012c15f004a0ec437682fb06ca0d7c1a986c508ee29dc2ce91e30d96485223bc02507620bec1b2835f08ee29da012c2fb06ca1b140af853702920ed417d835f02be1b140e78fa50b3214dc0a485cd1a161afc44e80250e0a44321d8c3b11c730bec362815f06ca49c21d8c2fb06be29d217dc3b105f6492492a4ddd8dca1b1c23ac5f521b90ec60af82fb1f2e29aa17dc47507620bec1db9249158111d61d8847505f6167494d924923c51e1695a8eac87631e140af82fb0a8a0ec47148915a41e244a3c2d2490f0920e636a8f8c8f0b11d417d854508ef29542ce8a670b664a3453943b18a2a0ec4930925c88eb49240af82fb0a8a1e1453b42fb85f611dc0af82fb1c5215141c5c3b514e90bee924883902be151453a838b036e0bea1c5d22d0b3a1bbc2bf86cb071624541358a450a1e11d21c5c6b30bca0e2c61c49158b3a1bbc91686cb109e2b1495c8b8885f7151441c83eb059229d42ce86ef245a28d417d8355158920e60af8785172911de37484768f0b073c1f38517220a1c2c81345459f2e057a17ac6e91c71057e17a802702be151453683b724922af22a2c02724920d7c55e83bd1fb624ca17ac15f004e2e9a0afc2f514560bd43c2854502be40343658b9b171629ac2cf91ca8f0b20e40af82f51bba1b843c289149bbb103448ac35f15760ef48da4839973e0bd60af8e03122a0bd441c8a0b0dc21e148f14839881a478c50542f58a8a24540af8ddd0dc20bd43c290da85eb1b843c28e0314e240342d290250a1a2e443708a510dae17943658f8d0dd64af442b82f51096456c41c50258dc21e1453b4ddd8a8a169448a840d1bba0edc94d8ac09bbb057c8068e03004e480a53bd17d14d124560af8545175e40342d28b950a1a48045ac42f18d960bc44178865234620fc410869d05de4ac22a2c15f16f6151448a42f185e220fc40b882b1a9a0bd49584915922a1b843c291bc922b10348de454596f6057c37084770a8920e63fc882b0b124ac42d886730e1d1fee18590248a8b0d7c55a83bd22e111de2068784871749ac365838b0bca293c62483f51bb90e2e23a83f524ee0e2c50d4475909e21ac95b87ff1d5a2bb21c5d2b70ff5057e701815f173e28ac5cd8b7f257e29aa0afc15f122a29dc70192490716436c8f1438b972216943658a0b113629c45398a5114aa299c53485e50a1616cc1c592bd0dd63e3423a847705ea09b413082f710ae217442a87f910561c8c3f8883925621a842a2867909ea430a0afc91514ee380c0e7924d0b4a1b2c0af90db144e28c450786d50a161bb42f283552162)) (q (ReplayFast.packedGroup 6 0x2cca494c92914c60f0c5b5455da1d60fc452d45538aa6152c36345578aae157471d4cb39966064c69953c78bc6187274bc0ed1d2d4f165bd898f026a29d29e1c5630d8d43ae1fa83ef14392cce37786f1166534be875892289434f0c69784a119e94f0e251849d19e54c3e1878ecc9d8f03c476384f8a5e3063c0b9521189be4c3c31c803308c13f460be85729b27013c0b044f9893a13e26b6d02f060932ee2668868934339dc85780150891258e6b682b3197524261f5821d07c90dbe95a849306de1b1a099c909134204cc4b14d698d8e0f7433749558b4a16a44aa4d43824a075268fc9c923fa279a666c46708c633324b2cd5b1b26350c6b489651a3d226628a92109123055481b488f912222641f8888e91eb051c81b48ef8b4e3f42476c4f10bbd224e8158892916b1bbc37888b491d723bc476859d11d523be2d085a711e922461f783f5112121fe43f83c3114123a697888ef0b4223a2838c47320e2161a9e0c0d5005a1162839c6cb20e5421e046808b210d341e35f86c30c790c0e1a783028377143c2c441b9837206ec38b48ff9a0e23fa9dfc08701160bfa068c0d301a2105a87cc6bf21f13cc60638f30a77b0d9496a53bb811a022c3374fc5811602247e253918dbe17cc9c8436f806600c41b753b98bd618f4323864926c5196e37686cf0a1e11cc95b882d0cb54dbe37685af105d48a636f9228a2930c1418391491db548760188523242f16649b78592a203256c8808952a0c3487483049bb934e16944dd499f8b5216944cf4985a42e2612940d28105ae29f2940c03503a64a0277dc487096930f6045808d1df526de16d90c9060a03f405549ad935a26dc2d18c3ca76f0fe42d4882ea76b191c6fd8668a7670e447704eaf8baa081411c40959d5e02529d8c4850cd137566ea8fe0a75f10d49345271a4e22e229d6c58f1be14eae12682a705014ea625680ff099e1402729ce530c014e9e393806692cf269c0998966a74b060c017829ea74703f40fd4d378ca634da9d0c5f30cd54e7e2f986890cd54e761a38306a2b30ccc8ac539b8a9e37ea9ccc11b0069471620691c4a1bf166486f8592a72f3f0c897539585ae0faa9c9c67311954e46344863ca71f0d841c0538d8dbe1a2431f4ebd945e2ea41658b089c2f4ddc1588ebc8f6f1454374817d0ad510fe36a85b31c2d02b620e847b0f6e10fa025c04b01593e9e28a8fa6a717487483153898a1e349a9c3c08b06564c027c7c6bd1f1d443e265910ea70b080c07a87409aeb0cac1754d4789a2117a692cd25054a0abc6ba4d259ade0aa46b64d0d851e0b02682c6cd0b5a20ba0f2cd0503ca07846864d059a0a079c6a348ff99e234ac0f18d2484c7098c1328a9e912f23fc44b826b1149239632b88e4a6ef00ec9bb5383807601a2652c191033232929c0c2ab212d4dfe81482e2a6fb18a414c537b8f1e0cf29bcd0290e213af675e833ca6ef0ac403353758246062a9b9c46f0b254dc61ac83d6a6df087c0ea536d844606229b5c61517c51dfe12782ef0efd1df66758ce50efa33a2770c2011dc205b29b4c08306160bbc7225367820a01ea9b2c2fd04b94d8e1298327052d4d86081935f86420d3a9aed26d042a07d2961c11f2585383e0268e0ea6b706240c380cb1e294d6626b842108c14d5e7bb844b26ab004400b886ca6a724b41188980a6a3431c306534f899a13042ec52958bd64a529a6c4cd0d0d4d2e77f82bea693045c0c3534795660edc53144f9897613e29a2c6c30c1540ce2fa84550c85286636590330d4e1a948d044298d8216542cc842914314d0e26c8492a6831b1435f8568a67f1afc1c0533d886a4cee90e86069093212430c53398bda4a5299bc4910b254c561f9882ea2b320a498a4f5da2b2196a43ac5c71eb91e963d285888e3b1b2c43a400181020004002871ca66b0b7c16980249cff084c04481091cfd3ba607b8ee89d9b014c76653339c760a6a7a5c3911e951d1e082805b044a1d1a998c4c3083e1122995c2e705c6096c3344ed1823e42ea6b2c20f1da113fe08284fe91af03fc26784ad0156008424948c98bda19aa462c8df113a231499588cd00be017436a83b7115235941d3931d075a22c41fd86c51172236437584f310ae21743d087f90e464c8c78681b705924cc446488d6a663018402f869b0ce619d48b988d2919319ac337870d08de370c2ca88c8a2af13cc8ab532f81de01aa996c5f31f214cae99588dea6534ca443d532b913a0edc37188a8a6530f0c44e487189960934438532788de19a2884c5a722114c960de8eaca6470d5c1f783d69d3303b411b8e9900d14c862328d9ca63f16b4298531d80be017498dc6c30d760eb298cc3530e3140e681c86eaa62f15047b15315a5620b2418053139f220b6c90c5311865640a4848530f8c72483a986d16114e93fb61888feca3ab029c25a51c9a3aa47227c2c5a71f09464636791909f3b1bb47ce45818dde160264ec057193939ce02a8e728817080c205530b864a0d32857c055215d4c261c690e290e31854438908aa60f11a401e8068a12f1ddc3968067000e09fa7b1c18f212e119c7028853002a00147b14c9181023242982c6cb105d40c63659030a60716844274a138b56284a980c1091d451d76241859283d7168c28681310a561d740f552ff8cd6375c32350a1a142336a97ecfd31e92) (q (ReplayFast.packedGroup 6 0x3d8c2a0938319f21c9c3958813281a0c5c9be8ceca86300cc067845a8aaf12ec25e84bf19e633c467c855726b150be10083130ef150b60c6818f2857060c66f4e7186160bbc7388eaaa85333ec15c82bb0d0632329fbc53b0a824fda7afc20f0416081466f8ce119c63d7c7f58c8ca84f0cb40178125284e1b1c92e86e5053d509e018802f065a18c414f8f3b0e1a4532a12c74328460e241d08cdf032605caa11cdc5284318a467d541fa0fe337aa0ec77919cd506e32a82eaa1f714ec18d941b21f63392a0dc7771c0a0e440b95419802609faa0bc62d1fe6116aa0ac05b0206038a9d3c38907424e9c66f509187120f24206840519d939be9e58cf919ee068c67182051cce502c1c4818d00a603947378ced0742339c156806d0e5a1da48488813001e09f2848c20501ca033c06580c91dba33d42ea82389cdf0814705940b02ee0e240c6805301ca032c74c909119d6042c67a85d504721d9ca078e6e9d33020405d800319c2100474c9413879250460ef81d4a81f0acc67252a581ca4a92031c063020e06bca05817d031a13da952d38319c913de0858cf5020e338c07280cf019633bc803930708d21c9c39887b30fc6436427b857f0baa174c67c509184060c3c4094e5f99d6063407293fe8b230e84676832f073e0e94a05817702f201740c68389011a136c07180e519ee068c6718e5f19d2094c33290f3254a424431885909cbf080c0418315018a397c3d681df1e0a100467083c903a9503604183151d1d502e9e68c8d016e030c0be818d0712502c67a84bd097613046788cf319fa4d6467786110c724c1c6738727055a399c141540ba79a323405b80c3097205f40c690f719e2431626484cb218a33e287bc3891a8e116467786110dce3d3c01e839f19ce0ab487b4edd861a0c4c6758edd19d150266fd8cf2a80f42ec6705405856a33aca01d0c719f550060d18eb4a7ff4ddc67253fd831a3ad467b44f9a7a613e24f8c2af19c9144e0fe820103fe337c67081a50aa2047c0c244f981ea016425d808509f233ac3ef85131d1e081410081ff19f2337c670811f0f7733dc0d28eb489f3426c27c8201274913e69fe8cf9200e33bc07a841f00b212ec04289f108961eec74687cf0fc23a3c23d84f90cf243163808cfc93e3139423784b1200e040c15e861100ee27c4672801f054a431467353fda00e03d425d85d509ee1f8474693310a82337c67b81a52135144e25d8e8d266214ec07a8059010a1f7c2898cf9040a17542a080c519be33dc40281a5258633842c185bea7db18549bec70d19f9144e67287750a260abc4ed451385420aec2898ce719fa4c24987c70d19d91f7e184830b061a0c446748ce719fa094c15d937c85470a8c126830d097a016407b84e109b633e46798085261e338c10285d510261f7c9e993eca7f3063411c53ed897a401c27b53a5a79a337a987c085097a01649e9930f0f823a347278e8f04fa083c105838919be3d7c670530fa7da33ea7f5d3d300b233ac07b82b1007601ac39387b91cce4c3c673830d049a4f7c13e8cfd0712138426d8cf919e6406c998820f041614ec66f8feb19c14c3e9e98ceb01ee0ac401d806b0e5e1e3c39387b909724fe430893fb19fa138426d8cf919e60214998853b0a82337c67b81a3274a4b0c1d08ce119da082498753fb99d60ac407b83110d061a64817833f05de33a29fccecf19e6136c3428cfca7ef062c66f53f59fde033c019845b27e718b467d53dd89924f7467c53f1857633ea2bad3ef19d615d40d68cf6a7df0af48364575820233bc2ba8ce527ce339c15d807aa7cf0a8c31286150f82393c8464de5a13633aa2bac53b0aea379466f45758a8215d467b8cf9035a426c2698ceb27ce33d26f2c101042a06840c2801d1bca01cc67a8513057a33aa9f6c41f09864cc42258e5119fa185467393eb857641b68698cf69ca314ec9f5857519be085472845758a76150467b8cf9035a37c47e085749ca304040d0818525860624836801d19c20e24192833106560cbc6f2807319d633b46748ce719ea0a8407b82511ca14fae29d80df09c233e42a08cf719be06b40c2801d1001479e080805b1de2038c66f821923cd4fa6078806aa7cf33ec28990d2a7a7118c6774513a7a6144c646468588ce1a1284cd09900ed479615b91e500ed4f960bc83aaa74f064473550958106425284bc199212e1da43bc823719be077c9d3838d19da4f94041808119d2338408f9014a7cb204c4368727000e43429f1c083010a33a467984cf1ff14e9e14185111cce000c9d353e1854633929efc0f706360aac233910ea7bb130c25e8cf319ea02343a353db8b1e3842721c30d00ae21b439f8e430496094440382ed19d21a043af87110caa0f7454a53d98d02126c32a8494a7af189c67d4ed1845208040ff8cdf19c207ec7684685897a1a1441a8e8d0896106c677468586221a6425e8684a7ab0ac4672468399d6144e18880f70542119c8878ce70d3212f4672803b00d61c9c39787cd0f1e0cfc17682ef19d2144c32a8682a7a70c4434c82a101ee0aec6738ce50c2a42343ba878b06854f3e11093cf03124f462a88cf6a79f4f2c64693cd834a33da9e5c46519dd4f261528ce49a67155467b46258c2a106c265844e8c3f189430f4cd7813607ea665ccd71996119c6cd4cd788c6119466b4b338dda) (ReplayFast.packedGroup 6 0x7f4736938781de3c527f7c2b919f51ea66468ced063a07f40768cfb057233ac6729377071e1ea265dc21d19c202049f88c8d1fde32ec6724fef86223c5214ec3890196037414b9363053a33a46728083062e4e1465d8fef19194e161c78cec9e5b503c6464d6d819618a46b68f2ca41f07f418e84cb23ce150467c821f19c204440408e72a3cf42bc73e8083002233a42278611205d43661d78ce0a1a7497422c50b98452059467681af071e2472836c115010207f41c78e729977085c1128ce3197633e27f7c2891fdd3fce03b8c8c9f27508429d80331de233c47a3c5411e8b1c3467c4ef189be1182776c31719fa0c2c6759421270506860d0880119e90686677810119c60e84676943507123bb431681a108c633c2776c2b706423bb414c41a18c2218b43148cf119fa12f420d831d0342112a757c1071de1344e150832f09ca0aec15c8629191a33ac6898ce500763d146788467097a4fa4393872d0e5e3a7470587b90e861ecc3b4878f1e8e037c7f584e119c633e40cc8eae9e8f32346898ceb065e1a5c32a8ff519d23714879838919e6107c998847f0afe3d1c66f83a119da0c3c201833d07920bb46eb4f478a7632340c985411cd633e4670821f0ba53d1601d862909ca3c44677865508d24fa43938e9d0f663fd467490f319e6128425d841d08f53c5667d82b919d53c461978ef989be1a5a74dc40519da12f43ce8ce7065a184474d8cfb05763fc274dc6110f3a339c0808ce301ea080402c810319d64da467493f1205d1e760808ce30322016c77c86110c2a33f467d84f919e63a6c0818ceb061a1e748784e9b89b6023419880e3043a338474d90f319d13be612682810f3b3be43bb4747880a33b40808ce303220804082874719ce1e743bb8e0502e6150474fcdef19f11e768788309061a33ac67d82bd1e6d1d1e0808ce303224fc42ebc32d020a040467182011e6201dc3a38cef003e33e420d82990a8218442eb479b85420a941578ce70eb34d8467545d7a17205ca202c10119c606441008059071e1e6c67a84bd01ea3bdc673840505420abc67d8ceb02060c8403b8cef003e106c23182990c2218a42258cfd0f7e1f0c18e8e05112a4e12202c0590202338c1008191097a03d477b8ce7071e3be474f874b1cf61ebc3ce8767281a0f1c11c823719d20ddc2eb8253080a0204062830f063a33ac67e82b72842483a202c1ed0eb21e7c7c384049d3f0404671820100b205cc0b68541001a044467c80c50112087c187831d19d633f40818e9e9df3040467180f503220804702876902e605b411b8541021e04440ef8cf9217633cc27c8cfa9def0e3c12682a5063209f4755c7770eea38147478895801a05b23cdc38f0202338c100857519ce093415283191e8e09f23c3c0f3061e0e3c0c8820105da0bfc77b82c90f161e1c3c68e7b0f36382c3b48e6b078e100411c823706ee3e1c2d48f928aeb04141c7810119c60fec10081650aea38b49768cfb05762004675830f0c1a33ac15789c91116016468f89e704d60bfc73c902f099618a467e480185760c8479b4575a3ca33ac15793f1139d159e1c78cde83433d143df410199f6040467881a10ace33b227dc325069d040608084fb19ce0aeca0b802100ed13ee27d8cfd21ae00844008cf689f70404672906d054213ec67693090eea1e2c15e8ceb1fda379c67a4567a7d6339c67b856721a506862ba8cfd112a339c83682bd19ca33ac0d084d5054633d2728d0f119c92256080889527e201da44ad3f1003e0cb414c8cfb0c5a18a4678857519f91f8e788817289f713ec0d0456799ca0a8498487750f161ddc3d68e05057a33ac1c683190aea33f42b38ce901160cac3f180df042608548f3941f19c11f8e195808b0202016c9c38cf50546038a2b3cce505de0cf4059840883430404672824d04e6016c10b905919d20c4c83682a1057a33ac17f81a105de09f43b987771cea381475583c90ace33c42ba8cfd06624f740718e510112006c068889519c239a40be941e8acf016c080905919d2339483682bd19d60c4c12682a104e6085c0d0827d0ee639d47fa86551df233f432b8cf31bf6384428e853b1fa618442108d33203e337c83f8ce127b6159c0d6857c89f713ec67382bb0c5a3fca27dc4d709a2137425c805b0202085c77c8cfd09f64fbc67544fb86363394126827300ae33cc0428cf919ea0aa407b869919de401c0d0827d0ee61dec3ba87cf0fc63a3c86c85b709f53be619890d709be00b407141a187120404673839119be3be40d08f14a8870f440e24013841a01541cb90a31d1e3a543ba80130509428e006800f21455106041943f99a63392a1ec30906420c8c6738ced04a20e5c83fc2850e9241faa1dccfd09961334678943999f250de2a78cf6a86b0804101943399be50c61d08ceca4c30e840c5812124c109fe1278313054e09faa17c10b19ea12ec25e84bf098233cc6788cf919fa10842af92509cab395403553838206323401d810719c6042c67a80e5019a08040c7942f19ce4e0c25d84bd0aae33cc6788299053e4d6415083890a76019c72b92f0a70703940818c8d020e338ca178ce7031e080401d8083019e03349c18cf128620a6414f82a10712019c4348727062a1d0c6768173073a0e8c29d9204a707041c6718103191a063c100808300a6042c67a80e508ce))))) (q (q (q (ReplayFast.packedGroup 6 0x160c2de421981ea0e6c67a846919dd085686b8cfa81eb0e6c67a80f5097633cc25f8cf9042633c49cd8cf681eb0e6c67a80f101ea338c10a8ced0442337c0c8822519f2175410e811101624ecc6734215873633d40788219042a323413b80f519c6084c67880b119ce015c0fe80df01960c64062876904f6337c1118cf90baa08e40c68cf70aaa32c422c427b8162339c1cd8cf501e209dc0fe8319042633c41cb80130a2214ec150909884ef0e6c67a80f1042633c40588ce701be021404080bb19e63384210821b043a337c67680130a76116210ac0f519c60e6c67a80f10162339c10a808100060034670821b043a337c676818f1eae3d5210accfb01ea338c1cd8cf501e2084c67880b119ce085467e862719de09dc18c831319da33a4112840521e633e498384a10baa3b1213bc39b19ea03c410c80b119ce07f476c4215873633d407882190162339c0fe831b1dae0a9c67240f5873633d407880b119ce07f40808215042e323466f915119d903c607880f504d1097e0808ce28433184410c8c8d0202338c1098cf1073633d40588ce701be032c22d845f1fa60084211853b19e612c47348085200e06340bd8cdf193a33b410e822519c2166c67c858317690866308821319e202c467381fd04323f4c6798cef010a00f41568ecc843302c4673831904f609dc67684050aea097a109c0b119ce084c66f822119da0c641cd8cf5042a338c07a8219191a119c25e879d0e270ab4389479d873633d41098cdf042a338c07a84bd0436338404081fd0162339c1108ced0632086464684670c2233ec32882a127d63b3210cc0b119ce015c1cd8cf50426337c10a8ce301ea12f410d8ce1010207f41108ced06323a3c3ba8e8d19ee06943ce838926b633bc29d84631e35084e1cd8cf5097a02c4673805703fa084c67180f50432150467c8225043e33b4670811106320e5c0408e8f1ce61dd40c6818f191a1e760588ce7019601ec67282a121c5086610c8ced073633d41098ce3097a03d47b18c8d0162339c67282a507221e7210cc39b19ea084c67184bd01ea3d8c8608c8c84270e6c67a84bd0162339c08082130432085c6468ce119f233b4078854110c532c60108e688f9b132467884cd098a1e1e67e8cf30842435a2ebd0e319c915d672b806c880b085c1108ce3031e337a1f6d02905d505be175849907923c9a058c0b102de338c080821527de32320b7c16f03420664058c16f01623c521cdc0df01961412058c0b1053b03cc077826999c6040464640b182de02c43c5872b04d206869f88c8c81630ccc058816f03420a741f68cf119ca0b1c3168dc519d20c2c1cd43ed853a0fb43a181a1080a33b4187833d05da0c3c646833307da1f3470580b102de07f406e8ce5058e06e4177838f19d2337c1298dc505ca088c30886290caa33e49a68cfc880b07f4110821d044a337c0888cb119f10fb63938269191a0a769f8816e84d305bc67d82b919d603bc9ff40b182de339478a80b1191a00ec1c481a103fa03bc03387271c161d0c12f81b919d9097e10b8221043a338c86c8cde837303bc1878e1708020bb4177825e816305bc147838903fa040415b81b919c6339466f80b119fa09a43a58e6b02e6338429d821d201e33b42028cf084d333ac672838903421ebc3c7841519da1e1c7b490f504bf33a41e48dd6837305bc716828f0712040467182b719d603cc67281a103fa037c110821b073e0e940c0817919da33840f98879122624b4483920510fa24d41878cf1088e111473c840b04be09a40dc416f82de0a7464685d702f2032c03d429d82de0854671819927d605bc10a8ce301da086c670822119da068406580dd00ce1c9c3978e9d0f1e0a7414b9363049633a467290f5059a33ac176834a853b05bc0d08179121d05be0b783ed19f6175c14e8cfd19be032c06e8f9319e215d43088ff09f2703749fa8d6d8c5a0a6214ec29d288d1ea60c98c8c87db337c080819119c50a76065801f00ee05be66f8c8d053a337c0b78cf6853b064c671821719da086467c821319c20a74a238cfd099a0c7483680ef0f510a76671821719da084c67081a104aa094c67483ed07a2274a0b7cc8d034203b40c7829d19fa511c1298ce519d200ec03387270e5e1d0c3c7816f1ada33b20b7c1fd043a3e4c088816e853b323465d93eb031e068414e80ed03fa507c033800d2059507ea0f8053034207f4076829d1b9a39b4670831d043a33b2907d3eb1b9943062028ce4a133037c06590c100ed175e06580dd2131068606580dd0542175c66f8f2d03420a5c00f93cd00e5068679685d719be33941578cfb034233aa6f2cde519f5175e90785d71e59483e15080dd052e007c06580771e59175ea2486110542032c67d86290c5a33f46788575031a01ea2bac4cb19de0e240808ce3241e33d467285d70aea33b2907c4cb083603d4231920f089633b43df821d044a38140888d6519f1512615080cb01ba3fc2a23c0dd288d35b687a8cfb1ada33aaa23d421053151162e088050f7d507e0cc8ce3042a4fbe0c98cde9cb306646714cbb899613342638cf119f24e6c67947a99cb233aa058c2a119764fc467682a1191a1ea40408003001a02c4670821319c6063c03393db8e4e1d0c7ac47a9991a064c6468ced0f52338c9ed93eb807633929edc21919f2133418e82a100aa) (ReplayFast.packedGroup 6 0x48c090802f053e02f467881898c6618ec36340bd82460484017829f017633f414b811f19c200640c493f1191a4e1c05e820b19f2134c67a86310d050c5e23f81a18792506a05ec0bb27e2323467e84cb00b20a8404080bd042906260178297034200a401180b101c603940918121005e0a7c05d8cfd0996016414b82a1023e33840408019017a062410ad3eb1cd9062601480230162038c10581ff19f2338c80190110d0502f6058818d03121b9436380b58c4633ea00cc309062e33f40178019016a508414f40b5862e33f400c942106d20e2418b8cfd042a33c405e86550032030c05a8309005e0a641508fef19d60c2c1878ce919da198c33283a107461b1c6798cdf024e107c6708729191a04046718ce5274e1d143e7874708f6401c67a47298326483a18bc0bd00320c240178673062233ac18b8f670b7b3fbc14c4317862233ac10a80bd00320c240178317053e0a5c15c9390862f02f418b8ce90cce0c44675831d19da08546788019018602d4184802f07120da41d083a30d8e337c0938ce10b7a1844147872926c23232394c1931eca33ba2dec29905420adc6728c8d0076064c6e64215817a00642de8cf30e5233f418e821519d91ca6018802f1ffe18e433083690e5108560148309004602c42de8cf309ae038c05e8019006200740178317062208546748ceb0cce404c3a8829f052e18ec1a382e3229e38bc93081af07151d462de8cf309ae02f418b8ce90cce00c41b490d28b7b02f400c846f0b7a0da43a88ced07421d5c67e831119d6500c3344757806218e47788521284e04a23a8c369017a0064018831d062a33f467486390cc61ca692e8ef08c6f008c01481051dd516f623780bd00320c24017829f1ffe3d9a05ec019061200bc05e8cfd062233ac2de86319fde0a5a2dec019017a33f418b8ce9223e0c742068cec817b0064184810f005e02f426a84df09c2136c67a8cf119f233cc2de829f07124f4c3188cdf0a82359470393308c6300bc00c83090b7a0a7c08f8123074a0e84676931110c5187e1b4811f07420f9a2ded421003102f600c830928421a5a05dc6310c6d006605a8309021e00c400e8023005202c4673831b06320c341898cfd19da33ac6748019202650546718c8d01760f2493a83e119c202f4672870d0d2e33e412f81230a4a337c24c818f19e63afc394908084bf187c67d40bd99ce0c64676831b19fa3d14673831319d20c6c67e866519e6195418c8ced01760f8467083c9061a33ac01480190046404c671889519ea030c05f810f006217542c190810eae1f543d8847f0b7a107c29d925119e102ee673830d19d602c4014830900325054646831919da008c8098ce3112a33d41898ce9063633f406180b5006200bc1758663082e0da492e870d0aa61a2467c81231de2337c98b8cf08033339c18d8cfd09b633cc26f8cf1083e138467c8023112a33d41898ce9063233b406180bf017a02ec184810f005e1a3c17583c907c23394670824d0b0642043a8875700321ec401d85bf191a175412f4895863633f405884d51db9154e38486630d8d095e26d86612039095644a825504ae154c67b489580661172396c31b0a82185483f400599c60394675818f04020e2405882b51d061ebc848800502da381439693fe800b063c100810f000a0444a088e5a90c70c54674480199c602c40b282011eb205b40d78ced0712105c717838a802b0834395805501e2503467487270f72003400a881306320c3c6738ceb100232344318fef205d218e3088639108a33c2400c2b7284240ba3cec20d00aa03c40c7873b0e4e1cac3dc874325e205b429d800d002a144c67e921119e212f4422940d0c2240bc674473b81e215d69838cee8a27130418e8e8e89ff0aac99744e789be02c4192941500361cec67d445f99ce0934678908b0ef61f0c202845f19f215049d2445f99ce33c4126908b0eee38143ba84cb0636063402b810119c6088c67a80f119ee06942898cdf1d1e0e4444a44058c4a33ba167c10b057a01ec058805b1e620a9c67e8cef19ca2004673824d059e3c0c67842cf844633e49e4908b19ee1dec0d287c319be150431242a7864a3a8a13dc1a31d2109de0d18cf6844b0c5c167422389a604142824219a15e1122109c213084233ec10c821b80421cec675842119e6021467a84bb19ee1f7c0808ce301e63fa428986270c5a33f4673869900ae204c1548e92843312d427f4213a0ca084c9f98ce6842b02c41848311282a33aa109c4dd08b2157c07a821519f907f6727907881eb04046718cdf040243ea058c1fd0162339c1cd8cf501e203d410c8c8d0202338c10d8cf90446089410f8cdf19da33840888319072e02041098e7309ce3b82109c21b19f20864646821319e2037c065818d1cd233dc0108f0684370864646839b19ea03c41098cf10162339c0fe80df019612fc10d818d1cd23394010845b0c2209dc6698de484370e6c67a8219191a040467185d5097e03c40588ce700ae07f413d8cdf0442086c6768ce10632020472e427b873633d425f8219191a040467180f1042633c40588ce701be0a9c10e8ced06320e5c13d861108be3f4c29d8cf3010a39f2153c0b119ce08646468ce5049a33841cd8cf50202338c2ea84bf042633c40fe80df07223c3c152874b0e9a393c3d882810c22117c7e9853b19e6)) (q (ReplayFast.packedGroup 6 0x20142e1427b810214449ab8389279d07ce1178029004602c407680e301ca090467680bd19ce015c08f8ce10102048c0908019021e00c401787090e1a1b1c67c820b03e633cc2628583018a1cfc3a08753100a393c3ea90810b860f2429d827b05d633a47648e4684f719542f9847f1de2107c678422f805202c407680bd19ce4f846759415038507ce330874481db02f467393c901d9070e1568c8c81db02f467380ed059a33a425c8057023e338404081230032070c67884dd09ae137c67c859b19e633f410585830cae1cfc18b8e4f1c8e0e1c54b83b71891070e0f98cf5017a339c07682cd19d2094425c8057023e33840408019021e318c632822f19fa138426d8cf919e6082c2c193d3083e0314747874110da1d4c74687d50c26185c84081c3266211e41e683d30a7a3b7a117c2510972047c6708019003a422c30a877b212a1f0c105839919f2107c26c8cf283e703b41668ce90972033c1208ced017a339c08f8ce1003200a42688eb109a633c467e8cf90c2a082c84a40ed817a339c08f8123016203c41d28cf509a6133c2cd93c903e632340768ce304f633da0f9cce101e233d42678cf309a633e42c184d119fa040467181f301e633ac11782cf0c8108be0808ce319ce03c467a84d119e218544d5822f1292117c67242cd897202f4673811f19c20064166820b03fe33e467184e109ba134c0808cfd19e233d4646861527a61c4a166c4b9019e02f46738057023e33840408019003a031439f8e8f0e821d4c7278e8d0faa0b3467e839309ae133c6788cf50c2a0e6400b908b05424f841a78cea8733033c4228c8d279a39a21c9c11f19c2020400c84b9017a339c02b80c50ea61d043ea82cd19fa3a3c74680cf048233b4087801d005e33cc18b82eb0792420467c84dd09a633c467a8615083e3b3c2258c8d279e05dc734431799e633f425c80810032015c3a087d51d1e3a3439f88070caa0c5c2c18cf909ba134c6788cf50c2a107c340844b09de11ea18bc4b908fe107467742cd8972043c01784df09c2136c6788cf919e6160c840841f062d090605e8ce700ae047c670808102420064087802f07f6082412083a50b7e1d4c16684b909be138426d874119e233e467987d50b06420420f83d1088e11fa166c2410246048412f85bf0ea609041d2811f19c208241fd80bd19ce048c090810f006200bc31d8747059a33cc39484011bf233a42bf9442859b00c41208747074a047c67080810032082405e8ce700ae0484091863b0e7e1e0c2df87ad0ea60fec087802f18c6198c2008ce90e0e09441e88eb31e0a0b3436381c507f20e641c985e10b01198e02b86550e0e1b1c33186828e8f09041d2811f19c2020400c8209017a339c02b80310242048c31d87410faa16fc3a983fb021e00bc67c874719e6160c84083d119d2100433186550d8e11fc20f8cf10ac63bc23a3cce10e521d162ca84988e53015c32a86650d073764674463b8c7633e426484c519e233cc12bcef104ae4f0a31dc62319e218ec2618cf28c47157c77845bf84820e9408f8ce1041202f467380570102048c0908019006203143118cf90b7e12f425d8cf119e6157c31793588b7f00c409081230482047c67082090102006405e8ce700ae0e940628029004602c425c80e30c4633e43bb83fb005e33d4765810519d6323415585bf19e2130c679863b0c221dc46748665080118ee34b86338cc21c1c3634623899233c42dfc62f1e750e9601180290162039407880e309aa33d2120c11f19c208241fd80bd19ce048400c810f004600a401780b119fa0e9407280f101c633d426884d3099e33c467c8cf30c2a160c67b8241106e1f4c9a68867088f19542008ce8848303c467a84d319f2133c6798583016e1d4c40281c30b7e077c119824119c50e9667e83a5017a339c02b811f19c2020400c8209088e1cfc727838d1ca1111e090811f099a132c2638cf919e233cc7099358874b33f405e8ce700ae047c0188611088e1b941d286230982132c67a8de319e1188e32a861119fa3384104808100321cfc4038686874b047c67083fb017a339c090802f080233a41c683a4888f33f408f8ce104120fec05e8ce700ae020409181210032043c018802f0d8e17cc2008ce904a20f4422382d10cae33cc30f80c50ea607142bf8df90e1d187e090811f0062133426084cb19f233d46788e131bc5111e0408019021e1e0473a87530e72071426584c70afe33c47088cf288030f9c17543a5a0f221bc3bb40bd823e338404081230242006405e8389074a05dc1d086c719da08243118cf100b2100414780bb0be633f430f911f099633a41e884470e7e1ebc7824447a23e33a400e8023005202c407280f101c601cc67a84cf191a33cca02865713ad100605e83a1074a008c01480b10802039407880e319ea1354269870e8803188c6788059023e338405e83a119da08240908123074a1b1c1c48081003218cc67e844719ea12f439f87af041200640178f05080233a41e486631ae9111e08f8ce1017a0e241d08ced0c4633c401782990c6633f41508059041205dc0bf80810032008c01480b12602135467180e3020a32340cc8935125a111c2218e408c67016410480810032132c39f87af0412006420446319fde1a0a311c0bd0742048409183a50d8e05fc01886331de2118426e870e817b) (q (ReplayFast.packedGroup 6 0xa641c4836928523a546b2812919ea14ec67c852509a6174a134c081017a337c103801900aa06dc0e08241018a3814979812319e2043c017832f053e0e241b48d6519f21c341d54241824633c405e8cdf004600a401780b10972132c26484bd19fa33e467a832f26023b2c14f80e3020a001464641c1836e048c678802f03820cb4146824119d60b3414b838904d2132c2648f4519f909a605e8cdf040e020400c810f1ce61c6c0c88268859b090467581b703820cb414680bd19be081c040812319e2015400c942119fa4fc42658c8d10263394393819326ed090601782411fde3aa2120c081017a337c1038019036e0704196828d00aa048c678824119ea12f40628e05021e02c41c493a71ce6338c0c690cc848306dc0e0832d024602f401180290162042c153824105723cda146c611024633c405e8cdf021e008c014802f01620394078829d074a038c67a8ceb0482134c26782b91d5233e467983891ed5070605e81b725e600bc67d81c1053a0a320e0ccfb017a06dc979802f03820a3667582b91d520da41d541c1817a337c3088ced19f618a467e812100aa048c67884cb040e0064040873f100e09ec67481c107920b3488f41c1817a337c0408207021e0064739818d00aa1ce43a7840b0382338c0ef824284f702f466f8081040e043c00c8e73031a015439c874f1e4a0f440ef840b0486338a120d2f31a0e18f43608128831302f41c88cde8247048c05e8cdf03124fcc120425f99da3fe46744257817a337c01180290162095a120c0310482116a12bcf21021633b476a839719cd09060918389017a337c01780e1053e06261c88ce68247048c26e8cf9017a337c25c820f09a233d4078810f0032135c67980851ce60634067801d1cd21ea2091c0bd19be0064018801d0162116422d853b0c22090467a8123191a040431b810519c601dc734820105420a340c687e319cd048e0918ceb00621164290853b08b602f466f810f04ae153c67c820f02ea38140c9829d0c2202f466f80192702339c0c48639024a33f467084cd1921095e01884590a42382405e94370ad1048e1208cf50062116401180290162048c08582a7287509060188459287203c4018845b0c221164290853b017a337c00c810f041e12fc74a8081214633846738125031108be15584ff000e09f2091c0bd19be043c018812306420c8c18f8ce719da33a422c845b0a76184483b81f38e9241e2091c0bd19be00640878031004600a405880e3282a03940838c8d19c6063c1008e730102338409281270c5633ea090c0bd0acd047e0c4845a81db1d543d78f52817b00640878031023e04840918ce1010202f40f980ed19fa0c94198832b065e33ac6768ce919ce0a741e88057048208bc678862319f2095c6799081098a3992117c0bd01da33f41928ceb065e339c154833119da0cac6748f29017a03b467e832f19ce015c08f8ce1066233b41958ce907a209441928ceb053a07cc07080810032043c01887730eea39d43a78e8f05a207142618655045d09060768cfd0246048412f40ed817a03b46758323063e0c846768ce919ce09043b9827b0c220e3483c427b84821dcc05e80ed19d60c84673832319da0c7c674827b19e20e34430427b817a038475b4241823e338405e80ed19d60c8c676831f19d20f441908ce704a207cc0708019021e00c473a874f05a2071432a8657045f15fc24c8cf281db02f40708123024200c401780ed19ce08bc6788241031211840bf829a848308bc67880ed19ce02f40708031051a116a117c11f19c202f40768ce7065a33b41938ce907a207cc14e8081003208bc64680530996101c062422f823e338405e80ed19ce0cb4676832719d20f44066801d1e560a743bf8ce481db02f4066801d01da0a841558ff281db07cc05e80e1023e33840408019006203b467c84cd034233c478b829d212a33a419490d519d9068614e8615287d03b601880ed0982132c67a81a119e103b602b829d03e602f408f8ce10102048c090801900621cfc72780ed19da07cc08f8ce1010202f407080311e1633c430a90d481db03841948ce904a2422c0768cf083e702f407080cd023e338409181210062008c014820b03fe082467c8ce319da37d40809013065a33f46468ceb19ce03b467893df02df141467a40ed8abe33ec3108460817b047c670803101da09ec67880bd04163c2c67c40bd8052008c05880ed01c605bc671900303e633f47578ceb0d32130411780e5048233b405e8ce7023e338404083931c8505be0f98cfd0c3e05ba0d0c55f1bc505be08f8ce103fe0e4c0d08cf303e633f41178029004602c407680e301ca02f46738057010200640878031005e031439f8753100e42543438ce90caa05ba1c9c27b19e203b40188f1684f7068467981f319fa08bc0148023016203b407180e5048233b405e8ce700ae047c670808102460064018861509960e4c67181ff0e7e09ec4038745059b195434341a183e633f41178029004602c407680e301ca090467680bd19ce015c08f8ce101020064087802f098e0b3467886150726338c0ff80c50e7e09ec84a8753100e33e4674908103421a1a1c9c0e50202400c18bd3d3221e3232166c0ed006211640f98cfd098e00a401180b101da038c07280bd19ce015c08f8ce10102048400c853b1c2633e41058583018a) (ReplayFast.packedGroup 6 0x1547478775016a09a467341d3816a339c0918cf1017a337c02a80190c2a074c747877504d1074e0918cf1016a339c30a8673024233e40768ce10062020c04288d519d233cc26c858f0932199c8b94171816a339c0908cf901da33840918cf1006203840b88083010a33a4679832b0b1e126467e86670c2a45cc46a417182e233ac06680b519ce02f466f80550032043c00e8e8f1ce61dd40c681d319fa0cac6748e4705420aac0398c8c83a7048c67880190c2a4f841414171816a339c0918cf1017a337c02a8019064a0c7c67e8ce90c2a020c7259078817701e464640b5824233e405a832719d20cbc67e808300320c84675829d017a337c02a832d19da08343a087d502d2038408780b10176338c142853b0ba505a60768ce1024633c42bf858f10ce33ca05dc0b5064e33a40418019064233ac14e80bd19be01541968ced041a1d043ea832f19fa03840908cf901da33840918cf1017614ec13d8df119e615fc43340bb816a0c84675829d017a337c1968ced041a0c9c6748083019a006408780b11cee063412340b5824233e40768ce1024e049405e8cdf0032043c017818902d202d467e80bb038a0a7c1c48e95041a4c3a05ac16903e6048467c8189024633c405e8cdf021e00bc05a8c8d08ce074c308844d0f7e1f0c702873104820a5c1c4819302e109060918cf108ce02f466f82a1047f064c03641d3816a32340918cf1005e0a320b4c1f3024233e40768ce1024633c405e8cdf003200bc29d823f02d2074c67e80b5191a063c671827b19e61c7ca1486110531074e05e812119f203b46708127024a00bc05d829f0e1a074a11fc23f191a02d60768ce1024e00c400e8023005200bc9f88297053202d493d423f824633c405e8cdf0a7607cc0908cf903120064087802f048208fc1068ced0e1a33f40908cf903e603b46708127024a048c678802f0e161b1c05a828d8c620a6213dc4d9275909060908cf901da3384058808519e613642c785d2847f015473987410e6e0e243e18009053e184442241f3824233e40c480ed19c202f466f8019021e008c014802f016233d47b684d319c6038c1008105191a063c0f9853b0ba6163c679808527d61cda0f9c12319e200649e583be8313008c01480b101ca03c407184d319e90486017818919ce048419681f307120a5c11f829d1e2908fe0768ce1024207cc1c4802f0312339c196829f024e049405d8fe519d2020c67e8611052e02f466f820f024633c42a080550032043c0118e770e8250a43e18cf510b633cc0c88e7f19c507ce0c48ce702420cb405e8cdf041e048c678854101da338409381250032043c0178d650e9a1f0c0f98e95010602140088ce919e6113c1f08611223e0a7c33383a30d8d07ce017829d048208fc67541218312339c0178ced024207cc14e8ceb0642090411fc6110b7907ce676812319e2043c05e8cdf024235943a687c31cf60624673820f0a8203b4670812500aa00640178e95281a0044674844f064e184414f81d38dc60eaa0e0c6111a1d06260c481c119d6048c67881d319fa18540f980bd19be083c2a08019021e09048518e9483e7048c67880bd19be043c18f832319d233b41cb81f31ac9074e0e08ceb017a337c107812319e215040768ce10032043c0588325074a071473b8e9503a606341c4839719c633b40838417039608fa0e2c0ed19c200c40178083010a33a40e28cf283a707046758325074a02f466f820f024633c42a08019021e0a120e0c0bd19be083c0918cf10a820064087829d038232340808ce304f633f40e98285832239da0e9c02f010602146748cf303a619946ba427b853a02f466f820f024633c42a080190c2a4f840d041d381da33840918cf1017a337c08783c907c233b41cb8d650f563da20e0c29d0381071626d866505d6074c24c41c1817a337c00c820f0ef106867bb9355089d03b607681a119fa070467380bd19be081c00c802901620c941d281c5282a1de464641c5834233f405e8cdf040e02040918cf100aa006425c84db09c213543a08cf319f233d43e1841f0a824f4c22440ed817a337c0e08ce7072233ac07681c119ce048c67880bd19be008c01480b1038a33b413d84b9097a4f740719003191a2134671427b99d60714676829d034233f405e8cdf040e02040918cf10032043c7a38e94838b03b414e81c119ce02f466f82070102015400c8eb9024633c405e8cdf004600a405884b9097a038c67a81052006323485a8ce281db0a740d08cfd0382339c05e8cdf040e048c678810f00620384198832b19da33a41cb83d101da09ec0e284c30afe33cc34884988343070467380bd19be081c040812319e2132c14281a119d50a1614280e1024633c40e08ce70c2a02f466f8207021e02c418f832319d233b4128943d07a20e5c396853b10c233e43b9874f217a0712142c12319e207046738615017a337c142839104810a1605e8cdf0382339c1c8812319e2132c05e8cdf040e006404080550e7e393c0e08ce70c2a09a6142824d19c909060918cf1017a337c0878023005202c407280f101c633d426984cf19f23dac67941c1805e0704120829d19d60c842de42418382090405e8cdf04d20c9c196832119d233b4675838f04f509a61348cfd010202f466f8207003201540db81c104820314702812319e2043c01780b1053e)))) (q (q (ReplayFast.packedGroup 6 0x7f40408ce103f642ea0fec07719d61f7c1208cdf00aa0404671820101ea33d407884bd1d1e39ec03d854119f214ec02c8cfd09f233cc26d80b10ba6163c38681111eb233b203dc10119c6090466f80f519ea03c403b8ceb0fbe12f4100807b27a6268203dc07719d61f7c1208cdf01ea33d425e810119c60804078801127a6086202cc07719d601ec67b8cf101ea33d402c8ce727c207f203dc0f519ea130403b8ceb0fbe03c40808ce30482337c10080550322084c67c85d5050a1dac3b2878f10263fb4041800d055233a47708ce707124d8a03bc10119c63cc407a8cf501e2090466f820100aa040c1118cfd098201dc03d819119ca00840d8824719e2505c673839106363aac878424781ea33d422080590f36117a111c0f519ea040467180b109ce09a467884f919e503d6146800519fa090466f810119c604140c8822319f21334672820100aa016c058829d0fbe091c07a82bb19ce0e448788ef70eea33b49f18e8e81eb001467e824119be04046718105032201dc0108de3282e03d2123c7df053a001467e824119be04046718191044633e4266820119e209ec2a0801f215e33bc312841b19ce113c15d861123ce0e2414d4241848e14ec1208cf5000a339467e8cf7034a155484d936719e233ac15d8cef27ce339a146c2cf19d50a1614e823884f7001467e8ce5020a39a403b82a10576117a120c2470202338c120820519f2157c67884f91da233ca120c247048209de9e88cf884eb34cc6784241848e34cc25f8cef0482091c29d8cf108c6106ca22844884d3136c1929414848f006405893cd030909060808ce3003217543dd8cf880b3110412081a519be0164746824719d627c40fe4257897a118c7614247897a040c8f28cef19ca0e24231841b0f363a6c225405984824fc40808ce309f233cc3ac87670202338c0d28cdf0402063425e805901e2006418893f91d1e08dc2ea808103be501c67c4241a7e2040467184f919e612f484d807b00f2090467580cd019e33bc00f80210f823a34188869908c60a6440387e11dd218449ec41fd99e2091c673861519ca07f484642478202338c18884bd00b203c49f88fed0f161e3c7468241034a337c100888b0e7d090625e807b00f20334677801f08c6106c14c8611089507ce6788ce719ca09340f98cfd211607f63ba878b1fd907ce186833309b633cc2708cf927a6021407884b901c202c41518c8d00763fac76681d3840a338a0e2c33319fa136c67984e119f24f4c20f80850496016407884b9003202c46318c6504e6094c6728ce906160bbc0e2873f1d1e1fec3c18e8d1fea1124225865927ee14fc29e85411ee2337c1e79430838b03840588f5f0387083c1089432837333ec15c82551ad906267f48cf682eb0f247b44169820e338c0cc81691fde43f20b8cefd19f105a6672803b020e338c0858cf500a603940669435056633ec03382b90e560a64817855719d250349c194328247092c7388ce882430e240c140f581ea339a087c32f0c5241aa002c0ed19d633ec26a84e5021e400c0828ce3191a00146738121061a066414e8389024d04866758ce3191a339c0918cdf061a0ad4029829d00323bf467c87cd040a425c3088120824f3cf4672412387222132090c2bf0ca1001667582b519c60664066829d0c521a5c672865526ee1df43938dc51c160e24a1a8005037250ca087c4d50a0903b626a80bd8216141205dc019016214ec05bc277030902d60298dc519d233940418315007639b2059c3070ebd01ce0ee8ce080cb042c1534023991a02dc06080c300ca01cc0588023064a3b2a039c0190056006c016808d19e633ec2618cf10c4e4222032c05f2839008e6718c8d19d6008c25c80b101c61c340028c8d031e42e2011c32f0662339c85a8cec803300c40918cf101da33840928127003212e426584c9098633f467c8cf30b1e18cc24c4019803233f4090870119f100660908cf90166062403280ed19c2048c67880bd19be0064087801d004600a405880bb19d63bcc67a8169054202d467182011ec63234a0a810309b201cc679818d010a39da05ac169016a339c08081c282d302cc0908cf9004603b467080bb19d63bcc67a812319e202d467386150312019405e8cdf003206841008ce302020c5a05dc12319e202d46738615024233e4059818900ca02f466f8019004600a49f081a10402338c0808f6d191a4f7c67a40b380ca02d4673812319e202f466f8019016602ec67e8615002633b4191832919d633a49f087710ef61f0c20240b381c2019405a8ce7024233e40918cf1017a337c08780b301e20a7467a8ceb04ae0c9418f817519fa33a43a5861503f902ee03280b519ce02f466f8019021e0cc41958ced19d208341cb8ee480cb02d4673812119f2048c67880b10a760194078829d031233d467580e104ae0c9418f85d319fa33a430a90791a9205a2032c12319e202f466f853b016a339c0908cf901da338400c802300520194100820d19c633b4080870d191a33f405d8f6d19ea4f4c156910e817703340708df1039a445a032c0bd19be02d4673839100ca33b40908cf903a64df2032c12319e202f466f80b519ce015400c810f072e05c40e98cfd038a3a3c39c8e730eea07cc22285d7031a02d467380bd19be0154087801d054209d438a8065017507ce05e8cdf0032) (ReplayFast.packedGroup 6 0x1ac67382ab053a02c408081911ff233a4677803d00261f44395877500ce059c723401381b633c426880730c22116c20c801319e633f40588061020206447fc8ce90cae05bc23d849b1e1106e61008ce280e7004c6798cfd01b633c426880b100c204040c88ff919d2195c0358ce704a205bc03b830d00b2323415580190ee21dcc73a87cf05a20f24280849b08fa15fc0df80728203004c679808501b633c4268816f00c201dc0358ce7061a016464682ab053a02c40dc90950202097a0dcc07700d6339c186829d002633cc0428059191a014c0b780db19e20aac05886111a8e33bc67b803d0aaa39b466f818d031e3a44671410182de01dc0358ce7061a016464682ab053a014c00c80b110da14440038389072e39b40808cde832333b4108820319f23c04671401381b633c47e98611032233b406d8cf11bf605bc03b829d00d6339c186853b002634cc66f419181b633c421084d102de018403b806b19ce0a740588ff919d2378c7e98611288233dc2aa939b19be083c67c416f99ee12e40c88cf9097e05ba0c8ccbb19fa036c678854f27ae403a0b3c389003202c40c68167285505d60d18184821f185407840db80b232349e580db19ea01dc0358ce7061a016464682ab053a443c078c00519f9036e220807700d6339c1868059191a0aac14e80b127be07cc23384bd19fa036c674808b0656038c02e8cdf01e221dc02988131d1e3b3476987270eea001c036816b04f903c6106810f19d9036e0358ce700b2323403b82ab27be33f422081f30032036c676833101e2043c66f8f350112338410581ff19f2338ca008cf6821f083c7a240f180d6339c1288083097a0164646846700ee0c34155829d00a6006405888131d1e3b4c39387750a7601b413e818d02d603c206dc06b19ce094404184bd00b232342338077061a0aac14e8053003202c406d88131d1e3b4c39387750a7601b413e818d072e03c60c28cde81b712f402c8c8d08ce01dc0358ce7061a0aac14e80190162083466f80db04fa1dec733872709fe01b4004818d030a14ec7a640db80d60e3467340bb9d1a095a035ccfb01760c9c674832f19fa01dc0358cf10c5a3f4c6798657053a0ccc4f8877c80d702ec1938ce9061201dc02c8c8d19de00f423280db053a016464682a100d6339439782ef26f5036e02c8c8d19de119403b82b513b502ee02f80b1017633d47408cf3017633d474f80bb19ea01dc00c80b1000a33dc67e80db038608141078ce319be068c0c140db86220a7402c8c8d00a63dd439380b119ca4ddc0c68e911cb102ee67d8077017633c406d86110c5233f402c86851919036e05d8cf100ee0ccc02c8c8d0162339401d82b104821cbc3c793fb01b60a640e2906a81b702ec67880770666339402c8c8d056200ec120872f0f1e4fec6898cfc80f70c2c03d40bb80ee0a7402c8c8d00a60064058862d0312339467c803b056212fc05d8cfd04aa0c4414f8389038633dc7e98cf3010a1c6c1118e6c817718b405884df03f901de6758cfb017601dc67383210c5a06e203bc059191a0ab467280db19ea33ac05d80610322016464680b100ee1c9c733827f211a33a467e84df1db501de02c8c8d01e200640588ebf031a064c03b8cf681b733ac6f380bb99f602ec67382b926bd02ee6788059191a33bc2328cf1017633bc20d800519fa4f244388ce4817702ec6788059191a02c467a80f108ce036c674808b1daa05d467340db8592036c6798cf100b2323467a8467017633ec058821319ce0ae4863810f1daa19c44728cfc8427064402c8c8d1d9e1f0472782ad0ee1036e6788cf5097a0164646846701e202ec0c880b1011a3b54673817501b633a20bac19100b23234058831f1db60d3c02e82a119be33941c8817481b70c4c38940bb99e2064405d80e1069d02ee07080db01aa33ec02c8c8d01620a8415c8ce519ce00ec1098cfd211a1dec73387c30e4e4344671824119ea3b2c2678cf919e6216c81180bb19bd090623393e884270164646803b003202c400284e119ea33e40788ee308ce4fdc1c4817483230164646819119ce084c1508ce500760904678861519fa001467a846727d21c9c733930919da18543818cfc848318441208cf5222a3f4c25a424180b232341098ce500760a8412084b909ae137c6798cfd19de091e272846909423b1c20e93e90cea1c9c3d9847a84830164646821319ca00ec0c88ce7054218440588cef08d24fa43938e67261233b419181fc8447063403bc07719bd084e0c88ce70c2213ec67e861519e23f4c1098cf5096a4452109c21304370c7c1a74219a85a338a109ccfb09f633f40c88ce70c2a33c43088fd319e601646468ce919de195c27284c7007a11a425080ad0bfa193a0fec06101c600b422d41918c2233ec15c8321205e0c141a54175a75600ec72a4101831a060a02cc05919f503d69308cec80f70bbc19f407982ea075203bc555030901660808ce30482337c02a820101ea33d4078805905420af415d8ceb19ce33940c887df072243c43bb87751c9e38143b4878b02da0a141a1800d09d61cfa02cc0f519ea03c40808ce30482337c100805500ee33ac3ef805919fa01ec678862721ae3f4c010821b19e601e467c901b0baa1d949fc407b8202338c1208cdf032203d467a810119c613e4679824119be006403d854119f2)) (q (ReplayFast.packedGroup 6 0x349ed401780b23234002800719be041c671818f021633d410680e500a60a849b18ce9281a1cac39d401180b232349ea8059191a4fac0038cdf19da083402c8c8d00a6001407280111d09004e02c8c8d007a004a008c01119c9004e00280e500b2323400c80b10026019c8018218802333b402c8c8d000e337c0c98059191a00340038cdf041a0014072838f002d0026676800919ce0044677401782da395c9bb4011802200340018389000e337c106800501ca0164646801719d6042c0838cf519c611a40c7902d00d1005e008808119c200341c4800719be08340028059191a006405880172006338c0c7816d151e1d2c0ef87af00f1005e1c4800719be016464680170e86064c0b6401780b2323439382b5002500461c4800719be083400280e500b2323402988131d1e1d9473d8011000e337c106800501ca01646468053003202c467a90030216338c67583af08163384a098e968023001c66f820d00b232341c480110e3633aa008c00500b232340038cdf0712041c0b48ce3051e1e72004c00704e60e9a003c00500b23234004810719c606640318ce700b23234156806319ce00447338017071209240028009020e338c0858cf5000e14ec0728059191a339479e90e3285e02fc18d8ced19fa1c3467c85d50b81018e02c8c8d000a002400b8169051e001c0be8ce50566243a00bc009000e001402c8c8d002e339c0b486e500c5005e0588019030600140048107000e016400b80110f720014004810719c6042c67a80070a76039402c8c8d0032119c25e90212662113467e8cf30c2243cc6748313077e08140b84063816200640c180110f720014004810b19ea001c29d80cd00b232340b4861119ca00ec03190830ab633c4a17900080c7001402c8c8d001205a4308810b19ea041c003853b05423b8c00bc1b50aaa33c2008c0050012041c671810b19ea001c0728059191a006405887270022339c0b486e519ee15542a68cf11c76119c00b8ea9285a0a840364017800a00240858cf5020e338c0038cf70aa233e42ea801119ce1d940728059191a0664a1a823880231c9c02c8c8d055a0014004810719c6042c67a800701ca01646468cf70aaa33c4233819900d90026003800904e9003e3c38cfa801333dc03180090e4e399c3dc8ceb001e339c1868059191a0aac003853b000a0064058855119f213240088449021e005c086827d03460482031c0090e4e33ac0078ce7061a001c29d8059191a119c67a8cf7021e15440088cf8801301646468ceb000a039400c80b10012060c0c693fe801333ac0078ce7000e14ec1c48277061a016464682ab000a1324031820519c6400c9e98241045e00247a6877a80c700140728059191a014c0d0810f19ea119c039400f99d6001c29d800501ca01646468053003202c40078183074233b418782b500c633c4035872727fe4ff40cc8cf919c613240e1900327a601ce7698003048101ae675800f1c1602c400c8183074233b4187838919ee3ad467c81c30811018e0588019001e060c1cf80070dd20014067855b1e9e047a007c007000a03340be800f19e2156c2b18e3b27e60a7a007c18d19d600140728059191a003c39393fe801f1ee4003817d031a33ac29d800f19f2018c188830b19fa508c674406380b2323467582b51d3a001406680b100c633b400886111b8a0a7c0918ce4802313243dc800501ca01646468053089a113c23380112006074c409406389921ee400280e500b2323402982111026070405a400f800e14ec00280cd00b200642ac85611dfa38ec80193d3053e12f4308844c800f00140728059191a0064058818b030a06340078ceb000e339c1d08ced061e0ad49ff87270e5e382c3c7833d19ca0bb41878389000a03341778ce904a60b8c1e48402800f003c0038cf1003202c4002805900c6043c05b810c80c7003c675830d00b2323415580190162062c0c28389000a0a0c73387271cbd003e0038cf1003202c40c58185281606341c4800501ca0164646810b19ea119c0078ced0742339c156806d0e4e399c73793ed1edd003e00280190162062c0c2818d0712039402c8c8d001e339c18c8126801f00140838ce30406001c6788059191a042c67a8467003202c40c58185031a0e24072805300c633cc95285910e4e1cac67e8e0b1d32144a003c0190162062c0c2940b031a001402c8c8d19ee05d4003810d09ee5022003c019016206140c6818b000a039406780c900b2323408590f719d6378c6a38edd061e17d437380f519cd001600c80b101b633c4007800509ba33e4102820f19c6337c08080b6800b036c6788059191a01ac673800f000a337c1068ced016201847fc8ce900e61c9c7338f4a800b04040028cf502de036c678806100ee01ac673830d00b2323415580190162062c1c480730e4e399c723827d050633a4003861101164d640718cf319de0cac1238cfc80e7001467a8059191a01dc0358ce7055601ca080c00f01b633c40808cdf041e50e2080c0db04e9003e0028cf502de036c678806100ee01ac673830d00b23234155829d016204046748cef007a11a40098ecd0e4e02140078e6719e609f426b8ff9071a33b2080c00519ea05bc03b806b19ce0c3402c8c8d05560a7402980831d1e1cac039ccef002700f423493e8800b001406d8cf109a2018402c8c8d00ee) (q (ReplayFast.packedGroup 6 0x2ca189c6391e210c36176855c8617042c985430987e2224a178c2b726c10bbe0ce8e0e85d317cc9c642d18ae21eda167c6e520650b3636686b8856b1bb417842b38b52491a013c6ed004d0ac636792b6855b0fdc7ca42ab90fe238a154c5a71efd0a9e2cf8a14854b0d9c91542a3884614da14ec6690cde137c88541ef94ee2e5207dc0fb03dd061e7998f79030d065635e819480f7332c03d8d9485371aec361810084af178c12b42978b4e10e49cb428d829e01b2142c6c9109e3e3440c86a720b50a0e0c4880d101e205c42c916320b509fe2d292971f1909f640b86c90b4e416c356882e84f71764601858684ef169c47642758666139435042698f96370212fc5e300ce45d405b42578426385212acf8d0dd61ab4834425385260972128c5a5213909263668fa2848f459c1f342418dc649341b2840d22d108fe2d181bd17d908e620783e8845f37ec257421188c60842111c5ab23d102c636680b0844304c481c421987f2213a10ac6cb0bc637f482d4213a2ea1802108c5e30c3101ee03d8da8841b04d498f420b94e6081e56183b71761080624581ff8cde19b436087010b2507f62e685970b26087435e870e83e71a247b341d3839e4a620e2c6cb0d9a2f0a08bc56b022e44320e1c2e104b907062f180b6837f171c8e841b98b8e417a0d0c5c7033314747d541938b4a10d42934113807a1b047d9400b8226002a0c8c2cb1f0d063e2a892c283172eec5e3843317e506262d3921e830b15449b641838b3a16cc6df41758a2e122c86f853682e31bb4892416f92b20fc44bb416d8d9a3f220b4ccc9093e331a021ccff1a7100de01b8041008632d209fc151027e11d2099c13302d204c409a891682d3250c0978a8c82cf1bc498a412784420cb420b412383ee013c0fa412185962a9208fc84f0d5a1802088c44323c238d2087cf9f0c19043602791b68157013c05541019e9e117207ac353070903c61fb8f8c81cb10cc2f2904f20b5036e4b182ad054a32da064c03305c60ba419590ce81870b6c18240c189e21a6a05fc5150a3203e205cc6c3070902de21c8600816b1aa435285ad1f4502ce2fa84550c79020e2ac8082816316b40988fa28153133c256849681071af436283aa80f7332c2348cce80f317cc2f6864a80ef16842398f89271101ce6528cb280db15c47da406b8cea1a6a034c57b0a69019e28584390b5614a2031c2db0cdd01660ab8e2e807b122c337402382ae0e1200cc9bb0b5a16a460f40179b8e14da00acc4114ae307a009c4af096a004607f80a8801f028c25a400d8dde1b3469d40098d861aec1d44007810e028c9714005890a3d9a001c00719be004c9c2800f19ce00340038cdf00b232340048ce3031e000c00280e5019a0064672803b1dda019c674872704a61d0c00881111001004e02c8009000600140098ceb021a0c440784013801e339c001800719be00140098ce91dda3392009c01319da003c673800d000e337c02c8c8d0012338c0c7800501ca00641298011241e3382009c005021633d4006800719be0164646800919c6063c00180c3017e039418e93eb19fa019c3938015214d004680a8cd70ebd003e004800300320c641898ced19d2003c67081fb2029003e0038cdf072200140068059191a0024671818f01ca483a006c0591e5900260028059191a041c67593d5000600140838ceb061e33b41858ce9062233f41868ce7017e001c66f8059191a0024678800d0e4e3d1ca12400d800a400c02c8c8d020e33ac0048cf108ce001c66f80e5047d0026001830f19da0c2c674831119fa0c3467380bf000e337c00280e5019e016464686391b9e0e741d19205032614ec9ff94250e4d000e0038cdf000a039402c8c8d000603040118009001a400a004c00300b2005c002810d001233cc67190c519e2001c66f8c8d0022339c00787270e86399c6fd8fd30a761844a0c88528013001c66f8059098e1314004400f801e004c677401199ca001c66f8059191a063c00b8ceb001e001407280cd01624ddc393872f1d3a1e3c01e8ce921ea0044676403d801e000c8628cf127e63712011c01713e233aa00bc0030182001c66f800501ca0164646810b19ea0036006941c801f000c8628cf10712005c6738023098212ec0074023800e337c0028059191a33d4801810b19c6213467540178712431467880c1000e337c00280e500b23234672800d19ea400c0858ce319d6063c9bb87270e8605cc29d894519f500368628cf1097e130467c8cfd0c720622004ccfd004633e2001c059191a503c0038cdf00b232340c9800719be00340dc800d007a1cbc3c7800719be083c67c820719c200240318ce70006005c6758005200633940348ce904a602ca034c00501ca01ec34c937c8023093c738400d8012000c00880048007001c66f800501ca033402c8c8d0162020c04080b9000600346748ce100ce0f8439387431d9205b2031c00719be4f24672824d00c61c9c733839104f9018e6728059191a00ec9e4800719be0014072819300cd00f6002800719be0804671900301ca01642ba8c8c802f001c66f8005020e338c100801181ca01646468053042900260038cdf000a039402c8c8d19da0044675810719c6063c0048ce7072e049a004c00719be01646468005002233ac0838ce3031e002467680e519ca00ec00b886900ce) (ReplayFast.packedGroup 6 0x3de05d854080f301e40f980bb01ee08245da8bbd16222ecc51b8bb90da6167c1f88f8c841301e407b81f30176082458a8bd1177e2f4c51d83b50b560fc42a0420983e616846eb81c50176192c104825916262f1451c83f110a2206c87f8fe113e609ac1608a79271e4b1a12cc4390652375c6bd86fd0e0213f49bf85011b4a3674070831f0bf2116c6c48d970d324daa104c0bb163228f45ef8bdb07e248fa07bcb4703e6192c05d80f7162a2f445df8bd3076a16ac6c78d550796150207bc1f30c9607145a880bb1692168417684391b1e35546cc832904121c0427e86691b4a36742f0849f016e346440d82fd10a236241e580f680f3096416481c507f601e405d8bb51622168c0de83f31fad01e62d781c501761c1438186691ece01e42c88b1517a22efc5e983f30aa5164627e8329063a16445898bc7178206f42788d5a8b2316bc05d843916322f6c1f9923e8aa70ed48af43299b4636642c18d5484b30ca42c382e3265609642a9458785b20fec16487030cd23d9c36185f90b0e16044bd458790e6463c0e280bb0b0e21943cf8f0d15f5161e05d8a81247e29fa2c0c08b0943086c1c2447785b6486403140af815e013c29b4341a592074e07e834c80b3017402c8517039e05542508fb303a505660958e2e81771bb45aa91710b0e02ec0ac431d979211dc5ef41598baa0d0418e81590b02184c260c14b0af90c762c385d70177171c0ac85730b0e1bb430986110be61a246538c8909fa31f464184c10b2231ec18e8f670d0e37ec41a80bb18fd175e2eb858182b2161c2c085d58dbe1a242c8870e8b03192c3098c8b0ae615f437081a120ba417c27e81a3190a31b42ea92ee868316042c391ad02b217ec2b9861320824e7c17083408c27192c64345fba35a147446d853d06820dac8cf434180ba0d0499b80348baf38bc2c041598b0e145c0ac85368b8314f436341ff8dd62d620acc15903fe11ec2c3453d80ba18d20acc1ff0b0e145c2c086e10b8e43b47cc81d102b2013c2eb85c101864e7c2f982df0a79175e2e386e120ba3b0489590f32495056602e90ed03a2171c8d68f990dc24034685851702b20d7c6ee907d20ba00d47609029249507fe2c385170b82175c2cc805d0b0e342c2e083af0b02145c2eb85fb0d8e0f8c0ff45fb8b0e175c37e8f988baf01742c38d0b029a1604248832724ea0b842c883e48b831bb45aa45bf8ae23f1a2dec689265916462c0840d15622d641db858f9c0629822c6c4391691161e3778b4c8b031bc457d457fa5ca07ea2bac6ef1bbd086e02e81512489041e083821a8ad71bac8028f128ad3042c76a416982d2324a2b3c5e71dcd158e35286af2071158628582488a2305542888f968abf16cc1f9823e8abb1434058455b88ca359a2acc4350bc6084c8a140618afe124a02fc6ef260501762ac889d231a4c7402e805f032a0e9c46f93291172236403088cd118a0b447de88bf0b621c342d28e3d23321b4c46945599e7222a446f8e0311621bc436b83bd10f6472c6a98883117e0fcc2d68f8c8aaf329c3608faa8943073c2ab8faf0942430a2abc6c50682153617083ea8a870b6c7d783e90d861c0c7c845418d96457a29fc5171b9114f636383e326fd149e2d48f8c8a4b172c870451389f233649908daa8a231b1429a45018cd219bc195937e89ff0ca419744fb88664cea27cccaf199a334227bd02f220513a633b84e90d3507d60d681f489cf022489c44df94c2276c1e08b58810b01fc0428d0889bb163426c92b4899711cc8fd44c98d961b3461041d9956e2e241dd89e08253076409444c78a1e2dba20dc3f308350d0629284c681ef03dc34c8340898f148c01a44c587e62aa477789d289872af45d383bb13cd12f64a989690776263a021ccff008634042518d4089770eec56144b981c202f2256c06309b63e42250c49124e9126653183f712f9125e21991b888ff24e41e18a7288fb371415f447b8af63f5223cc5fb05b219aa1efc21d07be350a1d7c5f90bf60c9a1b7c3af268605f42fc907d0cd60f741b744619c3228447d543cf9c6a3e0455241259b4a360432b8d9880af0f3c6f9405580aa015c69a405b80b601349cc40d79a86049406b83172459117e3628f96889f1afc361863e889b029c8c9444b8bc6416a224c2d90bf64baa223c50f0b663a2a222c6511e5d07ae11881ea88471bbc3788a5c883f1b2c0b3441d8d964aaa20dc50d0de23e8a205c4f10d41102623781f2880f04940ec821d1f61101690a80350bf6419a201c37b143110064978a6887a300c40108160879f419485643bf8f4a4dc21d7cde9256a15aa073c0e7195504be1d78967026204bc54843af928e243409a891a874b0edc55841e79a0a2034366843109da05b42ef81e720990e8e2d289608743470c2d691d2873f256c48383c3131d0e6628e85c721da1b847ad8568872f4d1c5b543938fde0dfa1c8d05d071b15447ad8fd886972e9c1a1d21314d90cbe35f86c507d9076e36186bf0d8a40a488f8d750c7d049609281da865b01842b8845924a21374197801f0d7e0cb4387433f9bc612ba19ec6d50a1e16cc2a187f5227d01de2d984ed00ed0cbe030857108b2035419386c50a6d0cb606f80e101aa49d490a8416864f04f40a68034863316948f94317890e487218ac6d3278d0ab62d682ac824f0e8409340b38dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b2292c67116b1141e36f86890e1d128e2e780e2893b3f1c29a851b087d05a60b48c97093a128c64a443f8afe07e202cc0790c7601642928661004a198c714814916b22d2c5a78b4d0daa16742d986eb0a0e215c11487f90f09016631d852500f219840128149206e38a405d8b4f16b22d2c5a386d50b4e20f47c6843f21ba2d3402c8a608a8716cc2ee452580f218ec3308e2902922d3c5ac8b4b0daa1bac42b87f90a4a029c7df81f925422d32292cb470a4a169c41e843f169914960e78cc50a4a150c88946638916331213ac275193518ee31d807916a2198434080790a2e38a43314681829214da338cab1076e2982332c59d087d198e8c78b59017616145a78b4d10ae167498245858dd61b545a543258b0a39243874323869a0c8c192870e8cc318ec9344659a4423b02327c2c51e3a0b02320c301060a03f41a7463b9f0601e2104c20915f518e695c935c817f1b0405f4637850e00d231ac2c1282a0b12273c21d2511017602e84e6875f01741d7440580ba1012193c05d064d0a7602e829c821f0174087447580ba11d2319c05d1bb9001e02e80068c630174740406580ba019200bc05d002d18ae02e92808c5301747cf462580ba29f22e4c05d0b91188e02e92e28c4301748bd461f80ba42c230bc05d2515185602e91ce8c27017491645fb80ba48522ebc05d24e9163e02e90588b03017480844a980ba402224fc05d2025095e02e8f7281c70174071403580ba00d20e2c05d1b8d01e603c8b48827f4b0c1d5407980f2071405d813f093e2d445ac82571f1a1aa470184a88aa73ce4558425780f204fc4bd83f70b1d05660528304827f04fc03c900d02b2167c2d28bce82b304fc03c900d038a02ec2a98b5116b22d34286815914c2095c86e858116aa0ddc1bc8d4d22ea34522c0c2db24960e920acc079201a1b842c0835f02b21b4c36b8b5315621a242f9840d2256020e041919e82b340345a6850d02b117561b2840d1f611606012835f23aa41f422644038a7a3e4209fcb4b16b2142c0e28079027e2d4424f86d502b2175209fcb4b0aa604fc03c859f0b4a2f3c0e792a70b02009405381f7094e451a09fc55300f22d440e28b590a161b542eb84030dd629845a7813f21b9175e36a850b02b3056481c45d592f629841fb84028b230fcc4bd43918dc20e441cc45818916498c70c449f8b5a16944c843cb8bc61b6471c407980f22d620ffc05d014e3f8c64d91d51cfe07e209fc0a71f3501e65a880790b022bec0e2813f0b8e07fc5a485c70796100e05d8f8d0d521b5c36a8fa3158e04ac2018e2d14f507fe37b820907e62d245a78b4b12f6142c36a80a71f361baa09fcb49038a01e457d8b510b0204fc0ff83cb093d161e24581f2893f02ec4278f8d0fd21aa42958f39093d07fe0ff83cb8b4a2d3a0ffc0bb109e3e343f486a90dae14ac1e5840314a504fe02e8d5f0dee08248c783f3169e25ec2c381ff1c6a1b5c36a8b5315622d2c716851d027e30aa2c3c0a71f3614242c98c9b090644c2265c6f70872132c21345819692154e5a88b4716b213745a74541a73e46a226ec5ab08720a5c265c6a70d5235643004427844644ba1e6c09d259d0ca62f992fe859b1fac40d8d4c84af100c7d1407996922d345ac807915f60ca40e282cd16a2167c28680bb16aa1794435884f0fda095c558842714c2100c68a43b58e46456434e4329876a0ca21e5d03f1f450b365a6859f0a1a071403c8b5115f602ec16686e3076a1be43d383cb09962f942f981f30d1219ac23782c90aea16c438783fb079a0f52265c1c5084e167c05d850d09533e8c24fc40314c1109e05d835d0b3e14345758fa287972bec16683b507962d621e9cc9b23aa3f3c085919a879b0d5c79c8a808797167c05d8e0c876b3ce48c742cd8b3e143405d82cd065220bc42b83b516b21b5c37543b581761be43d38acd159e1b7c2f981f30d1219ac23782c90aea16c438783fb1f1a1aac1ea43298b3e14341f9820916b22ac44bd86d7014e07fc7cd8b4e859b143405d85e315620d6436d884b10ae07fa12cc3f12589095e1ac86d7106503de2f284730a1a10e42d084cb00ce0b343f583d3230501e65a38b49169a01e45a8850d0b5647745aa4079968e2d2403c80f716a22d340db81f308de47ea07bcb4716922d4421c8b530c8a20749548b4c80f301e407b86890316194c0f986c10d7a4ad46f484dd01c2037c8b9870f051e105a0c5d3911bd207ca07bcb47169216ac32580f716a210e46aa818b079a0f2c6c08d8f07e601e4362918f041225ec2c382d9084e16020c5c0bb0a822d4a07bcb1916262c7c58d86d3052e2c5a03ccb4700f237a407b85f30d1245cc9c88653051e4e7c12b8bcf17a22efc5ea818b1591095e5a485a10be61a248b993910ca60ae42378dd716a210e412b91ab0951095e3ec87e9217d062e36b829681ef01e407b8bd1177e2f545e986d3052e2f3a07bcb4904ae192c0e280bb0a1a03dc58e8be717c62f740c586d30bc635546c083d31ca503de12b85a10c9611bc0e280bb16a210e46aa8d8104b20f3482380f717ad096621c8b1b0c8a4aa440e42578cce2d242d081c50176143412c8be717c62f740c582570bc61b4c5e68e5306a6467a12cc64b16a210e427e8d9d09e22d3a104c3f1144101e603c81f30cda2d1c5a6864b16a22d2421c87010651) (ReplayFast.packedGroup 6 0x2cca1c6c03f00b215ec1c6874b10b614445cd85a516ed14463a5885b0a2218e439b85a515691cde572938b15b918e656f85a515dd144636b86eb10ae205c3e6906310c10e363a5885b0a223f544c2403f9c0600fc1468059030e0d7e8e583a0830f061c15ac6f10d4a1bb438486eb22962c9a0c3cf8d0d521b5c55e80b19582480455a403f9c0600fc36f80590afa02c481d8186824f049c0c3c3810f62034622a87b281631b241d0874b109e3e3440c86d701622ad48318ac0807f145401f8fc506be226491485f50f8100fe02c803f1f06145436f874b01a22b0436b8f8d135a43b41cc85c7071a08742b786271ef103463a580d11a162614093cf8d0dae22b2068c74b0a2a049c43386c306c621bc3f080d110e21e92068c4550dbe1b5c375885710564b8423790270ce6191c068872f0b8e2612093c5150dbe1b244178f8d107e1aa436b8abd050a0ad433988670d860d8c559886f08aa4b8418b864708de034439785b10aea2ae2068c127030d00fe01f889102aa18e43d886df08aa02cc380872e807f016412187370112021c06380d5007e0344282896509e624c41de88ae8e6f1d2c28a86df10da1cdc4d690ed0732171c1c6821d0ade3de422a886f0c5d1cde28a88670d860d843f087370dae1e944378871862e2612437c3610e3614da39bc5e50a2a1bac42b882b0a6e1c6c22a80b30e6e4b823f0c7750fc121b6364882f1f1a20fc36b8abd1582219c1b082b50ce602cc434c71b070d0ad634d82b509e6285a433c515113248a41c285f50e35218e1de893690c30ef449544a98822103c25444c7898e2db2110c6f10d4a1abc3768979164e0884492485b8d9220bc429c85724e61baa098c6c9109e206441788570dd61a9c35486d701622ad405b8fa3123e04c44b540b18dae1aa456f8921016225ca426c8810b5222ba3bbc77712a20fe44e1484593920fd44e2483da46e29ba41bd1c714c920d6012830c85af0a2416b4805900a2c1a419d18914e5201e58383ef14d920161f9898680bb07e48de805c897712ec4f648018c260e0216bc2d704b91fee2d18bea8fdf1fbc4d185ab13311fbe2d685af17e11f8e09a8fde8fc32bbc2d489728fbf1f7c4d285a918391f7e2d285ad13711f5653783f713111f4e29f83ea8fa31c2c4c347cf8f5227323e6cb970b4a2dca3e5c6a90dae1b4c5708ad923ea2bca3cec6d30f391f0e2868d268f371e6c55f47c18e3638ba1efcabf076e29ba10ec3df043a058c1c147bf87e22c123ddc3bd0f731ee456a85ab15b91ee62d385a515a11ede8df85a525dd07260e4851d234648f23d9c6c506c644323d8c381070e054430944a18c2612823d7caa907e2283a186d0eb061a282a3d2c7a50b5216bc56a47ad8f5a0ef448385ad12551eb64b485ad15691eae1de89688f530eec4e946058d6618123d2c96b0b4e25c237ec99f0dfa30623bcc77912aa27ea3cec6d50dae2b9a3cdc3bd12691e3e0db81ec8f1728cc1fa8a728f0f2b0c1de89388f070c9c03647818b5e168c569477f8e360e0a3bec6f10dda2d02398c5ad0e611dee35785288ef316b42d2895687270fdc1c9477787e60fc44a74775877a24ca3b5d2ad14d91d9e77f82c68eb30edc536475788ea18fa3aac4550c251d4e53585a714c51d461a38071058d1d3e20a93e4853340bc14c474d8c4207ea1d1c3a312ba16a4545474b8de21bb458547438b8e4172290c5210e851ce639c8c010b56306a16ec2dd183a169c5f942dd8b4a0b723a4c5b126e51d1e2f785f10e350a6614c832106011d168c08a648e871ba497d40578bde015a3a0c0cf01be091239fc935078629ba39dca2d07e22c1a39cc5a50b4e2fba39bc67320dd1cc61fb913c82df05bc1f983f914391c2637887088e5f14542b741c98a3a0722396c51721bd089e0e286c683030604113472b8a2e1b1a0d1c1a307591ca60bc83a68e4f104c071471b82ae1c6a09fc365027e0f9a38fc621028a06ba02fd36f00be26721d1c5ad07451a0e37886828e37050c01a471586d24be2389c40d211d1a5634a869301c51c2e1fb8a6c8e131bb459d43938a1604d41c9852a8dfb267c2d689b28d732ac41dd89da8d2f25ec1fb8a608d1b437453046878a3e18ca342c3f926091a0e1f893048b2312443344585814e07da18ac68b0d1a038a0dfc68b210a135c7b340f18d96221203cc81510424ac202cc05900f225ec2d48b4e80f32d445ac86cb00b225ec07880bb00f229841fb83b7105e2ac442b8365081a1a0c7d8858480f303c403c8e2516b21a0c078c68516a21b2c57d805912f61644078807901762d645a785a9083e21ac432882310ae1ffc3cf868714c20edc55883c113b60c545a681bf0b090c560de932526462d2c1fd82d1239a1104139828f062a2d4a343c6cb017616a443587ff029e3f1c5a69325051a2d2a342d269124e01644bd88bb0b2203c403c80bb16b2090c5a782310b523e346b583bd0daa192c5588e2d16960d740ab81430aa7145431940f180b201e42a9897b01762d6434185711c4a2d2c5a78a610daa16a407846839c064392338c6df08ea1b1a2a9c0590b2201e405d85530ae225ec5ac8b4b169e1b542934661829e38b22a9d26916b2249c1de85528c774afc5ac457f8d1215fa2eec2cb1ef90e462e383908b9f0d141a380e28b23164457d457fa19e11649c84535819a)) (q (ReplayFast.packedGroup 6 0x260a263c0b90c190bfe7d284c684470edc3ac91bf271629820a3c1470dae088c3f0909f0dd6215c40b86790fce0e8437682ff1f191f8611187c19aa60ef2315c13b0c5519e65a58b8120c62db217fc3871c0604ac7ef90e88447051c36b83bb076e4bbc292895b14ce1bac42e882704461f043ac42238d921bac42b82231416217c408885d0e4616a444d889f041613cc71e84e9076a1a842ef85bb0cf239e2111c6ed276d051e36b83bd106a1f8437588570fce088c0a382fe84471b5c3f086eb10ba209c1db83bd0446472c3e047e1877a472c97742ff8dda1b5c3bf8387237d088e36b88350dd6215c41583bd0446225443d886723961eca111c6d7106a1bac42b82ff04462e0217fc3bd106a22a437b86d70dd6215c3f38855076e1bb43649111025621ec17f87e09153472c8df47bf8f7e28aa44eca1316c522563f381478256051c1db8a652222299a111cb5d04462db241ac3bd029220d41c392ee906b1b5c41a86eb10ae0ef40a486ed1f821b247c192af14ed224e3dd8382906b1b5c375885d104e0edc41a8f830f8345f429292950f8120d636b86eb10ae20ac40b83bd029221ec2f28f83106a02c429290db072d21ee1c38758877b21ec48e887b077a0f144e7487b877a21ea442c4550afa4432083cfcf020e47b2441d12d06092206941860d02a60504314487b87764b6a43bd1fd1a3e099450547e194ce298c0338a64877b0ef43f08ac084eb09d47e74863957e2b0c71a8675079e21741648723207a0c023f0c7e1077a218c48a803f0dda2aec4b485c9157e16a491f4863922a427c48a803f077a2b0c55f8abd0cea38d41da885c8fc3245401f86ed077a1f8443180250f5e21c2431c7e1077a245401f909f15862afc36983cf10c60b248f6487195762ad455f85a5247d218e55d8ab5157a0a5c55943bd90c60ef484f891490c328945bc8b7502422bfa3bac4f300d51cde48883c314150ef63ba86d70dd6215c1de881720c6016234cca2307e22bf2293d0ef1fa621d21dec861122a1cdc37686d7077a3e0c3d586990a4e24c2437c67501811cde01f8381070e0d840ab864b0c9e371414f83450e6d21b62798bfe8947174425148678bca02c242dc321053d214e33a83b49087026c07147e19f0624523e6c301060e37149a547ab8f56241a3e0ca6714de0d7c53947478c1a357c3a3928280474124315860d0d86008a108c675042201aa3ddc6c510dd1ece41a91c880af17ac02b408581020212264c6c9099113fe1ee84fe84f7167413d47ad8b4a3e6a11fc6f1047d066e376819a823f1b2c08f41838dde060a351c0531cd902d635180b48eff16947c6471d8dda1c723bec5a120e11dc6369861c8edb1b3c8ef465f87be2eb2315d02b021d189693f862a8acf49fc312435f8db2159a189c3f5141d02c68f6865f23a900fe058803f252a472c7018d53044a43a4402805905e31bdc104d38b0d524802058cf39007e02c41af80250f5e1b5c01f80b106be00941788f830aa608249c583128aa728941f88afe81633ce494a826f0aa60d7c79c803f252a1bdc02c876d10ae1bac35486d701611db637b881720aa2ddc86d83d316b5154e7c1835f9c0600fc1af8f390aa51a6648383f9122117264b483f9141d0bfe2f282fe8aa70ef4250caa907e625a21afc90707e6248a197cb9b16ee44445c24313a52a1cea17fc50b26322fea178ca3107e22c2a15ac97d07f2288a137c7751579093e57e83f312f9089658583f31315061e9c58058824f436c02c403f807e472c79c8d531c060e8494a818700b100fe701803e8093027c9ce403f807e049c024815883b71b94361835f0c2505661c3838106c205640ad80a502630c1c098830482b347b47e78131868a0baa024c03f024e40ac79c80490d92412409885151f06407c0ab84750aa621bc18b8455166626140ac83330572466433988430f0d0566180911f049d04c62bd8de10a65049e94a8f39070e0e0435f836103b605642be87b308aa1d2c1128127026105660ed92951e7201640ac82b510b505660ed8f3902b1076e01f838702ae3e0c1c0804903b6093c1a3834501560cbc182424f87020afc77f8e6905fe033419741dba23e0ae4180416b9b36361c34c8da082b31ee41de89310b4a24aa059c34505810126059803f009240ac1c3838103b605648f6802102b505660ed81590c25012601f8f39252a016405982ed06e20a84308838707021d2c35f81db02d615f43d991a9009108963d6815109421724474416b8af24d246cf8d4510b61eec0b58435086624f2024cd9f1ae636146d98049049e09bc3b68e9d1cce08943b88db9062635fa059c03f252a016481583870702055c36281db0c26193c18082f10a6615ec22a80b301da144a3b3ceff060d117e36f845e8e6f1d9c17f403fa52a00fa0b5c9410b562b5c5fb816b127d18e621a8ad08a23028c02843a98bee1dfa01fc5110c7200fc1d48e330cc21f7a1d4c03f0c7214448e2877d06ba1b9c14783a907f60bd436488650f3e3e3435586d514862cac9628c368a2318e401f85110e6e472c4c647378b522e72288c03f1c061df428846399e7200fc3c3445f88ea089a034c15508be01a2288cf8d0dae2b0a1c6c5f518290d7e22a8646807f3ce4701838d007e01641af851110a50d7e1af814f1f823e0c4c245118d92061c417814f1f82) (ReplayFast.packedGroup 6 0x6148704187830e3e3212ac6a504a924be8cd84b4925b006412187a5106924ae1cd8630924f042c25b49258c96216a066c85b0c9e033432c492187e22c3a431c1cf0a4612442cc46198bc618647ee86028c7b1b1443145f58bea248499f863c924313f47c1864900b24cfc32391cb057615f403d48f591ea40ea48fc6bf0a01247604684210f61246e3d880c98bf203242ae4565809606b40fd4463983e30a42788bf4821b0c1c7b0810d0aca118a3f5c7eb0fda206c42f86eb0d4e1802443c91b123a308223ecf6108f91fee33c8317100223c42d688868cf31fec60b85a3134d061e0c3867890b70b1c42d82c4865719bc1958668923b10c421a8c06923710cc21a8bf491ab36f446a4917919a1402488cd0b110a21a2487c231173d2436265824e81a31afc068407380e624ea483c64b0c9d0336066829e91ff196477f8103060d23b636591a0910b00c444248eba3fe0922396c4910e5923a637786f116692396361855d0c25226637786f11661221624892168abb122433743f9937e252c6128c4707f215720f5c9c11852312c5a2894d03d6315232cce69009a0e1a316c0310dca22120f2d04103c91596163862d057d0ea622a83a888cb11942b743a987521eec44c44679b7a303c2768c5488cb067c2b2446388ce118c23284691b21119e6c68cbf08ce362a0f2c5f30d0d000e47f8c8f08ca0794001865903c6348a343cf7b0d0e00d232ccd2908ca34aa08bc5f31131015e36086c30d7617bc02b83850cb2045a46fc4af1fa6144a46ccd9f1b6a11a466d48d597ce2ef42788bd888c733042318cc291a737ec8078fac915b327c4568ca31941233604684891001135628280d509aa433c40048c59b7a303c614917918a918e631c8ad686570cac17148bf8cd619b4046853c917332e46bc84691af910ae807842a912b1e747c6465782b60e1a092c657024a119444a48af89a202f2424c5e70cea212222cc45900f522b623484651a7d195e66a8cbd0cae337244acdb11b4e195c6c1486f8f760e02433cea1070d218e361842a87531b0c2fa83a8909b27e42398a0283370b2c0cd48358032269c4a38c1f165208c41f98c6922b91fee2d6859f13611f2e2768c0e8f832a0c35047b78d964462281c1090a051ebe2d686f107e609223d2c6cd10a2206c21a87838c021acc81a45db89e6176a3c0c6290bf6419a3acc1531f81017e37b805f0ff6264a33cc97f0b462dba31fc9570b4628022e4c365062e17ea1f6cfcf23da0c7c1f645258da61b545c1412790ea43b424381cd006902d605a8f8c807f00fc0938ac086270c4c52844c78f0225ac2d0896e8607357c178d2830c1a04f40a68628824f049c01f830305e20ef62d28aba86070c0c093803f077a053c96b8759109a224a181c127007e0ef43db92ef0b5216744b48a77051305247e04127877a049c144803f098e1bb47c686d321522afa178c03f15690a2601f812705120bc455a86ed1f1a1aa41c3812b04910bc655a8abd05e22ac2144c7c1024f049c8be92ef007e4a541058ab107be09fe4578e34824f049c36483b1237e09fc88c852484ff049c8df83b105e21492093c127007e1bb41de827f1e860a2441c8ab6851317243d9814923aa326c96b8fc124c909fe01f86ed077a09fc1448f8c84ff049c01f83bd04fe215c37582898daa3d0c55b427f90562af43d985e501620c0a093c03f024e1ee43d28f8325de169c9a34127807e2aec1448127007e2acc55a8acb0dda09fc55a4127807e0ef409384c7a396380c2504127824e00fc55d917d268e4a5433c83df23622102144c127007e0ef42638d530dda4bbc9a386c9109e2164428872322fa3e3471a86d107be17ac324820b018219cc8b5863f115a49cc22a82890f0519e68be9295041621bc1ef44c7824e00fc2e484c7004645f494a88628b931724011830394a20fdc4b44127807e0ef409387b90f4a05247e092671a9d09de3e58f8c824f00fc1de8277060619e437686c910a2206c5598127157919e633c8e25094119e655d8ab3157a137455a4303807e0c0c1de44c7804a1eba181cab306062af213bc03f077a2acc55e8a51060625a41fb827708390c0e55d84dd156a38a4939906104ef10cc558411f90ae216440b811e844b1d2c7c640d38116021c06380d3060500fe01f8277098e1b5c1de8b9b044a19e43a58d530efe2dda33cce0304ed089670182248c571804359852e898f0ef48e58277807e4092111c4f1018209dc88486a1269e0c441028e60828f142c3d6403f828e1bb41de8223051a00fc263862b02de1b5c45c462b9c06088a263c835044500fe1de8223007e0ed6263814b0c55061e2d68678807f0ef40a3822323960a3437686d7074200fc4338f8c807f0ef40a38223051a472c1d0803f0dae061a01fc6ed0d922dcc5bc83bb112a277c428803f23160ed245cc3a11f19088e11186d725de45f410592950a4a1bac1ef88af89e62174391806a915308f466b4223828e0ef411186d711521f447a188ae8447051c36b83bd1c52088a454cf43115122c653483f7130522be894938b0d2d22a637686d725de1dfc8df44c5897a380c262458d8866163244ace0321d121ee7c6887b16b6169c5b84891a26a29aa43dc6c9105e1dfc2d58b6090cf380c4024835a3960ef23f0cd0b11d51d66448814f25ae1eec7ed46798b3e))) (q (q (ReplayFast.packedGroup 6 0x79e2d28b9e80bb009c0bd81e711ea472c024805c830f3e0c01341158dc61d3a066d07b0969009e0bd803b004e0e1c095902b022a061c1da80cc830f04541c08361070e3ce484f8186819b406440084c9062e015602a8b0e804f03341c3814b02f60f2c146803b00321b8484f83810d8a1b0c48b802680ab006402a898e883323cc2b088f087f310d402c43cb870e0f2c066814b02f6354c01d87fa879703341c3812b1aa60f2c01d83f9082f1bc458743f9899205bc42787e917122e7c8888b7a879703340bd8387029604ec6af810e8303038c251841503010c7602c857d1259033679c80cc83374aec42740cd819a0c7401d819b02de0164325857d190e0e645d3892d03d5033618e86e103361454325838702ae193c71d80cc870b178c5d6431d8076066c121890f063902e605c8380833705bc0bd803b0e8e0e1431d9171010a090c2be8019073228d40f58baf07f220d42f386750d9a066c587438580762ec431d8a3502f61d1c01d8019048615e40b79171010a3f2c1c2812b106a0d7604286cd10ca20842b08c35165a048461c431d8c9615ec6b542bba416009a14bc51300b1087602c84fd0afa231210dc4ef10d9078e6098c2508862f220edc887063905ee08a909f0076016432584fd110e2ec46de8d9c822b0e1c1c08d5302ae427c05c410d967e2cb45918b3d04be2ca2033cc35184a019c60540eb86b20f2a06bc0590ae613f446240b986ba0d8432580cc815710d45f440858de21bb45a1402797622e9c0138bac80b7293c20e8a4a80ab2e5420d8b7a809f1aec37d866880830b8c38880dd01c21a442e9870e807702e479c803f205600ec3448381008201248678613014a07cc242915a808302e41c086c51e7200fc01d81f30dbe16f4815804105d24e440df818b123a46cc1a38ed50b9a141c10e8594808302e41c383811e7200fc01d81f30be61b7c34485bd2056010415c9173276a37a448e83a9073213040ed404181723ce401f803b252a40ac02c838106c60e1c34493a105aa11e40f985f30dbe16f418393a9009e184c2c8848d0842191c15d807b0e86010405580cb082e141c08685d30aa222b4904838f09422acc1428abc80833ce401f803b03e6108434485f4807702e479c803f20560bb43d5803b0092380c1c0838706c2016c8e5814b1002233447280d7083237140bd82fd010a192c42d81a7033a06ac26a80551ae635ac6bf8d5d1a4235146da824d008203ac0f18093022a1cd20bdc7ab0c9605ea02dc0b907020d8436186bf070e00ec79c803f2056086c3df885b009a016c472848905fa12d210dc0b91e721f3202ec0a71f9e47b41a282d900ba086c24491d480bb01740fd417b81723ce41608dc5060100ee79c803b07020e1c0a891cb06c21efc066403b88fa02e41c083610d860e1c3d58f39007e40ac01d86590296200424685cf0ba205ec9a081ab1249061e32b804d124900ee05c8f39007e0e1c1c086c51c061eac81586590296053c400803b0922437a01dc2970f3a00ec0c3465981723ce423e834707020d843df865910b51efe3d5864a88fb02e479c830708fa0c02246c48d0d1e19a23dcc9b7009e030a3d5cf390f3502e679c80b880bf1b247c686eb0fde265442b885900bd02e605c879ba2e200fa396c6eb10ae205c30392bd1fc22f8238dc6eb10ae1f9c40b92bd1fc230cc60480671845164645f808b0a7a164401a45538e5a1c6a1c1c6e308263a9a13bc5251f19049e46d8126815b13cc05640b99e7202e208bc86116ed02e601f8e03022e02e40f385530c720e0c13b87b90e721b5c71a878790f6215a31cc6df0d1217cc84385db0f62191c21081f283cf23d448d40b9822e00fc701816f01721a2402c878707421b2443287f7007e17cc7c686a90dae079c7b38ca708de18e43d28abc8c732b6c555896d037a162a0f3cf8d0dae18e456b897315de079c56f46399f1a1b5c35386c9109e206414286390c011e1e05c803f0d1217cc70181170d5a1bc435286eb10ae205c3a18ca7160e2bf42c686008bb7375c9cf40b99c06045c2ed8011802205bc1d087be802300fc3a1848b1c324144008801f009e02e419545db9c0605bc08b85da852f1bbc37886a511322c945908297165d176e8e0827707071bc4352826f95fe2bf42138b06822f3e0c01f8e0304de0e0c34490870d32045c86787ba870709bc70183830bb6053c96b8d5f1125176e3a1816f0d92261441788571c6a1e6a137ce0302de0e0c137828d0e8649cc9048f8c84df380c1c1805902de1b243c387ab241209bc2ed86f11f1a0a1436b8ab28bb72c0c58289230dde176a3dfcf8d0da61b5c55f47438dde1bc45814383807e380c1c1848b2522145c0aa90de8707145c685803f1c061d0c0aa87b1070617e4248891e8e8700fc70187bf0e8624460a78fc08f7f43b42e38391043a141a3a1c03f1c061d0c28b86df0be61cac1b089108e87380c28b86c90f3a1e1c3d586eb10ae1f5c90481672522437c2378b0515fa0acc50e473b8dc21d0a34cc6df0d123d9c6fd83288aa71efc39d855309ba1a62212cfd31f3241942128fe6921f24ec487898e8ab732b46b184690ab50b9606e82e51211009e5d780271469243621c9177016d0fe61fc8a4c900b17dc16b403ba1d224344024037806e344401d8c98918b23144438d9a9243248451a4185a572) (ReplayFast.packedGroup 6 0x4b72008c0230022009c033817b01a201540428ba7241600ec03440558be61a2402a8d3681b70ce451a40d1a152008a033c0230022009c01f85f30d1201543068d3680ab1a249b193a08047008c0bd8011004e015484f80d1174e2c3c5d68ac513de1b2c37885e30db60d646ed810d0342019c5ca850d16f503461c8922480ab05440118b6b131e16bc5d68b0f0de205ec5d3821516b1008e01384bb007e004402a802303421d0c03383bb094221c2033c02702961934370828d0a2a4ccc43380da8047015401f8011029648241c8874300460eec25040238d92213c40c83bb157a2acc55d8abf1fc213c40114055804e273c4f289d312a616a437883f31c9900ee013828d02390046033817b0021008e1578fcc8023019c01180550022427c0688b0f010a132400c8baf16f62e9c562803b1711034600c85f30d12329c58786f116f62e9c5b58b890a1647d202ac06700aa008e0118067802200fc36f80270be61a243359363276900ee2f2835905f5008e0138d5302390046033803f010a05ec00880270032008c84f84c901d5008e01d80851412281c4e889d913fe27f42f383590a161b346ed401180ce0344008802301ea009c261817b010a043490392251a160c5c437410d8d9603ae417882301d503d601389ee81a300fc033c10d0de2061401d80d102b200640a584c900ce2bd45718ae915ee25d428585e307e61ebc6ed812b01e9019e37880190992009c1ac80670402061c0bd82c9036e0f6c05bc7a70df1019e1ac86f1003213240a1813b025a019c1f989a9137e097c4cd406790a2213c40d87e900ce178c68180b7029d04b63788c4d11f626f462b8c3111fa316c60383f30a1613c481a88ef1bee15846ed8fcd085a10ec11582330b7204b42f483370e2d04ee3788019099230944d38463184230a42f183f31f9a0abc476410d81a205640c28019004e052c32684c9167e27645578b2d167a2ca408685e304f2142c2458201030e04ec0bd93631fca34d463983951aed06160ac83a1030a1e74013814b0dd6215c25e841f0985061e2458fb30b2e1b043808ca6830b2aa401387a882df10e48af415b8a1e340a0acc38106c203446858553252103461c0835322e2009c06888e900762e7c5878ba70d9605645748aed15ee25d428793250bc6387a0accb95131e00ec0ec86cb0a1e16cc1c28e2081a3009c0ac815b02de0eec068416f8f3a273c4f184bd07e616a40de81d90a1e16cc3f9838f077d056e068802707761f3a0acc02713ca0eec55d415789e21992068c4a115721bbc2ce889480e72adc9928aa8807700ec57486d915ed00ee36d86dd186900460a88011007e0aea008c03b02a20e041b086c3004e0324195808d09161eec00880728077054401383810d8a1afc99983630076485c23780d1004e19341a48d2513dd03463ce80270c9a0d2469280d080770544013807302de1e743a1803b1f1a0eec263415187021b0c01386510c15053e2858bf88297009c222403b807618fc2ce85a713ed050e4fe89f9140e281412f89fe81a3009c4f780270dd6215c3eb80d112a504ee7ad85990b2e17349ba40eb807e2b145d68bb10c362eba068c9dd13da279415989c480e723a45ca8ba713de28d45628bad17122c3c28786cb04ca03aa02bc6ef0de2287a02ac8e9172a2dec4c78b89161e2e7c17f86cd0abd00ee3bb88950dde1bc44ea40279c063ce401380570dca015401d851d11b6171c1c3814b027611943aa8632807701548e5803b11d20154013817b070e053c33c9295174e01a607b8b7a80ab015c02a8069073215f42e388db004e1b941d481850e5d01a62e388db004e1b943d8845503910156013805707021b1402a8069207618b43d8406980aa009c94a803b11d205ec0f5831d174d0156013805507021b0c1b09295070e00ec474805702aa016447f817b244a090c4718bb1174e21a41d486cb10d61f74970846f092e2dac02484810a0a243c2ad405580ae009c034805520761ec4039838c80ab00ec03483870256054402a4069804e015c01d8921070e23a40ab815500d248944718a3517621b0c3098151075201645d386cb25c22c3c432886b08de20843ee849716d603242ee8bae80e715f4068406980ae009c01d85150286055c91488e308bd015e79c80270dbe015c01d806900e623d43d8803300620084291815b252a05641f680d682b700ec01380730c720214490806916f605445d38b9f0b4a03da039c069004e015c01d817b00320e041c3929506c20d8c0958073203205640428419006a0c5c06b41598d121642039c5770486056c9a4804d00e503de3d2805880d3015c488847b00af015c8e5818680ab132402a40579e7201a4013803b06ba40ec3d8821d00ae248494a815901ee2e9a02bc03b00ad0876013803b26721a24867821c86bb00ec0bd805780d22dec36688e9070e04ac02b406980d2061e01d815111d248940bd8ba70d9621943fb8b0f131e2e245cf9325172905ee4c783f3161d054694a802681ef02145628b6b17122c3c5ca8baf16f61b7407b40b98bb60ba202ec4f30305015e00a886b11d61fd457189471826307c3da8c16804f380c79c80272396015c013838702a202e202bc02700ba061c8e5857d00ae183202ec187004e05ec02e835d239605621aec03b00ba061c1c38b7b025624845d88a3506ba)) (q (ReplayFast.packedGroup 6 0x295441c86eb0dde111c42e40ff828647241ca8915007e05d410f80ff10723d0c1f9441b883e296a1cac143237e00fc083841b0186050c97785a50bfa47241ca444794ee1c8c06d441b82864bbc8df85a50bfa446c1cac3f905fd07f602a93b082eb05d408340ff94ee168c4b440db891638648288d5f09ca03fc34d86730aae07f433685cb01b5030e16d80c3014a027c1ca80870bae159c48484a900aa12143364073957201cc4b443c58bc61db2141c2e10acd015e365882f2062108c1358056831306242ce85a31371062661f85a9135d039602f80e516c6017c072841b0312039402f89970506261c5c08a6d172e1c2c36a88390dd61bbc37886ed10ae217c5c68b0717461f5c3f3881106ca10343f18f8b174a2dcc51691090a2e1d24159428380be03941d841898312009c14180e500be0f1433084c2878b017c0728189004e279c1e2893288770a1c17a418980be03944c3870b0506265c364843b07623e9c2d88b9716a20624407881110b21bac352886a8877017c07283428507017c07282830837009c79c84c28507017c07289870e162dcc0c28b5081cb041c20d80e51e721262072c1071e72106c8e4911b11221374894806322661a5c37b84ed050603942d8846f08e63e64458441b8836482421d8447088a1b244be8a6316ba1b5437588571f1a28640b386ed04d62bf45b380631445111e21d84471e8624a2223c43b00be01645ad843505fd11165ad8b5d07b62d1a21dd20900be10ea21fca6b09ba299221dc25500b110b641c8a668853465c535441b9e72041a1d2c4390a5d0ad64f590db25b1093e5a98a61254628820e4c6e30d120a3c07a415794e6299c534815714d5041e0e48107004e1312083c03f0392041c8e4911b00c6132c894410789320ad4083824e802300444ad41c98392009c1cb920904aa0e9401383972412106612a8a6087e7299c1db8ab6850b09ac50c4255850a10cc12a411f8b1a047c02c86eb0d4a0a121edc4350e490f3e287823e8423084486d8a8487971bac7c688570dde1bc444c905516490efe28b888485af17dc16b43b5806214821d4c6f30ac5094e2fb8252873317e424643958bf215721c9c5190a650dbe26c836e87231bbc7a0438fa06e1d321aec01b0e3d0c763778446847f0fcc11f42d786d60b5a148c5ad07250a368d78b6a82231b54088406385b626dc3dc801d00423f0403186c3234a3eba031c063095a124a0c2c5ab08620bfa02fd0a900bd034e324828d051e495c16281032615017e0a1805f12521cfc23f86d322e20614872405f80be4a14069415997221494375885d0f920c740ac8b5f07de3e320c2c56b0cea052e91d8a7081a745c40a186c901a61d14494873f0b561b4c37588570fce439421881850a620de45388a730cea15aa069d17100be1e6c0a5860d0c1e1b0c35d85f121560e0c14882eb01a60d7418093510e29052e8b8805f0f36050c3d980250e960e3436985250372052a1c3c3871f790e363c386ea852318342f791f7081a4ef431180a105220c1a1c3c4a3070b104c14591cc8703028496840d38056021c09880d282f705ec14c435d8c1a42ac2f88629014204c20acc15916190c76533831d14c10cbe2948836844b3c4c8dc8673264d017e3cd814300be08941cf89290b5e45c439f86d306b20cbc1ae911b0e9648fa1accb911f1a090488d422580be1e6c0a1920922e23d0c292824722360892123c6e306ca10349de83ab06b2091a1b1c9e9078229ba1b0c8a1078222321aec40d06ca1b8c395842925864bb21acc3650a2e1cac91985ef06490cde2068625048104fe371840d027d0cbe1c885c710ea486c83a912a864b3f547e083270af50c765398a630f7a29ba0e1c2870385017e3cd814322e2017c292831d22364704173431d8a4a470492582c905ce44cc3ea83cf05bd08864f586ed016a446c7c64133a37629ca05ac6e3081a13dc925405f828645c43cd8133063a446c8e0805f04420e7c05a874480bf050c8b8879b02660c7488d81b900bd0c76925824105a6171c28e912b1df23eea17fc6c9030a215c37586a5252d06163f3818485f719cc89542dfa2a629ca099c2df22e2050c8e48745073e16b405a86ed1216158a05ac5ad1f1a02d4369813285cf3e3437586ed10ae29c43f3898b12320cba16fd171028647243cd91c100be06e42b985251f1a1bac3768c6f10ae29c41bd87e7065d017e5c8805f0da6052e0a58ba885770f0450542af803a054c21f42918c1a183c9a88008836b06d47e881ae851b1924686425386ce094a13cc687006a1b1422a856e84bf06ac2b2425d8b4e3f3210fc6ef0de22ab210ec2e10c2d056657e8afb16021ef458440e790ba1c8c42b87d702b1025604a80e683d7087c07141c98286412a0c2c77b105d056641d80c108de05620bdd02f052219020acc6731f5905464ef83bb1569019e03389ee829f17cc3448d3682972d945ba8b53171e0a9c5cc413b82761b1a06ec2e7064a037492f41439e72004209dc25d038904b622c80588197032c93c410d80b242847a488d900b1041e3dc8e2e81eb17cc9da404f8916013a075d28f1a9901e603c8d4c801b16cc00640db85be038a008ce03002103460838fe280d34e7c9bc850680cf036c5d840558d221a3c071403b89e649f2011ccdb1ffa3482008c0112396009c08e8e3f004e) (q (ReplayFast.packedGroup 6 0x29416c8492817b12d424280bc82eb46d43758857102e0a3415a828d0b4e1bac42e872310ae1f5c40b92d920b610cc11d844b04fa17841128377154105662b9807b1b3d02a60ac80a90a4a1bac42e872302ea029c13a848082eb1494198826f084d056605483a10a4a00dc375885d01ca056406182e70faa0b7c429913282b31bac42b83a10d96446c4178573190d02a605481490dc605d40ac92d7089a145c38983ec82b33f04292872d0dd62174391882710ae1fe440b88550bfa01645c8821102b241843228365081a0f9c5c28c4f25423112108c6cb086617fc29b85090e320dcc5388211150d05d605481491f8202a40a484bd02ea08fc122c367089105d61b28545081a05d211fc01701420aba11dc6eb10ae205c7f084fb16c902a601b86e301520d9c14383ad058a0bbc0d28538815300dc3a880e500a202a40f2c41f0b920e0c08a80e28153039402881c50a6607942fe80590dc600dc3658241025200d424992d7026206ac20d82c7115e02a407682fd024a29c44d6823e83cb03940f2805180de01420f2c0e503ca090488d849882530da40bb813d022a04a20f2c41f0b920e0c08a80e3013e3bec19241b59c4616941ed4037806e17f43294147a4ee46d471186d5028e1baa0abc77907820e8a08fc28d236a13747114037806e009c0ab811f08521d142be802724d210d42fe864b08fe0a3c279915720ae094433987c50b6211ac220916d22e5047e01b811f0bfa192c6af8169851e05f48e68dd3082a104c024838708ae038a0abc027006e047c7a1842924d211fc27985fd0c960aac15082ed0d9647140ab839f223616a40b48fcd22ba20bc4658231046608ac4068311269e05ae43c887d1c8905a63a581a10e85055e28a82a50dd23e841f681e503e612242fd411f804e047c23c803702fa17f407286e90c960a3c8eb871526360d9c0b48345068e0af41c0902b02ad05a62fe864b006e0a3c0be91d706ce4c6c3748715239a104c15f93bf00e201bc0abc4a304f1047e0728037004e38a42148929004e49a421985a704aa13b42fe864b08fe471408f8d2f0666102c42088470f8e2044821846c823f0a3c3b382be806f00dc0da811f0bfa029c32586e7238a07240178882823f00dc2bd80270bfa24a4934842909ba169c3a282551faa192c8e28d2f0786055a01bc5fd006e06d4055c6e31abe029c325828f238a072420a91ed1f9e0124098869504b6191c45784b6812f05247f1823b014e07e425e86e30c960a3c12291c525d20fb203dc07b0b1a2d1a03dc43508662d6a01bc2a30ae617f424b84fd0dce0a3c38a818d036a077c02c91c5082a02ac15e807b1bf60e049e0828f117201ec15082ed0b9e114c3088389006a092c1298281202e1dcc01b8733023e025c64c8d1d08d2345a08fc58d02d23ff468b40ab8bfa01642b984fd004e0afc9df80710d2a047c16e833102d61b542c680aa823f15cc2fe84fd088a047c2c6816b10650a8e24b828f036a4b9c0bcc315057e0a3c0bc84bd0dce09140a48715238a1a5429c82a3003e028444142a382921b9c23a917305460cb41ca81a3202e07ea18ac28f02920c520bcc14902f2139c1d344c1882a1a5225ec14911510cc637b86f307190c563408539034a0652122d041062a03d20dac0270d9606d424b847f004e49a42148027073e16a48e281c922361d2c8ae883926a506d60728d5f092e0a3c20a86e70e2a4714013833101ca072425e82bf068e09140da81611b26007c44144bd80e201bc23a869522e63c0c117425784ae0c1a198c49709420392070c0e1066245020d9c28f23ae06cc25dc06f0bf512868e2802703921d2c88d8d5f095a12844af842c8943261425044ad8a2e0c5c15283270a6d128601391c5223617f402c86cb143208fc28b8317054a0c9211fc0270e96446c150885106b21c8c35486d516fe2e145c3898111862c045be84f322ba13a40de823f1f9a081411993691b7512664c28a18892f17f43254051814a0534028442ba19e12242154493838a00d42e090cf0912403c31e4415882a1ca2246ca191fc21f52240cb9d16f2051c5c344278a4a29942138a6287533e3450c837b075109be29286eb0d96215c08385fd04de149437588590d961c4c92582db0e362e441bb884e88fb1034881447b931a2e1c3f18b7888f31d1449484dd085100be0178367050e4a32232c1cb07d5032643180c88403122401a4187814e47b47e782d51e6e12da007c48b001e3e640c382010e02073416c859080d3032434c939f0dbe14548148fa10c2a1b9434480690a9e0ca2231cb6f0b3a2dc2230c5170cc6122c7d08fb31f56073429e8ca70e0e140222fc1cf030d11661c98614888f213c91888ec883f145c2e5875c8837192c46f4395a45e424c0e24283a19e19ac170803482eb015498941078de20fbc41740ff90be204442e872310ae1f5c7c2822280e70a0c3114011807e041c07f80c302864bbc03986d70dd6215c1db80110b52106a07fc14325de01cc36b86eb10be20441db80110b52215c1ca803f020e282c34286ef14ee145c2304073820e0e540a1803f0bfa05d407f80c300e5087e6ea8e3480e7050c0ba92ef122a00fc7a183f30daa1bac42b87f900e6145c7d5820b00b216c471e4175a5de16a44b440ff8286041c8e48a0f01fe082c1ca8915007e28641358f4307e6) (ReplayFast.packedGroup 6 0x1f9c40b85fd00b202f4535905714c902f605e819316ea4a8c51240bd96e228ac5a7826b2679027e01185fd00b2471418686990e96027c5b68b7f015316943d2409f8daa3e34966809f086a4b04532409f8dd6215c40b9061214a29c2026c09f0c01010e02192770daa013401186eb10ae1e4440b91c9236a029450c8603130a16a435a8fc123e2256a021c1030a4a1bac42b8791102e17f432582a1004601348e48043031a0e2405e80a9028e053409e89850dc60d6402b8493075e0d940e140bd8c0602f47f086b502560dfc5374147804614943758857102e093c02691c9008606341c480a9029a1724212814f04d629bc5358a67028e256a0a7c959145e289c5158147888616a464088388207008c02691c9008602fc4c28147050a040c2164147944e28a437788388207471421140e1851e1b9c96b85370a721b046e98f8f034a038415f834d01fa249a05fc517095a3f047fb82a5064d02f67f0883d173228647e0859d171d02a629286eb10ba209c42b8817049e02a45378a67078e178c22181110f32187418d8e6721e102a61358a2f0bc63f0405f404d8086008c02692770daa1bac42b88170bfa194c05292bd13d61a047f086bd00fe0d8a052c5fd10ed013601180a9009a14943758857102e029450c8fe11079029602685250dd6215c40b80230292093c05285ff1f8202fc5358a6714d202f453940bf8d9609ac1b98a2f144e28ac18e8a28809b008c02640bd89e61992054c149015202f46a68fe11f8248e40e492f4817b1bcc0a480230d96029402685ff0a4a1a047e086eb0a12215c425837314d6167453440a98046206c42e86eb009a1492052c023009a14943758857102e1914517826b14dd027e35980a48087010c04f40a584d60dec2968a24813f027c71980e4813f008c04f86f7246a20dc26e8444813f15cc2fe84fd00f6016463e8d9b071a040c36a8b7e80871984021404d851e1b9c0a486810a721b0436285191ba63e3c0d181a501c207ec0e982be80870634011804d01ca01d48da927725b21b5402140758dce0a3c03a809f057d01d60a4804b00de097c0fd8e2700ea374a04fc1490d0214e43628f8f03464e8c7a8404d804617f40c685250c96039401b91b500864b6201bc149006e097c29c4037858a0b1c145834d1bd64e8a011cf3900460ee401b842921ca027c147847f09e6029416282c1009a0ccc350883f20ae1d1405f8536814b0a3c327409f8046439439f84291c6a215c40b844b12522174391809f014e11fc27991370d41027e01190e50e7e10a41dc82a105da0e7c23f85a91c6a217c408885d0e461b4c2798e3d0bbe1a6c35084cd045608cc118867d02d5011614382c08047008c01b809f008a46d496c8f431c46169410489eb0bfa02942f9814f2722152c2a78507073a467a052d2d91e86388c21a8d9e808b008c93b91b525b206d40c6802324ee1b548da92d90086059c04f80450526008c01b818d24ee1b548da92d900861bac42b881706c21b9c03f89eb0bca44042d483590a2e12b47fb832480ff06fc2bf4045831a008c93b86d5236a4b6402186eb10ae205c1b0809f0dce00dc17489eb0bca44042d4835908fa12b2021c6eb10be204442e872310ae1f5c146827d0b4e13b4901843309f60ddc25581e900fe29cc44d82228047027c14782a1031a00dc011817d059e473417a844f21f2115c05e80890116021c04680c70a0a1c347d384b1117a01ec0218d7b1b023aec6aa4023813e1b9c14787150542063401b82ed008a077c05480a71abe02942b9802300e201bc26087568153011404f803702b2029614783150589011604f86e7051e1c54308803705da0e2405285731afe0a841628d7300de09340b082811a621dcc3b78044814b0394250809f813e02a47148147023e061c8f680a502f613fc17a41478152027c0a3817d0dd206e41c2815706ca496a0abc0a702ae033c1e68139071d055e64d892b23a9051e054809f006e051c9de88bd1c5213f42fe81b900b201ec43982551b3a13bc41941478152027c714803709fa17f40be853b031a0e241c2805900f6367c69e8d9d0206051c6d18fe9094601c42894147841e12fc8598172820713cc2768b68817b0bd425d82c4814b3ec48e683670531027e0548147013e05ec96f409f828e02a40728f431c4617f41b092d902ae00dc88d87b713d605f4374817b239a0bd438a8195082a104c1b3809f00420294183834f1e6e040c067845b0a25027e7a1817d006a058424490cf0e1a01547de809f017a3c0c2584147a056051a0bac4b1117902ce14580b2828f03942fe803701523d0c0dc8241080e1d440a38175070a06a40be80bd00de06b40c081b11f7a453428f8637032906c622892fc83533fa42a4838682eb1d440dc8241080e06a40d583d1058a0a2c14384a30302037c97e8fbd229a1b046c981fd1105051e0be83b5028e06c429a8741094615b20a3c3d102c201bc08640bd835e1d048b2841b00b102a681580a90a4a05d405e80a7028e059e0a480d0817b149405491b524ee05d437588570fce205c3658211017a388c0ab8fc3222212341bd85ff2202059c0618a5a84231bac42b881713d6179488085a9044102f6054852502ea02f496c4129806a071409440bd8dc617f410880bd013e3a1c1a784b9083502f605e84b6842305ec18383010e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x11429b91930d824d9206ec0510ea2079204bc0510bf61b8c01386cb051e47147528715010a0fec01a80bf08ea094c91282c910ca1e7c04b85e50e3a3edc339846f067e45ca04bca711e1a2d0a03ac05100bb016c37185fb089200d409481c502ee3eac38283aa80af00240138007261a17f402c86cb240e015c0368baf083a10cc7e080e480af001c0049207004e4c342fe805900061b2c02b806d00b63f0400b88e9042a039202dc365081a3e2a02bc6e3004e0a3c0e486891ece47342df8fa70ae20dba011c2bf066610746068b9b08163182001c5fd00b2008c00480272392001c36580030256010491280571e86192c02e926b00ea016c04b405d9e8604f40a686e3092600cc1b38287075a067c0ce810c80af17f40209225027a0534371802723921b2c14791c500d211d434c88e901ba214439180570d8a04ea02bc28f0dc614cc0cf81ab074e0afc2098333244e0d3408584b11bf6191c339869d176101060a680590dc601ec20f85c903ca02fc9028115070601c43258635058e15a42894003800e17f402c80230012009c8e486cb00da3f04912800324d6214440d8041012e015c02dc5ff00b62a745498a9900ba2a9a02bd1eb1fc23172020c02300da0382001cfc104824b5c03681c908ba17f43258fc1244a1b8c01391c900ae20fc29b86c10d8a146c08a838303ae000c0948013050e121431a40038c96016400f806f00820cac20d84f90cd612148b288d70ce6000c34d89c080b71b2c1358a49147e29145238a4d06e60c72011c009000e009c8e485fd240e0164011811300d20a3c8e29207004e472408f805a80d3027c1688455064d016e2fe8059004e1b2c0728433039210742fe806900b5047e20a81631faa43840cf8705074d044e01381132392481c2fe8059004717f427e864b0046119c64241139f82009c8e486cb022601b40724113804e47248e28fc111d21b2c90385fd10a2206c02c8433146a429453a40e597f2303c6028bfd11aa060a03ac6cb10a2206c7f080431545008e04b80230d96214440d80971fc201d45208433147d005e5f2801718a1025e36580e522be293203ac26b0bfe2a2482d8a808013002403a85fd1c52025c0a480b303fd0406371828f0982191a03ac009029238a42fe86e300b213f401b864b00ea0d942068101075614e40d2851280eb17f400480370c960a2427e8059029214e437181491c521a04362851b022a04040ee81f50a2500de714828f02f1005e6238c0b186a13b40c14009806e052496b807500120094206807280130a240a492d700ea17ec3718e290d0214e400b8287212606540d180dd034a00240fd40f796722a741ab83d680eb05240378510806f17f403a864b006d0396365912122be2a8a034c08500d1008e5f284331815001e79c80070046461a003c0070046009c43f4023800e008c79c83608047001c01380e5004603dc8e4811f119e230426e88bd011a021c2d284b109ca231c36a866507520b9c82888a281ef001c01388cf01ca230426e88bd0b4a008c2fe81130282231c2ea830d116a03da0a0c6d50dd6215c3f38fdf025640da089c08d0116022477a8113118e1ecc012874b107103960038d0b25ce039442b86eb0daa3d0c46340e58046472400393bd130a015a064c6cb1d11029614791d680d34484538404d84d6010e3658446800f050c021804d000e10a40118737073e16a48e486cb02c2244c11880e521ca01a420086ef22ba11fa034c5c710ea0684237814b224e41cc16586732256296a003c04d008610a41dc802300d21d1426e85a51252029418687b306ca492c80691c5081a0e0c2a282e108021cfc2868e350f5a0274003839901c5029602180a480d3010c06484010dde0564026851500461cdc1dc816102ce48fc20c873f1252471403482a51f42296c0a58017059605048938671006a11bc22a863c82cf1454186924b06ca486c206924d1c363ee4895818f0a6505861fa82848193056401180430e6e0134365816121ca095450c892904d60324389887514b6052c23782cb2239058618687b306ca4a744318153028210120acc04d0a2a010c21483b90bfa169c2ce892908023e840938287054a241a064c5151f423ecc06481cd080901360218429004601348e48243073e16a439b8a1904d6244c21682310af631aa026c0430852008c09f830d009a1d142d280a5a75e0bfa026c023008604fc18684290e6e01343a184010b3a2864135842c809b010c1dc86e3005e145c7d0857b08b1010e79c802300863d0c0268e23236a16940528a19029f1754186414785762712026c04d00863d0c08fc3a1004647242fe805900f617543a187a5028d01ee37481b921da0a3c8e28715082a0752026c04300f617f40118f43023e01640a3843520aa013417f8857061a38d48e28a6e828f20dc53282851449047e04f817d070a03f607e8103a4b2118a07ec5c5024e01bc1ae407b80863d0c08f80e50046010c7a180bd01fa01ec026c6cb009a1a9c35286a90c02207440d87ed065e214207ec43f14c502f604f86f70de621cc1c6851d0da61ce41c285c70e2621d47dd82e30a81027e1b3843a8087050c021809f24ee008c71186d50dd6215c40b80a50c0e10d496c404d8dd6215c40b87e70099002615f80fd06823d44004404d809a181a04fc0430046027c29286eb10ae) (ReplayFast.packedGroup 6 0x1a94404406d89e6232c34d86ad0de21a944208b2d104a451202dc003174d010e2f68ca6801b135c14e40078f8236fc19c86cf1391000e0a1800711c6001c53a80ed01b6001c036804300b6006c02d83c9000646d4003800d06ee2dec2ea8097059a01d2006c3c9000e003413391eb012d003602d8003000e46d44fe8713249a175450181b7001a49c202dc003236a001c7148149097a49c403f805b0b4e16741468fbf172901fe1e48003000e46d41bb8713249a025c5ca81b701d5016e0018007016a016c3898017249627ac14a82c923d60d3c89382671f9e2132021c00300da03b4003807f0036461406891eb13d62c3c5bd86f1008623b46ff812b0bc610e45d6828d273e0b540ff40d184ce034437889d881a32ec413380e480ff000c8da80ed00da036c0a4807f0b4e0344146407f8006001c8c286e3029238a42fe80f123d627ac58786f111da178c7e08bad0ca601fc0c540e58d9627f44ec83ef020e039441f843904ea27e2036c0ed0006001c8da930d131e16a403680ef00b627ac8f580f184ce27ba077c007082e000c8da8007131e16a498686cb01e22144427826710361fa4077406d800646d4003898f0b524c3407680db0bfa01b405a805b048227ac02c841d017e10cc146406d800e263c98684170b52036c00180070d962144435881b0ffe0404133915500863f844f5812b175a07cc0368fc108de49c46e18b948203000c00389ee81df27f40c989f481db000c00385fd01de2a9c4e58a0d0672099407640ef800e17f400189c701dd03c600c93c5008503b61a480ec81df0d2403380ed8ca635ba06dc003077102a6344832880f340d435980f0801324bc27e4003804e000c1558007004e0024949806b161e016c5d791c5000e009c0358b0f17622eb433a924b059201e41bb8a7480d70fbc53a402b98a6169c606402998a2169c6054009800e009c0018009005600a40768b7b003601ac0548bae80d7001c013800316f62eb42f18bb100d61bbc3578b950e260684097890d125101ae5bd86cb105e05bc41f892901b601ac5ca40ed800604fa054c7b724d101ae5bd850d0bc601ac53a4029800e009c001802b005101162878390806710cc134844a8057001c0138003001200ac0198045000e009c0018bb1173e1b2c2fe92690c9613cc05488cb0ce63ea489540a997622e7c93484f30dde1bb46428b95175e068427e4045973e16a42ce839f0e262e52019c02b000e009c001800917622e7c1508045006649a2022c515000e009c0018b9f0bfa16a42ce839f172a3e8429385c710ea1cec2aa914d2196241a015c007000600242fe864b0af61b8c017802b0486243c6b5402b872618540a98538801347140048003004e001c014c01b005249a2004d1c5004e000c0049269000e2ec45cf802b0006009c1508007006724ec53a84f30d9623744708b0f0de2041c4658fcd22ba20349a78311046a08b40cb804d1c8900ae28a8003004e001c152851500562e7c90585a70b3a24a40938b9480573e849054009a38a009c0019269000e002400d802996f62c3c37887a48037079c5bd4009800615ec373802f051e002400e85330d8a4a32001c01b004e000c9de902b111d006e0018007008a240401388a5277a22dc378803311f200b4014801b0056239c84482d1015223c2019c8f30db2178c47c86cb0de20d5c07688f71a1623c42d2803281db1b642ce815a808b23e4046808b004e1b2c2fe890511ce011478f88db120623dc2ce817123d60ccc9df8896808b23cc48288f901aa031c36588e70a0a13cc0c188f71a1623c42b98435008903963658dff109e0dec40c87e90c55038605380ab00e236ba059c26b11d9014e0298774812f2c3c02d8bae8067142c1ba8560800700cc00180070bfa0fe45bd406f8e2a01ba038cdfb096901be16082c500de11d43ab864301da08ba019c003000e01c45d88b7b00662e7a03ac37922222e22019c02725260bb415088e100662d62038c003000e2dec5cf86cb0b4a01c4428881b0f0501c635686af0176084c18c406b91da0dec12440698de21bb45a2805b18c1014e17c835e808b13cc6cd40338dee13cc128905722ae1f14406883f269e11b42ef86a100a603bc10292408047192c6ce40178dc611f2004c1c50a65000e00180450046005c0348009000e17f437180590c9603743a880b300d600cc1c981ab058e09042fe864b175e0bac20d88af073603b4318812480d7053401383270bf60a1c16282ef075901a67a183af00d2146421540178bfa001c0048003008a008c00b84fd004e1b2c02c930d240e192c02b8baf190a107442884330e46302c0358c0e80af235462a87cb17cd005e0348f43004e1b2c2fe805900b64c3490383bf002e015c474821480d3053419385fb0891008e0038009008a04f40118003029a11d4013930d00d20a3c03a8097072606ac15f828f082a0d1c2e784530201008e0048007240e000c022814d027a11d40708027261a01a414786cb0bfa01d404288510e46016420a80e500ae10cc01181ab00e2069c177810103660e9c229872681cb04f420a81d50dce145c7ea921721c2067c6fd83a70e1a191a070c6e706ca2014113407580d2072202bcbf9180a266c5918bfd0b660f3a022c009004e001c98680030bfa015c96b806d00a217ec03a80970c960cdc06e8129050e)) (q (ReplayFast.packedGroup 6 0x110c1af8d7106f629c200ccb4906be2dda00ac051000e00dc01780830dee006400a86e3014e1c4c7e791ed00920ccc164917107da447c20a8f8f22920fec9538483036e478c27286a1107e1e8407b83d90b4a2ca2041c051006e01fe94a9171175a15cc30685e105362d645cf86d92276110c041805318fe35c42858a7100fb0dec1b98d5680eb029c2404051806e0bc40174037806e014400184fd01ae15cc03a86d50dd6016442b87e7113a2dca03acc2d18222f2c8bc8bf680db16cc405405d843613c45db403780062e940288007005e01b427e800316a22e5c10d803700b901be377854280db000c028899709fa2d445d28b81172e086c03a805d97022d443258ba1088636ac9ac8fe71f3236dc2d98b8c80a3000c5d28003000e00bc02e8b51172e2e0427980ab00a215cc03686e7051e01ba036c00317022d440708443174101460018b97000e029c0a480511fc64b5c0fc85fb036e0e0c06c8621083e2e3202ec00316a22e5c5c08ba509e6017437e857300da01d68e281c9100e1c2441c8ba680db192c5d08db50886351c6d7405d80062e5c5a88b81005e13cc02e80bf00ea2e9a02ec00316a22e5c2798007005e2e04325805d00da037403ac665171901763718051048a0174018849280db31346188bdf18ae014c62c40678e7e2eb201ec5b30ef900be033802f00be4a5402b84fd0af649a45c48bb1173e2eb40298443175e234c6d4402f800e019c01e80a70dc604fc0179171026100f603392950af60e7c934924f005210a4292847f0dd61d14279885710be1f9c40892cb26a608c401e891280cf000c1a5403d8b5a1f8a015d3591a8e12ba00bc6ef0b6637da003c017000e137a00bc017000e2d3a00bc017007a01b200bc02b000e005c0698b530da6019a036c6e3002e01b414786490bd61824929406d800e005c03685a50b4e2d1c0208b4880db001c015852500cf02ec3468f8c807b169400392691e862d22015c00716b1005e02c8007802e001c5ce4017802e001c099803d002e001c23f878b0056034c2ea91710e9601b45bc80670efd01b623f817d1c521cec0c4835900cf1b4c5d5402b8056019c924402b802e001c5c386d50f1611fc01e80670e961dfc0158b7880cf45c401ec003000e2e9201dc9e7078229b2014c57d048604bc0ae890f1a59005e5d88007800e0a848da8007002e0f041508003005216941dc8e2314da0c0c3a94029802e13cc00386c9054200a40a383390d42210442c86eb0d4a1b5401d814f24ed00a615083b8802f001c15091b5002e16945bd8007002e0a8403e851707721a049054017800e0a848da8017000e00f4279913b05420d24033929300523f3427e86ed18f227ac0d08572807b13cc00b913b000e0a8403392931f9a1bbc5ca4017800e005c15091b4802f001c150800309e6005c1dc834900ce4a4c014830309f900a663b8c74802f0a843299191153e292c131833907ea31c47e64007800e46d400b8007000600a401e8429172e034c7a181b9020500f601480170de61bdc0038003172e01b41d081030e26034c292838d1732149437588550fe221744138003172e2dfc5b8844306be38c42a38b9b0b6205942f6803d1f56375c0ca406d8006001c0148b97085200ae181805e802f001c8da8007005210a400b923500062e5c0698b990da6175458286f11f19005e91a8b7f0daa3e3437586ad0de221745828827238a005c5cc827308861dc2014cb9f000f000c01480070b3a16a42d2802b0772388c4f1828912a500ae8558a04800f00a41dc8845005601b493b89c50baa001c37889d2800f1b240c684f31f9a001c4658f8d22ba0cd419d89c9111622242d884cd0d5208144098fa70eca388c398823680db1b2427986d51c7a1bac2d8885710ba1c8c4e481070d360bec4e9402b93de00a6036859d0b521694014802b00ea01fc3a283a102fa027c1c280fd017901fe02f8f43203e0e7c0a991f7024e100203ac0030686010e7a18b72805700a4015805f005600a402080430c9217ac30480f880870e842d284f30a4a1bac42b885d10561c8c34d867302061c4c02181168083493c181857a805700a42d385a50b3a000c1a18b8d16e62d8c14480411f8100a62d385a50b52000c0148ba7005601f494a8875090e171c0018ba70dd206e482e839f16f605fc3ac878080574b4c9038e29125100a602d92950b4a169c02d8075010601fc014802b00a62fe203fc07f00f9020e6098c2700a6309203fc51723ee48bc1928247062d01d62ce85a90b4e01d203ec59d172901d64c7801b172a11845b5406d80da1b8c36484f300ea01f435286ab0da601fc39f883d0a4a1be44658dbf0baa0e1404f87a70ce616c458482e30e1e23241fd8ebd07a901fe8e29257061a4e4a03ec4f31c7a1bac2d8885d0e461a6c339912b061a3e348b8874a80eb1b24001876b068601d42ea838502fa027c7a182e300fe0a3c05291cd06a60fec9cf8a2d174601f4583407f80060d0c2ea8ba10da606e41e5407580061dac03a91c503921d2c41c8b8080eb1dac279864b174214947c68c851a8e32042218b8080db016c0698a75175a1b3c279805b252601b403f8365081a005c13980750ce619d48958baf0bda020a03fc6cf252613cc8b88085012e232a036d29300fe492403680978cea2eba03fd17100b501d6465869b0d5a) (q (ReplayFast.packedGroup 6 0xce00180110286044c000803300fe00fc06d82ed08c2034c2ce8160806716940b040018226050c02e85fd000602ac02d8069007e0044150809f006603bc34481150b0e3d9c069846f0dde167407c807b1c5201fc02c905709e610d408087a504a21f1470e846d066a0cec1f885b70b6a020400086a2822b000c008805b01d61374278807f029238a403d86651f82034a019c1430006004402d81130bfa045407584dd00fe38a403d803300b1045600180110226050c17685fd022e006c08a807e822f000c01f805b028638a403d80591abe110c230833d01a504562f186d30286027c0018011007e044c36486eb043e215c42e885f04da098434190551f861c8c408842f022e4c1408a86ef01a5045e3fc849b05da1bd4186831305ee117c44f889b14d21a74350843d269e19f427a827b109616dc1ad40a3895e12dc0518102822b050c22f8a5a8227050c05e405d83be0172088c5e71e321dd2070c07d01c22a7a087ce2900b504367a1805a821700d42eb9394820f16040fb4103811a0802076c02701d902ce2f180b2820313cc82b905281ff00142bf40fd8b421f0a04bc203012d03e636a919c81ef16ac1d240f580060fca078c5a1253d03be00183de81db000c0ec40eb80064d1a072c00324a90386001912281bb167c79f40db80064bda01bc003006d036600183b2800b1a2c00240d3800607ba068c3f123d5032e045821c818f13c412e40bf8bce352a05ec00325dd02ee02a84028087010c50d40b989fa319a05ac5a701fd02c600183968087010c57a40ab831a016a04fc0030415025e07982368037050c04f8097076e006a04fc003013d029600191bf004e054204fc3bd1569025e53285a514d500268f680091fc6161408c91710112025c943810e812f3f3c18f80090b0a45c40e7916e8013326c02d823d014e002202dc14300b5023e00181430cbd02162d9859d10d635843ff82290f09020e367810680ff000c8df407d80060ec203dc00307e62e2201ec50f007901d632480b880d701ac530800315620edc5ac406b8006009c35c8b5880d3000c8254067800645f202fc1550292016a02ec0030021016e001838a80a3000c32f40498d96214441480b0801f003c2304037806e0472021c26b04ca296401389d0807748343d14037804e0e2a017c68901e900b60658dee800f138439e4003828600dc01780070006234401d802d051e495c38191cc805b001c01680d5018e14149de8043117623044598309011a021c0c281748087238c003402d805a3e9c83282d0805f001c017803b86c2238a017c007005a00ec373828f009200ba01dc043000e00bc61e80d5018e023404385050076233c45d88c711821694392843102e9010e003802d0006010c373828f11a201262f5864924a5010e0038d0b005e30f46af87e1277a22d4973911b04ee00ee480890311e6241447c805311cd00de79c82ab000d00be003800311a1001e79c8006805316c46fb40238d92012200ac4f31015001e00a800721550056003800300762e9a003c007002a00a4011929500be45c401b80a7005e027c0284037802a008c0149171252a00bc2ea8029000e0054011929522e200bc7a18037175638d442b875b16f2027c098808f00f629cc4c68b0d00862e4a01bc029000e0054011929522e200bc7a183a1006e2dc45cd86ed0baa027c8b892950d92446c0988f8d0df2023c03d86d317161d8c4da8a9b166e010e0de82ac806f00a4003801500464a548b8802f1e860e8404f85d5070a446c3a582eb06020ccc3648f8d1f9a1b4c2798b52805f10a423f90e50e7e09fc0a54023806e0054017817d0052000c27e80431c522e945cb8b5116c62dcc02e8431030a008c8ec8806808700dc0178029000600545a887d116c606140214037802a00bc0038037002a00bc7a180290006001c37e8b73130e01ec0b48b8d174214343699039026a29b2017c02900060d0a014c007002a016c017802880a31754098402f813e45c40be860d0c1e4c6c15c828b060217541754029802a016c014929500ce24a402b8bb122e22ebc2f386751eba11bc2398875172900a6003805b252a49a40338051005e00a2028cbb1173e13cc8b88881175e4c341cf86ed0cea16a446580498d9e29d201bc5d5070a05a40dc8156805f029c64d804900110066035918514bd005600a8b870032005401b929522e22e142928b7f0dd621743918b830eea2d2a00ccb89002b01442b98037002a017c27e8019181e30a462a917917cd006602f92d300fd00560288007002a006436a802f0fbe01d4375402f80321b5400a80510ae6001c01b92950542000c1c4802f22e218342f086c305362de45ce8b570dd610dc42b885d0fce209c888812b070607fc23d8aa114e20444221867f1ae209c430e402f8e4a2de200cc01500a215cc89d8007006e4a546148aa718aa317c5f380690a16169436c844322e231842f3860d053601f46b8401580a2001c01b9295005e005436a86eb10ba1c8c00c91710dc60e8408180a700561c4c7e791ed00920fb4199911f0d421a7420a8f8f09ca19cc8a487050906138a00cc051002a1b5437588570fce15cc0038037252a45c400c8b751fbe04ac30686c3070607fc3ea82e680331b54375885d104e215c3f3929500323f7c095860d0d860a6c1c181ff010602ec34b8f8c8107) (ReplayFast.packedGroup 6 0x7da05fc0bf0e1e1b7c0c1808e817f02d42d880458bca1b2c092811d024e02b41aa84730dba0112050c10f1ef216c40ac8077824e031421c80dc80cb0004164803d016a00442f28143023e197441887ff00ee3de42d8806502b101de01e80b50022179400082c90cba20b437686550286047c08e8127015a0ac4285811300ee0312032c11d024e196c07e80c880b300f405a80110bca000416486730cba20c43ee8143023e1c0400383e70d8a0204089804f023a049c278865b01e202b421c810f0189001e01e80b50022179432e88310ffe06dc0b58113024e3ab46e880c880030c041f286bf07d2071c937815724fe001c7548321056e173c14f91ed060a1a4c05080fb03e20004387400786660f9436186bf06a60fa40b581c724fe00f405a80110bca050c365815f0c82173c1a380070e1e1a5426d8065011e478c05f8126800f06dc0a185b100b2136400384a323c6023c09280bf01c204a2008c0110209036633981050bce197402781131062049c05f87dd08e60ccc8d582a8807b45c47018105023e00f40c940c9832a031201ec00901b202f404f80b1252a023c2f38675019200f403f8195821e02b206ec473009e031406e87fd02261f6c41d419382d638dc0b591db010102fe0c980bf105620fc027869f0225064e33a809e830719d402740df82d6060a006c0df019e0354006418f88e604120c5c06d016904c625281308313133c03041258b3a168409240a5814a02d20c3c0f901d901ae235806a830b110c03540818b2a02020c1c597010106062cc808082ff166c040417d890602020bdc48b010105e6247808082ef07440404175892202020b9c487010105c62e6808082df172c040416b839e02020b4c5230101022628e808080b3022402c40858dde0212037c59d00dd059e365819a81b7034c06d40a98dbe02a2097d3bb05050306097809f018229aa0b2c4f300d5058e0a9801b0b3a1184040403b84d606441ab803a82c3192402e415f868a01720aec13506e201fa0adc3f7235607b208ac35706aa04520acc5c70101000677e8000826304bc135813082af0db42324077820a01ac21980770102145c9174037a20a0202000c001006d010e00080428033000400c40d78002035a02bc00100ad055600081da82a70004905415180024f120a7c0012525052e0009160828f000498641418002439a09fc00111b904ee00088e282670004587413180022902097c001151104a60008bf8824f00045b541258002301208fc00114e904760008ac4823300045244117800228d208ac001155d0446000898e821300044f7410580022eba080d1a3010103e628b8080804f03cc01340f583320202076c593010103ae870808081cf085c24f825681c31bbc28781bb0db2387a064c2a700d502ee8768080816b050c07040ad81da01ea038c07109a2488a052c43300d5025e21c860501ed01f6084858e80db10d40354053813a129c0fb405186d61532023c62100b500fe04e8103053e12cc18581050585004616d8305010e026c05080110396071c05d403382364a62000c001028601f4001879a802b00540528143002a000403e81430dbe0054027804700661b8c0288a6b007e298c073843114c10146019801502861b7c027804710ae1f9c00d86e100a214ac8fc813502861b7c02386e3076e03ac45380b51575014628580f4806700cc027c143013d011e71a80508067044c3718015007e013c24d86550002006c0a186e10da21bac42b87e70ff203d47ef8e15008e02043328dc309d602b200ac0150d7618345d34015806601b400a8053009e025c00d8baf0dda1b7c04786e10da2050c064850b00f500ce5d8801500a6013c36f808f0dc22dc40198c1280db1b8c56240538dc2465406b4033984e014c5e4402d886201aa00ac01500d61b8404b86df011e050c89d86e30da200b4935815f003600cc6178af118a6110c1aa8848806749ac0af803315d230e41aa8110806713cc0298c2700da3122016cc6118aa2be461d8c4b0bce0d5418e40158dbe023c3708015005a15cc4698c3b18962d5c62a84430d7616cc019846f00d236b2016c0150dc2025c36f808f028644ec3718c5515f230ec62d8c4b06aa178c18e8b56802b1b8404b86df011e050c89d86e3002a2dc46098ae3182e0d540168c210bc60c745e4402d96e2304c60b85b30ae62f240f188d309e636b40168da8802b1b840a1801500f503261aa85e31a061db406487e506fa14aa00ac143017a006c36f808f01f200548b88c42802b1b7c047801b0b66005403540f98ab201aa04bc14314e900be36f802e804f080c18780970ed2009a062c14300fd009e01380c481df009c72240db804e39e201bc1af006d034e150805c8103050c06940698e0e19a202ec14300cd016626981ea804f238400180591156227c1dd8027111501664708003076e22aa019c5b31b86143c36c8443248500467d782db06da0fa420880ba801f0b6c23b87030cd900062fe814300d20a8405e8003007e004402d800100b200cc03f8e2900f6027c279805d0cca169c06980eb1a16003a02ec6d50dd6217c408885d0e46000c00881df00b6063471e84f30b761a8434d85df06221e240798f230f1900ce2fe80590286000c01f85a509ba10d41ed80eb00f6068406987eb217d00060008113028600cc07585a702c1)))) (q (q (ReplayFast.packedGroup 6 0xa68b8818f056500760998143023e050c05e80050222000408b8001024e001400e80b501221bbc358804f008613c407c80af017100763769171020900060238133020a00740278143023e00040a586cf02a61bb44288829024e00cc07c80bd00a211bc01440518dda411c822808f21520292019c0010286047c0a586cf02a61bb443587ff021a11cc019404b825603e429b4029805203b200ec0030002050c08f814b020a1bb4025812702260144237917f0d9e007402740518dda00040898143023e052c367815310d61fb4028815d022101460a1811f22fe4444056808902b203b2025c1270002050c08f814b002201fa023c133000a45c405a85bd011e050c04f80b1017a4324199840b107e205c0e0806300fd01166fd84af00e213f201cc0050071010e1b891c902a6045c0a880c504d610e41bf86b70f2a1fb404b4039809e000c08e8117000e0d5401c8110807f1bbc376815901ea041201cc10d018a0dc48e480390dde0194398403986e202f4033810d018a04d436781530112056405d80ed036e11bc01c80b101ea04143768865109e20843c9904506fe023c135803da52a02d201cc09106a20aca018c26b023d009628480f90b6616742ba4021803200040a7401d805a411a008c02d23dd003605e85b300f500160008025002200140b580510176003400e817b02f20084046803d02461c84281862122e215dc0964021a66a08e200ec16b01be060438291a6801b05a40ba8180800b01740008011004a003423780050d8619bc010866902260f8c34780150d8a35a415080310dde050c89d801b105e203403281df09fa015c00e81f700963fec2ec85831952354401c82490189007600d90b6800b00040128021001a11bc0088005003600741f387030dde023c0a18fad016a045c059811e803b1bbc0108143002244ec00d886b0ffe0004012803f05c2151496a800d08de019400a81b70ebe16242d8870f00aa007404e84b4803b00040018143002244ec00d800500ca008401f8015004a0b843af86ef10d61ffc0db85890b621c3c3399171003900fe006846f00020094336870307c900860008143029d00360008143029e0034000801100ca1bbc00d81432276009443587ff0b1606dc1f483eb0d861c0c335400d8002050c0a7800100220194377801b028644ec012857510d616c43ff858b036e003402285f90cd218340104031895e014c28240218ce600840188001004a0b8499a808b002201943778005011e006c0a1913b000602d4033801d007e01542a283531a061b6c0218166808b050c008913b0002019400d85750b621bbc43587ff0b1606dc00693350116009402286c30bae19a43478047024501160a1801122760004032801b0aea16c4377886b0ffe162c0db800d10ca00140478003004a0f9c38186690bc204743b6811e806f04640598a6a8067044c6e180ac803b1bbc428872310ca023c0a180b501820f1408e400d8022005400180051b8a000401282e1266a022c87986670e1e10441ee907b006e01840c4800d003a1c8401991710c9a0a5a01bc48500a6038a019c061019e0c8c00e8721057d00760198e00800b004400d8143227600540008025273e07cc0a7846f008a01942ba85b1000a141c1ee907a800b0004008804500ca050c012814f006e44ec00d86ef10a2206c43587dd03e611bc820939f002a016400286ef10d61ffc2c581b705c21a242f9801d0bae04bc03985450d8e12a408d926d047a372a032c50d0189007600e80050dde21ac3ff85750b1616c40db8507024601f40514059816a11bc00d805702aa04c430340458002009401b81f3002205ac0bd80bb01ad00f603980350e0a040201bc001004a05847974011800600040128143006e4e7c36f81f30d1200449dc84211bf6032c28a8fa0802300040a79191023e0004237802500220394377859d10d61ffc6e18194806f000408b8007006e02d40009171004900de0478001004a00440a1814f04d600dc2ce80e4806f1bbc0b34011a5ce05ac07c818100a23e840ba8616800f050c08f400180060004003801107c247b2008c011000e1614000840f0276039a008c0070b0a029c0fc80010dfe03548de8139028a042c06683dd23d9001e02c8037000e38ac02d400780b2043c01e80b5002217940a1811f0d9605ac00380ac806f01640878037000200440a1811f007a02d403285e502861b2c022816e80cb4b9c207804680b3000401b8411081e00f40088143023e01640b5816f00ca07dc02d813b0c4101960438842806f004432a8143023e00f401b805902d6020406f810102d20234085849502461c841c091bc80b302d405886ed0d9611cc0278113018a143421c883b208e1f6440c87e920160df407b4037807a02d400885e50286047c365810f006e011603d8007824a049c239850f023a044c1aa86dd0b660e42000d27f007a02d4008800105a6019417e83d3000e01642d88045013601dc0b5409b8002019493f82d305fa0f4c0038059008a16c401e80b5002201dc04d40458b6200440a1811f007a02d4087804502d6026e0b78106800f000416483d3007a004432a8143023e1afc36f86e107ce023c0b5800701b202fa02cc3d300b21c3a032cfcf00020b4c93f80110286047c01e80b500b2019405080bf02d60f9c362808102de05c4071809b008e) (ReplayFast.packedGroup 5 0x3e4377807b0a361b040a386cb025e004c344846f011e009401b401b8d8a24243e940178002001400480151abe14dc09e814d0b82004c1b58102802b050c002814702a602d40828117006247aa008c31101dd003e0bd8186801300240a98017000e052c062811106e2054400781170d9e000c08e8355002a08643c9801106fd005600a80ad0522004613591710169003e00b80110dde1bc4099800102f6003a008c00706e200240a880c502961b3c00b815310d61fb400080c3002214bc8b8818a802f041400b814322761bb40048153028e1be43b1811f02a20444062813b0002006c0568039003a142428680bb02b201740db817701da056c0be85ce803b050c004811f02221cc4062401b820a1bb42b04017828644ec376800902a6051c43587ed023e0544062813306ae000c033811d002214bc7ce808f252a062a008c143023e0314004850b0a1a00440564009800600140038207000e0dc403f801b000e000409986f106e2008400b8117001202d40368078802f001c099801b002e0414367837100421bc4428881b105e1f14176801d016a4a8c04780a902260594220806d00d5007600381150266016c00d8017020a0bb4069810900ea023c0c6837100421b3c0ef813f0de221943cf882f107e044c0b2869b0d423fec6df867b004e081473183d4802f1b3c1b880210de221944108017022e034c0908109011e00f413580d0802f000437883710042002405a85e50091005601f800080231b3c0a981432236005400081590112004405d80ed0e963d6c2b78fd3026602dc0ac8001011203b423780bb036e0044082932307f61c3c33986270c5e41cc9a280b48023056407a40018286047c089804f024e050c00083c900321bc436780c7028600041e4801902261bc409385a70d9e21943cf91070fb60044086804f000601ec00b88ef1bee03e42d885bb0b7204fc08e80ed01d611bc0db82a9264636ec17983fd01b500460a1811f0002050c89d83c90032044c00d804f00ae007408280b100fe1bc4432879f109e1fa442887db002200b44778df702da083482384ab1c2a40d410280e90b6204dc23784710b861424401817f0e6606dc0c88092803b050c05891710226015c27e814300020f2400c86f12276013c0aa8d9d208e10243254001828602f4027801d005204cc0a18001000a47240a9802310d61fb43ee8761024e00e408b807b02220244159846f006603e4025878f030100ce03f8151222100a60148111000a04ca014c143000205040998039003a044c0118007009e00cc08b85a310d61ffc3ee8127015a00a40378ead016a0784026403389e2049a011c1430045)) (q (ReplayFast.packedGroup 4 0x3f3a005c143000a006400480b50d96195400580bd00be0212005c0010012001407c83ec8007004c0ef8005001202d40868699000e041408b814300320024000849b00624a6c6a68815103e205c3cf88210f2e20fc001804f01ca04540b2859d06fe1a8434d80f90266047419a833b0cee00ec12c85dd07fe002a009c005001204340098699020a001c0a980b52536045a009c0b50286001400c8153023e0bb4008c6cb027e013c09981130de2020c0b280d3101a20fc2ec86a111963fec2dd85b901e60042002c05b000a003e0a1800d8012043403d4005801a00140a1811f001e041400980b50d96051c0a986ed109e179400a82b10006047200ac001001204340228d5f02861424287853700ce04f40a682d70ce200d40b9861e8027050c0a380b50d96054c3768851011e214c04f400f8002030c006c143000200140a38153001202d4365810d001a1b4436f808f002a003c377807b10ca00dc0c2850f0fe24aca007c6bb02f601a4007400d828600140a38153016a002400b800d020a004c237801b224d004e05a800d00120004002801d003e004a00ec6c505ca14fc54a401b8592006a006c6c10002001400e800d08de12d433484af01321a3c282400d801203e436581530286051c284810d001a15d200ec143000200140a98009021a) (q (ReplayFast.packedGroup 2 0xbb404781430032034c055805b00f6061400581530022047a005c2ed0936029c0a48d1b03f6127404a81ad19a1001e00281330286027c00280070006023c05a8143001a006408b86f10db200040c2826b0c3219d408280e51abe058c0594003801e1b7c0048001021a004c001800b020a03fc01786530572) (ReplayFast.packedGroup 1 0x18009021a000402081268003126c0004003816a0014001864b000e0024000810d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33354 : (runProg 6 (evenMask 217) (s33354,get4 s33354 0) p33354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h54 h63 h64 h82 h94 h96 h98 h100 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s33354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z710 7),(R Z5165 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),(R Z5733 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R (R Z5361 u100 100) u124 124),Z941,Z941⟩,⟨Z1898,(R Z6647 u52 52),Z1898,Z1898⟩,Z2848⟩,⟨⟨(R u71 Z365 71),(R Z4704 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5512 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6911,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z538,(R (R Z4982 u32 32) u96 96),Z538,Z538⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5619 u32 32) u96 96),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2304,(R (R Z7665 u52 52) u98 98),Z2304,Z2304⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5777 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2642⟩,⟨⟨Z290,(R (R Z4264 u32 32) u96 96),Z290,Z290⟩,⟨Z970,(R Z5409 u120 120),Z970,Z970⟩,⟨Z1931,Z6757,Z1931,Z1931⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4807,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5534,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R (R Z7032 u44 44) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨Z577,Z5016,Z577,Z577⟩,⟨Z1384,(R (R Z5638 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u62 Z2356 62),(R (R Z7814 u44 44) u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z806 u112 112),(R Z5266 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1765,(R (R Z5821 u112 112) u124 124),Z1765,Z1765⟩,Z2662⟩,⟨⟨(R u7 Z315 7),(R (R Z4432 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5439 u32 32) u96 96),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u7 Z1987 7),Z6849,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z473,Z4862,Z473,Z473⟩,⟨(R Z1206 u32 32),(R Z5581 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2207,Z7278,Z2207,Z2207⟩,Z3390⟩,⟨⟨Z620,(R (R Z5054 u120 120) u124 124),Z620,Z620⟩,⟨(R u28 Z1409 28),(R (R Z5665 u100 100) u112 112),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2426 u63 63),Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,(R (R (R Z5340 u32 32) u96 96) u100 100),Z871,Z871⟩,⟨Z1817,(R (R Z5869 u120 120) u124 124),Z1817,Z1817⟩,Z2757⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,Z5468,Z1067,Z1067⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z491,(R Z4945 u112 112),Z491,Z491⟩,⟨(R u121 Z1270 121),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z7457 u44 44),Z2234,Z2234⟩,Z3456⟩,⟨⟨Z653,(R (R Z5118 u32 32) u96 96),Z653,Z653⟩,⟨Z1487,(R Z5698 u100 100),Z1487,Z1487⟩,Z2507,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R Z5188 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5743,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4137 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z947,(R Z5371 u124 124),Z947,Z947⟩,⟨Z1903,(R Z6699 u44 44),Z1903,Z1903⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z369 71),Z4746,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R Z5516 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2083,Z6926,Z2083,Z2083⟩,(R u127 Z3255 127)⟩,⟨⟨Z544,(R (R Z4986 u32 32) u96 96),Z544,Z544⟩,⟨Z1341,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1341,Z1341⟩,⟨Z2318,(R (R Z7710 u52 52) u98 98),Z2318,Z2318⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R (R Z5239 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1704 65),(R (R Z5786 u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2646⟩,⟨⟨Z294,(R (R Z4318 u32 32) u96 96),Z294,Z294⟩,⟨(R u28 Z975 28),(R (R Z5418 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1949 u54 54),Z6774,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨Z436,(R (R Z4827 u32 32) u96 96),Z436,Z436⟩,⟨(R u71 Z1169 71),(R Z5549 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u44 44),(R Z7074 u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3352⟩,⟨⟨Z585,(R Z5027 u124 124),Z585,Z585⟩,⟨(R Z1389 u92 92),(R (R Z5643 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2364 62),(R Z7823 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5296 u112 112) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1787,(R Z5833 u124 124),Z1787,Z1787⟩,Z2696⟩,⟨⟨(R u71 Z319 71),(R (R Z4438 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5446 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6858 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z479,Z4878,Z479,Z479⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5588 u32 32) u96 96) u100 100),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2216,Z7300,Z2216,Z2216⟩,Z3427⟩,⟨⟨Z629,(R (R Z5075 u32 32) u96 96),Z629,Z629⟩,⟨Z1447,(R (R Z5670 u100 100) u124 124),Z1447,Z1447⟩,Z2440,Z3656⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨Z881,(R (R Z5344 u32 32) u96 96),Z881,Z881⟩,⟨Z1831,(R Z6333 u44 44),Z1831,Z1831⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z336 7),Z4516,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1074,(R Z5479 u124 124),Z1074,Z1074⟩,⟨Z2036,Z6889,Z2036,Z2036⟩,(R u121 Z3060 121)⟩,⟨⟨Z500,(R (R Z4953 u32 32) u96 96),Z500,Z500⟩,⟨(R u121 Z1277 121),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,(R Z7481 u52 52),Z2238,Z2238⟩,Z3472⟩,⟨⟨Z666,(R (R Z5122 u32 32) u96 96),Z666,Z666⟩,⟨(R (R Z1497 u94 94) u125 125),Z5708,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2522 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R Z5210 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1595 127),Z5755,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2613⟩,⟨⟨Z267,Z4200,Z267,Z267⟩,⟨Z954,(R Z5380 u124 124),Z954,Z954⟩,⟨Z1914,Z6716,Z1914,Z1914⟩,(R u127 Z2866 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z4771 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5521 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R (R Z6955 u44 44) u82 82),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u28 Z552 28),(R (R Z4995 u100 100) u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1349 28),(R (R Z5628 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2339,Z7777,Z2339,Z2339⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R (R Z5243 u32 32) u96 96),Z771,Z771⟩,⟨Z1723,(R Z5805 u124 124),Z1723,Z1723⟩,Z2652⟩,⟨⟨(R u7 Z302 7),(R (R Z4370 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z982,(R (R (R Z5431 u32 32) u96 96) u100 100),Z982,Z982⟩,⟨(R (R Z1973 u98 98) u118 118),Z6788,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u57 Z2944 57)⟩,⟨⟨Z453,(R (R (R Z4831 u32 32) u96 96) u112 112),Z453,Z453⟩,⟨(R u71 Z1175 71),Z5560,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u44 44),(R (R Z7168 u44 44) u52 52),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3359⟩,⟨⟨(R Z595 u92 92),(R Z5034 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1393,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),Z1393,Z1393⟩,⟨Z2401,(R Z7832 u52 52),Z2401,Z2401⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3840,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u1 Z823 1),(R (R Z5314 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,(R (R Z5845 u112 112) u124 124),Z1802,Z1802⟩,(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨⟨(R u71 Z324 71),(R (R Z4448 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,Z5454,Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R Z6867 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨Z483,Z4907,Z483,Z483⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2222,Z7365,Z2222,Z2222⟩,Z3445⟩,⟨⟨Z641,(R Z5100 u124 124),Z641,Z641⟩,⟨Z1461,(R Z5681 u100 100),Z1461,Z1461⟩,(R u127 Z2446 127),Z3665⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,⟨Z888,(R (R Z5348 u32 32) u96 96),Z888,Z888⟩,⟨Z1874,(R (R Z6395 u52 52) u82 82),Z1874,Z1874⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4584 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1078,(R (R Z5492 u112 112) u124 124),Z1078,Z1078⟩,⟨Z2044,Z6894,Z2044,Z2044⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z517,(R Z4959 u112 112),Z517,Z517⟩,⟨Z1288,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2272,(R (R Z7548 u44 44) u82 82),Z2272,Z2272⟩,Z3498⟩,⟨⟨Z683,(R Z5127 u100 100),Z683,Z683⟩,⟨(R u62 Z1509 62),Z5713,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2542 121),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z5218,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5768 u112 112),Z1659,Z1659⟩,(R Z2634 u52 52)⟩,⟨⟨Z286,Z4260,Z286,Z286⟩,⟨Z966,(R Z5395 u124 124),Z966,Z966⟩,⟨Z1923,(R Z6727 u44 44),Z1923,Z1923⟩,Z2888⟩,⟨⟨(R u65 Z418 65),Z4795,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R Z5526 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z7014 u52 52) u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨(R u28 Z563 28),Z5008,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1359,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1359,Z1359⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7806 u52 52) u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z783 u32 32),(R Z5248 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,(R Z5812 u124 124),Z1729,Z1729⟩,Z2658⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1003,(R (R Z5435 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1977,(R Z6814 u44 44),Z1977,Z1977⟩,(R u57 Z2948 57)⟩,⟨⟨Z467,(R (R (R Z4835 u32 32) u96 96) u120 120),Z467,Z467⟩,⟨Z1195,(R (R Z5570 u112 112) u124 124),Z1195,Z1195⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7266 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z602,(R (R Z5039 u112 112) u120 120),Z602,Z602⟩,⟨(R u28 Z1402 28),(R Z5658 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2406,(R (R Z7851 u44 44) u52 52),Z2406,Z2406⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z5325 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),(R Z5858 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2738⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,Z5459,Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R Z6876 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z487,(R (R Z4924 u32 32) u96 96),Z487,Z487⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R Z7384 u44 44),Z2228,Z2228⟩,Z3451⟩,⟨⟨Z649,(R Z5113 u124 124),Z649,Z649⟩,⟨Z1471,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1471,Z1471⟩,(R (R Z2475 u44 44) u64 64),Z3674⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z3997 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z926,(R Z5353 u100 100),Z926,Z926⟩,⟨Z1893,(R Z6519 u44 44),Z1893,Z1893⟩,Z2829⟩,⟨⟨(R u71 Z361 71),(R (R Z4668 u112 112) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1090,(R (R Z5506 u120 120) u124 124),Z1090,Z1090⟩,⟨Z2053,Z6898,Z2053,Z2053⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩,⟨⟨Z525,Z4975,Z525,Z525⟩,⟨(R u28 Z1300 28),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7608 u44 44) u98 98),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3505⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5146 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R Z5723 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2550 121),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R Z5170 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R (R Z5735 u112 112) u120 120),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,(R (R Z2582 u52 52) u54 54)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4070 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,Z5365,Z942,Z942⟩,⟨Z1899,(R Z6675 u44 44),Z1899,Z1899⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z366 71),(R Z4716 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5513 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6912,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z540,(R (R Z4983 u32 32) u96 96),Z540,Z540⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5620 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2310,(R Z7671 u52 52),Z2310,Z2310⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R (R Z5236 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2643⟩,⟨⟨Z291,Z4284,Z291,Z291⟩,⟨Z971,(R Z5410 u124 124),Z971,Z971⟩,⟨Z1937,Z6759,Z1937,Z1937⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4813 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z5540 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z7060 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨Z579,Z5017,Z579,Z579⟩,⟨Z1385,(R (R Z5639 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u62 Z2358 62),(R (R Z7815 u52 52) u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5282 u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1773,(R Z5826 u124 124),Z1773,Z1773⟩,Z2663⟩,⟨⟨(R u7 Z316 7),(R (R Z4433 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1019 u82 82),(R (R (R Z5440 u32 32) u96 96) u120 120),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u7 Z1990 7),Z6851,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z476,Z4863,Z476,Z476⟩,⟨(R Z1207 u32 32),(R Z5582 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u44 44),(R Z7285 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3422⟩,⟨⟨Z621,Z5059,Z621,Z621⟩,⟨(R u28 Z1410 28),(R Z5666 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2427 u63 63),Z3651⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z875,(R (R Z5341 u32 32) u96 96),Z875,Z875⟩,⟨Z1819,Z6029,Z1819,Z1819⟩,Z2758⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1070,(R Z5471 u124 124),Z1070,Z1070⟩,⟨Z2024,Z6886,Z2024,Z2024⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z492,Z4947,Z492,Z492⟩,⟨(R u121 Z1271 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z7461 u98 98),Z2235,Z2235⟩,Z3458⟩,⟨⟨Z654,(R (R Z5119 u32 32) u96 96),Z654,Z654⟩,⟨Z1490,(R (R Z5699 u100 100) u120 120),Z1490,Z1490⟩,(R u57 Z2509 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z720 7),(R (R Z5195 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z5745 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4139 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z948,(R Z5375 u112 112),Z948,Z948⟩,⟨Z1905,(R Z6703 u52 52),Z1905,Z1905⟩,Z2863⟩,⟨⟨(R u71 Z370 71),Z4747,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R Z5517 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z6928 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3256 127)⟩,⟨⟨Z545,(R (R Z4987 u32 32) u96 96),Z545,Z545⟩,⟨(R u28 Z1344 28),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2320,(R Z7769 u98 98),Z2320,Z2320⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z762,(R (R (R Z5240 u32 32) u96 96) u112 112),Z762,Z762⟩,⟨(R Z1706 u98 98),(R Z5794 u124 124),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2647⟩,⟨⟨Z295,(R (R Z4319 u32 32) u96 96),Z295,Z295⟩,⟨Z976,Z5421,Z976,Z976⟩,⟨(R Z1950 u54 54),(R Z6775 u44 44),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨Z440,(R (R Z4828 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5556 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u44 44),Z7075,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3353⟩,⟨⟨Z587,Z5031,Z587,Z587⟩,⟨(R Z1390 u92 92),(R (R (R Z5644 u32 32) u96 96) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2365 62),(R Z7825 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R Z5301 u124 124),Z811,Z811⟩,⟨Z1788,(R (R Z5835 u120 120) u124 124),Z1788,Z1788⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨(R u71 Z320 71),(R (R Z4440 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,(R (R Z5447 u100 100) u112 112),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z6859 u44 44) u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z480,(R Z4896 u124 124),Z480,Z480⟩,⟨(R Z1231 u120 120),(R (R (R Z5589 u32 32) u96 96) u100 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2217,(R Z7303 u44 44),Z2217,Z2217⟩,Z3428⟩,⟨⟨Z631,(R Z5086 u124 124),Z631,Z631⟩,⟨Z1450,(R Z5674 u100 100),Z1450,Z1450⟩,(R u127 Z2441 127),Z3658⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z882,(R (R (R Z5345 u32 32) u96 96) u112 112),Z882,Z882⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6335 u44 44),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4524,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1075,(R Z5481 u112 112),Z1075,Z1075⟩,⟨Z2038,Z6890,Z2038,Z2038⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨Z503,Z4955,Z503,Z503⟩,⟨(R u121 Z1279 121),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R (R Z7484 u44 44) u52 52),Z2239,Z2239⟩,Z3473⟩,⟨⟨Z675,(R (R Z5123 u32 32) u96 96),Z675,Z675⟩,⟨(R (R Z1498 u94 94) u125 125),Z5709,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2535 121),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z5211,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),(R Z5759 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2629⟩,⟨⟨Z268,(R (R Z4204 u32 32) u96 96),Z268,Z268⟩,⟨Z958,(R Z5388 u124 124),Z958,Z958⟩,⟨Z1919,(R Z6723 u98 98),Z1919,Z1919⟩,(R u127 Z2868 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4786 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5522 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6987,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨(R u28 Z554 28),Z5002,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1352,(R (R (R Z5629 u32 32) u96 96) u120 120),Z1352,Z1352⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7789 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z773,(R (R (R Z5244 u32 32) u96 96) u120 120),Z773,Z773⟩,⟨Z1724,Z5807,Z1724,Z1724⟩,Z2655⟩,⟨⟨(R u7 Z304 7),(R (R Z4372 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z984 28),(R (R Z5432 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6789 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2945 57)⟩,⟨⟨Z456,(R (R Z4832 u32 32) u96 96),Z456,Z456⟩,⟨Z1182,Z5562,Z1182,Z1182⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7198 u44 44),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3373⟩,⟨⟨(R Z597 u92 92),(R Z5036 u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1396 28),(R Z5653 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,(R (R Z7838 u44 44) u52 52),Z2402,Z2402⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z5315 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R (R Z5848 u112 112) u124 124),Z1803,Z1803⟩,(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨⟨(R u71 Z325 71),(R (R Z4450 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,Z5456,Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z6869,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z484,(R (R Z4908 u32 32) u96 96),Z484,Z484⟩,⟨Z1235,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2223,(R Z7366 u44 44),Z2223,Z2223⟩,Z3446⟩,⟨⟨Z644,(R (R Z5102 u32 32) u96 96),Z644,Z644⟩,⟨Z1464,(R Z5682 u100 100),Z1464,Z1464⟩,(R Z2449 u112 112),Z3666⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,⟨Z917,(R (R (R Z5349 u32 32) u96 96) u120 120),Z917,Z917⟩,⟨Z1879,(R Z6443 u52 52),Z1879,Z1879⟩,Z2825⟩,⟨⟨(R u7 Z342 7),(R Z4616 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5494,Z1079,Z1079⟩,⟨Z2047,Z6895,Z2047,Z2047⟩,(R u62 Z3182 62)⟩,⟨⟨Z518,Z4960,Z518,Z518⟩,⟨(R u28 Z1290 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z7562 u44 44) u52 52) u82 82),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3500⟩,⟨⟨(R Z699 u94 94),(R Z5128 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1510 62),(R Z5714 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2544 121),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z742 71),(R Z5220 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5769 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2635 u52 52)⟩,⟨⟨Z287,(R (R Z4261 u32 32) u96 96),Z287,Z287⟩,⟨Z967,(R Z5398 u112 112),Z967,Z967⟩,⟨Z1924,Z6732,Z1924,Z1924⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4797 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5527 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z7020 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322⟩,⟨⟨Z573,(R Z5010 u124 124),Z573,Z573⟩,⟨Z1360,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1360,Z1360⟩,⟨(R Z2347 u125 125),(R (R Z7808 u44 44) u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R Z5250 u100 100),Z785,Z785⟩,⟨Z1730,(R (R Z5814 u120 120) u124 124),Z1730,Z1730⟩,Z2659⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1006,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1006,Z1006⟩,⟨(R u7 Z1981 7),(R Z6816 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z469,(R (R (R Z4836 u32 32) u96 96) u124 124),Z469,Z469⟩,⟨Z1198,Z5573,Z1198,Z1198⟩,⟨Z2189,(R Z7267 u98 98),Z2189,Z2189⟩,Z3385⟩,⟨⟨Z605,(R (R Z5040 u112 112) u124 124),Z605,Z605⟩,⟨(R u28 Z1403 28),(R (R Z5660 u100 100) u120 120),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2408,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5327 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),(R (R Z5860 u120 120) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4460 u32 32) u96 96) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,Z5465,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R (R Z6879 u44 44) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z488,(R (R Z4939 u32 32) u96 96),Z488,Z488⟩,⟨(R u57 Z1251 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,(R Z7390 u52 52),Z2230,Z2230⟩,Z3452⟩,⟨⟨Z650,(R (R (R Z5115 u32 32) u96 96) u100 100),Z650,Z650⟩,⟨Z1472,(R Z5693 u100 100),Z1472,Z1472⟩,(R (R Z2477 u44 44) u64 64),Z3675⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z3998 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z935,(R Z5354 u100 100),Z935,Z935⟩,⟨Z1894,(R Z6587 u44 44),Z1894,Z1894⟩,Z2831⟩,⟨⟨(R u71 Z362 71),(R Z4685 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1101 u54 54),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2054,(R Z6899 u52 52),Z2054,Z2054⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z526,(R (R (R Z4979 u32 32) u96 96) u100 100),Z526,Z526⟩,⟨(R u28 Z1302 28),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z7610 u52 52) u98 98),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3506⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5150 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1553,(R Z5725 u112 112),Z1553,Z1553⟩,(R u121 Z2551 121),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R Z5181 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5736 u112 112) u124 124),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5368,Z943,Z943⟩,⟨Z1900,(R Z6683 u52 52),Z1900,Z1900⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z367 71),(R (R Z4724 u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6924 u98 98),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z541,(R (R (R Z4984 u32 32) u96 96) u112 112),Z541,Z541⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5621 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2313,(R (R Z7683 u44 44) u52 52),Z2313,Z2313⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),(R (R Z5237 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5781 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2644⟩,⟨⟨Z292,(R Z4308 u124 124),Z292,Z292⟩,⟨(R u28 Z972 28),(R Z5413 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1945 u54 54),(R Z6760 u44 44),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z430 65),Z4822,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5543,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨Z581,(R Z5018 u120 120),Z581,Z581⟩,⟨Z1387,(R (R (R Z5640 u32 32) u96 96) u120 120),Z1387,Z1387⟩,⟨(R u62 Z2360 62),(R (R Z7817 u52 52) u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5283 u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,Z2664⟩,⟨⟨(R u7 Z317 7),(R (R Z4434 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u7 Z1992 7),(R Z6852 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z477,Z4864,Z477,Z477⟩,⟨Z1209,(R (R Z5584 u120 120) u124 124),Z1209,Z1209⟩,⟨(R Z2212 u44 44),(R (R Z7288 u44 44) u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3424⟩,⟨⟨Z625,(R (R Z5060 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1414 28),(R Z5667 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2438,Z3653⟩⟩,⟨⟨⟨Z155,Z3873,Z155,Z155⟩,⟨Z877,(R (R Z5342 u32 32) u96 96),Z877,Z877⟩,⟨Z1822,Z6031,Z1822,Z1822⟩,Z2761⟩,⟨⟨Z334,(R Z4500 u100 100),Z334,Z334⟩,⟨Z1072,(R Z5474 u112 112),Z1072,Z1072⟩,⟨Z2030,(R Z6887 u82 82),Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨Z493,Z4948,Z493,Z493⟩,⟨(R u121 Z1274 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,(R Z7463 u98 98),Z2236,Z2236⟩,Z3469⟩,⟨⟨Z657,(R (R (R Z5120 u32 32) u96 96) u112 112),Z657,Z657⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5700 u100 100) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2512 57),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),(R Z5206 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),(R Z5748 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4140 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z950,Z5377,Z950,Z950⟩,⟨Z1909,Z6713,Z1909,Z1909⟩,Z2864⟩,⟨⟨Z386,(R Z4749 u124 124),Z386,Z386⟩,⟨(R u7 Z1135 7),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6938 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3257 127)⟩,⟨⟨Z546,(R (R (R Z4988 u32 32) u96 96) u120 120),Z546,Z546⟩,⟨(R u28 Z1346 28),(R (R Z5626 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2332,(R Z7771 u98 98),Z2332,Z2332⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z765,(R (R Z5241 u32 32) u96 96),Z765,Z765⟩,⟨Z1717,(R Z5796 u112 112),Z1717,Z1717⟩,Z2649⟩,⟨⟨Z296,(R (R Z4320 u32 32) u96 96),Z296,Z296⟩,⟨(R u28 Z978 28),Z5423,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,(R Z6785 u98 98),Z1954,Z1954⟩,(R u57 Z2942 57)⟩,⟨⟨Z447,(R (R Z4829 u32 32) u96 96),Z447,Z447⟩,⟨(R u71 Z1172 71),(R Z5557 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u44 44),(R Z7078 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3355⟩,⟨⟨Z590,Z5032,Z590,Z590⟩,⟨(R Z1391 u92 92),(R (R (R Z5645 u32 32) u96 96) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2367 62),(R Z7827 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z5305 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5841 u112 112) u124 124),Z1790,Z1790⟩,(R (R Z2714 u120 120) u124 124)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R Z5449 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R Z6861 u52 52) u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z481,(R (R Z4901 u120 120) u124 124),Z481,Z481⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2219,(R Z7328 u44 44),Z2219,Z2219⟩,Z3430⟩,⟨⟨Z632,Z5088,Z632,Z632⟩,⟨Z1455,(R (R Z5677 u100 100) u120 120),Z1455,Z1455⟩,(R u127 Z2443 127),Z3661⟩⟩,⟨⟨⟨Z166,Z3877,Z166,Z166⟩,⟨Z883,(R (R Z5346 u32 32) u96 96),Z883,Z883⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6343 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z339 7),(R Z4528 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨Z2041,Z6892,Z2041,Z2041⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z514,Z4956,Z514,Z514⟩,⟨(R u121 Z1280 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R (R Z7499 u52 52) u82 82),Z2240,Z2240⟩,Z3488⟩,⟨⟨Z677,(R (R (R Z5124 u32 32) u96 96) u120 120),Z677,Z677⟩,⟨(R Z1499 u125 125),(R Z5710 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2538 121),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z5214,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),(R Z5761 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2632⟩,⟨⟨Z270,Z4220,Z270,Z270⟩,⟨Z961,(R Z5390 u112 112),Z961,Z961⟩,⟨Z1920,Z6725,Z1920,Z1920⟩,(R u127 Z2869 127)⟩,⟨⟨(R u1 Z398 1),(R Z4792 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5524 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z7005 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨Z557,Z5004,Z557,Z557⟩,⟨Z1353,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1353,Z1353⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7799 u44 44) u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,(R (R (R Z5245 u32 32) u96 96) u124 124),Z776,Z776⟩,⟨Z1726,(R Z5809 u124 124),Z1726,Z1726⟩,Z2656⟩,⟨⟨(R u7 Z305 7),Z4392,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z987 28),(R (R Z5433 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z6798 u82 82) u98 98),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,(R (R Z4833 u32 32) u96 96),Z459,Z459⟩,⟨Z1186,(R Z5564 u124 124),Z1186,Z1186⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7225 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3375⟩,⟨⟨(R Z598 u92 92),(R Z5037 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1397 28),(R Z5655 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2403,(R (R Z7844 u44 44) u52 52),Z2403,Z2403⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z5318,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1805,Z1805⟩,Z2719⟩,⟨⟨(R u71 Z326 71),(R (R Z4451 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5457 u112 112),Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z6872 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z485,Z4911,Z485,Z485⟩,⟨(R u57 Z1239 57),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R (R Z7375 u52 52) u98 98),Z2224,Z2224⟩,Z3447⟩,⟨⟨Z646,Z5107,Z646,Z646⟩,⟨Z1469,(R (R Z5685 u100 100) u124 124),Z1469,Z1469⟩,Z2463,Z3670⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3922 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z921,(R (R (R Z5350 u32 32) u96 96) u124 124),Z921,Z921⟩,⟨Z1885,Z6513,Z1885,Z1885⟩,Z2826⟩,⟨⟨(R u7 Z343 7),(R Z4624 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1081,(R Z5497 u124 124),Z1081,Z1081⟩,⟨Z2050,Z6896,Z2050,Z2050⟩,(R u62 Z3183 62)⟩,⟨⟨Z519,(R Z4964 u124 124),Z519,Z519⟩,⟨(R u28 Z1291 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7586 u52 52),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3501⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5136 u100 100) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R Z5715 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2547 121),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R (R Z5222 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R Z5771 u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2637 u52 52)⟩,⟨⟨Z288,(R (R Z4262 u32 32) u96 96),Z288,Z288⟩,⟨Z968,(R (R Z5401 u112 112) u124 124),Z968,Z968⟩,⟨Z1925,Z6733,Z1925,Z1925⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4800 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5529 u100 100) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z7027 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3324⟩,⟨⟨Z574,Z5013,Z574,Z574⟩,⟨Z1378,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),Z1378,Z1378⟩,⟨(R u62 Z2351 62),(R (R Z7810 u52 52) u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,(R Z5252 u100 100),Z795,Z795⟩,⟨Z1734,(R Z5819 u112 112),Z1734,Z1734⟩,Z2660⟩,⟨⟨(R u7 Z312 7),(R (R Z4428 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1015,(R (R Z5437 u32 32) u96 96),Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z6827 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z470,Z4849,Z470,Z470⟩,⟨(R Z1203 u32 32),(R Z5575 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2200,(R (R Z7270 u52 52) u98 98),Z2200,Z2200⟩,Z3386⟩,⟨⟨Z609,(R Z5045 u124 124),Z609,Z609⟩,⟨(R u28 Z1404 28),(R (R Z5661 u100 100) u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2423,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z859 u82 82),Z5332,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1815 u100 100),(R Z5864 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,(R Z5466 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z6883 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z489,Z4942,Z489,Z489⟩,⟨(R u121 Z1265 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R (R Z7393 u44 44) u52 52),Z2232,Z2232⟩,Z3454⟩,⟨⟨Z651,(R (R Z5116 u32 32) u96 96),Z651,Z651⟩,⟨Z1484,(R (R Z5695 u100 100) u120 120),Z1484,Z1484⟩,(R Z2478 u64 64),Z3677⟩⟩,⟨⟨⟨Z194,(R (R Z3999 u32 32) u96 96),Z194,Z194⟩,⟨Z938,(R Z5355 u100 100),Z938,Z938⟩,⟨Z1895,(R (R Z6615 u44 44) u98 98),Z1895,Z1895⟩,Z2832⟩,⟨⟨(R u71 Z363 71),(R Z4687 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R (R Z5510 u32 32) u96 96),Z1105,Z1105⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6900,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z529,(R (R Z4980 u32 32) u96 96),Z529,Z529⟩,⟨Z1305,(R (R Z5617 u32 32) u96 96),Z1305,Z1305⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7623 u44 44),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3517⟩,⟨⟨Z705,(R Z5155 u124 124),Z705,Z705⟩,⟨Z1564,(R Z5730 u124 124),Z1564,Z1564⟩,Z2560,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R Z5185 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5741 u124 124),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R (R Z2586 u52 52) u54 54)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z945,(R Z5370 u120 120),Z945,Z945⟩,⟨Z1902,(R (R Z6695 u44 44) u52 52),Z1902,Z1902⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z368 71),(R (R Z4738 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5515 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6925,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u127 Z3254 127)⟩,⟨⟨Z543,(R (R Z4985 u32 32) u96 96),Z543,Z543⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R Z5622 u32 32) u96 96) u120 120),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2316,(R (R Z7708 u44 44) u98 98),Z2316,Z2316⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z754,(R (R Z5238 u32 32) u96 96),Z754,Z754⟩,⟨(R u65 Z1703 65),(R Z5784 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2645⟩,⟨⟨Z293,(R (R Z4317 u32 32) u96 96),Z293,Z293⟩,⟨Z973,(R (R Z5415 u120 120) u124 124),Z973,Z973⟩,⟨(R Z1948 u54 54),Z6764,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5547,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R Z7064 u44 44),Z2145,Z2145⟩,Z3351⟩,⟨⟨Z583,(R Z5019 u124 124),Z583,Z583⟩,⟨(R Z1388 u92 92),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2362 62),(R Z7821 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5290 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1782,(R Z5830 u124 124),Z1782,Z1782⟩,Z2665⟩,⟨⟨(R u71 Z318 71),(R (R Z4436 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5445 u100 100),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1993 7),(R Z6857 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z478,(R Z4866 u124 124),Z478,Z478⟩,⟨Z1220,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1220,Z1220⟩,⟨(R Z2213 u44 44),(R Z7299 u98 98),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3425⟩,⟨⟨Z628,(R Z5071 u124 124),Z628,Z628⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5669 u100 100) u120 120),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R u127 Z2439 127),Z3654⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨Z879,(R (R Z5343 u32 32) u96 96),Z879,Z879⟩,⟨Z1825,Z6083,Z1825,Z1825⟩,Z2764⟩,⟨⟨(R u7 Z335 7),(R (R Z4508 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1073,Z5476,Z1073,Z1073⟩,⟨Z2035,Z6888,Z2035,Z2035⟩,(R u121 Z3059 121)⟩,⟨⟨Z499,(R Z4950 u124 124),Z499,Z499⟩,⟨(R u121 Z1276 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z7469,Z2237,Z2237⟩,Z3471⟩,⟨⟨Z663,(R (R Z5121 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5705 u100 100) u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2518 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R (R Z5209 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),(R (R Z5750 u120 120) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122)⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨Z952,Z5378,Z952,Z952⟩,⟨Z1911,Z6715,Z1911,Z1911⟩,(R u127 Z2865 127)⟩,⟨⟨Z387,(R (R Z4755 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6939,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z551,(R (R (R Z4989 u32 32) u96 96) u124 124),Z551,Z551⟩,⟨(R u28 Z1347 28),(R (R Z5627 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,(R (R Z7774 u52 52) u98 98),Z2336,Z2336⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z769,(R (R Z5242 u32 32) u96 96),Z769,Z769⟩,⟨Z1720,(R (R Z5800 u112 112) u124 124),Z1720,Z1720⟩,Z2651⟩,⟨⟨Z298,(R Z4344 u112 112),Z298,Z298⟩,⟨(R u28 Z981 28),(R Z5429 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6786,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u57 Z2943 57)⟩,⟨⟨Z452,(R (R Z4830 u32 32) u96 96),Z452,Z452⟩,⟨(R u71 Z1174 71),(R Z5559 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z7158,Z2161,Z2161⟩,Z3357⟩,⟨⟨(R Z593 u92 92),(R Z5033 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2368 62),(R (R Z7828 u44 44) u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z5308 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5843 u112 112),Z1791,Z1791⟩,(R (R Z2715 u100 100) u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R (R Z5452 u100 100) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z6865 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z482,Z4904,Z482,Z482⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R (R Z5591 u32 32) u96 96) u100 100) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2220,(R Z7339 u44 44),Z2220,Z2220⟩,Z3443⟩,⟨⟨Z635,(R (R Z5089 u32 32) u96 96),Z635,Z635⟩,⟨Z1458,(R (R Z5680 u100 100) u112 112),Z1458,Z1458⟩,(R u127 Z2444 127),Z3663⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,⟨Z885,(R (R Z5347 u32 32) u96 96),Z885,Z885⟩,⟨Z1871,(R (R Z6387 u44 44) u82 82),Z1871,Z1871⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4560,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R Z5488 u112 112),Z1077,Z1077⟩,⟨Z2042,(R Z6893 u98 98),Z2042,Z2042⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z515,Z4958,Z515,Z515⟩,⟨Z1282,(R (R Z5609 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2241,(R (R Z7520 u52 52) u82 82),Z2241,Z2241⟩,Z3489⟩,⟨⟨Z680,(R (R (R Z5125 u32 32) u96 96) u124 124),Z680,Z680⟩,⟨(R u62 Z1507 62),Z5712,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 Z2541 121),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R Z5215 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),(R Z5766 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2633⟩,⟨⟨Z272,(R Z4248 u124 124),Z272,Z272⟩,⟨Z964,Z5393,Z964,Z964⟩,⟨Z1921,Z6726,Z1921,Z1921⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z7012 u44 44) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3320⟩,⟨⟨(R u28 Z558 28),Z5006,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1358,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7801 u52 52) u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z779 u32 32),(R Z5247 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1727,(R Z5811 u120 120),Z1727,Z1727⟩,Z2657⟩,⟨⟨(R u7 Z306 7),(R Z4416 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,(R (R Z5434 u32 32) u96 96),Z1002,Z1002⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z6804 u52 52) u82 82),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨Z460,(R (R Z4834 u32 32) u96 96),Z460,Z460⟩,⟨Z1189,(R Z5567 u112 112),Z1189,Z1189⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7265 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z599,(R Z5038 u112 112),Z599,Z599⟩,⟨(R u28 Z1398 28),(R Z5657 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2405,(R Z7846 u52 52),Z2405,Z2405⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z5320 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z5855 u124 124),Z1808,Z1808⟩,Z2735⟩,⟨⟨(R u71 Z327 71),(R (R Z4454 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,Z5458,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z6874 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z486,(R Z4914 u112 112),Z486,Z486⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5595 u32 32) u96 96) u100 100) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z7379 u44 44),Z2226,Z2226⟩,Z3449⟩,⟨⟨Z647,Z5111,Z647,Z647⟩,⟨Z1470,(R (R Z5688 u100 100) u112 112),Z1470,Z1470⟩,Z2469,Z3672⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3927 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z924,(R Z5352 u100 100),Z924,Z924⟩,⟨Z1888,Z6515,Z1888,Z1888⟩,Z2828⟩,⟨⟨(R u7 Z344 7),(R Z4644 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1087,(R Z5501 u124 124),Z1087,Z1087⟩,⟨Z2052,(R Z6897 u44 44),Z2052,Z2052⟩,(R u62 Z3193 62)⟩,⟨⟨Z522,(R (R Z4966 u32 32) u96 96),Z522,Z522⟩,⟨(R u28 Z1299 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7603 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3503⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5140,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),Z5719,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2548 121),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z5227,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5772 u112 112) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2640⟩,⟨⟨Z289,(R (R Z4263 u32 32) u96 96),Z289,Z289⟩,⟨Z969,(R Z5406 u124 124),Z969,Z969⟩,⟨Z1928,(R Z6756 u98 98),Z1928,Z1928⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4802,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R (R Z5530 u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z7029 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨Z576,Z5015,Z576,Z576⟩,⟨Z1381,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),Z1381,Z1381⟩,⟨(R u62 Z2354 62),(R (R (R Z7813 u44 44) u52 52) u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z805 u96 96),(R (R Z5256 u100 100) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1735,(R (R Z5820 u112 112) u120 120),Z1735,Z1735⟩,Z2661⟩,⟨⟨(R u7 Z314 7),(R (R Z4430 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5438 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u7 Z1986 7),(R Z6848 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z472,Z4853,Z472,Z472⟩,⟨Z1205,(R Z5579 u124 124),Z1205,Z1205⟩,⟨Z2206,Z7273,Z2206,Z2206⟩,Z3388⟩,⟨⟨Z615,(R Z5049 u124 124),Z615,Z615⟩,⟨(R u28 Z1408 28),(R Z5664 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2425 u63 63),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R Z5338 u124 124),Z869,Z869⟩,⟨(R Z1816 u100 100),(R (R Z5866 u120 120) u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,Z5467,Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z490,Z4944,Z490,Z490⟩,⟨(R u121 Z1268 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z7394 u44 44),Z2233,Z2233⟩,Z3455⟩,⟨⟨Z652,(R (R Z5117 u32 32) u96 96),Z652,Z652⟩,⟨Z1485,(R (R Z5696 u100 100) u124 124),Z1485,Z1485⟩,(R (R Z2480 u44 44) u64 64),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4000 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R Z5358 u100 100),Z940,Z940⟩,⟨Z1897,(R Z6639 u44 44),Z1897,Z1897⟩,Z2838⟩,⟨⟨(R u71 Z364 71),(R Z4688 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5511 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6909 u98 98),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z535,(R (R Z4981 u32 32) u96 96),Z535,Z535⟩,⟨Z1313,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2295,(R (R Z7628 u44 44) u52 52),Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u7 Z707 7),(R Z5163 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,(R Z5732 u112 112),Z1565,Z1565⟩,Z2570,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33354 ok33354)
