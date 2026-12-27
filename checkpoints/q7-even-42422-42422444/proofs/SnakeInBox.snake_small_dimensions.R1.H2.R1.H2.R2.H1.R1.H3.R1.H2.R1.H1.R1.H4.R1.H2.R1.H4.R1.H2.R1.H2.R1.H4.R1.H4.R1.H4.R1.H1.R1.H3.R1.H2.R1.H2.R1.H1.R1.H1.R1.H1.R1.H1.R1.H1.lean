import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38985 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342687) (lf 882796790993436680) (lf 155653)) (node (lf 1026915284114751620) (lf 864776896402423836) (lf 7305658340891777351716) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 1035940071326974006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143965709) (lf 116553870016519) (lf 7231817308207136849932) (lf 42333143965709)) (node (lf 130304007577765) (lf 12080021544) (lf 7674737348549831868472) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 12483117114) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040706222) (lf 1130511268944838682) (lf 16040706222) (lf 16040706222))) (node (node (lf 5704491029) (lf 102260621656075) (lf 828753594659684372) (lf 5704491029)) (node (lf 1387139475112755220) (lf 15435874344) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 963886882651390098) (lf 1026932872340865100) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 794689) (lf 1130517867088445482) (lf 794689) (lf 794689))) (node (node (lf 1279039888305586188) (lf 1117019160754192486) (lf 7231952421693516349462) (lf 1279039888305586188)) (node (lf 4362592305) (lf 11543642156) (lf 4362592305) (lf 4362592305)) (node (lf 123709622509781) (lf 7517061210) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309867) (lf 693631310173929480) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3539307) (lf 882806686598234120) (lf 1204359)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 8191327236412815376420) (lf 1035923583015338118)) (node (lf 12101460473106039078920) (lf 14362001462) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9003074083391570215076) (lf 1130534357749841932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980976582794) (lf 963864884028997643) (lf 7969786150348663422988) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 12482723880) (lf 7969930293024530235454) (lf 4228243495)) (node (lf 7449862223) (lf 125357211287616) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 134703462531104) (lf 2056437) (lf 2056437))) (node (node (lf 1543675913) (lf 1008916276754251848) (lf 1071957873766367252) (lf 1543675913)) (node (lf 31339772813353) (lf 837764092583657516) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 1117009263874228308) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 1103512762401538096) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 774704900767809564) (lf 8191327228716233981974) (lf 6375858207)) (node (lf 15235326147) (lf 7822320306140008218676) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275530) (lf 1035953266137808996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 101158828015624) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 936857579513495560) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 123155772080156) (lf 7305793449980110340134) (lf 10920724719606218145800)) (node (lf 99739700883462732043010058) (lf 7517061174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 134703462531092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302663) (lf 98965375369268) (lf 84664543035412) (lf 1302663)) (node (lf 26941055115281) (lf 1008918473160097832) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 9150548940839411433544) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 1130512369127571492) (lf 2007269) (lf 2007269))) (node (node (lf 5973155873) (lf 1008922873824018516) (lf 999917870841004052) (lf 5973155873)) (node (lf 136352328261812) (lf 8412580083304722071596) (lf 136352328261812) (lf 136352328261812)) (node (lf 119311441649815) (lf 136353669906516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 1130534361105285182) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 828752495148040224) (lf 2617548835)) (node (lf 125907840311491) (lf 8486466143189543338036) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 134700240912392) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211591) (lf 882787994900283400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2751537157) (lf 85767946993675) (lf 792710503452540940) (lf 2751537157)) (node (lf 837764100167843978) (lf 1008900880973791272) (lf 7969849220534656024624) (lf 837764100167843978)) (node (lf 1495239061920104516) (lf 918836585679126586) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 1130507970141470742) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 117656804573238) (lf 114354578259988) (lf 5436088337)) (node (lf 105564995944592) (lf 125351037190184) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 1117002666804641864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130777) (lf 1130512369261789222) (lf 16712130777) (lf 16712130777))) (node (node (lf 85232590957989897410068490) (lf 14362001419) (lf 6272631657866327261206) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 963864885774172204) (lf 1564735) (lf 1564735)) (node (lf 5973401685) (lf 126458199326806) (lf 5973401685) (lf 5973401685)) (node (lf 3178789) (lf 1130534361642156102) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 98966515908636) (lf 972878680487821344) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 1008908577555300406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212113) (lf 138001863180296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 111055640723464) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 1071947978161569800) (lf 286731)) (node (lf 30239321546787) (lf 7822320292945868685340) (lf 7305703376888051138596) (lf 30239321546787)) (node (lf 44535120453701) (lf 963886874261880886) (lf 44535120453701) (lf 44535120453701)) (node (lf 195719848542244) (lf 1103478675124649996) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000833945388945089052676) (lf 117656804573224) (lf 7969687071156861091852) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 6040240168) (lf 7674755362948341383224) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 7896107289032050409536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 1130525562596212762) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 102263910383674) (lf 999890383049900052) (lf 1237015)) (node (lf 134152566751396) (lf 917544) (lf 134152566751396) (lf 134152566751396)) (node (lf 1531272257522515988) (lf 1117004865827897420) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 1103483075587145776) (lf 3219847) (lf 3219847))) (node (node (lf 120956816408716) (lf 136348770959466) (lf 7969822184643240591382) (lf 120956816408716)) (node (lf 12953567416) (lf 954862082686631988) (lf 12953567416) (lf 12953567416)) (node (lf 136904298930391) (lf 8486529217773582450784) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 765688905285599240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3457393) (lf 972878680487821320) (lf 1335435)) (node (lf 26940786663461) (lf 116558702215196) (lf 6789194543922755797030) (lf 26940786663461)) (node (lf 119311039013063) (lf 737334) (lf 119311039013063) (lf 119311039013063)) (node (lf 13208400242012121219110) (lf 134701180551188) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 11543085067) (lf 82465519747092) (lf 385035)) (node (lf 11879702695) (lf 1035933474257109032) (lf 7969885260326791331908) (lf 11879702695)) (node (lf 16040730831) (lf 136352327729216) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 138003205521440) (lf 2056439) (lf 2056439))) (node (node (lf 3825475607) (lf 954875276826345483) (lf 891820483057057812) (lf 3825475607)) (node (lf 3825655849) (lf 1026915279751790636) (lf 3825655849) (lf 3825655849)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 1103496270263746616) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 954848888546983964) (lf 882790193923620890) (lf 12819095703)) (node (lf 14161633475) (lf 109963242962996) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 136354743648356) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 111055640625160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 972888576092618760) (lf 13221601413)) (node (lf 32438747488291) (lf 1035913683719208988) (lf 7969885243834116915238) (lf 32438747488291)) (node (lf 113813212455107) (lf 16643981366) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711999717) (lf 138002668584980) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695903) (lf 98963563118603) (lf 882790193923571732) (lf 1695903)) (node (lf 62126769446953) (lf 116554273030184) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487312) (lf 1117002666804461640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 1130525563267301412) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573028833030733832) (lf 1117009264881107028) (lf 7010456384819777716246) (lf 10330573028833030733832)) (node (lf 1531963) (lf 109962706092076) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 1117010363385856086) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522841) (lf 1103496271069052996) (lf 3522841) (lf 3522841))) (node (node (lf 6644097059) (lf 8486276978811053899804) (lf 828753594659684384) (lf 6644097059)) (node (lf 125908377215173) (lf 1116991671688183860) (lf 125908377215173) (lf 125908377215173)) (node (lf 123160269340830) (lf 16844587016) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408201) (lf 999881586956746760) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899282953) (lf 1026906486276390940) (lf 891789696731086860) (lf 4899282953)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 7453340390867895566392) (lf 26941055131661)) (node (lf 121510062301387) (lf 116560715481146) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307430383788) (lf 1130514567211335702) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027202705) (lf 123154631229494) (lf 747687700647411732) (lf 14027202705)) (node (lf 3959873587) (lf 737320) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8265096220299510841420) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 1130517866820010022) (lf 2056379) (lf 2056379))) (node (node (lf 6862900449933387776138) (lf 7114276875) (lf 6494001593950499291158) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 94565114265644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 5973401673) (lf 1117010363386036310) (lf 5973401673) (lf 5973401673)) (node (lf 3309861) (lf 1130522267282505802) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 1008892084880850972) (lf 999903577189629984) (lf 88253503491431971867082756)) (node (lf 56630687883331) (lf 12482723894) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958095064) (lf 138002265882632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490133) (lf 747687700647411720) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 936842186350477320) (lf 548899)) (node (lf 56628540153895) (lf 900805694897848348) (lf 7305739405685070168100) (lf 56628540153895)) (node (lf 44535120453641) (lf 116555749425206) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676963) (lf 1130511268005314572) (lf 15906676963) (lf 15906676963))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 882782497342226444) (lf 95118293082253)) (node (lf 1433647) (lf 7113981992) (lf 8781587028970692018232) (lf 1433647)) (node (lf 5436465223) (lf 116561118134336) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 134701314785312) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 1035933476472012864) (lf 936845484885409812) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 8412679184486756958292) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 1103490772168654896) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 136348770959472) (lf 8191210135125922136086) (lf 2214846487)) (node (lf 4765294659) (lf 98963563135028) (lf 4765294659) (lf 4765294659)) (node (lf 136903762026697) (lf 126458870415456) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 972854491231649800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3506547) (lf 891817184522125320) (lf 1597603)) (node (lf 26940786663433) (lf 963856089681149980) (lf 7231952430489609371686) (lf 26940786663433)) (node (lf 14564270277) (lf 123152819290166) (lf 14564270277) (lf 14564270277)) (node (lf 15504007335) (lf 138000118136852) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187979) (lf 900818890580885556) (lf 792716001010696212) (lf 1187979)) (node (lf 12819226795) (lf 954873077803057192) (lf 8191264204709729747014) (lf 12819226795)) (node (lf 14966972615) (lf 7896161336625625464904) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 5973155863) (lf 112157300195339) (lf 1071964470836232212) (lf 5973155863)) (node (lf 3825639465) (lf 7379535393577343860780) (lf 3825639465) (lf 3825639465)) (node (lf 103367511405016791359471638) (lf 125358553464916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 1130525564609478712) (lf 3162383) (lf 3162383))) (node (node (lf 4362346525) (lf 1035913683047612444) (lf 7305658335394219212826) (lf 4362346525)) (node (lf 46734412161093) (lf 8412670159695316156468) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 136354877866086) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 130849265844232) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 837755301926486044) (lf 999917870841004040) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1116978477548830748) (lf 8781623047872106397734) (lf 90068884478223274941366282)) (node (lf 113263389532298) (lf 8265006138411358617658) (lf 113263389532298) (lf 113263389532298)) (node (lf 16644882660) (lf 138004682096660) (lf 16644882660) (lf 16644882660))) (node (node (lf 1140957193) (lf 102258474139659) (lf 90162369658900) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 116555346772008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573325) (lf 9150593976835685220424) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 1130496976098770982) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 117653784674315) (lf 828744798566613014) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 954857685043019820) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571222) (lf 1008923971389489238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 1103512763743715396) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 810733698457960476) (lf 1071950177184858144) (lf 15235063971)) (node (lf 117111747289221) (lf 9150611980239078457396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 137999849668616) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 972862187813158920) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 98965106622504) (lf 999876089398591500) (lf 221195)) (node (lf 1351106279510458380) (lf 900818886352863272) (lf 8781505964177399201848) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 102261695660090) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 1130534358420930582) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 136348770959414) (lf 855774093314916372) (lf 1812127763)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8412679180088710447180) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 1130534359494672422) (lf 2007261) (lf 2007261))) (node (node (lf 837756402512576650) (lf 1035951068658057312) (lf 7969741119849947774998) (lf 837756402512576650)) (node (lf 864796144299262110) (lf 1008900882047959084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288981) (lf 1035951066443415642) (lf 6510288981) (lf 6510288981)) (node (lf 3260711) (lf 1103512764549021776) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 10469425180) (lf 999906875724562464) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 12885426230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 138003608223752) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 882795691481792520) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 891809487940616200) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 918820093407363100) (lf 8781505953182282924068) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1026938369496236086) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1103496267310956556) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 136348770959400) (lf 7969732107153134878732) (lf 112711552966797)) (node (lf 7449485359) (lf 102260621656104) (lf 7305793463174249873470) (lf 7449485359)) (node (lf 6375989323) (lf 12885639232) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 134702522892320) (lf 811059) (lf 811059))) (node (node (lf 117657878806662) (lf 954873077803057163) (lf 882806686598234132) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 9150548947436481200212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 1130517867491098672) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 16643981319) (lf 7674737329858134196246) (lf 4228112411)) (node (lf 6644359235) (lf 7379562419573154644020) (lf 6644359235) (lf 6644359235)) (node (lf 1117015867454570696) (lf 1117015860944175200) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3391797) (lf 90162369560584) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 891820483057057800) (lf 1409359877)) (node (lf 31338833158153) (lf 10469720092) (lf 8781478932684030279718) (lf 31338833158153)) (node (lf 50032947060803) (lf 125351842578486) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781959) (lf 138001057775636) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695889) (lf 963869285364187188) (lf 891795194289242132) (lf 1695889)) (node (lf 16040583343) (lf 109958679560232) (lf 8781650087062056714310) (lf 16040583343)) (node (lf 1712209) (lf 9150539933640156676168) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1103483074781839396) (lf 1859763) (lf 1859763))) (node (node (lf 3825377289) (lf 963886877550231636) (lf 1071967769371164692) (lf 3825377289)) (node (lf 8120705081) (lf 102266124582956) (lf 8120705081) (lf 8120705081)) (node (lf 122610110881991) (lf 1117009263874359380) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 1130514569895690302) (lf 3293455) (lf 3293455))) (node (node (lf 4362346513) (lf 6641602571436743295004) (lf 7674674281662374150170) (lf 4362346513)) (node (lf 97926090784102505085681668) (lf 9150539922645040398388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 134699569741832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 747680004065902600) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 76967961591820) (lf 1237127)) (node (lf 102815948431523) (lf 837764092583575592) (lf 7010591507102250238000) (lf 102815948431523)) (node (lf 44535388921925) (lf 900822186095870010) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 1130494776001740822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 109955995058187) (lf 101158828113940) (lf 2214731785)) (node (lf 864788446912544912) (lf 117653784674344) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 126457259802696) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 1130507971215212582) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 1035945571099918422) (lf 936831191234117654) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 116559775957036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 1026938369899003990) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 1130517868967493702) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 8486313007608072929308) (lf 882806686598234144) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 12080513076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 134702522892296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 101158828113928) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1269899) (lf 105562176487464) (lf 6493929530858903093260) (lf 1269899)) (node (lf 97318390292621) (lf 1008905279020367912) (lf 7969876246530466807864) (lf 97318390292621)) (node (lf 121510062301325) (lf 125356808634426) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 1130496975293464602) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013756563) (lf 954865381221548043) (lf 972867685371379732) (lf 12013756563)) (node (lf 1387139475112869924) (lf 125351842578472) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 13690945612) (lf 14295916739) (lf 14295916739)) (node (lf 991329) (lf 1130507971483648042) (lf 991329) (lf 991329))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 6789194535126662774806) (lf 15944730714125)) (node (lf 105565935485086) (lf 125355869110316) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526963769417) (lf 15301640282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 1130534362850115672) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565637) (lf 837755299711893532) (lf 999917870841004064) (lf 125905692565637)) (node (lf 127008023044291) (lf 1117002666804314166) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 137998104690700) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 972867685371379720) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 891803990382395400) (lf 286725)) (node (lf 1026919682161262724) (lf 864776897476165660) (lf 7969741127546529169444) (lf 1026919682161262724)) (node (lf 8486466157489772093574) (lf 112157702848566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1035953273856082082) (lf 1103473177566429196) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 42333143932933) (lf 116557292929064) (lf 7305604284502109274124) (lf 42333143932933)) (node (lf 130304007577741) (lf 102258474139688) (lf 7969885253729721565240) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 12483166266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 1130512368456482842) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704687637) (lf 102263910252602) (lf 855775192826560532) (lf 5704687637)) (node (lf 101716973740197) (lf 7517061160) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1026932872743518284) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 1130522265135022122) (lf 3162371) (lf 3162371))) (node (node (lf 10537353356) (lf 15435874315) (lf 7305739397988488773654) (lf 10537353356)) (node (lf 4362592289) (lf 136350985551916) (lf 4362592289) (lf 4362592289)) (node (lf 119311441764553) (lf 868442) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326251) (lf 76967961526280) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3285391) (lf 891813885987192840) (lf 1335431)) (node (lf 126455045701766) (lf 954848890023739420) (lf 6789167522324991524902) (lf 126455045701766)) (node (lf 114912455614661) (lf 123151745499190) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 137998775795732) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 94564040146951) (lf 7010591487311040937996) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 900825483422728232) (lf 8191327250706466537534) (lf 7449468967)) (node (lf 14027448523) (lf 126456722931776) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 138001997414432) (lf 2007267) (lf 2007267))) (node (node (lf 3825393685) (lf 1035937874518523976) (lf 972881979022753812) (lf 3825393685)) (node (lf 3825655861) (lf 918828887084285996) (lf 3825655861) (lf 3825655861)) (node (lf 52232775720983) (lf 14227816532) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1130534360165761072) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 810733698323644444) (lf 738675003700281370) (lf 10671579287)) (node (lf 13624729795) (lf 900818887560986676) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224275482) (lf 126459138850916) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 104457765552136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 972886377069330440) (lf 2483200005)) (node (lf 10920724719606218129416) (lf 8486529180390187106332) (lf 7674728331454972461094) (lf 10920724719606218129416)) (node (lf 99740291179273090748661770) (lf 868406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 138001997414420) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 738675003700232212) (lf 1433735)) (node (lf 62125695672361) (lf 1026932871938015272) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 117661166649416) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007253) (lf 1130514568150859812) (lf 2007253) (lf 2007253))) (node (node (lf 5973155849) (lf 1008922874092453972) (lf 1071975465952673812) (lf 5973155849)) (node (lf 16644513972) (lf 105564659515436) (lf 16644513972) (lf 16644513972)) (node (lf 135804250415255) (lf 1026938369496268886) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293463) (lf 1103490773510832196) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 7895981168451274506268) (lf 882795691481792544) (lf 2885984291)) (node (lf 125908377182403) (lf 963869283820683316) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025162911) (lf 137998775795720) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227975) (lf 891795194289242120) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899020805) (lf 85771235835932) (lf 828739301008375820) (lf 4899020805)) (node (lf 837765199679471754) (lf 1026915279751708712) (lf 8781505959779352690736) (lf 837765199679471754)) (node (lf 12248998395249496195084) (lf 918836586081779770) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 1103489670912180246) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 6040240139) (lf 118753161642004) (lf 5436219409)) (node (lf 1466419) (lf 126450683035688) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 13422690376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130745) (lf 1103492970520854566) (lf 16712130745) (lf 16712130745))) (node (node (lf 87421711769747) (lf 14362435670) (lf 6493992586751244533782) (lf 87421711769747)) (node (lf 35738356244535) (lf 117659287601196) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 117655261233238) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 1103496271471706186) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 954848888547098652) (lf 999900278654697504) (lf 55528894308389)) (node (lf 1630279) (lf 1026922976333217846) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 134703462531080) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391829) (lf 114354578259976) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 792726996127137800) (lf 548875)) (node (lf 56627600613411) (lf 7896107269240841109532) (lf 7969786163542802956324) (lf 56627600613411)) (node (lf 48933166964805) (lf 1026937269984591926) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603336999258325028) (lf 1130500272888872972) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 9328869416) (lf 738667307118886924) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 123151745204264) (lf 8191264197013148352568) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 109964048269376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 1130534358689366042) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691175955) (lf 12483354682) (lf 1071947978161569812) (lf 3691175955)) (node (lf 134152768102564) (lf 16643981352) (lf 134152768102564) (lf 134152768102564)) (node (lf 1531270608053633044) (lf 13691125836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 1130507971886301232) (lf 3227907) (lf 3227907))) (node (node (lf 14765236364) (lf 868363) (lf 8191183113528157863958) (lf 14765236364)) (node (lf 12953567408) (lf 963869282075590708) (lf 12953567408) (lf 12953567408)) (node (lf 136903762043081) (lf 125359358771296) (lf 136903762043081) (lf 136903762043081)) (node (lf 3506477) (lf 792710503452475400) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3482023) (lf 999900278654697480) (lf 1597579)) (node (lf 31338833174565) (lf 8265105201110486532124) (lf 7305703377987562766374) (lf 31338833174565)) (node (lf 14027399367) (lf 1026943867054456886) (lf 14027399367) (lf 14027399367)) (node (lf 13208400238163494748198) (lf 137999715434516) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 98965106638900) (lf 738672804676943892) (lf 385031)) (node (lf 12819243183) (lf 1116998268757737512) (lf 7969930296323065118788) (lf 12819243183)) (node (lf 13893198023) (lf 918844282260521032) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 138003608223776) (lf 2023651) (lf 2023651))) (node (node (lf 5972959255) (lf 963882479503720524) (lf 909834881834975252) (lf 5972959255)) (node (lf 66524279136297) (lf 94565516623916) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426780905495) (lf 123159530176596) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 1130517868027969592) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 85767947091996) (lf 891797393312579610) (lf 14966579351)) (node (lf 15235375299) (lf 918833287546896436) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 126451354255462) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 114354578161672) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 810733704162213916) (lf 972891874627551240) (lf 13221798021)) (node (lf 58827831894059) (lf 126454307012636) (lf 7969903258232626429990) (lf 58827831894059)) (node (lf 113263389532354) (lf 7379562422871689527354) (lf 113263389532354) (lf 113263389532354)) (node (lf 15504023753) (lf 138003205521428) (lf 15504023753) (lf 15504023753))) (node (node (lf 1695919) (lf 1116991672963498036) (lf 891797393312530452) (lf 1695919)) (node (lf 62125695639569) (lf 1008922871206674472) (lf 62125695639569) (lf 62125695639569)) (node (lf 101553901350691461298454544) (lf 13422510152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 1103512761596231716) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 14228185172) (lf 8191048005539336503318) (lf 1269787)) (node (lf 34638576050203) (lf 8265060173910305767468) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 14362034262) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162395) (lf 1130517868833275972) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 774704904928591900) (lf 891803990382395424) (lf 11208532131)) (node (lf 117111478853765) (lf 12080332852) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160269275294) (lf 134701180551176) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457353) (lf 84664543035400) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913685531148316) (lf 909804095509004300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 11543085096) (lf 7674701319752812838968) (lf 24741897609229)) (node (lf 130306155323595) (lf 117660227125306) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1130517865746268182) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 125353386082358) (lf 765702099425329172) (lf 1204243)) (node (lf 12550840499) (lf 1026943867054456872) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 954875278705459276) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 1130522264866586662) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 6789149499130388987926) (lf 711654513434574986)) (node (lf 11732412989545260630046) (lf 1116987273641672748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901719) (lf 14362214486) (lf 8120901719) (lf 8120901719)) (node (lf 3162407) (lf 1130525565817438282) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 1026906483658768412) (lf 909834881834975264) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 900825483422728246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095056) (lf 134704133701640) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539285) (lf 765702099425329160) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 1071950177184858120) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 9150485866255372320796) (lf 7969822192339821985828) (lf 56628540137507)) (node (lf 48933166964745) (lf 14227767350) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789637) (lf 1103490769752735756) (lf 15369789637) (lf 15369789637))) (node (node (lf 112710479126669) (lf 9060614184) (lf 891789696731185164) (lf 112710479126669)) (node (lf 3288719403) (lf 7516635176) (lf 8191327247407931654200) (lf 3288719403)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 137999849668640) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 12886007872) (lf 972874282441244692) (lf 118208171532435)) (node (lf 30239992635415) (lf 7379508371979579588652) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 8486466160781729382484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 1130512369932877872) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1106032) (lf 7453367393773962166294) (lf 4228128799)) (node (lf 5033730115) (lf 12080037940) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930377) (lf 123152819372128) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 82464848642056) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 972881979022753800) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 117658213859356) (lf 7305739406784581795878) (lf 31338833174537)) (node (lf 14564335817) (lf 1117015860944044086) (lf 14564335817) (lf 14564335817)) (node (lf 16577847527) (lf 134701985955860) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187975) (lf 900818890849321012) (lf 828744798566531092) (lf 1187975)) (node (lf 16040452267) (lf 109957203165224) (lf 8781560015069509140550) (lf 16040452267)) (node (lf 16040714439) (lf 8265096218100487585864) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 2214764553) (lf 112159246647372) (lf 936857579513495572) (lf 2214764553)) (node (lf 66524279119913) (lf 7822257251347178405932) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110882003) (lf 1035944470044786772) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211535) (lf 1130534360702631992) (lf 3211535) (lf 3211535))) (node (node (lf 6509830173) (lf 85769020833820) (lf 7010591495007622332442) (lf 6509830173)) (node (lf 55530505183301) (lf 8486457135990288580660) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832738461) (lf 917610) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 693636807732150280) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 864776899690758172) (lf 1071975465952673800) (lf 188423)) (node (lf 90068884532267570048622602) (lf 10469900316) (lf 7969786166841337839658) (lf 90068884532267570048622602)) (node (lf 112163810721930) (lf 864793390150582330) (lf 112163810721930) (lf 112163810721930)) (node (lf 15436906696) (lf 1130488178931875862) (lf 15436906696) (lf 15436906696))) (node (node (lf 2214731789) (lf 102263909990454) (lf 91262015504404) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 116555749425192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573321) (lf 123158724870216) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 1103478676869480486) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 117657073041494) (lf 855766396733489174) (lf 50029725442067)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 1008923971792142422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 1130534361507938372) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 7379508363183486566428) (lf 828759092217905184) (lf 11476983971)) (node (lf 125907840311429) (lf 125356405981236) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 138000118136840) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 90162369658888) (lf 3457357) (lf 3457357)))) (node (node (node (lf 352267) (lf 98965375057960) (lf 1071933684510261260) (lf 352267)) (node (lf 1351104630041640972) (lf 918833285130780712) (lf 7305793459875714990136) (lf 1351104630041640972)) (node (lf 121510062301381) (lf 102262098313274) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833871) (lf 137999044313114) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 442379) (lf 882795691481792532) (lf 10403111059)) (node (lf 12550824083) (lf 15033172008) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 8486466156383682871372) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 1103478677137915946) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 6494019608349008805910) (lf 1286173)) (node (lf 105565935583406) (lf 123156845821996) (lf 105565935583406) (lf 105565935583406)) (node (lf 66526426865737) (lf 123152819290202) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 1130534362313244752) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 7379535384781250838556) (lf 936857579513495584) (lf 125906229436579)) (node (lf 118210990497987) (lf 1008916274136809526) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913040483) (lf 134706147213320) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 891802890870751240) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 972874282441244680) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 9150503880653881835548) (lf 7969876235535350530084) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 1035945568885194806) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 1130517865075179532) (lf 15906676901) (lf 15906676901))) (node (node (lf 6346382602072256233604) (lf 327691) (lf 7453232280287582666764) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035930175722176552) (lf 7969876249829001691198) (lf 3154468903)) (node (lf 7449731147) (lf 123158187999296) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 138001057775648) (lf 679987) (lf 679987))) (node (node (lf 117658348609670) (lf 963880280480464968) (lf 891813885987192852) (lf 117658348609670)) (node (lf 93696104730989123407855638) (lf 810742498443296812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716100) (lf 117661971955796) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3178761) (lf 1103500667773452336) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 16644104312) (lf 7969885235038023893014) (lf 6375596059)) (node (lf 13356277955) (lf 8412580087702768582708) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454554312) (lf 15033303136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424565) (lf 91262015406088) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 936856480001851400) (lf 2483101701)) (node (lf 31339370061833) (lf 8412724189696705167388) (lf 7305766428382346068006) (lf 31339370061833)) (node (lf 58829979623499) (lf 15301640246) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 138001460477972) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302667) (lf 963869282075574283) (lf 936831191234035732) (lf 1302667)) (node (lf 8781505959783715651750) (lf 1117002666804314152) (lf 7969930299621600002122) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691))) (node (node (lf 5972860937) (lf 963886874261880843) (lf 972891874627551252) (lf 5972860937)) (node (lf 8120639529) (lf 7379562415175108132908) (lf 8120639529) (lf 8120639529)) (node (lf 135804653084887) (lf 14227947604) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326223) (lf 1130517868430622782) (lf 3326223) (lf 3326223))) (node (node (lf 6510092321) (lf 774704901438930972) (lf 8191210137324945391642) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 116560312827956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 137998104625160) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 792716001010696200) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 738667307118788620) (lf 1368199)) (node (lf 6862972516324592599178) (lf 864785690750451752) (lf 7305739412282139934768) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 900822187169611834) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 1130496975025029142) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 116557292929078) (lf 104457765650452) (lf 3288473609)) (node (lf 105564995961004) (lf 1008923970718318632) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085524113) (lf 109958679838792) (lf 123709085524113) (lf 123709085524113)) (node (lf 136356019618006) (lf 1103489671985922086) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 85231410240267290920763402) (lf 117657073172566) (lf 972859988789952534) (lf 85231410240267290920763402)) (node (lf 1126004372998013082) (lf 8265105209906579554348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287348821) (lf 1026938370301657174) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 1130522267014070342) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 810733701947621404) (lf 891813885987192864) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 136351522422836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 138001057775624) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 104457765650440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1400971) (lf 109960223064104) (lf 6051225687487578062860) (lf 1400971)) (node (lf 95119232770189) (lf 1035926877187244072) (lf 8191237175415384080440) (lf 95119232770189)) (node (lf 130306155323533) (lf 1035930175990972474) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902862) (lf 1130500273828397082) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 963872580610506763) (lf 999889283538255892) (lf 14161240211)) (node (lf 1387139475112869908) (lf 1117018059967332392) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 8412724216084984234060) (lf 14295916691) (lf 14295916691)) (node (lf 991297) (lf 1130511270018580522) (lf 991297) (lf 991297))) (node (node (lf 18143888187405) (lf 15301640203) (lf 7305703369191469744150) (lf 18143888187405)) (node (lf 105015844126878) (lf 126455380754476) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510288969) (lf 126450951569498) (lf 6510288969) (lf 6510288969)) (node (lf 3522857) (lf 1130534363252768862) (lf 3522857) (lf 3522857))) (node (node (lf 125906229436549) (lf 837755300114546716) (lf 1071975465952673824) (lf 125906229436549)) (node (lf 127008023109831) (lf 13422362678) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789635) (lf 1130485979237498892) (lf 15369789635) (lf 15369789635)) (node (lf 3539291) (lf 1071946878649925640) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 936839987327189000) (lf 548869)) (node (lf 1026919682631049348) (lf 105563585773596) (lf 7969759141945038684196) (lf 1026919682631049348)) (node (lf 8486466157489704943750) (lf 1117004865827602486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 116553870016523) (lf 7453178237092054122508) (lf 42334217805837)) (node (lf 130303739076749) (lf 109955995058216) (lf 8191246182614638837816) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 136351925076026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 1130514567479771162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 1008908580441292858) (lf 936839987327189012) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 868392) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 1035940071998275660) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075))) (node (node (lf 14765236378) (lf 15436177510) (lf 7453313350578433622038) (lf 14765236378)) (node (lf 106115691389105) (lf 837768490630168628) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043093) (lf 917594) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375405) (lf 738667307118723080) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3309935) (lf 909828284765110280) (lf 1597575)) (node (lf 126455515504774) (lf 954848890426392604) (lf 7453250308979743342630) (lf 126455515504774)) (node (lf 119310502125765) (lf 7114276918) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 137999044263956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 1008900883591462956) (lf 7305739392490930634764) (lf 385041)) (node (lf 7449600047) (lf 1008911876090232872) (lf 8781623061066245931070) (lf 7449600047)) (node (lf 14027448519) (lf 12885770304) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 138002265882656) (lf 2007251) (lf 2007251))) (node (node (lf 5972877333) (lf 109960491778120) (lf 999903577189629972) (lf 5972877333)) (node (lf 66524279136309) (lf 954857684640120876) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 8412724220483030745172) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 1103489673193881656) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 85765531172892) (lf 747682203089240090) (lf 12819095707)) (node (lf 14161600707) (lf 8412616116499787612212) (lf 14161600707) (lf 14161600707)) (node (lf 1558297154224209946) (lf 15301689444) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408183) (lf 107756703088648) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 999907975236206600) (lf 4630814725)) (node (lf 1400875) (lf 1026906484061798428) (lf 7969876236634862157862) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 136347495825462) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 138002265882644) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 1035926879670681652) (lf 747682203089190932) (lf 1695879)) (node (lf 62126769446957) (lf 13690830888) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 1008916274136957000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 1103496268921569316) (lf 2007221) (lf 2007221))) (node (node (lf 10330573028833030750228) (lf 1026937269984591883) (lf 6051225692985136201750) (lf 10330573028833030750228)) (node (lf 16644571321) (lf 7822320301741961707564) (lf 16644571321) (lf 16644571321)) (node (lf 122609976631495) (lf 1035945568885227606) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408153) (lf 1130512371275055172) (lf 3408153) (lf 3408153))) (node (node (lf 2886000675) (lf 774704903854850076) (lf 972867685371379744) (lf 2886000675)) (node (lf 117111747322053) (lf 117659824472116) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160269340878) (lf 137999044263944) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 936831191234035720) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134925950981) (lf 1008892087498440732) (lf 855760899175251980) (lf 40134925950981)) (node (lf 1417261) (lf 94565113888808) (lf 7231979461982978293816) (lf 1417261)) (node (lf 1495239061920104460) (lf 112162668904506) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 1130511268676403222) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 9328869430) (lf 122052099178516) (lf 11879456909)) (node (lf 3691421747) (lf 7114276904) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 136352864600136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16711884985) (lf 1130514568285077542) (lf 16711884985) (lf 16711884985))) (node (node (lf 102815008792731) (lf 123154631229530) (lf 6789140491931134230550) (lf 102815008792731)) (node (lf 34638576148527) (lf 1008900880974168108) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288983) (lf 1117010363385987158) (lf 6510288983) (lf 6510288983)) (node (lf 3227941) (lf 1130517869235929162) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 963856087936057372) (lf 1071957873766367264) (lf 55528894341157)) (node (lf 56630151028807) (lf 102261695397942) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890961617) (lf 138001997414408) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424597) (lf 118753161641992) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 828755793682972680) (lf 286739)) (node (lf 30239724216359) (lf 900805693421453340) (lf 7010591500505180471332) (lf 30239724216359)) (node (lf 40136939708425) (lf 1035944469373550646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 1103483073171226636) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 123154362794024) (lf 747674506507845644) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 125351036895272) (lf 7969930289725995352120) (lf 1062944631225090188)) (node (lf 1695823) (lf 112163071557696) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 134701180551200) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691241495) (lf 12483387450) (lf 792726996127137812) (lf 3691241495)) (node (lf 34638441930791) (lf 810742494550982700) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522401300) (lf 136353133035596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 1103489672657010736) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1138794) (lf 8781478923887937257494) (lf 1302559)) (node (lf 12953518256) (lf 98962086740020) (lf 12953518256) (lf 12953518256)) (node (lf 123709622493385) (lf 1035951066711900256) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522861) (lf 828739301008310280) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1071957873766367240) (lf 1335443)) (node (lf 22542605918217) (lf 8412679153700431380508) (lf 7969786164642314584102) (lf 22542605918217)) (node (lf 14564270279) (lf 1035951066443415606) (lf 14564270279) (lf 14564270279)) (node (lf 16040911075) (lf 134701314785300) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 98965375074356) (lf 747680004065902612) (lf 647199)) (node (lf 16040468655) (lf 12885426216) (lf 8191291225207982391364) (lf 16040468655)) (node (lf 14966972619) (lf 918844282663174216) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 138004682096672) (lf 2023635) (lf 2023635))) (node (node (lf 3825393673) (lf 963882476215304203) (lf 936856480001851412) (lf 3825393673)) (node (lf 8120639543) (lf 11543167020) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 8486529211176512684116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 1103500668310323256) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 1008892084880736284) (lf 936833390257373210) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 9150503893848021368884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 15435907174) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 118753161543688) (lf 3506491) (lf 3506491)))) (node (node (node (lf 107763146522757) (lf 85765531074571) (lf 999913472794427400) (lf 107763146522757)) (node (lf 58827831861283) (lf 85769424027676) (lf 7969930279830390702118) (lf 58827831861283)) (node (lf 927853687049044106) (lf 7527136375461634375738) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999689) (lf 138003608223764) (lf 16711999689) (lf 16711999689))) (node (node (lf 7600842271574581133446) (lf 12080701492) (lf 936833390257324052) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1026937269984591912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901350691461164236816) (lf 8486511190180933402696) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147447) (lf 1130534359360454692) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 14227767307) (lf 738672804677025814) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 918828889500385324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571270) (lf 8412724221582542372950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 1130522266879852612) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 774704905331245084) (lf 972868784883023904) (lf 11476967587)) (node (lf 125907571875973) (lf 8412724202890844700724) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926440472734) (lf 137999715434504) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 828746997589819400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 85769020735495) (lf 936825693675880460) (lf 1138699)) (node (lf 26941055082509) (lf 98959670804520) (lf 7969849224932702535736) (lf 26941055082509)) (node (lf 114912724082829) (lf 1008908577555562554) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 1130522263792844822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 9060614198) (lf 792723697592205332) (lf 1543675923)) (node (lf 12148170915) (lf 1035951066443415592) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1130525563401519142) (lf 2056413) (lf 2056413))) (node (node (lf 837756402579759242) (lf 1106010) (lf 7010510428015306260502) (lf 837756402579759242)) (node (lf 106115691405487) (lf 8412724198492798189612) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287332425) (lf 136353804124246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 1130534361910591562) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044026257412) (lf 85769020948508) (lf 936856480001851424) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 105560230330422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958062288) (lf 138002668584968) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359063) (lf 792723697592205320) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 828759092217905160) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 109961632350236) (lf 8781478931584518651940) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 117653784674358) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789605) (lf 1130512367516958732) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552868493) (lf 9329049640) (lf 936825693675978764) (lf 112711552868493)) (node (lf 3288719399) (lf 136347495350312) (lf 8781623057767711047736) (lf 3288719399)) (node (lf 7449747535) (lf 963875880890449984) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 138000118136864) (lf 974899) (lf 974899))) (node (node (lf 86871553228934) (lf 12885426187) (lf 999895880608120852) (lf 86871553228934)) (node (lf 34638307581975) (lf 7822230229749414133804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716114) (lf 963886875604074580) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3350935) (lf 1130514568956166192) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 917515) (lf 7674728322658879438870) (lf 6375612447)) (node (lf 5033746499) (lf 8486340042399976734772) (lf 5033746499) (lf 5033746499)) (node (lf 1008925627905638600) (lf 1117015860944126048) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309873) (lf 84664140333064) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3375481) (lf 999903577189629960) (lf 1089541)) (node (lf 31339370061861) (lf 85769021243420) (lf 7453313359374526644262) (lf 31339370061861)) (node (lf 972891882211819716) (lf 15033172022) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911047) (lf 138000520839188) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302673) (lf 954862082686615563) (lf 855766396733407252) (lf 1302673)) (node (lf 12819226791) (lf 1008916274136809512) (lf 7969930297422576746566) (lf 12819226791)) (node (lf 16040845519) (lf 954873079279550536) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1103478676735262756) (lf 2056371) (lf 2056371))) (node (node (lf 3825475605) (lf 112157702848523) (lf 972886377069330452) (lf 3825475605)) (node (lf 8120639541) (lf 837764094731173932) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 126458065109076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 1130511271360757822) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 85769423487004) (lf 7231952423892539605018) (lf 53328528777233)) (node (lf 55531042054213) (lf 954862084163272756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008927826794610844) (lf 16643981418) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 82465519747080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 900805696709787676) (lf 675616911396077580) (lf 319495)) (node (lf 90068884532267569981440010) (lf 136349911810076) (lf 7305739408983605051434) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 105565599039546) (lf 113263322349706) (lf 113263322349706)) (node (lf 16644882632) (lf 137998775877654) (lf 16644882632) (lf 16644882632))) (node (node (lf 3288473613) (lf 105562176487478) (lf 93461307195412) (lf 3288473613)) (node (lf 106114751783085) (lf 1117009263874179112) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 1026930673317609544) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 882787994900365334) (lf 50031738724379)) (node (lf 105015911211163) (lf 954857686116761644) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061472918) (lf 9150593984532266614870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326235) (lf 1130514570432561222) (lf 3326235) (lf 3326235))) (node (node (lf 12013854883) (lf 7896017197248293535772) (lf 972874282441244704) (lf 12013854883)) (node (lf 125908377182341) (lf 126455917625396) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 134701985955848) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 91262015504392) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 9060139048) (lf 6051207673089068548108) (lf 614411)) (node (lf 1351106279510409228) (lf 954862082686615592) (lf 7453367412465659838520) (lf 1351106279510409228)) (node (lf 130306155323589) (lf 12482986042) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 1130493676758532122) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1138742) (lf 891802890870751252) (lf 12013723795)) (node (lf 837768498751226002) (lf 1035953265466703912) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586579) (lf 963882477557563468) (lf 6107586579) (lf 6107586579)) (node (lf 137455329968348) (lf 1130500274902138922) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 18143888236565) (lf 15033491552) (lf 7453250300183650320406) (lf 18143888236565)) (node (lf 105565935583390) (lf 1026915280557473836) (lf 105565935583390) (lf 105565935583390)) (node (lf 5973385289) (lf 15033172058) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 1130525566756962392) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 7527109337371195686940) (lf 972886377069330464) (lf 99517413499013)) (node (lf 118211393167559) (lf 1035937872303685686) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181475939) (lf 138004682096648) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 909817289648668680) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1071953475719790600) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 7969885242734605287460) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 117654858416182) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369543845) (lf 1130525561656688652) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 1138728) (lf 7969741114352389636108) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 102261695397928) (lf 8781532989073698357310) (lf 4228243499)) (node (lf 6375989319) (lf 8486529200181396406336) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 138001460477984) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963857191810515078) (lf 109957203165195) (lf 936849882931986452) (lf 963857191810515078)) (node (lf 93696104703966975552176150) (lf 9150395803058917769260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1008922871206723668) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1130522265537675312) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 16643981323) (lf 7969930271034297679894) (lf 4228112407)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 52232909840411) (lf 136354475212896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 93461307097096) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 972885277557686280) (lf 4630585349)) (node (lf 10920724719606218145828) (lf 8486511165991677591580) (lf 7969849215037097885734) (lf 10920724719606218145828)) (node (lf 58829979639883) (lf 126451354222646) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 134703328296980) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 963869285632622644) (lf 972859988789870612) (lf 1433739)) (node (lf 1450033) (lf 13422362664) (lf 8191291228506517274698) (lf 1450033)) (node (lf 62127843418185) (lf 8265105225299742343240) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056518695862450) (lf 1103489671851704356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475593) (lf 963886877818667092) (lf 999913472794427412) (lf 3825475593)) (node (lf 136902151184565) (lf 7896071249239915102252) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610110881943) (lf 1117009263874408532) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277077) (lf 1130522266477199422) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919820304) (lf 6862963500321660567580) (lf 747687700647411744) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 963869282344288308) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913153249393488019486) (lf 16441835528) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227973) (lf 828744798566531080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 963856087935844363) (lf 747674506507747340) (lf 1630343)) (node (lf 783720904639398026) (lf 954857684640038952) (lf 7969822198936891752496) (lf 783720904639398026)) (node (lf 42336231399437) (lf 900822187572265018) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 1130500273559961622) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957257) (lf 116553870131211) (lf 107756703186964) (lf 5435957257)) (node (lf 97318457409680) (lf 14362001448) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322191048) (lf 1117002666804592712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 1130511269750145062) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 117656804786262) (lf 999881586956828694) (lf 85232590831888008332066826)) (node (lf 1126002723126591642) (lf 8412679162496524402732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 48934106603593) (lf 125358687682646) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 1130525565549002822) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 810733702350274588) (lf 909828284765110304) (lf 1351717)) (node (lf 8412670170696942895236) (lf 954865381221548086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287299617) (lf 138001460477960) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293521) (lf 107756703186952) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1663115) (lf 112159246352424) (lf 6125012663782550487052) (lf 1663115)) (node (lf 130303739125925) (lf 98963563118632) (lf 8781532985775163473976) (lf 130303739125925)) (node (lf 121509793800333) (lf 1035930176393625658) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 1130504671874973722) (lf 16040902830) (lf 16040902830))) (node (node (lf 945853788618670227) (lf 963872584167505978) (lf 1071946878649925652) (lf 945853788618670227)) (node (lf 11363446580124630417428) (lf 15301640232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134467) (lf 8486511192379956658252) (lf 14430134467) (lf 14430134467)) (node (lf 925793) (lf 1130512369530224682) (lf 925793) (lf 925793))) (node (node (lf 1279039888305635348) (lf 126452897808486) (lf 7969786155846221561878) (lf 1279039888305635348)) (node (lf 1581121) (lf 94565517049900) (lf 1581121) (lf 1581121)) (node (lf 8120967257) (lf 126451354222682) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 76967156219912) (lf 3195179) (lf 3195179))) (node (node (lf 810742502000967812) (lf 102265050841116) (lf 6494001601647080685604) (lf 810742502000967812)) (node (lf 7896134315035445444742) (lf 954875276826345526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 1130488178260787212) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 792724797103849480) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548871) (lf 3391845) (lf 972868784883023880) (lf 548871)) (node (lf 1368103) (lf 7527172387765978988572) (lf 6789194542823244169252) (lf 1368103)) (node (lf 1646665) (lf 13690830902) (lf 1646665) (lf 1646665)) (node (lf 195719848542276) (lf 1130496974353940492) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 80999653353768227677749252) (lf 116557561364520) (lf 7674539165976971395084) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 116553870131240) (lf 8781541992974418231352) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 7822320312737077985344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211025) (lf 1130517866014703642) (lf 7584211025) (lf 7584211025))) (node (node (lf 83418980840616371454885892) (lf 1035930177937129530) (lf 972868784883023892) (lf 83418980840616371454885892)) (node (lf 134152768102578) (lf 136347495825448) (lf 134152768102578) (lf 134152768102578)) (node (lf 1531272257522516036) (lf 126457528238156) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1130534359763107882) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408716) (lf 9329049706) (lf 7674674279463350894614) (lf 120956816408716)) (node (lf 106115624272048) (lf 900818886352879668) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622509769) (lf 16643981402) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440941) (lf 747674506507681800) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3342703) (lf 936849882931986440) (lf 1204363)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 8781415882289246978086) (lf 1035923583015338118)) (node (lf 13490512069) (lf 136347495645238) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219142) (lf 16844587028) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 94565113888779) (lf 693636807732150292) (lf 647185)) (node (lf 11879702699) (lf 1026926274868150312) (lf 7674737355146901635140) (lf 11879702699)) (node (lf 14966989007) (lf 12885819456) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 138002668584992) (lf 2007219) (lf 2007219))) (node (node (lf 2214780937) (lf 13422878792) (lf 1071961172301299732) (lf 2214780937)) (node (lf 35737953558569) (lf 963864884029079596) (lf 35737953558569) (lf 35737953558569)) (node (lf 47834326425623) (lf 1008922872280514644) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 1130512370469748792) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 864776894657396764) (lf 828746997589868570) (lf 14966579355)) (node (lf 15235342531) (lf 900818889037381684) (lf 15235342531) (lf 15235342531)) (node (lf 1558295504352788506) (lf 15301738596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 108856348934152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 85771235426332) (lf 936859778536783880) (lf 11074117765)) (node (lf 58827831877675) (lf 125354795368476) (lf 8781532975879558823974) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 917558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 134704133701652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 98965375500340) (lf 828746997589819412) (lf 1433759)) (node (lf 62125695672337) (lf 963886874261880872) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 109958277054536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 1130517866685792292) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832359645192) (lf 1035944471588290644) (lf 6125012669280108625942) (lf 10330573028832359645192)) (node (lf 136352328261812) (lf 900814489514475564) (lf 136352328261812) (lf 136352328261812)) (node (lf 118211661586583) (lf 117655261102166) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 1130514570298343492) (lf 3490073) (lf 3490073))) (node (node (lf 3422871587) (lf 8412490002516081475612) (lf 792724797103849504) (lf 3422871587)) (node (lf 125907840344261) (lf 1008905279020679220) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008928926440472734) (lf 16441933832) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 972859988789870600) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2751602697) (lf 1008892087766876188) (lf 882782497342128140) (lf 2751602697)) (node (lf 26941055131685) (lf 94565516541992) (lf 7305766438277950718008) (lf 26941055131685)) (node (lf 114912724082885) (lf 954865383100809274) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1130512368188047382) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 123154362794038) (lf 130849265942548) (lf 14026940557)) (node (lf 3959857203) (lf 7516930088) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 7896161338824648720460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1121531563521802424) (lf 1103496269055787046) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102814874558611) (lf 125351037190155) (lf 7969732112650693017622) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 1035922479141044268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426882121) (lf 14362165334) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260709) (lf 1103500669518282826) (lf 3260709) (lf 3260709))) (node (node (lf 55528894275589) (lf 85767947206684) (lf 972881979022753824) (lf 55528894275589)) (node (lf 56630687899719) (lf 102262098051126) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714764496) (lf 134703730999304) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473749) (lf 122052099178504) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 891806189405683720) (lf 548883)) (node (lf 56628003282983) (lf 900805694495195164) (lf 7231952429390097743908) (lf 56628003282983)) (node (lf 48933703852103) (lf 116555346772022) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848296484) (lf 1130507969470382092) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 86321394720901) (lf 125353386082344) (lf 828739301008474124) (lf 86321394720901)) (node (lf 1062946280693858444) (lf 126450682740776) (lf 8191291218610912624696) (lf 1062946280693858444)) (node (lf 5436465227) (lf 7896161332227578953792) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 137999715434528) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5838921751) (lf 900825487650652224) (lf 828759092217905172) (lf 5838921751)) (node (lf 34638441930775) (lf 6862999537914772619308) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530437) (lf 8265105231896812109908) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 1130511270421233712) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 136348502524016) (lf 7969849206241004863510) (lf 2214846491)) (node (lf 1597507) (lf 1026919677798301748) (lf 1597507) (lf 1597507)) (node (lf 136904298930389) (lf 1035951067114553440) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 891789696731021320) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3391859) (lf 882809985133166600) (lf 1597587)) (node (lf 31339370061863) (lf 8486466129995403804700) (lf 7010591501604692099110) (lf 31339370061863)) (node (lf 14027399365) (lf 123152416636982) (lf 14027399365) (lf 14027399365)) (node (lf 15504007367) (lf 137999849668628) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 837768496066019380) (lf 765694402843820052) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 918844280247222312) (lf 8191327254005001420868) (lf 11745452199)) (node (lf 16040714443) (lf 112163608428616) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603))) (node (node (lf 5972877321) (lf 112156226453515) (lf 972885277557686292) (lf 5972877321)) (node (lf 4362543157) (lf 7084387488397454164012) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 1026937270790029396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 1130522266074546232) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459926) (lf 1026906483658653724) (lf 972862187813208090) (lf 999903581552459926)) (node (lf 1613893) (lf 7896161325630509187124) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 15435956326) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 122052099080200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 85771235541020) (lf 1071971067906097160) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 10469851164) (lf 8191327237512327004198) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 864793389076840506) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711983305) (lf 134706147213332) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187857) (lf 12080021515) (lf 972862187813158932) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1035944469373550632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858317001) (lf 1008916275210747976) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 1103475378334548006) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859676187) (lf 117656804606038) (lf 792716001010778134) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 7896161321232462676012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8191327264458147414166) (lf 8486511197877514797142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 1130525565414785092) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 94568469331996) (lf 1071947978161569824) (lf 12013838499)) (node (lf 125908377247941) (lf 123157382692916) (lf 125908377247941) (lf 125908377247941)) (node (lf 122609909481630) (lf 134701314785288) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260747) (lf 855768595756695560) (lf 3260747) (lf 3260747)))) (node (node (node (lf 106507) (lf 94560953106443) (lf 972854491231715340) (lf 106507)) (node (lf 1351106279510458404) (lf 864790088797028392) (lf 8191210153817619808312) (lf 1351106279510458404)) (node (lf 121509793849541) (lf 1035930175722438714) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 1130525562327777302) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 9329049654) (lf 828752495148040212) (lf 1812111379)) (node (lf 12148170899) (lf 123152819290152) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 8265105227498765598796) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 1103512761730449446) (lf 2007277) (lf 2007277))) (node (node (lf 837755303000948874) (lf 1138778) (lf 7305658333195195957270) (lf 837755303000948874)) (node (lf 106115691405471) (lf 1008900881645305900) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769429) (lf 1026943867054456922) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 1130525566220091472) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 85769423601692) (lf 972885277557686304) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 105560632983606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709823844560) (lf 138003205521416) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424599) (lf 828752495148040200) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 855780690384781320) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8265060165114212745244) (lf 7969849213937586257956) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1008923970718318646) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 1130514566540247052) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112710479093893) (lf 136348502523944) (lf 972854491231813644) (lf 112710479093893)) (node (lf 4228259887) (lf 442408) (lf 8781650079365475319864) (lf 4228259887)) (node (lf 5302214727) (lf 117660629778496) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 138000520839200) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 954873081225707592) (lf 855785088431357972) (lf 963857191810515078)) (node (lf 65424633159703) (lf 7896017206044386557996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109380) (lf 963886876006727764) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3482023) (lf 1103496269726875696) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1138800) (lf 7969876227838769135638) (lf 2080595991)) (node (lf 5570617411) (lf 102266661453876) (lf 5570617411) (lf 5570617411)) (node (lf 1117012018962530504) (lf 15033253984) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375413) (lf 2147647496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3408249) (lf 1071961172301299720) (lf 872488965)) (node (lf 26940786647049) (lf 85769423896604) (lf 7969822193439333613606) (lf 26940786647049)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 134702522892308) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433745) (lf 954862086377865268) (lf 882787994900283412) (lf 1433745)) (node (lf 16040452263) (lf 1026930672914726952) (lf 8191327255104513048646) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 954873079682203720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 1130500274499485732) (lf 1859795) (lf 1859795))) (node (node (lf 5972959253) (lf 13690830859) (lf 936859778536783892) (lf 5972959253)) (node (lf 4362543145) (lf 8412553061706957799468) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 116555749605460) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 1130512370872401982) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 10469310492) (lf 7305739400187512029210) (lf 53330676293661)) (node (lf 55531042086981) (lf 954862084565925940) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 16643981424) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 738672804676943880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 918820090991050763) (lf 693631310173995020) (lf 581639)) (node (lf 102816082665643) (lf 94561624227880) (lf 7453340383171314171946) (lf 102816082665643)) (node (lf 1679437) (lf 7527172404258653405242) (lf 1679437) (lf 1679437)) (node (lf 16644866248) (lf 1130493676490096662) (lf 16644866248) (lf 16644866248))) (node (node (lf 5435957261) (lf 109960223064118) (lf 96760244731924) (lf 5435957261)) (node (lf 106114751766673) (lf 14227767336) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 125357748158536) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130775) (lf 1130504672680280102) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 891795194289324054) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 9150539918246993887276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 1103496271203270726) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 8412526031313100505116) (lf 855785088431357984) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 12080463924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338129) (lf 138000520839176) (lf 6510338129) (lf 6510338129)) (node (lf 3178833) (lf 96760244731912) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155211) (lf 102263909990440) (lf 6272568601973985820684) (lf 1155211)) (node (lf 97318390292645) (lf 963869282075574312) (lf 7674728341350577111096) (lf 97318390292645)) (node (lf 114912724033677) (lf 123157785346106) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666798638) (lf 1130494776270176282) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161207443) (lf 864793387331960839) (lf 936838887815544852) (lf 14161207443)) (node (lf 1482805) (lf 125351439925288) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 963882477960216652) (lf 14430150867) (lf 14430150867)) (node (lf 991345) (lf 1130504672948715562) (lf 991345) (lf 991345))) (node (node (lf 18143888236557) (lf 15033171979) (lf 8781415873493153955862) (lf 18143888236557)) (node (lf 864796144299262110) (lf 9150611975841031946284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901717) (lf 125351842578522) (lf 8120901717) (lf 8120901717)) (node (lf 3408169) (lf 1103512765085892696) (lf 3408169) (lf 3408169))) (node (node (lf 125906229502117) (lf 7822257242551085383708) (lf 972891874627551264) (lf 125906229502117)) (node (lf 127008023060679) (lf 109958679560246) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 134699569807372) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 936838887815544840) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 855785088431357960) (lf 1138823)) (node (lf 95668720124038) (lf 8412670146501176623132) (lf 7969930278730879074340) (lf 95668720124038)) (node (lf 12101460473106039095304) (lf 117655261069366) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130307497435301) (lf 1103512759985618956) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 918828891043889196) (lf 7969759128750899150860) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 102262098051112) (lf 7969885257028256448574) (lf 7449468971)) (node (lf 7449731143) (lf 1026926275673751616) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 138001863180320) (lf 2023669) (lf 2023669))) (node (node (lf 2214780949) (lf 109960491647048) (lf 972878680487821332) (lf 2214780949)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 116555749474388) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 1130525564072607792) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 16644137080) (lf 8191291199919214952470) (lf 6375596055)) (node (lf 14161584323) (lf 105565196386356) (lf 14161584323) (lf 14161584323)) (node (lf 50033349713947) (lf 1035953265735155812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506485) (lf 96760244633608) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 909835981346619400) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 9150593952646429409308) (lf 8781505954281794551846) (lf 10920724715757726105608)) (node (lf 58829979607107) (lf 15435874358) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526599) (lf 138001863180308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 98962086723595) (lf 999881586956746772) (lf 1695883)) (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 963880278936961096) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 1103490771363348516) (lf 2040053) (lf 2040053))) (node (node (lf 5972959241) (lf 116554273030155) (lf 1071971067906097172) (lf 5972959241)) (node (lf 12886417588) (lf 864785692495446060) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415303) (lf 14227996756) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 1130525565012131902) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 7379472334386467536924) (lf 792723697592205344) (lf 1335331)) (node (lf 117111747289283) (lf 8412679166894570913844) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913148743045081579550) (lf 16844488712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162439) (lf 855766396733407240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1140924421) (lf 963856091493089308) (lf 765688905285664780) (lf 1140924421)) (node (lf 837765199746654346) (lf 94564040146984) (lf 8781478938181588418608) (lf 837765199746654346)) (node (lf 44535388872717) (lf 109963645616186) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 1130504671606538262) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288604689) (lf 116557561364534) (lf 108856349032468) (lf 3288604689)) (node (lf 105564995960976) (lf 123151745499176) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 13422641224) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264353848) (lf 1103490771497566246) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590957989897477251082) (lf 14362402902) (lf 6125057705276382412822) (lf 85232590957989897477251082)) (node (lf 9224227823600260169882) (lf 963864885371519020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882133) (lf 1035945569556414550) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 1103512763877933126) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 9150395794262824747036) (lf 936849882931986464) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 102260621656118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212121) (lf 134703328296968) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342673) (lf 108856349032456) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155085) (lf 112155286634507) (lf 6789095450437302304780) (lf 1155085)) (node (lf 97318390243469) (lf 1116991671687872552) (lf 7453376419664914595896) (lf 97318390243469)) (node (lf 130305886822541) (lf 126456320278586) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 1130507970409906202) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3557007381) (lf 102263641817146) (lf 792724797103849492) (lf 3557007381)) (node (lf 1387137825643986964) (lf 126450951569448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 123158993305676) (lf 14430134419) (lf 14430134419)) (node (lf 925761) (lf 1130514568553513002) (lf 925761) (lf 925761))) (node (node (lf 1279038238836817932) (lf 126453166243942) (lf 7010591492808599076886) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 11543593004) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120901705) (lf 15435874394) (lf 8120901705) (lf 8120901705)) (node (lf 3244331) (lf 675616911396012040) (lf 3244331) (lf 3244331))) (node (node (lf 1026919682631049378) (lf 7379562406379015110684) (lf 6789149506826970382372) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 1008918473160097846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 137998104789004) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 828753594659684360) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31fa9acc4a326b14efe24d849f1ea94ef63e38715815e1c5439d539b8ed61dcc38287130e361f149cd470d8e1a35f639a80ae98fb4e3414c86e9272e39e477e8f011ba6127c3458d7d18fa055c9ddc0af0e621cd4382870d0e361f0c9cdd39b00d54ee605783ed0e6a4ede41987c2a76b09ec12f53b38ee61ffc3e253b180aa015c77053af895a173a9d6c1bf04c54eae0e28216a75318941ca83f0a6b301dc9ac53a7848e31f29d2c3950a520fc29d1c62507d94e8699982b1005a098a9cfc5490b9d4e7624d849f272b3c5497e8f12a72319641ca859d088d05c603c81709ceb4bf47ae4b699606091c54f42d185a202ba4e2d39d092a37b23c8c727107e1e42003ce51000e4df49ad82b500b61bb4374837306f6087c1be80bb019206340d681a5006206fc0e5818708aa4e545b48e971cf6382c75b8ef51e3e3c540bb859d04d627125b4c053273e39d45b4826704d2380273ac0531d8639d49c8539f8dda061c7038eb31cf23a5477f8f0504da05dc2ce89c4a72b06a405d935b272a396a003c2b500b64cec003473f8e7e20cc39a539d85324e346f680af0d160b4639c82d10f2b1c4c3ca539b800a0fb29ccc6591cd14e5e03880731cf14e3607180db1bd94e2e73d81971cb9001e0039371856a228e02d821e800f1bac15a807727160a24728801b005a00c49b388a3273202d4064818d035a027c04d845508ae05cc00381a92719001e0169367037e1bac15a938b051201cc14f939700a6001c73a8e7b1e3e3c5407884a10b3a1964222937102b91d4641187509ceb08dc1338de916d30a7c039849b0cb22da4128877d0e121ccc05780df1ce6167475540079d6e39d47478ec91d8603c406f8006a7330ad49b553978dd60ad49c582890dd20dec9cac02d26ce00c406481ad0352115472e8e571ca639a473782670cb216745b4538da71a396a451c8a31ca14e4e37482471541228e01693670062006c37582b500ee4e2c14486e906e64d041bd837d013e026c064818d035a06a422b817308aa4e4c72e8e5b1caa39bc72b8e531cd20a6403980df0942167413388a326994e4e029938d271e4e4614f80731e2a3b0c7528f6b04ce037c250934ca71f1964582538d9d2a3bd473c8f051dfe037c14c807101e2001e250859d000d4e2e37481d304c54e260f18d4ca70f1ba41c28372a70b0a5402a86e9269a4e0e1be8372a703031c060933aa6c74d8c3b5537f907a1daa9bec6eb0dd20a2c147807b05624de29bdc28f26f3073413152db88ae4bf4238846d1ec23d4c7b9805709220e4420493751ef612b42e585cf0ba2147496d5377907a1efa9bac49100ae066c05787310e6a1c1438687d70f8613142dc83eaa6e702bc3a6870f907e1cca003c15d0e9a1d44384870f0e661f3c057800708814dc63a888230f9d05b603c816ca6df1ba41b9936d86f60aac1c6536b8dd20dea9b4c1271ce14d9e0d293329ca33ab46fa81331ca14d964118770a6c720f438d53618d6a1a84183535f88ae11029aec84310594d6e374820580f608129acc46d08a14bc603e92f0a6af1c4c3b94819908220629aac2ab01ca0b729a9c773015e1c4c39c41718dd205c2102c2b104bd07fe0ff801b04094d4603c8170a69f071410a417181e605c29a6c2cd269702bc3c7883d0e614d260ba8e50a68f127424c93459ec24bf47b653438dd20304061837aa6831ba499fc0b5016e0dea99ec05b056a4cee0e5821ea67306a408a482980b60ad40e582208e2f1c5c4145337803a00c40fe5335a65e2e0a999c6e9266301e40b8532f8dee2e02996c6b30d520ffc20084b10aa10dd625885e686e70dd40638372a6571b0c1e285af0a254c7e98f87a6a6531b0c2c286e683af07540eb86bca64f05540be479990821e62992c6cf07ce14b2991c2c916e94c8635f84f70b0a14523d1c8430f454c7e4218796a63b13b4284531b821e0c6a3f2c7570e8f20e43f247198e321d1a98cc0690ad23f1a98bc7e10fe7210c3f953158b5a061a989c7e10fdb210c3f6531181fe0bea987c6e906b20d6c178825ca61b0bec985c7570f3720e43cd4603805a00bc30153098da61594087852ea60f1ac435192cea60b0ac412d44e78b5e198c1e78480877313b427a83b900261ee441e870289bb137405c84e6a60715742758506a603006401783d8839f073c0e6835ca5ff0d641ae807b039a0ac412e40fd8a92151407e444d8746113297ec07d09560e8c22a435d8dd20d7297dc3ff0c7318bc31c86bca5f30bac18252f7817e031401941d1839e074435e52f580ba12ac1fe52f380fa37c4978c4ad08a94bbe372859a96fb4bbc333860d0bea2df2977c66716e94bb625a80cca5d716ac24352e98d561adc2a852e78b56122a972c6e919094b8e33386f4a5c3129c27252df8dd2320296ec6570ca61b5437352db87d613143df883d0fad15561568682889b01f4255844c8a9f1554356854ea5b3178437a52d79bd216746f845c980fa0e7496b4423894a0174211839b07fd17162e480c90b894b5e23384a308991a9627e84ff0d761a9418292d583f607cc01952d38cce4b4635986a5259f16cc37a52cd906e201e4208806a5971acc3528667259316ac37a52c78876169a962c4d309b60332961c0fb02d54b0627c84fb006519c63378671015d089e0e982af044d4afe2dc84f10b410c9e10883270479) (ReplayFast.packedGroup 6 0x389615593e493eb0cec4fa8e249c4f509c6294e259c4a3a6a387c013015e1c3c38347818ffe1e02712c1331c71388e3748eb71dea01ec9bc49f5a8f608c44fa8e97026638d24fac9f51c4604cc9c38e3a9c473a741559407282527d6a3d822d00d21bb437586e91c4604ec09994571d523a3c0b89471030a39cc74a93cf069637fc6fe89f3086210cc74f848b13ea3a9a711ce271c5651c437686e9024e388c71881711c4a06141a593cf1bfa27f2a45d48b1d1551c60e694709c5751ec1168e2aa9270a9c340549188aa3b0aa47c0cb09c9523602c81ab0a7a045aa45c34b1e0d27d622f89f48f7b20cc3de5489854e3b42a43c7b50f8d52160938e92a907063c7495481870a0b7aa3fc0770dd209e412f547d855a1a02a3dce2f02663a4a9e1d3c3015d51e6023827b039a07f2a3bc733015d51d677a834b1e1551ce03d8a22a8e31ba403d827704c1515e09094569cdb511c736546f8dba0d0aa36c34b02b551ae06c80d11d2e3a3c9e78dfea8d32a7439454678696093aa32c4f10b72168aa31c5b91b15518602d933aa8bf01cc127545da89202baa2dc2a704c5288e3748a22a8b31a0475647a990821ea2a2bc1331ca951560b8945502e2504ea098e54a8ab04cca29c1271c45514615b867ca87f1f7ca1bc7b50e5d50ce3c087ff0e594f3e03b80e504fe4f3a38ac7150fbd288e0e982af04c5276e5118bb50202276a511c0ff0206288a51ad433146a50cca1b943f2866047ca1bc171286d513e3c080130ffe1c42a1bd4371c455136154821ea8971e743bcc82b0ef151264118736a88f511c72a813f1b85511e097812b1b9139b67368ea9024e37baa22c6e50685510e156940ea8831a04738533b85524ceaa1fce27024e36faa1ec27f031501b60368ed48d431ad435083088feb21043fa543b88561382a1cd41d1b6950de0998dc2936738944d98e72a86b1ce405754339ce605c472a8e27024237223f1c8410fc550c617382faa85f0b9c1a7542d84c63be2a13c37d284e4b7aa15c6e92853314ca13cc4306c63292a12c6ff1b65508e12a877f10661dbca10d3ab283f188c33d541d8dee36caa0dc2e705f150669f18f38a82f3ce424d8f40a82b01e4374826104be00b4063933282e3068c0b854138242389aa08c2b9281f12a434052d7a5ae3712a06c6370cf9502e25480cca8130e5400953fba7f60deaa03c6e903520dea9f2c1a506f54e9e9d382bd00da501c15c86e927c9501e9d382bd00da501615c86809bfb5014a038df902ea37f2a03c17b02ee3892a02ce271ce605e46ff533980b24ce29fccdc91b86047c6df53dda7ee3a529c2c2b927ba4e129d3d3a705724fe49fdc0c90d014fe69d393f385724daa9eec48d0d014e9e5bf8709031a39449ad86e927d24f749ef80790e264e9a9efd3df1ca6063c72a53dd8e1206340b893f3031e4f746e453f3a7ba37129f4c18d1d2a063c0c88e7902e2396a9d3c659274e4f761188a6aa74f06346e18de9032e11546e2802f26651c2615e8708a7070944057870f0ef92dee9f493dd1c0d21b6064871381960dea384d3f31ca201b443693f90e12126c24f87048e133944036886d27e64fe406f80550532001c9fd8dd300e602bc9c987330e721c24389877d104a4e0c14c8b7b05864e9c6f486590cea084462153a78d621aa421b92fd0e0a191c31293a696f7071403986b10d52094432c8de90e0a4bf4312864716f54e0e0e2807300aa0a64374826526fa094432c8de926b24e0c4e253fb8dd201ec158825f04c609949be827b005a4fac9b3938500e237129fcc0df0dd208c49fc807b0562097c131937d004600b4018936727f64fc403881271ca54fee24684950936128422a8f651ed6039c0d680cca7f34fec9fc849b093e5004a01c1271cd1500697e93ff824e399a9feceff25fa3bf29fdc07327ed4fe611880df27264fde0938e5aa7274e149c98b04a7e701b472880070d621aa49f08dc904624fcc75292fd0c8e3a8c9fac62516014fce03a849b271e3a549f8c07b05621ba412f826527094fbe22893e308ae00dc04453ed90661dba9f5c229046237329f4c26d04d23aca436c6e903520dec05e80cb056221b49d0ce951c6204cc6e94a9d90661c7a436c17110da39cc0b88a359c4a26ce0998dc490db05c402c86ed0dd2045408d802f08aa061451a886d1b7e26cc7224a358dd2372475289b38462196454e8ae502aa26ca436c175026604dc6f48def0cb214f496b8a348e0b37a497e8de480db394414c80070dd24fac03693e900b206a41b9837b06fa02f406582b11da204540b88e771d26063c9f386ed005e115471781851dca05d432c886d146a02bc2ce87311dda1c142e5875d0ba206f2036c6e900da01c40398e771da206949d053eb81b637429f4c0071cb23a4c08f8e2ea7cf126c24f8ee525fa3b8239fc053015e1cfc08847a790861e9a9c6c0db01aa4e349ac8dbaa7cb03241bd53e380fa4bf42288e1508da3d629f0c0df01b637229efc191032e39ca9eec2671c014f6e77286251ea91e463c8808aa7b320fc393534ba6960b3a9ebcee926b238129eacf59278e3dba9aec69d26ba20129e9c66d1b054f4607393cf808e026a9e6c07300aa07149d582510eda4f2e41f877ca79301549d553c789624e7a9d3c6e9274e36aa9e2c18f02ee02bc04493c38e6220f439253c18dd2)) (q (ReplayFast.packedGroup 6 0x1f0c03281b70e6e208c3fe86b10d520f8c32393651dca176e2ce85db0b754d96250818d00a201c4057873510661dbc398883d0e4a031c05d86e90c4a20bc131825f28fe51c40df8265042e08b4a5b8e00905f3bfc2ce8d7e836f032406380bb00a21ba421b845500620e3c1ce82631df63b449a993fc80cb1284339818d00a201c4057873710461ecc39a88330ede1f0c398883d0e4a017c0d480c901761ac4354882f25fa114422a864708ae0e3c0db839d09724d649b2937900ca38540bb93eea6f301c476e8e05007a05dc044406580e2014431293ab07da019420693c51c214d960288e931d463a7c9a9c625295506de05d80c900be06a4250818d00a201c4057873710461ecc4178455071e4bf439a88330f8606dc7498ea71d4610449d141b786ce017c37685eb017603240d484a1031a014403880af0e6e208c3d9882f08a2115c97e8731107a1f5c39286e926a60d2c1b48c7f18ee06dc2ec93ef0c4a3ba29a9cf3b1e6e176420884c4905f06343388e53105e3ce2729c34b07060da2338c6e90ce23a726fdc65918e119ce02f81a906ce515406386e901b2036c06880dd1ce63a747558ead1d2e37fc753947f26b23a54338cea5069619642ce8c7080bf0d9c02f9455031a031c05d80510dd2394c72c8e6f00e219c49bc86731cb6098c01881cd1cae08b4a5e8e71054637ec5f680db01a2515c72e4dfb8192030435486b30c461894733840507fe10b42a84beda6a6085a339c05f0192031ca20805f1cb20a6c1b38e6f26f2515472986731cd220be2ce876b8cb2360a339d4551ca601c40c680c90176014497e84551cce0e3c1ce86251cca10341f687c310661cd405780d91ca90d9e02f94550dd206b40d58e611ca639641b38231045a397472b94711cb60d2c339821117d119ce02f81ab1cb20d9c1188e5d297a515472981ad1cc208b472b94711cb60d2c33880710542395406c818d00a21ba43b5867318fd1dae73886b10d521ba412a8c7b0efa191c41f92fd0e6639a424d80ae8ce71ac43548e710c8e196497e8e6886cf017c0d58e59035a398472a80c9018e0d9ca1394c1288219c4a2a8e5300e20a8406c818d00a219cc3b987ff0e7202bc21e849f280239a2339c2a10dd208541b18aa086cf017c0d58e590ce251547298071035a39841508e5501b2063406480c700a20d9c10b86230ce61a1472e8e710c4a399c97e8e69093602bc3988733107a20fc392877d105e396c1a5865904a919ce33894551ca601c4730818d057a0e2ca1594bd1ce219cc0884671818e02ec37481bf038a098c72d436780a2017c0d581ad1cc251547298e591caa03641b380710542063406480c70ee61dac3ff883d0e721e3c5f68ea907160b4ca15867128812fb60d5805f28aa394c72c81ad1cc20a840c687730ffe1dbc41987b10e5a20bc72d834b06d120bea2a81ab1ca601c472a80d9018e02ec374825f28fe0994a5b8dfa86cf01c4150818d0192031c05d86e9275a1dcc3b787ff10661ce43d880af06ce0d2c72d826300621154734849b2881017e0c680c700a2049ca42882f00be0a8418a9365298a516406894c717da527c6ff876f28fe20cc74a87b1297d531e1b0810928aa06baa2cc18d062a0a849b294c500e203240638051293e1dcc3ff8739015e5164a4cc49b093e52625f6c315298a0d841c58c99298e2fb2a62d4551ce54d96a2a8e73045a08c418a86e91d2e52541a58be880bf049c02f8e9c8e23196477c41118546014406d80af0e621cd441e88330f1e1dbc16982170cda329202fc0c7024e2104755948501924d94388811128aa39cc038818d0192031c02f83111d360e1474b80db28b23a5c25093f127263a529b2c0b5018e08cc1188e9b29023a5a420c1ad1d3920be09394c506fa1c4474e474387fe101c0354741908220bc34e47118dd20dca088c2a328b1017e02880f10e823a942ce849900e204240c680c90182527c3b987ff0e721c443a18753015e04440ae93e101ba017c736851d0a5205cc7538ea328d610a40e083fd071e004a3a0c18d0192031c05d86e925fa115475180310a52098c0888e950e820a6c9b2934ea98b0df4a42812728aa0c546149427298a39cca638a97016a031c11882df1e3d531e18a82a10212531c73654c9838a0d2c132824ea98f03c4038818d016a031c02894c71d46532c75385e30b8a1474088874110461dc4a6454cb831a02d4063805101ba1244057873510661dbca64d49f04620b7c74b54c780e2063402892fd0a723a942e2843d087617442f18ea701ba02bc3988735107a20cc3eb876f098a01a4a4f54c586c20424a2a85b7035d530e21484e4a9831ba4614836318e952fe1a58366a97b03240638680a85b031c05d86e9037e0714a1654bb8a3a17442e254b7806e52daa5cc6230d0952de0bb8086a96b3c1ca388ecca9670a741498f0aa9630324063849709363d747bd86458c8a1a12a57c2a51e0d3acea3993811d6552b60938ea4a95710341f654a98c460882a53c5d9099552961be82dea947032406394a18c6e1a129d6c0c701761ba49a78215275a396aa4fc0c701761ba49a78215275a3a52a4ec1271d55526e2509346a9333a9497e8ea2a92f208c3d954959d2a51c4747547b816a031c16f5457a8fe37ea9bcc499093a39a497e8e669d6f049c74e4ea99e160c5472e4e2b8dd2) (q (ReplayFast.packedGroup 6 0x397a74dce9b025a3952a09c21f1c773a740ba8e3a843f087c51a45db8dd231d41a58e5b1e0a14a42df421f843e515402f9473272e50b40c68051268e3a04057873710461ff42ed8f011d2a504c9fb8f050bb216ea2edc5db28aa017ca399397285a063402893471d0202bc399883f0efa1d3433780b5018e0d2c0ad800d049e099416e5413843e515402f9473272e50b40c68051268e3a040578731107a1f5c06480bb1e023a5420893f71e0a16742ec8eff098a37f622b84508bb7515402f9473272e50b40c68051268e3a040578733107e1df43a680b5018e030405d81730bb637f4718834b2922058400680ef049e38fc1328049013538c674a81751c61176e10f86ed0bb6504c2f554a388ae13122edc5db282706aca09945382ea514a2edc21f02aa176c0ba86e91c923934708c5d918ed176e02f9473268e3a041b0942d28aa4e5c0c680c9018e030405d8ead1d2a3aaca4886711d3e0e7422a421fa8aa017ca399397285a063402893471d0202bc39b88230ffa384451a821f1dfe176c74a421fa68e28d4a2a805f28e64e5ca16818d00a23a040578733107e1df41a5821f049e0994a51421f80be031c06081bf043d528e337949f816a031c16e549180a202bc39a88330f8610341c883ed290b188c11242d986fa0b62a2cc01b0441515e32c84468bb74fdc2ed8f04a7ef017ca3993f6a88b167451c4e81853a52ba708d42d268e515402f9473272e063406480c7018202ec028845108aa119c9ac84571c223c1c77d82a5288202ba708d42d28aa017ca399397031a031c0608051053a02bca208e811c2200dc9e28e9ea8831cd441987c3071e00c4028840d29520fb2a16d347093e12747bd81ab26d34da47564eb388aa3bfa337c05f0cde3acc78594a3000d4eee0bb89f2a6cb1964640443f853a0d2c007801102c210fc12a4eb3a8aa19bc73d805f0192031c06080bb1d2e3acc78f81ab024e3972759d4731dea0d2c3748c750b3a3c5422a8031043d19be02f94a30cdd315602893ba8cdf19bc02f80071d3a3acc02f9473000e19bca2a86e91ce63a541c5834b18a93ace02f866f000e0e0474e4b69a5fa3daa532c5290e7d19be02f94730192031c05d86eb0d02001c1c58b69283219bc1bf82c91e823be47598031039611541448f390cb22992337c05f0192031c340800707162da4a0c94731e66515437586e926ca19bc7458f07165e0a240e58eb380be031c060821e8cdf515402f9473272e063406480c7018202ec028866f269a08dc10f8eb3285600c40e5865929214d96a2a805f28e64e5c0c680511e8219bc9b2934c8cdf19bc652541985860b145564b6980be03240638681000e0e2ca0c8b69194d4fde0d593f696d351cc374837f057e2da477c541980be51cc06480c70d02001c799838b28aa1bb43758ca706fe506473f807f02ee061c14589cca83303241bf8f41285a125424d849f283150b61bf945500be51cc9cb818d00a24d2c9b2c23726c94efe9df8f61092e3db29d6cf3f035639829d1c731015d4e069ac8f38965f0dfc1a58b2ea6cb4e0475d5347a946017a799d4b3052e3be202fc0c9018e1a0402f4c518696176462846738c6a3c4a1b3c34b18d906de24c849d1e724bf479b406582ee17644d6405f80be06a4032811182220a8c1528ed882233bc41508f4080cb19cc02f81a906ce51540c680c70176014437480651de23a2c7568f411ef64d1c03880af0e6220f43b081111e0e098c12f81bf039a0994766822d007607a409e813f05ee3ccca228f78822351547458071031a01449a380af0e6620fc3a680c901760d2c9a4815b02be003c000859d1eda4bf422884551ec2115c1ce93c51ea63884206935926ea3dca032c67300be06a41b3945500ca3bb479f8e8902223c141a581b70936127c73ace751ed506de0888f05038a51547448071031a032405d8051015e1ccc39a883f10661df43e182550cb23dac97e84551eba0e3c1ce862529563d3a088d4551d1201c40c680c9018e030405d80510dd2098c01881bf039a11547648f6b045a00ec24d8bed015e188c31287311eba20f43a140658ce6017c0d4818d00a212849b2838b00ca4e8c03880af0e6a20cc3e181b702223a4c76c8ee5275a3b52a00c37f193104460639401022208c41168e22a80306a41c580c701761ba40df81c1285a098c7118e951dfe4eb61bf859d19310446250818d00a201c4057873710461ff40d4838b17da1894a0093ad02223a942ce94c0a803188c250818d0192031c06080bb0dd23ce479b8ef90b3a098c01884050a3a16fa9d6c11106fe4eb4a60411180e2128464c8111275b167478a53a380be06a41c584a128aa063406380bb0dd239dc73f8e731cf639e4118837f04c624540df811080cb017c0d4936507161284a2a818d00e6019473b8e7f1ce639ec0e2823106fe04429b2d36514691d0e38d8742a6cb1284339805f031a031c06080bb00a21ba403880af0e6a1cdc41988230f861ff403281b726ca3a9474a859d04c616fc016851d02314d962508673031a014403880af0e6a20cc3e18065036e1cdc41187fd0e6220f439280c701761ba49b293a30b3a3bfc12f947f04ca52dc70b53a3831a032405a85bb0ba217542ec93a31dfa3c0ca618f00a747515406386ed28fe061c0d98a38a6cb1284339818d00a201c405787351066) (ReplayFast.packedGroup 6 0x1fca0382910572087c7a08e64a80f5244759538184ce4e9a759c59d049252b4420401f8b3a1ba41a593810046007c01280c3018a098c759424982b2055c02f86e90492501ca2a8f3ea80f01c4374834b1e0a01ec51182b3285a098c7768f6b037e07341508ec9045a00eca03940f1edd501e02880dd091e2fb405786230e661a1441f84b30e0e50247ae424980b24e041248e6505725272124c059270216740ac815502ae01c4028849d280e52bc25c84a92822087c79c80d1006e01f4228845508ae0e3c04487290e4e20cc41f870b0e66004c12480aea95f167402c93810dda1baca35807d095e114422a8457071e0e74245807f293a0a4415c9347043d52762ce946b292312bc340546b80be1ba479c945585720deaa03d455285a3be415c9406a8ab3bfc79c82b1280d4e062ce815700e21ba41a593811cbe01ec51182b304c606fc0e6942d1eaa4e442528680a89f039c147542d8dd24fde03d82b304c600c42578454a72301447aa8f651dca3b0c25980dd09260a8411686850c462fb29c0c34b02ae3a7e24e859d00e2014474f84b909524d2477f8e95014a01f422880d9006e115c9e2937585221a029a4c4a905661a0274fc49d0b3a01c402f86ed0dd61ba474d807d095e114422a845700620e3c1ce848b00fe3a7c9a380a50566098a9a3c0711e83037420893749d3f1ba41488297019a098c0728ef49d3701443748ea51dfe3d9406c807b14460acc13184111dca07341508ec31c9b02bc116803b1c871cd454e806a80bf017c51a4e3b9ef614a47384c619c3a4d647b746719c424d647b9421f9e7e3cec707859d270102967828e071e0216749ac8efe80bf087c06d80d91d2e017c9c381a91d35017e10f80d901a237fc06e8ea726b23a9402f94731d2a52f475686590dd23a74052834b072631c474f843908ee3182052c21f01b203446ff80dd1d4e4d64752805f28e63a54a5e8ead0cb2036c0529455272e1bb474e867106963aac0d58e5501e238ec0c2946a9c77014401d81c3289e095210fc21f146919be3b58f3885b30d2c0b0421f85b2087ca2a805f28e64e5c0c680c9018e0144374866f035a06ac9cc93471c76393497e93f71c861d3441f87331e8202ba721c15d02be03c41a58e609c774d1c33781ad05b2087c06486e91c76390c75b92fd1e83514ca0b4eb79ec23a8c9df849502ee4f8a721ce3b268e031c064805f043e19bc0d6939903560b64a2a9473272e063402880af0e6620fc3a6877d0f9a4d2472192fd1e8203c40b0834b1d6d3d067308e69087e515a71dd3f70cdf087c02f94730192031c9a3866f273206a4a61466fa68e017c337821f27220b64a2a9473272e063402880af1c764e1c0d494909c771cdc41187fd0e6620fc3e6874d272e063406480b51c76057c0ae800f285a0d2c79b8f4125fa515c79c542d8e6e208c3fe8733107e1f3477e93fd1d2a3c1422084570b7617442ec85d51e023c0c21484de9c770634a168e3b28db1ba4a29c34b18e94d269a48eaca85b3a5478281b30b75500e39d80aea7ff0d2c9b2c6e926c92106737859d1cd10b6610f805f0192031c16c81ad03564e644208e4d25fa19149d6812728054eb6738849b1cd139360d58e4ca7334e6414e829f1e6e19147a05399a8e63be477e86451d01210642082d9035606b410f945500be51cc9cb818d0192031c02880af0e6620fc3a6877d27fe4bf432293f7275a056c00680f104aa4e6473853ad85b24fdc0d685b706964eb474e53f780be51cc9fb8e94a7ff399c77e8f3701e251b2420c2d9035621049a393ff2807526475653ff843e03240bb9349092a126c9f1940290830b640d6805f28e64d1c42093dd9d02531a420c2d903564d1c0aa8173043e515402f9473272e063405a80bb00a202bc399883f0e9a1df43e693dd1c864bf49ff8ead10823a9421f86590886094c22b808504ca02846ff53ff8356514a721cea302ea390a9eec05f28e64f7216cc2d927fe504ea4e8e6ea7ff0b642ce8e4d25fa500c7524e4d843e4ffc75142d980be087c9c894731cbe51549cb818d00a206a4732834b053a02bc7268733107e1d343be815b001a093c132945500be51cc9cb818d00a202bc39b88230f6619bc05a80c705b20da29c8c0c9018e1a04a4d8f5d29622da2726c05f28e6087c72f81a91cca0a74a2a9397031a0144057873710461ecc9a393911d5605d472653919cca0a741a5859d268a0da40d88ea325fa19c2732cf371e7e4bf42ce8f389cbf4ff42ce8f04843f28d4a099391043e50b49a3945500be51cc9cb818d00a2399472f80af29960f8c35486b30aae52bc7284e5fa722087c337945500be51cc9cb818d0e6620fc3a6815d01e2398472a93871cbd39969c8942d268e515402f9473272e06340288e65298a02baa65c1ad298f3be414f8f40a98b017ca3994c39ca20a7c9ee4e65843e39942db81ad10824eb609393ac9ccb4e443379455035e4e1c74d8127272250b402f80c9018e030405d8e6f0b3a39a422a9441073a39929c8c21f285a4d1ca2a805f28e64e5c0c68051021206a49d68ef91e820a7c0578733107e1f34a6193911e71530ea2a805f28e64e5ca16818d00a2087c9a38f411df20a7c05780c9018e030405d94b788aa51041ce8f34a95f0a7c72d8f05295714a46a55413a82606a4337938729233a6c0938e5f827a)))) (q (q (ReplayFast.packedGroup 6 0x1c402f86e91e0e097c1318265006207342298ecd08ae4b6c01d808b1c4109262ce801f2936066c038824905a63bfc3bf8f39056a0aaca6694228eff16741698eff04920a4400f949b033601c4028834b0efe0aa478a80db015e1cdc41187b307020da23bfc01f0b3a0b4c77f834b04920a44061949b033601c402f80511dca1dfc0e28e53015e1ec418a884102361504722cf69027639123d8c05106d61ec4419876f00ce0852729c59d1dca0d2c0cd873710461ecc3fe836b06d20c5442087010b7a385e28e811a85a70924148801f0b3a526c0cd807100a20ac41538f391e2a036c057873710461ecc1698e1706d10b4e00f949b00e2066c124829100a216741538f1501b602bc399883f0e0e1cc441e871b017a288c77282311eda032c06182d302b2242c31193db08463d1c215803d08060ffc035851d071e10640098f690426150439f8840921702bc39c87ff104a1a2433c424985a6167402f86e90492394c7648eff0dd20d2c486890b019a03a4a544e53803e16747b682491dfe0a7ca4d819b00e2014472980af299b03647524e53803e16741248eff00be1ba4764873710461ecc7b6829f03360d2c1b4837d153a3c5470bc37f1d492a7605c82de8eff3db435886a90dd2394a124c01f0b3a3db4a4d819b00e21dfc12487428eff036c0688f1528fe385a169c01f0b3a526c0cd807100a23d9406e877f052202bc39b88230f660b4c77f8a9d1e720ad415594239dca3c549c8c2312725394e32393db18fd0b4ea4d807103363d9406e8051052202bc398883d0f1e02f47b682b114460a9c79c8ee51e2a1a2c11882d28eff16747b280dd003e3db4a4d819b00e2014472987431dfe0a7c057873710461ecc02f86e90efe3b261bd8f388eff0a7c0cd877e8e870144374807b1446098c7728023006206fc0e682a31d8602bc116803b0e622fb441e86230e864f6a729c59d1eca037400f8f6d2936066c038805f00a21ba425b83e304923bfc14f80af0e6e208c3d98a9d06f6399254ec59d1eda066c14f859d0eff394c7524249818a02fc00f859d1eda526c0cd807100be01443748a2304c63b9401681bf039a0a8c76180af045a1cd4419876f042a04541bd8841062a3ce200fc07100a2007c1248ec900fa4bf4257942d08aa3d74782839d1e9e00f420693911ede4d6470e80d129220a4415682b71e3e3bb413481c50462093c0358a9d0efd4e46038805101ba12443408291055a0adc15c8f1f1dda3cfc11881991c853b26124801f00e201447b58ec90952533414882ad056e0ae41598f1f1dda3cfc78280db038a08c40cc9391087a508a9c8c4a900a24e42a66d40f1d9309247b5807100a23dbc06e848f1d92032c14882ad056e0ae41598f1f1dda3cfc7828231038a06649c854cb8f1e0b4a764cec90d01504e2478051072a504aa35c051282710441f64ec984923dac7b7805f0dd23b241bd8f3e9d9309242598f5d08220e5405f848f01ba01c402881991c9a3c1414e80af0e6a20cc3e183ed1d3f188c33e4e4d80a21ba451182631dda07341508e4d1d910926038819b0b3a092405e80cb05220ab415b82b905663a7ca098ef91cca3ce4785845108ce115406d838f283e1c32a09ce9f0972092415982b7055a0a4406580bd0b3a066c00f807128d64bf4228935908ce11541c794c3298e014433d86230e1a3b84a098f128e1b014424e870d2989531e06d80d11c15531602887c30ede0fb42068edd1e1e07141188216a98716740cd807100a2029477a93fd1da23bec0688037093a08c4a61546b85660adc15682910196014477f8f151dca504e11881c50dd219ec31182170ede20cc641877f0f62093c16283689d3f092415c8291019602f42ce8e9f1cca3ce479d845108aa115c1c793469d3f092415b82ad0522032c05e859d033601c474f941325fa114422a8457071e0e74a0f946aa9871034721ce43015d52c63eb84c6a8d7066c038946b1dd23c647ac8f4b0462036c24e94af881a3152a35c19b00e2014406e8493268e3b8478981c5289f08c45f6541380a23d9478a8ee501ba124c0e282312723507c5f642d387020b4a74fc2490566030c2ce819b1d3d092634082490b3a12bca354249a81e0922759c6e900f6098c011944e84935244124829d282616740cd801f00e201444208f6501e2037424980af0e661cd441f88330e9a1df43e1815b0d023d9424980bf018a02e42598f550822501c9c8824e849316740cd807104923acc03e84af004a1152a09d40f282552a678a8eff06c21bac37480e71d4a0e2c70b828b165f09a4597544f8dd61ba403d825f04c603340e6944ea827016400f8eb3053a5244a098680a93b124c06e80510822132c2dc83eea82701c42ce8f6501ba066c0288493015e1cd441987c30e6620fc3be874d00b2017c05f80b909663d542089407049e4e440ad80eb001e0faca04c51d022d501e02881bf002207141f694a91dc94e460b986ed0dd609949c8809b0142012424053918dda1bac37484871c2e02146324eb38b3a066c0388249285a3a7e74f93fc84931ba47b28eff092601ec51182631d3606fc0e69390803f0924a09815502ae01c4028801f1d6612e4a038291055a0ae4159821f1df206dc78580d1006e09a49e180869e8300940664eb3803e01c437686eb1d6601f4257845108aa115c1c7839d0916) (q (ReplayFast.packedGroup 6 0x19dc06c80d101ba087c15a87b9000d19de032801f049202343bf8e51053e01f4a4d819b00e2014405787310e6a1ce441e88330ffe1c943eb87c3104a1ec40038f0b1cca19dc79d8dfd043d2a861348b7a8cef1a2c55086768f63007ca4d807103360194124808d0efe394414f8051015e1cd441987c30e6220f43eb805f05520dac3d88f2700be0dac97e86ed0dd232047088aa180fa01442088f2b0cda2a82795c41100fa01447a047b180be0aa41b5807103360a7c0aa87b11e4f3cec9c387b91daf04f479547b1855201440578731107a1d7497e805f0f6201440578731107a1f5c39a88330f8601f420886871543132c26385b908ae0fac1c784528eff066c038834b0efe0aa4a67807d0efe032c22a839d071e00c4154829d048a4bf4a4d80510dd61ba40578f270e621cd439b8739107a20cc41187ff0fae1f0c3d9882526760da476b935905162ce49a3867915420b14789534780b6188c1114aa180a219e41f682c5081a3c3a3bfc77f0dd2019c550477f853a016c12292fd00fa526c02f80510dd61ba405787310e6a1cdc41e883310461f5c3e187b30efe3c9c1b4933b1dae4d642e484a3051611440668c831672135c1628f0f18be10347894ed78dd23b5c78c533b8dd2320497e807d29360144641866d0d163c4c2088f41a8d60fbc1c785b92946114a793d49b053a0144057873710461ecc3748f2306d23b5e64182c9154137f613484a316f737f4a54477fa9360144057873710461ecc1b4837d00b61bac16f80e526760a3416d470d807601aa046c0650492007c3bf808d0e1a036c06880dd043e0aaca63470d803e0924032877f011a394403e80cb08aa0e741c7829125fa526c0cd807100a202bc39a88330f862dec1558ed70e1a18940364b7b803e39440288e651db24d4c79a408d81960a4435492fd0d62191ca4d819b00e20144374834b011a02bc06880dd27c619c463f862527ad023614886a90d62191c0cd86e9299a1cdc41187b30d521ac4323808d1de11dfe124805f0efe036406d80dd298e1ee61b58ea68eff019400f877f1ca20a7c12492fd00fa526c0cd807100a202bc3988735107a20cc3928b7b1dae3c9c3dc93590b92128c228845508ae0e3ca62862526f23a4a793d49b00e2066c728829f00a202bc39a88330f861cc441e87d71e4e1894343949c9e4f01b476c4ed79e6e3b849c88f1296f7007ca4d8071033601943bf8e51053e01440578731107a1f5c354824925fa1ac4323805f0dda1ba41b587b916f631fc640866d1dae384675185eb1c213b5e2088625294e3a4a5bdc07103360a7c02880af02aa2dec7294e5f9e6e0ddc1c28ea3027a3c9a5bdc731107a1d7402f8b7b0f631ec42ec8ea29ca7017c3748ed906ee0e14749813d1dad2dee39c87ff104a0a7c31294d086d701f41b547b980be1ba41bd8f3a8f631ba479b837706fa06f4751477f803e1aa412492fd0d62191c032819b00e21ba41a594cd0efe034406e86708eff3bc414e86a925fa1ac4323949b00a202bc39b88230f6602321b5c4a301d20b4e7a08454811b1ba463f836b04222a82032c05f0dd2023403294731df2029615a837a80cb007c0468e51049201f4a4d819b00e2029403280cb05220ac415384551cca3b64785839d0c4a036c11894af1e690196052801f1ca2092403e814b00be1bb4374942304c600c40e6845509460b4c088829905460ddc76a8eb11dd20e14a3f8ed71c0a17ac0c38e9304720192169c07d0dd2098c018845308ae115425181cd04be099435492fd0d62191ca4d819b00e201440578731107a1c94a5487b108e2394a052c08d1df2029400f8f071da20a8c0468ef91cbe092403e80cb0556114422a8457071e0e749a394c2814b017c9b5408d849201f400f949b033601c402886eb05a6032c148845108aa115c018801d071e0e7404694730552397c77d8ef5268e00f420680db014a02bc03f8731051620f439287b901160eec5bd860504010236124807d05a6032c22a803105221ba43bf82a704c20234a67c0db01ba531ea6393591e310236132801f0d52092497e86b10c8e01f422a839d08a2526c0cd807100a21ba40578731107a1c6ca208e5309724d64a66807100a202bc398883d0e4a01f4228845702aa02349f78e051c1618944854e538dda1bac374848b0132533c729544180a23bc47b08f231ea608c401e840d00d51dfe124807d05a6032c22a838f08a2115c148801f1cbe3c1c9a3877f01a20292169c24900fa007ca4d819b00e20144a1182d300b651cc72f8e81015e53542e484a31df6510422a54a5a8e63a04a528368a9ab51cc780949b00e2066c0288e81015e1ce43ff88251e0e534431194d380b60892a68c6870cf1508e03e805f0dd2033c06d80d101ba02941318023019a128c78c947f1c350b4e00f836102221aa412492fd0d62191c03e949b033601c402886e9015e1cc441e872505a61dfc12f82630062073422a84530946508ca67c155299b320463f866d190552a601b808aa847115c1328051015e1cc441e87250d521ac4323808d0f620264729ca53149e19b452547b19c36381470a8e01082218941168c548eff007ca4d807103360d840888051015e1ce43ff88250e6220f439286a904924bf4358864700fa1ba472f8ed10c4a31fc33c81550d0e3c0405284a3006e37f404442d380fa) (ReplayFast.packedGroup 6 0x10dc03e92fd095a114422a845700620e74386878f144650b41318261054e099448593451dc23c4c7a28495046200f49f187912969242e97e849f09223d4c3389441007a51a4045478f80fa12b422a839d00be172c228843706c2052c37693fd1df6127c248840d1e0e3c049ac949109aa381c0c382ad1d2a0e2c0bb8ef506fe27fa386c05f095a173c28e807d08aa0e741c7802500624bf41b080510dd21c34511942d04c6044415380af0e621cd441e88330e361f0ca20878f29863b823c7c05107d60fc420686251db91c36256807d08aa0e3c21b805127fa1c343e188330e6a02bc14894911d01086e00f805f1c224da410d93bf09364f1ca5693ac84374da41528199003e01c402f8051015e1cc439a883d10661f5c3e1821b28e63bfc1678efd278e12c472d85cf0a7204bc78142cfa8e601441ca870d094e0b3c7808ef50d16104426594bb07d51c3602f80510b9e172c28e83eb0826104463042cf855251cc02d84a71e025214a09421ba6d20a940cc801f28fe023410d801f033201c4167838180be3b849e384b11cb2173c29c812f1dd50b3e03d82a500a202bc398883d0f1e017c37483810186032c2e794c3278e14e478e82310e1a098413282cd059e509c336890a8e1b1cd4419876f0e6220f438d8051006206fc0e68217042a188c18a932d1cae101c3864f1d9e3a04bc72e54c380f61cd4419876f0e6220f43c782a500be01443748f13046252d41328261005a06fc10a8315022a399aa5ac2a5059a0dfc751438180f6017c37686e904be09941c084b10b9e172c7598e178a7217ba1c0c731107a1e3c1528f1304620e04166421b80f60a94038819900a202bc39a88330ede1f0c02f86e907c6087c77293db1e2a08c410b821b037e004418a826307e239a40618e16843f01c402880af0e6a20cc3e1805f072a087ca2780cb0b9e172c28e83eb08261044a57ceeb0bc63ba2a27c07b0e6620fc383807100a21ba413181bf039a3ac401d801301de38ba10fc39500f60144057873510661f0c02f86e90c4a504c1f8851d0b9e032c25382631e3206fca27408d80f601c402880af003e017c37482a728e237f412f826304ca008c0df808d1c02087c7aa4e018dda12c42e785cb019a14e407485ee843f1ccc41f87070e6220f4392807100a23b0470a803b043d02360388051015e1ccc41f87070e6220f43928e01007652947728e05072a0232a52c0510c4a08b45f64e018e6620fc3838731107a1c9403880511d8638041ca8037011b0234043547f854a01c40cc8051015e1cd441987c300be3bfc76894a31dfa4f1c258947f1cb5528e02f8051072a18941f894130a3a3c04a4ec4a70b9d4da600f8e1100be3db4a4e93bf278e4da2a4ecf0700f6288c778836102220664038805f00a202bc3988735107a20cc38d87c328463c8c11893b51ec24f1c2588e7128ff173c07883150a3a1cfa9dac05f072a4ed420984111ef23dcc25385e30b954ed603d805f00a21ba41f5806b0a3a00dc01d85cf1c423b3406593b4a8471cd4419876f1e0e01ec5118ef106c2044402f80510dd252d4153822d0382098c10a8023005a0c5408a8e709c2312d470893d7856e5282708c05f096a173c12493471c224de49e385391e824e46781812f1cb54de69a98f551dfa123c9a48f58a6a7125c2488eff26923d929a3c29705423b52708c05f049212d40cc807100a202bc39a88330f861dbc70893471dfa3a6c15994b8a68f12d42e7851d033201c49e38f411da2019472d4f4185663c9e31a86849d3701443748ee11dfa3c4c03d82b304c608c40df82169c23017c25a85cf0a3a172c0288439072a0fc41f586230826104434282b318c33c042f18f0288733bfc9a48e9a849312d4a3e406581e20c5439f401f803e019412492fd1eba3c9c63089071e7e10e47bd8e11053e127c0388051038a32043128f4117d9241e630807103320d2c4834c6181a2037463049079ef60a7c97e8f5d093e01f402880af0e6220f439289071e3e3d3c7b7935909462a8470e4f4f8dd23cae3458c82920f4bf47958f7b1eba127c14f8051015e1cd441987c30ede241c02d873710461ecc02f82a906d63dbc7a7933ba90a51aa7a7c2a900fa0e3c22a80b92949241e7bd829f1eba127c02f80510d621aa43748eed0c8e0714312821d120e0fbc18a851d023639ba793c01f00ca3dec12492fd1eba127c03e80711e0a288c77682a30c4a3d3c3bf8f3f03323c9a7a7c0651e0a092406d9423054e3c7a793c07d14463bb479592fd1eba3c9c62a8f4184623c7a795d2fd1eba10342088f4f0b923dba793d2fd1eba01f402f82a71c9a0dac2088f6e8493019412480d91d5539963128c7a9bfb0a9ca3f4249803e01947bd8f6b04923cfc3bf8f050cb237f4708ceed000e4e1c798813d1d5537f60328c811e3e08c45824c8180be2dee37487b185560dea3bfc05f0dd219de158837a8873063c7554249803e01947bd824928e64ffc7824249803e01947bd849b00e2066402882a5015e1ccc41f877d1dda092478286590696071412a424980ca3bb400f8f7b093601c40cc8051054a02bc1248f1f04621a2415280af0e6220f4a65424980f61ccc41f87070e6220f4392806500e2014437482a728fe097c1318e1d04ca06fc01b821fa952021c21c808d82a6004a032c01f00be0924032808d0efe))) (q (ReplayFast.packedGroup 6 0x1234038801f096a3944046829f00a2055c057873510661f0c398883d0fae10441ca83eb0a3a17142e886870995023600f84b502a6023463e9473000e3be263ec01f096a129c04684111ca212b4258848d019602fc0a586b10d521ba432382bb04be099410f81570fb34f043128f4f1da9087e393807100a2087c78a8ee504621a2c9a5472785320a8c76a42bb80a23bd476882310c4a31f2046c0cb02a6017c374808d28e6086e1bd8ef8811b007c25a8e51095a12c4253848d00e2014435886a90c8e086c15d8727011a37f476882a329464fa49de408d811a063c6ff47278dda1bac03f845b090e1ba4632421b82a6007c24680cb00e2017c374815702aa1c9c10d808d1bfa3be41bb83851d2a04f477b408d803e12d472884ad091a381c0468e048e4f007c25a8e51095a123477f8ee5011b0a8c046421b806e0e5422d80890e521c9c419883f0f861f643864153803e017c3748153019e036406d80d101ba3a5c266834b1bfe01dc10d89bd0fb64f8c7528ea31d264f1ca3e8e551d5a382e18a8be58cb22f924dec4a709623d6210dc15301b2034406e8dff00ee036c74b84cd0696033c02f821b0fb619c49ac8ea68fb7016c15480cc8437007c256821a8ce30f8c35886a90dd251f43238ea51d5a3a4c32c8e64899b3a546fe8dfe84a7386c6fe8f008437054c06e80d101b6007c25387911eca3c6470d8dfd27fe3c020a9c01f00be1bac374821b048a0d2c129843725fa12b42e581530ce213349f78f130e3e4f8c03f826905162ce238fc49527ae4d12266c07d003e12b422a839d25fa3d1402f85cb0ba2114422b824502961bb437586e91dc2382ca3e8f13099a4f8c03f826905163a8c0c3817713791336118803d00a2105c035871f10661f6c34684cc9c1712b497e843702961bb43749345092a4f8c03f8eb7030e27f2338c153003e094c256821b06960a7424f84910ce24f5c381c07d095a11541ce838f005e009402f85cb08a20d2c12283610dd61ba4a3e870326b2178c26a828b0716382c7a68c5d16620b146254f4d882610347a64e0b8dda052c0c386e91e1e382c74b840d27751c0e038805f00a23ba478c8f4b038a08c401e840d00d61c6c41e8703002603c408a8e6a8ce301f400f84ad08aa0e7402f85cb08a201c40a586ed0dd23d4c96d86711ee6103426a8ead030e4eea0a9c01f00be094c25685cb0ba2173c28e807d08aa0e741c7845108ae4bf410d829d033201c402880af0e621cd441e88330e4a1f5c3e18f691e8a00f40a9838127de3c4ca0393e304d2022aa03c41709894fbe03e8455073a009422886eb05520dac06680e525cd054e129807d003e12b422a839d25fa017c2e5845108ae0e3c2e7851d04360a74038819900a202bc398883d0fae1cd441987c31ed23d1401e8733107e1c1c39285d1038a01940098e6702a614f49f78f5b083613127b4c0510e1a0fac209840d1e9a178c7a54253803e017c129848d0b9e3914a038f55278e14e47b48e688c8b0adc3225407803e086c1298e45091a0d2c24d843d280e4f5c7bc54078dd2017c246942728fa501c778831517c9509e1b086e9284e0e2c6294f4786fe314a722c05f091a172c24b84911eca178c72242538436007c02f82531e8e4ffc7aa93c7096239a42e785391ed304bc7b44f4784a6007c76e8f7927ae3d1a7bcc05f1dba173c7b094070a7204bc7bc548585521a027a3c01f00be3b742e7851d04360a74038819906960e040e28065280e3d1ca2cc6730cf54f569ea8e6a8ce701443118bed046219ca7a3c2ad1e8d501e7b093c71ce101960cc807100c93d1e76e805f0dd21a047b0805d278e3804738831511a53b7625884b51ec1094e10d829d00e2066402880af0e6a20cc3e18733107e1df4398883d0fae0d2c00f805f0dd2094c9ff8edd0b9e172c28e85d11e560fac1f78011072209547a3866d18be132c2178f649e57104c2088f690bc63d9276ec21b053a01c40cc8051015e1ccc41f877d04a64ffc76e805b0e6a20cc3e1834b003e1ba406584a71eca1044a03824f04ca50847958f14a84302e406582dca6d317442654edd84a619ac1f1821b06961ac4354864727fe0aee9ed93c084a7007c15d82531eda242e25a93d684a7086c14e807103320144057873510661f0c399883f0efa1d3400f805f087e094c06582b70b9e172c28e83eb0826104448542bb9dba086c14e807103320144057873510661dbc00f82bb1eda3b9478a84b518c308c4a1042bb84360a74038819900a202bc39a88330f861ccc41f877d0e9a1cc441e87d7069609141b0801f00be10fc630879113fe173c15d851d283e0fc276ec01f1dba0aa41298f6d121312d4340425380b6086c14e807103320144057873510661f0c399883f0efa1d34398883d0fae0d2c00f805f0dd210fc4ff841128261c341f5862308ae10ec22d851d28b2242412985cf04ca02e425a809f1c413b7600f8edd04923db276ec21b053a01c40cc8051015e1cd441987c30e6620fc3be874d0e6220f43eb834b003e017c21f8c610f2227fc2e785cb055a14747b983eb0bc63a062098f7898c3017c02884110e1a0fac21d851d04aa173c0e284b51de127fe02f80510f22173c2e5851d07d60fc420986230d0a242e7b985e31ef11e4625384b51ee51c36028841107d652ec262421b8332007c03886e90436) (q (ReplayFast.packedGroup 6 0xfa403e845108aa115c1c784c727a651aa1f4c4b90dda17ac208849107c6007c03883e928d64f6c31284471dda3a4c33694a686cf12e437685eb003e1ba47bd8ead284617641b343e9803e01c4007839507d2057475281b31ae11cee1f183eb07de0e3c1ca8ef727b63db20a9c3e3003e1ac435481531e7e3b640cd873b16f7394454dc6470ee718946bf473b8196124400f807100a212bc79c83950bb63a7ca0945db8f821f0c41f88330f9a1cd422080af08b60a6c7078dfd1df1054e208849107c612e4038805103321cec08884b7015e1ccc41f874d0ee614742ed80c5003e017c0a945db80e2066402880af0e6e208c3fe80cb017e007c37485db1c763934a3882630a52395c0df94a51cb11dce39a88330f861ccc41f874d0e6220f43eb8199017e1044248801f00e201441f583ef071e003c229816102ba115c1a584c5284606cc3128e928e77066406580c5017e1244038805f00a21ba43b9851d0e7602bc14e82a11dda3b4429482631cb21f1e01681168ee712bc0cc80cb017e1044248807100a21ba43b980af053a0a8421c8ed1072a37f412f83eb1c0a09943e3845b286e52a23b9c0510e661cd441f88330e9a1f0c04683ea8e7712bc06584910e661cd441f88330e9a1f0c0468e9f28d5132e0628153822e053e0cc80cb017e01c4374802d01d6098c0b0815d069638c2046c199003e01c4007839502c20d2c21c401f80be007c0a9808d019e036406d80d101ba3a7474b8dff055601dc75384a71cbd0236046814f1536132c15a94a1000d053e3b9814f003e017c04685cb0b6e1cec2658a9b16f61f662f187d9278e39b25bdc07100be3ba478c8f5927aa08c497e81971eca126c9c993f11e012a6e64084ca8fb33a8c09f8f5a8e77023439d8e508f7f50447284773811a1dcc9eb87bf000e132a3dfc05f0ee61ba4154837b09951dce25c814f003e017c04685cb0b9e1bb43b98e5109962dec70b87b99dc23c4c118868b16111dce046873ba80a132e0a7801f00be02342e7815308973cdc9e385391cc204bc79e414f803e017c04685cb02a6053c22584cb27ae001c39d813f1d39132e225814f07c6023400f807100a21ac435486e909963944323849f1ca61c9c3e188330e6a02bc0c781571d2e3a4c31282311535132e225801f00be02342e581530ee602340a7844b26ea132c24b801f00be172c0a9814b0dda1bac34080bd05720acc79d8f0b1e723be49ac84511c1e0a2c0c38e9d09aa05dc13489be8997112c00f805f011a172c0a984cb0ee7104ca02873b9e76178c79e44cb829e007c02f808d0b9e14740388051099602bc3988735107a20cc38d87c307d60e3c00283951dee01ac78a82311dc9132e0a9818f0d020ae474e444b829e007c02f808d0b9617440a9807100a21244208844b28e64f5c72880071df23c2c14f868b09961f7c3da873b015e055c7a7444b882212440a7801f00be02342e585d10b9e14740a9807100a2086c72887270ee6055c0578c7d08951dce35483e30d62191c3ec421b88221244028868105220ae41598ef91db23c2c0e2823104360fac1c783951dee3ce210dc7c50ffe1dcca0f8216829f0f8c00f805f011a172c2e7815300e20144374814f27de0aa43dc94851ca24efc10d829f13f202bc76486590f7d27e6374818f06f63a723dfc3950552016c28e805f00a21bb43998735107e20cc3e687c308860fac1f88457080e10343118221003600a401887db01d217bc7a5858107b1086ea3986e904351ee60a782a900be007c04685cb27de054c3748ec900a2023400f805f0b9e14742e585d1029e0aa420886811ca2124425c80710dda1ba41ca83eb0f7e1f0c41e88330fae1cd4262845b08761ee4057815718b6161c2f747b9a8e60a7c703898d0ce303943ed414f811a054c00f807100be0144a3e8e51093e386c76b8e530f8620cc39a80af031e053c7528e9d05561ee20a7c08d28fa394424f807100be386c76b8051003e394c3e188330e6a02bc0a78157031e1efc41e872502961bb437484370ce2133403f8037011210ec0c389f89ca7127c1f1805f0b9e14742e580511ca60e3c1ca8ef727b63cac1f74ef780fa115276bc291053e0a8c0888ed11dd201ec0748e5fa6860332729c49f00be173c28e85cb00a20fac1f884130c4a52ba70dc08d28fa394424f801f00be172c2e885cf0a3a01c402884111ca6112c70d86251cbe0a7ca4180ae9c370144046801f00be173c28e85cb0ba2054c1f1947d1ca21044729844b093e1aa4358864700e2386c9e04e5f87c61ba49ed862500fa1154768803128b5112e24f83e30e621cd441e88330fae1f0c26283eb07de115c1c7844b27b5394e2088153011a51f4728849f003e017c2e585d10b9e14740388051072a0fac3df87c3107a20cc3eb8735098a10ec96f8e1b82ae02bc14882a31ca502360a9801f096212d4728808d1e6e26f470d8f13000e1a2c77082311611386e02f80cb0dd2054c00f84b11cbe02360a9801f096a394425884a70d621aa40468f3b1c363c640038ee90c8e18941188b009c37017c06586e902a6007c253808d1e760ddc1c28ed71d4d31f639a88330f861cc441e87d7082201441ca941307d6189428e8ed50b8a1a2c9b4408d82a6007c25680cb00be1ba47648c7d003e12d47289365011931f600f84ad0196054c02f86e91d92) (ReplayFast.packedGroup 6 0x14742db80650fb24f521f4c05f0b9e14742e580511ee63de42f18e810e750d9e00f86b10d52129c25884b50f2226f454d8ee884a7054c00f805f0dd20d9c1298ee901d231d44b6896f019a0d2ca444253833201c4028815306ce51f408880af0e6e208c3fe8733107e1f34398883d0e36007c37483e907c610fca2992fd07c601740cc807100be138c12993fd054e1d0a271cf6f1e0a03a43e3425380ba066400f805f0b7e25bc2dd85d104a603341538f0109c627d620384e489c7174428e801f00e2112c220845709c5094e0a586ed01d203941298ea7030e1d860bb94448897332c02e8051071e0014202806b0c9a27d46c3443f833201c402880af0e6620fc3e6877d0e9a007c3748f7328464d14074834b038a10fc220890302be093c22b808502e609940508e2087d3007c35886a90c8e3b5c3b983e886cf06640a9801f00e2014437480bf01960d9c08880af0e6220f43928761089637fc2528ee918ea0d2c780825328e2098c12f80371d8e06fc132822d03d2021c07f8e48889706640388051015e1cdc41187fd003e1ac435483e30c8e112c7768ee9099716fc6bf852107ce3bac2198cca8897007c3b9819900e2014405783e9803e1ba4a29942286cf032c0cc8153003e01c402f8051095e12a42598f651ede3ba47ac8395054202bc3998735107e20cc3a687c31d3e4e941f88e6b0a3a132a0a9c3e906ce3b640a9801f00be316c2e7947d1ca2112c63ec6b10d520f8c54d4c5b803e01c425884b5095a3cdc7288f390c4a0e54a098e310f82315641f87cc86cf0d9c1f4c48d09221254247947d26890d9e0a984b900be1bb41f485cf0b9651f40888e1706cd1f1e03d82a701990d9e02f85cf0a3a51f4038819900a202bc39a88330f861154399883f0f9a1df43a68731107a1f5c38d85cb0ba23b847b080651cce14f47ad841b098a115c1b38f550e1b01f42284367803e01c41b3845b28ae38546fe8efc88ab0144208873a87d306640a9801f00e2014425884b5095a044405787310e661cd441e883f10661f5c3e687c308aa3b847728ef1072a0fa4386445580e2066402880af0e6620fc3e6877d0e6220f439284ad0962032c05f801f0dd21f1c2088edd1eaa115422284410cb2001462d47c780e2066402880af0e6620fc3e6877d0e9a1cc441e871b0d5212d435884b10c8e12b4062801f0f8e3d5422a836708811f1e038819900a202bc39a88330f861ccc41f874d003e017c37487c70696058463780eb001e03c431283eb281239c23e3c07103320144057873510661f0ca11947f0c4a51c462a9413045a3b0a0a9c4b9003e01c402881530f8e386c67c8f3f1db23cdc0cd805d25fa3ce4a3e81111ca202bc3988733107a20fc38d874d0f9a38c41c7801118fa101c7264e1b8926123c73a4cf983321f1c0a9801f00e20144a3e8111015e1cdc41187fd1dae397c97e807103320144057801f0dd2386c78194530e6e208c3fe8733107e1f340cc801f00e233e2781c40700ba01c40cc8051071e0044726c3ff0c4601a45f64e1b803e1ba470d945325fa1cdc41187fd0e6620fc3e68199003e01c4a118e4d0b76332c2e98f03054e1d0c22084bf1b093c0e9fe8f030882109422c8efa9daf1ac43548f610c8e35fc764cd830cda3612760c0e501993a8e02880af0e6220f438d806b00062fb23e3c153003e01c402880bf019612343e38f3f1e6e066c97e84b31e72044472880af0e621ccc41e883f0e4a1f3471880051d461dae3b58ef89d471ba46fe825f1c1e099422d808a9c63515c2208ef908b637f47074c7da5fa3ce400f807100a21bb4375838f000a003c1c9806b02ba3cd411681731d76109c30e804b279e121c1ed47c7891a054c00f807100a21ba40cc8c7d022202bc3998737107e208c3e687fd1bfe4bf47518e310f8e514c67cc4b90dda1bac72685bb0976110467c93fd1bfa121a726cf6b1e0a11046fe845b1c391f1e0a98051003e31f42468071033204440578e4d1bfe017c399883f0e9a1cdc41187fd1d4638c420d84070e721ffc41280c509721bb41c7800f02c20d2c3e3851d0802188c33c84c10bd635d23e3c199091a032c06280bf0dd201942df8e6f1e0a3dd413185410f8d3936399883f0efa1d340cc8071268a508c21f8e4c9d4706642468e5f8bae3bb2718d2fd0e6e208c3fe8733107e1f340cc848d003e386c7268e310baf175c2dd4e318332123406580bf003e01c47184e4d8e6620fc3e6874d0332123405c80bf003e01c49a2942308820d2c22b845908b6057c7a98e2102e6012404e4e319c9a3daca2b8f049c371ccc41f874d0e6220f438d8199003e01c40288005001e01ac0b0815d045a0d2c25c86ed0bd652540d98d749bff007c3748ee118ea0d2c77e94711d8208b45744c7d8332123406580bf00e21ba425784b31eaa3b8415080af0e621ccc41e883f0e4a1d343be87cd08aa1104002843f18b73bf46fe825f1c2a09940454455854202e405f807108ae116422d8f451c2a37f40248efd2992027a1b3c19900e20144002843f00d63bf411694711d81054e00f86b10d520f8c0a9947d0c8e0d9c223ced90ee639421b3c15328fa0444248807100a206641b380ae87d3515c22d8ed11bfa38121b3c051092210441f1947d0e6a20cc3e1873b0e6620fc3e6874d0e6220f43eb81990d521ac4323801f06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1c442e7851d0435087e0a98411023a01c402f8051043e52cc05787310e661cd441e883f10661c6c3a6877d0f861dbc129874306963b641188ea3269e01ac31180050d0a0fac061851d021e046c730425380e2014408e94b3015e1cd441987c30e6620fc3a68245003e017c374947511fe0584075800f01e20faca048e5c843f047410f8253268e0a5476c4253843e054c208807100a202bc337942d056652e4129466f80e23b44118941f1d45087e08e8f0b1dea50b4159866e82a7007c08e815328e6087c00387d986d61e46728876b8d1636123a1c01f00e20144374816118e60004006806b0586093a1b5c6e9044b51d463a421f8196017c37484b50ed6032c02f86e906f612bc065811d00e201441b584af02a651cc065811d00e2014477c8ef5052e08920a9c11d003e054c10f81991ca2361434587431e15087e065805f0dd20dec08e81530576087c208811d0576007c393879128da3b623c8c07104623a8c3128e508e4f51b478542bb8e4e394210fc6eb023a032c05f86e9029612e420881530576097c13181cd051e099401883e300e2014405787310e6a20f4419871b0fae1f0c3c887d9096e087c7788f6d04624ed23ecc41107c6114c22b8471098e1a2ca2042bb87c61aa4358864705763c1a3c8ced51c463c8c0e094a482a7032c02f86e9096a054c3b5c37b0e21054e065805f0dd20dec0a9474380be032c9b5464586962a620a9c4af019602fc208811d00e20144374864502a6098c0e6866f1db23c2c75d8295046200ec721466f823a01c402893470449191625780cb023a01c4028836ba96608960578e9f04a5054e065811d00e23bd477c8ed1052e08c474f8ea2823b007c02f815300b60aa408e848d044a1a04a4d8e5109361dac7b78f6527de172a112c48d092212542478e1b268a172c32293ef1ea904760a982a900be1d0c0a982a900be1ba41bd8225023a054c154947300b6007c02f866f0d020daca36879086d73cec72880e906d61f6406647919e021dae074896f019919be337946d1e76129479b466f9e02129477e42d9895212cc7ac422582a60aa402f86e906f60892167c0af18aa1cca112c11d02a60aa4a39801f00e2017c02882cf0d024f7405787330e6a20fc41987cd0f8625b433782d9120e172c9f782251e560e542eb89fe8cdf01c4028815328e60aa4167868127ba1daa167c11d02a651cc03880510cde25ac9ee80af059e3cec2538f3e859f1ccc41f87cd023a25ac0a99473003e01c41678907094e12b43c885d71ec925ae25a84a91edd19be08e815328e6007c33793dd12d525b677c8f3b1ca20dac2eb8f3892d701c4028876b815e1cdc41187fd003e16ec37e8d848cdf1ba42548f3b28a63c0208ec1530552017c3a1811d02a6017c154936a823b04740a982a900b6007c02f896b0cde4f5c3b58e511e7e3cdc97e8e010fb3138c79c476b855251cc02d801f00be1ba43b585cf0b963de49f787d9069631c448186591c023d523eccefd0a9214e49c8476b8dd23d747828f7b25fa0d2c6fd8f6a8cdf01c4028811d02a60aa44b59399015e51cc00f876b0fb219ba4b5c11d02a651cc00f807100be0144208896b12da4f740578733107e1f3416c8ef91ca23cfc2eb85cb27de3ce216cc73510661f0c399883f0f9a1d340a99473003e01c402f8051120e173c2e5851d27de0fac112800f05b1241e00f80711ef63c1448385d71ed525b6a42815292d704740a982a928e6016c00f807100a21dac9ee80af0e6620fc3e687d91df239442eb8f3900fa52da3ecc73710461ff40a99473003e1ba463a85bb0696176474a476b82a60aa4340811d82a60aa402f86e906f604722ebc39528ad0fa63748c74823b04741f481990e2212c479b43e9823a054ca3983e9003e175c337cef91e6e394497e866e8baf054ca3983e927ba01c402880af0e6e208c3fe811d003e1ba42eb94531e0a12c477e411d82a60aa402f811d0e8706644fc411d82a651cc1f493dd003e01c402880af023a1ccc41f87cd0e863cfc72884ad1e720e54718474382a651cc1f493dd00e20144057873510661f0c399883f0e9a0474154805b003e0b3c1a58161001e4cea167d4731e0a12b4112c73510661f0c398883d0fae51cca1182cf1dfd047620883e902a6007c038805f00a202bc39a88330f86089408e85b707c61aa4359855729563982112c01f0dd2514c25c81530552535208ec2a900b65134112802d0c46047428e83ee8e773cdca298efc8e2306640cd8f3e87d3054c1b3c2a92819094e39a88330f861ccc41f874d282651ac0468f3882a7017c37487b102a6094c79d80e9003e017c1b3947d1ca20fa479b805d25fa3ce427180cd054e1daa271c07b0e2225aa1f4ce5118fa3b621b3c15304a63cec76c801f0d621aa425284a916f63cda129c153003e017c129848d06ce51f41f4843f25fa4f1c9d68f7927ce0c54614443f891a017c2e5801f02961bb49df8f5900fa11449ac85c90bc613540c38f451d6e3d6c20c8a0c87d3123402f85cb003e052c37483e3093e4efc7b9807d08a20dac2e485e309aa0a9c7a6948b18b10d9e1b3949b1ef6127c24d8b691dad0d9e246947c84a706640a9807100a2094c1b3947d022202bc39a88330f860fa4729838104a6054c1b3819900e2014402f947d022202bc39a88330f860fa472985cb0b9e) (q (ReplayFast.packedGroup 6 0x1e3c782408d891a50b47a0937880db047400f821f011a03bc003806d15d10b663bf8f0081df023402f93f2811b087c0a9811d003e01c4028821b011a51cc79980af0e6620fc3a6877d0f9a03bc1b582d928da3cec7288f3725fa3ce4271865928ae1114007801108ae0574128817304ca09a470780e701410b661b580ef02a6086c0388051043e047404694731e6602bc399883f0f9a1cc441e8725003e0b6479d8e510bae3ce403e935909462a8470742d985b20dae04694731df2094e08e815f803e53041c58c9881df054c10d807100a2087c08e808d28e63ccc0578733107e1d3415b825301de057c79d40ef856e054c00f807106960584077940f1c91094e15b94731e02057e25494a0811b054c10d821f003e01c4028808d022202bc3998735107e20cc3e6876f02be094c16c8f3b1e6e3b6472892fd04623ce49d594570c460e4c2118f3485b3007ca36425382be054c10d807100a2023408880af0e6e208c3fe811d003e017c1298ee11da20e0477484a506d63bb2129c21f003e093e1188ae882bf086c0388051011a0444057873510661dbc10f815f049e0d2c76c8e51046218949d5424f803e0fa20afc6a9011a1ac41f18647003e111c00f8153011a057c35486b107c6191c10d807100a20444057873710461ff439a88330f86093c7788ed104a6394c2658eec84a7032c251944f072a3b92127c01f023a054c046815f0d521ac41f186470436044402f824f04a63acc05b86a90d620f8c323801f0ee6007c08e815302be0f8c0388051015e1ccc41f87cd0e6220f438d94410b923db41ca842f0c89094e3b98f06849f007c0a9808d02be1aa435883e30c8e086c0388051022202bc399883f0f9a087c37480bf0196129c251824f0896097a127cf07120e1894417415f8d521ac41f186471dd21dcc7b9408d82a6086c08e8071011a0b6412994b30872057c3a18ed882bf01c402880af0e6620fc3be874d02a60b6410f811d003e1ba41a5890302c2057c0068173049e0994134826728b219da21cc153043601c408e82532966023416c87431dd1094e0a9821b011a0b641298f371e823be2129c45502a6086c04682d9043e04740388051052e02bc39a88330ede094c9fe8ed10cde101c0388051015e1ccc41f87cd02a60b6408e801f0d0219ec05b867309c200449af421b8332063c74e408d811a086c08e94b3043e007c03880510dd202bc399883f0e9a1df421c8ed90696240c0b0815f001a05cc127826504d2099c33bce0527a23ac221cc73510661dbc254805118c1086e10f8153003e1ba4774821b1e75023610f801f00e2014422a84a926924dd477c8199015e19bc3998407081a20fc77d874d0f9a17240468681087202dc322c44108ae138222ac21f02a61ba47748f011e760a8403d82b304be0664225c2650895087e0a9811d003e017c78c821f08aa3c8c3228f13272a129433b8ef50cb22b942158069198d19de1588eb28c8b001c76a8f230d621aa437586e907c618943238d7b18de2b8c1168645048a19641238f1516ce4d6414546459dea0ac47114455843e054c08e94111e31087e0a9811d1e3201c40288f0b0332191479182a5015e1cdc41187fd043e3c4c2528f0b0332007c02f84551e3e1c9c77a836b8b763acc2e880b7094a10ac272421f823a191400f821f28e60daa322c11d02a63c6425493d7023a3c2c0cc807100a24d1c0578733107e1d3408e8f0b0332054c78c801f00e24d24a3a816101de38d20a9c11d003e017c3748153091a124424a848f1c364d1438f9405272a191497e93c71e723b9433b8e108c8b1254248848f268a386c00f86e91dc23cdc7aa8231285a19143c746779cd20d2c112c31517bd086e118864482a7047400f821b044a001c72881530d162b9c036c23100d9054e0a9811d043608940038e510f720aec038814b00be014433b80af03364e2c9e38f1e8cef017c3748733107e1f3439c86771de91ce697e8f15003e01c432c9457088a36041c984bd1e1e109c66342258436089400f8790889701c4028801f046253049a64225823a086c0a9801f1e163c4c791836b25fa01ec5118f15044a115478f8ec90895115602f85cf0a9214e478e444b833201c402882a5015e1ce43ff88250e6e208c3fe8733107e1f34398883d0e36007c2df851d0b7619e426084bf08961102112c11d00f6288c76a8245054a066400f807100a21ba406582631c4606fc1168ec917d9086e02f86e928aa054c00f86e9043651cc9eb84b30e75086e0a9821b00be089422a8199032e1c4479b939f1cc111560a9821b044a047403884551e6e3b647a082951df21d0e0e2945888ab007c374945308a91a163a0881288ab0474038805102a6086c14b80af0e6a20cc3b7822504a63bf4337805d0c6a101c20b83ff07363bea129c2b31e821a143118e9a844b04740388051019612d425987111dc23cdc1508231015e1cd4419876f1d3e3b8402893ab1d35086e08e801f0dd23c4c2598f410449054e08e801f0d621aa41f1821b02a6001c72886470ed61dcc76a4153823a086c00f815328e61f620a9c11d0436054c00f807100a2044412980af033239443b58f0a84a7017c39a88330f86115428e85cf043e1dac71d80590a3a017c08d8e3a843f0f8c35486b10c8e3b543b98f228437054ca02811d02a64f5c02f821f0332) (ReplayFast.packedGroup 6 0x3954747831504522a5a10fc26506d64d1c0cc8071043e0dfc06f942b087a08941248e5900a61a24168424980aa4d341148bf1062a395a112cef11d9a0154114934c843f3b54754838317e1054e1c593470dd2087c0a98e931d2a3ab472a83150491054e1b5819900e20dfc06f942b087a054c02980af0e6e208c3d982250cb2176c768422583323bc47838315297d087e374822528ea389a0dcc06d071604742668ed51d2e087c78f80550371112e00f8de900da04742258451099a138c322c01f1b91176e18a8bf089c74d1c00f8dd11ca2066403880df00aa126c057873510661f0c1bf801f09c6173c28e80651b864f1c9d48de489c701ec00f86e90196129c12f826513891336036838b003e372496b9400899701ec37586e926f6097a0dcd347033201c42ce8c99037606e42dd80af28921ff2225c06d071604742258455803e1ba46fa8dd31b9219641a58f4688973bd49ff8f22823b01b408e807b05661ba412f8263039a0994122808d268e06640388451003e37446e493e127d601541bf934c823b52f408e83e9803e37a208ec11d095201b49a3819900e21ba41c583e91da23b54749834b06fe037c47b8c53189e10f42ce80af1dda1cc42e5883d0ba21d740de81751c5d0fa6036838b023a12a49a383e90b96173c2e8851d08964e841a584550bc6007c3748dc91bde4f841bf8c53189e10ec21e8c4d00ca11dc26a8dc31bc2312c9e3840b1bc9115603684508897015437686eb0516061c2258451003e1ba46e48b2f1b75114600f8dd6889706640388ef51c0e3a540bb80d506fe06f45018a010ebe10f4a2e44458e6e02ba1f4c06d0716057e00f86e91ba6375c6e492d70696057a08ec06d268e0664038801f1ba237b46e98dd700aa038c24780af0e6e208c3d9834b0332007c3768dc907d20dfc25a85cb0b9e52fc2f783150a7a370a036ca35003e377400f8de9088a0444376806d023a51c46fe818700e2007c6e88dc31bea37246e68dbb00aa0c5424d803f02ee034c4f693c50876279a08ec06d088a0472036c06d0356111e00f86ed25ae37c46e4946d1ba637f40c387611b751116a5e806c87d31bb42f5801f0dd24b5c6f88ded1b921764636424986962f9208ec01f023a374a036c9b300da053e00f8ddc80db01c40a786e900da01ec15382630046097c1328dfd28e206641f48445003e09246f4444581d212940664249803e37d424d8dd100aa09221f4c07103320fa221cc6f71b090fa60a793bf27621ba4036807b054e098c011825f04ca37f4a38843907d210fe07484a7019910e60a786a90d62191c00f8dd11bea379496b8772829f007c6e2806d292612cc00f8ddd00e2053ca21806d00f60a9c374825f04ca37f4a38824527624de41f4c01f1bd2092600f8dd11bda37346dd82a1007e116c06b80efa786022a036c6b10d521ba4077814f146a06640cb87111e723b6477c8e511cc24f1c32c86471e6e01b4312815718f5053e0a78e7f0492017a0a7c2490e2103be00f814f01de28d49d08ddd0dd20d2c08e8ee51cd20c545f4411d8696007c3748dd11b86382c6fa40ef946a0ab40a793a101de12cc79340efa8861aa408e93970d664ec4a3e8249091a155c0778f391db23cdc79f8e611e760e54294859d182a2b6410883f1087e176a077c24928fa510c1a5848d27621bb42f583e9108210e40788ee51eaa3dac22280ee88731234374859d10823bb4755896b01e20c540708be1015e1ccc41f874d0366056a0a7d3a1029e28d400f86b10d521ba46e88ddd1bd237d41a5865918e24b5c9e386471cca37920a7d443023a10e47438e7301c2053ca3e4439a8fa510c9d0811d096a053c21f844508723aac070896a888b3d940708ea4887f3cec0708e9c88731674a364381803e37240708dec823b047414e829b1db1047608e8ef8829f12cc9d8848d272e02bc399883f0e9a12d400f8dc5003e377402c801f022a4b5c0a742d990461cf2129c68b098d093e25793d682a7054c73842259e2a3bd432c8f22836f52cc7998ef482a7196472d401f803e28d208ec2a11da103be18a8a64815b4ddc38d405f833a068473781711d11007e02f80d901b63a5c640805f01b2007c74e406d9db2394435886a90c8e3cdc3128d7a803f1ba400f806d00be036c06c8e9700be034406c84cc80db0d2c54c806700bf007c08e806d00be02b47288007043e093c9f340ad80be504408e815300da017c077848d015a007c03886e91e324f5c7748231270a2a641238ae481df19ac3df82d880bf007c37480ef28a6017a0afc37f189d017e036805f2936054ca0b8e511e7e4bf424f843e80bf089402f82b7281d017e036848d00be057c12981b71e7e3cdc2e785490a7239b20afc22502be03bc036848d003e052c02f86ed092e12741c08f3f1e72172c74e807d26b2172422885e309aa061c7078f4d02ee28321c0c06d093a125c0a9811d003e0d2c1c087031c890e0612286eb0dd23dac9ac828b1c3a09a459a422581de01b42468153003e017c3748f3b27ae0d2c77483811eb24bf47b28499044a4f521c0c06d091a4f5c0a98497093a3d943818f6e82bf04740af8f0a86d7530464c40ef80da054c08e801f01de526c10f8e51093e126c73a843f0716526497e94011e71087e9ce8f2281df01b40468ef901de4ff421b84991c223c12077c49d26a6))) (q (ReplayFast.packedGroup 6 0xf826fdc0e7013d37d63d082f89be31ae43104def85d60d726f6c7e3100e181c34b85069bd307dc1844de585d60c226f0c3cf0a3137761e48ddb89ee145a6ebc3c90a35374e27b85149ba30f3c3104dcda63e50c26e4c07100ea31f427687f70e8e14226e2c2b106ed370e2fe85fb006536fe25c85ea9b770e0c3d54d81820a05fa6bdc2e706a133e60e6825c990301d403986618bea198263ec4ed0b4d31ee158835527c9002602a87c5276e4d5c6be8009042d31d600c81fc884b0e6c21283fc8d0b1a143144c73809202720cec70d1dee0e749734197833a065c639419d833a45240cf91ba833b06740cc81a1229531ce0cd8199232131c69ec87c098df0fb4636c0ad00d5316e62d9017054a4072630c6c50d82080a62dc299052e40da62cc5ad03153156333848898a702e405b8680989f03e41758168989b068c08a4c25873615244b64c1581ae010422f808a97db0b7406584e097d302d416e4be588661fba5f0c0e905b9190601d806a8c7f18fc32086bc97bf16bc36186f496f716c437a4b69874e0e9435e4b67873e0f6259ac4a507fd2076141881c905f03944174b2f81d20b7a56cc42707fd2a8615582dc9537009c08a4a9980b206a4066482fa79e09fc023882e94cb06ac08a4a2383520aac1c2837094070ab416e4a0181d213824ffc36f019927e615581ad087d26f60d689bc93db160c27b932a93cf0e441f5443d8352016421e49c5873e0f724dec2b925d925b625883fc92d7185435e490b8b5e1452483c031040523fe25283fc91ef0c0c10148438c3a21063728656907f188c32a483d80620f6a41cc1d1040120ce35f86f490631ecca58482f813e20b62d98184905714f408d482787360ffa412c70b0f2d208e1c883ec903b11ec04f48178736109c1ee47d78fae131240ac2b906f1204630e83dc8f231e4434e434186fa0d02405c4270fa920260738477013d0e861cd83dc873f0e841cf86bc850b011c142847f013d200e23f86f490031e8c3cb47ff850a1bd23fec5b1030d1fc62a0842d08051fbe37286548fd34ecc1f640ef80de03ba3efc05517d91f6606993c4877313cc1dc47d580ba4bea3e9c05727351f4603994668f9b0374a0345d780ea175a2dfc4a10b7d019615080648f97017499647c38dd24bfa046c24501191efe248946a8f770a6c9e647b9803e4b5a035c05100d5056e038815a842b015410a408b80de022a128c07304a10576038815c82c301c40b043ed80ae0fb2043c06f010d110e03a844287d7015c1f543f180ae0fc21f7c05707dd086602a8218843b015410e421780aa085a220c07508810226037808884ab01cc12a47b790721fba3dac8391011004e41980128ecb20cc3b247b3907a4e8a3d7c7b70f5d1e863db87a08f1b1edc3c6477b8f6e1dea3adc7b70eb51d263db87488f23200c3f8478f90061fa23c4c8030fa91d6640187588eff20ac40e477d905620523b9c82b0fa51dbe41587ca8ed720ac405470b90861c2a3b4c843102d1d8e42188108ec31ed4413475f8f6a20023aec7b50fbd1d363ff88248e971ffc3b4474390461ff239ec8230ebd1c1e41f87068e7720fc3dd4739907e1d8a34ec8310d391c2e416869c80271c2c00947078e0e004a39bc05b28991cd62d893208e671b5c994473180f64c12051c0770145027e03b809e86131b14184444f80fa113a229c07d08a5088e02d82228443016c110426380f6098a12dc07b04b5097603d825c84c301ec13043598dd20d6228ac6c30a290ffe02e83fe822b016408a411b80b2046a04ec0770139026e03b809a814301dc050411980b2046208bc059022d188636086208a371b0c28d45178d86145a289c6c30a2514663618518860f1b14183430b8d8a0c2a182c6c506091b9e35f86e686bf1ba41af435b8dd20d6a1abc6e906ad1c9e03c92c282d701e40b5416980f205a20b7c07902dd100602e84008807017420143fd80ba0ff2057c437015d017e0cc805e8e0b007c382471f8d8a4be2388c3a325e9089e02d82268e07007c6f84677803e37ba339c01f1bd919be00f8de48cd7007c6f045db803e376a271c01f1ba1133600f8dcc88ab007c6e1444b803e36fa223c01f1b7510f615c940a880b1e741c1c82b0f110dae33382888623008401783fe8493017420240af80da38ac03682ab00ea1ba41bd818d035206b405794711bfa4d6c132801f0492370a057c0af06d601b49c382ab0dd20dec0d48c25003e370c6ed83111ba10dae51a806d05561ba41bd81a9035a4e1c420859d1d5604a479840af80da4e1c15586e906f602ec0c681a9003e370c6ed8dd1062202ba12fc7b50fa1092600f8dc51b924b5c6e68dbb01e200fc0bb80d3010e0574392883d0e9502be00f8dd11ba60a6c32c80af1be9057e03780d504da00fc043406d82be01b2112c02f07bd057e00f817127f1054e02980551cb102be03a8055003e1ba415694431bda0e0424780af0e6a20cc3b78153043a06fc0e282631ba5054e1568e9e80db28d400f8ddd003e37a403681530716057a10fc1cb040106e6247849b1ee5057ea39801f1bae057c485845482a7007c6ee83e900da054ca39801f1bea4ffc6e9415382a601b4154890882a7007c6ee844707d1047624c849b1ef501b64d9814f07d2112c06380bb00da0e2c08e86e9037206ac0a9825f099609ec10f8e931d2e) (q (ReplayFast.packedGroup 6 0x265c35f80bd0052228c42d80bf00ee00ac013807b0da20844431866512860c3c14682f50c3a193c30a83ff0d7a13a444a866d0bee1a1244ac8c7124a0c847ff9231081a48ca431c211069e0cac05e802911462a6c431830f817e02f433f834f121a0cac4cb802911462a6c05d802b00f61b5c124837b0dc222544c6830f0cda489a44ad16d247e48ec91e866d0a4a256a187c07906960c3c4b191470a4a46c2431c0bf017a19fc108807d00f61b9c329858b0652254c911916b24721964431432b817a00a44518905069e02fc03e807b0ca2250c33f889911de22544bf8991130e0cac1089223246a196491c4899817a00a445186f7130223c444c8989119608443368321247125962fa860912af37d44074953a30a409409391dc928701dc03d866503ee0a3249ec1011db9247e0f0860e920b0d3c05e80bb01620dec16e83869207162c75248fd8b123a92474c4d50bdd1a7634e88e58f1e141a46fc78f0d39234e86c90c702ee418a1a7c34f118b22f44cf48c19d561e7a45ec6f7132d22de2c6851291671824457c76b0f3922b6172931091170b9417d488780ee01e498a48778b523962439c74d286921ae868817720b521a62bb86de90cf0af41b0838a90c7043c4ad485f85ba0e2a42dc0bd017601f442ac37b00d90d3e761834e909710ec32d4847887616822e3c57126390d3e05e80291146009c19e82f515360d3c42d85c7108e03fc4564847867a211a405c5851015211e03c80ff115e21cc4608155108e043c0928121117a16147e8484780f2451c7d9821100d2231432688b28b8f005c05e8029114602fc015884f1096211c43b880b10be043c2e385a9263221546eb864d10d2080c43581e30422457a2e3c85f10c602fc05d88670b8e15942dc91a090171afc27b8dd30dae376c2a986ed1015216e1a78027067a00a417a86bf063e2a6c05f802b00f601e4225885b109e2144425884705d20bec3cb87a310ee221c42f84f70dae376c4058552910f0ba449e487790c602fc05d85910b0a163c42a885f0b8e219c034810f0b723f2242dc85b069e02f401488a3153601dc03c888710ee222c2c785a91ba623f40878ee0911724140d98902910f216c1a780bd0052228c54d807700f23b840878887116e43044818155111522de0d9812b024e255c2c28fac910f254c42dc34f067a0c7c54d807700f2234c4568ee105ce0bec3cf8759110e216c0d9812711d2163c7d648878256216e0be815511c90d3e19e831f153601dc03c885b069e234c42788ad11be0b9c17d879f0f1e3b8448f84ed11c9216e42d810101fe22da42dc84b0206216a1a7c34f017a00a44518a9b110e216a49ec6d3021e3b9418d4887910e01dc03c8ee11206043c0958127036624f47d6858912850d3e19e80bd0052228c18f8a9b017601ec03c834f10a2212c42382e905f61e5c3cf87a30f1e240c4b28f9b1f260c541bd8fa292cb0ba4093813f1dca0c6c34985089207434c7cb90a9062a08c486d838521ad0d3e19e831f15360d3c45782e505f61e7c3c7807700f23b8448184ed123f1424095812f1f2d0d3e19e80bd0052228c18f8a9b00ee01e41a789531dc23ab42c5891f02aa3e5409390c0923f222c4b2891f036601a47cb4ead9d5a05544b285711dd306cc8714ead80f23e540978eac9dc3429c82a81772151254e54d831f067a02f401488a3069e16244a9496f88560ffa4a9ca9b017a02ec03d807906f6254c77290b492a701e44a983151dd225ba4a9cfa3025e448a1a7c2e900f601e477082fb0f2e0d3c772810f062a254c774c15521893b96857834b214d3b8603c88c1117a055408790a6869f0ba43d187a7069e05544a986d326353b7627585610a113b66369810f0ac2040429793130a113b5e123843b24ae45d418a92249da313b42b881031d9b1424764c2fb1d8f1e843f5418980ee01e40c44ec380ee01e40c14a9b81762a6a316c62d0d793aee0f08e0a9d6f17d43044eb3817a02c416e4e9b9d3646ca756c07700f23ab48674eb18d8a1bd2756d1af02f64222755c78f0a113aa627284869d4f1bcc0c34ea58dae1b9a74fc17b02ea421a74ec179212d3a6e851817723ad3a3e1548e8e957f012404f41db959a2afc1d98ab083b307640ed86bc9d2b1af40ed835c9d2701cc14994349d1f072c1104ad987362b62744c62507dd3a1e03a84990f653a062ea85dd209907a611681c103d139fe2e985bc9ceb39d42e985dd23e139d695785d923dd39ce0d2835502d139c693c8417251939be88e8417223139ae25984029cd30a9c16e4e67894a1382732c6f71b5d398637b8ce29cbf1bec6db86ff19511bee37b86fb194d392602c8e489cb716b472cc5811ba5395e2fa860c938b012c4e24e5588b611648334e53a0de04bc82a4e4d9f763e7c092901a9c9301742a74c6d8922104463683ee9c8b16742204e3584d238d271dc41b082e465a71ac0872866517a221c659088538c6a3480869c5f01ec15880cc9c4f03e49984e23809600ca710c6210cc619940514e1d834603cc08b4e1b8962100a1f0c4ab07c1385e14182e181ca027a16dc2e1016e0b6a70ac5b31c2302640c549f993f20e32707c4b50aa927e64fc85ee861f48dc18791709c1717cc3044e0789d6156c2844e058b521bd2700c5a90a2537fe3f2817e9bfb0ac41bc43e187460ffa1ebc3d7003a) (ReplayFast.packedGroup 6 0x30c05982a1052a3e8ca408f9e843b0644a1a93570439071e7d68fa10dca016c7cd81c10392071c7cc8805106a187430586df12f10876087821c838f07240e3870a801f35f49db83f1001e0e641cb873f062e3cfa189c625054635f49db83f1001e0e641cb873f062e0c4c79fc6df0e1620d279ecfad081e3eaa44bc5d1128e225c7d58f3b880e261a79cc79d0ef208fa3ecc03f0fb13cde35b86ab0aa53cd636292ce9e67085437a4f318cae19542fc8620842b030c05986570cca0b72085c295009e50d49ab810b04293cae03887d89dff467409391f6943f1e641804897928e101c06280b300ba225c272913291cf16bc6e94897928e101c50f8025002a008c20684131c7a261c896913b1e56144444b83db1dfe239c87b4eff80b644141168efe912f016c88281310c3a225a795c407081a261c896805b220a04c44088897a1ee08b444b4e3d804a005436186c107ba38f278fd181024e4762783d2811e07103493b4811804a00544084eff8262225e37c88969df33be48d5817921253be60bd8175210524ce36086f50cc624ca775c6190de93b8602e805922ae048486f4de188fa1bd2637c4f70b5e37824a3c4c10262251a54dc0c100424b3c0b54a1f818a03044c7c5cb0e0526364ac8f971efa05dc7ca495992b23e0c0bc8fca92b305ec0ba8f80928f1be44c749419222408a001c011000631ba491c5f30c0d2446208841724e5239e54d86f4826304c4372889091ab017446a88e18822105c89448d580ba224e7d384091f49224602c8ee0911f1bf44c94883928e220a085c10d02161c3a43ecc71011121ee01280150c320f7240ac6650de904c643d894111c204c44738f02826321ec40a88d5128200540118131067a080c781822d1e0d21ee40a89591282238425c805d111a21ec09884350c9e193419e83af1126223c4488871097e17cc43e8607078a2034441878f10f3040c28648159282238406180c10166016448888751e0621e48ad82df11260c548ea868b23ce20548fd491191aa250406180b300b20b7c781890f846245f409391d491ab25644a080c30166016c82890071dd626344918fe5121e193416f901b11aa244443c492380b23f1c19e8923143e21c477c888302063eb2491c33d00b6401c02c8fc7002a008c49182031ff208a480d838520660c5445581e311d525664a088e112b201748288411256d3bd602e805908223bc68cd812723e925f602d8059025e3bfa4a0c9410dc604c24a0c9411dfa3bc43268ef51e3e2222476c12b1fa5239e324892311ce1304476821112f93c9e292915e9e47480411b922a9e3f1b5c77c4f1d904a0be278ac1e312ad248e324864f124524464be82c912213c2e114822d2035255e4ab8e0a9283248477c89409e0f0164782d1671ff2049c8e24f0380b601648038f01a2e2049c8e64efd80b6016477e8fb91dff04ec8564efd80b604bc0928f9a9df70b940f185f31c161b449ae4921924225542bd891a924315942b489209df3017402c84f70aa53bc6778864d128325042ba8571124125064a0857b122d3bc677888e70ae2251e4a3821111b5239e473821112e13bc644685711105263606280c10dae1732470c8e112b3031406085ca91c326347788059234223844ac812723f13bc64c688e11de2256402c813f22b93bd62b288e712e208444464ef1931a2384097895980ba01648288fc90a4a4112470c059131a01742a7895e91132564470821111113bae06280c11dd504c606280c100b204c47788ef5025e3bac8c54ef59de203140608eeb25253bc609880c501820164096814323423bae75285cc8263031406080591d4a1734828902b02623f2271acfb502623f624c6ce3513193b8609c8ee11dd63bb67d081291f253bae02c81351dcb047c7de4ee180b204e47da8f9702463f6209cc139027a049c09990b2827304e486c812d215104e6090813922a13ab67e2811f1f55263637280c5016613944c64eab8242049c8724e599f9239647f34e35818a03042c585cd1c69396608f8fae91ab23541088879911a06ec43c4e3580b21b94219928f233e04b482648d591ce06ec46a490f924206ec4874df5824e04cc85d4a9b8cce080250fc889021e21d24cfc231045a481a491c8d70422248a4cbcdf1060926460fb830a931b01644c69187204e049c8ef498d80b226347e281291fc5263609e812d22b12626118925a930f031405984e48fa71f4c10b487381f206123ddc39108160faa3c1c2a3042d1d8697b83fe8ceb12cc1ff42c788e20e74227415b83ae228a000c34b04d219d40ad8001001a0b1a33ac7530ea21e0439587d10006021a165c59d02c10b1e1498e3485830eac35e425180ea19640e282510fbe085c3dd8775058e1d8433a4251858209443c193cb0ec251dc165867485830b0c16088730ce90cbe19b832f14fd26163bf87f893031e8441d86de92ff25fc07f8103143d25fe4eb81011761258e87a90f90a4a42aa4adc6e90de918361da850d0fce1fac3b587a10c1a1a6417e4953876a24962fa86068d271a4c34a8ecc921b16b42f548f59ca20ae433e48f183c60bf43ce879f0ed61e3c30486970a1123be3798184918f1e24406489d85de0c2244cc66d0bee196a44ac66701320a2a431c3bd079a00ca112c01904490cae02480a2861f227447a8985121a0ba41a789050656)))) (q (q (ReplayFast.packedGroup 6 0x22c37a4317804a005423e831680c70e5c7708062872f00340998062838f17440e343178a220f62189c1c710c90b1e1169208838f17644a3419f8b62374a045c025002a16a44764063801a017402c8fc3023e3f7a007c6b70a310036062800f0166101c272800d00c6071a027c05d1fba3f8c2048fde801f018c0068921001e0174027808b1fbe1b940cf83131b7a101c085c6f50b6e042a045c04f00c63f62027c08b00c60034490800f080e01740ca82c70bb637648119021093a10241c890270bca0e5c02783171f19013e39780c50166013c010806f01a60104a0182a10536138480f900d08ae02240b981771ce63f321cbc05d204601647de8529093a0314061948707e2188c312868320590b1e0458063001a248400784071b7a0c4c163805d207213247c7804101a619bc0ca85b70bd60e5c37a44c980ba19bc2db85eb062f0c5c37a4397818a030c059805d009e008c27084570cce11ac12e903f201e126414d80ef04d20b7480c4317818a02cc23d84e0858f248400785b7001a018c18982c7080e1b9408543138bca071a163c00f033e018c6de86f4842b01647e084091f89071e46a8faa833f16dc06280c100ba016401280210d661aa422a8ef72666155c29487b9129d042e379810b0bd504c6203805908aa37047e084091f8a179437281308117018c0068921080e017402d90031ffe400420490050bca1b9402d8dcf09c604c2031c05d00b60164045806322de049c8e5413182161bd2031c08b124204c4031819f0bca071c02e8059024e42e20e3c01f00ba3a8437a419f818a071c031c063082e022c18941318262018c01e8417011600340078407018a030c059805d00b2013c0118f0723060e5c0cf84e124fe476c22b866708f6126406c825d214a495414d80ef04d20b7492d41319242018c20b808b080e1b94189810b818a02cc163408b881a018e0068059216e049c86e400d880e00340078131018a02cc02c80630116104427090bb0a52257a045c063001a04c400780591f2614a44958407018a02cc270895d097a3eaa031c92111221b941a1800f0b6e017402c8921080e009400a800d07b2143c2ab86af07b61874184400d801e04c4448831700c6042c29485d1093a00347d5875f08ee3df47cb80d30b79003649088910dca003c098831700c6042c294819f0b561274203884500b6085404584c308ee11c48829111226e01d41ca800c8987049c82c408b880e211422b85ab02161b9410a80d1006e067c203805b009e195c30e84c300d2049c869808b21a1130e09390d6842b112c799410b8b56112c203884500b220fc85d4063862e112c0078131093a224420388451242016426189872176067c10a906d08fa200a006c2950462036c0278d7d00c64edc08583f1001a084c39f42158896101c42289870dca115c2649111042a1bd428892ee8993034401b805b220a013c00a802304620a5404580ef21ee099430e82008987261c7d54317801e04c424e88911242101c02c84111f2614a477a83cf062e174497743178ebe0c5c02c8f93033e112c22b804f0986132406b8f7d08fa24ca264c7150991130e26185bc8ebf01bc03a8f7d08e23ea22dec31700b23e4c0cf804f28061d7c2de4ef591222484755c6e51c93101c32b4e3d8fd61e84180495592aa408c20c927292ab104c2059020924325542038025002a24842d585a907b23aac02e8e3d1f4e10648944e3d8826102c7d249219c7a255400785b71c92101c06280b309be11cc4908eab80ba3eb489a840d225d3a0620389209c7b017471e8e81226a106c8994e818826104489d4e3d80ba3cf47d34955801e16dc2f48407130e16dc7248e3d1d0224842db8e4900b23f948258fc70bb214a44aa4e8180b210442098efe9c7b101c4c385b71c92017471e89211dea4ad271ec5b71c92017402c8fdf20863a047e1852312a92a6e0e287de93eb07941808979915e183a4b9c29b2791204606280b3102125c697182dc91db16ac1ec408b852a070413680ef01160f9439493ed042d225e7db88ed1ff1211601280150d861b041ee483f818a02cc37a881188ea13823ecc04104d203ba295d3812741149e05783e8872f0314059846b09c10c4e02e80592332049c8f942c789c2198c32b421d8d82198c96741c7816627d2007c00f026301747d380592172049c86f400f801e225c2038131130e101c2068e3d08261044896913b0896009400a8023038e43dc408861d0402144497183da838f016c882822d111904c60078413082201640988eab217d04c602c81311bea4382098c0590bc642f409390e2801f3e840e3800f026216247d6840f08160c5c7d5821d1f49003e0e38faf112e3e84007840f08163eac7d28317043a15fc4b9421d9b7a112c203804f004a005443b85c9102221ec1ec8f971f523e6422b8477153601d424b8f7d0fb23e52007c51d1b7a112c2038fad0a6614ec00788770bbe178c7d588d510f61bd2007c40712e63cec7d58491043a0b1c41f8845001e25c2163c0e11f2d087602c8f9303223e5a007cfa1062e016c7cd80591f2636f4225804f0626003c7d882e30c59071e7d78407038e04c449085991f59071e02d8f9b00b23e4c7d080c5009e3e5c0958fad0bc63eac46a8491081203844af83e70a4e14ac0e38317043a01bc03a8f7d058e3ea218bc05b1f36) (q (ReplayFast.packedGroup 6 0x1bdc6944f239a4e1be469e4f079a7e1bdc6a04d2b9a7e1bf46954d9d9e0e366c37b8d9c9e0f1bf437c8db69dff032408a4ef59b2e3bae37e8db29dc32f3c37e8bd89db30a9c1314eab805a00bc13180cb1ded3a0606380c91d013a8600e820289af135c06643ab87563bda74ec5ab10653a4e36c854c9d171624744c6d70a993a162858e838f1e2032740c26300623bda667c56f0ae6333a73fc6b70d56153273cc1a301e605aa73bc8370f321f8c17d8e758d361422739c6e51fb139c62fa86089cdf4484345911c9ccf39bc7d04e63821e4c6271ec03305e6371e27f86bc9b8313b463e93170a0d20c607188309b7b39c481445d38ba62352652c69f0de931b616b828e989b1f1c1c54bdb9af64c7ca0d4b7d99221bfc69f4aaf8cda34d24e3c3e70c4d267e4cf86ff0e02366a4cfcca70dfa326a4cdc1cd0c41262e323864d07f9261e323865492f75094652495f89aa164c2f3495d87ce44d24a7c3251115251e1e9893783f21882499c9930dee266a498cbd90dfe2e7a495c6f717b124865ec86f717b5245671e850c91db074c15782628ab715b42b7855b19812356871913b0bb245022e9c55911aa174c2ee8e750a0a439246ac8d5255a17548f648d58a0a44f42ea90e080030a5c00048b78cc62df2454c4af1ded013e24e804e914f124c73f487f81ba31b219cc233133d0b2e0cd82ca865f0ce419741e9807607a2437c49f1d11216e0748e668fa313ac76c429d853a1f422ebc4970bad16fe0d085be90ab16a445b482183aa088a052c1a90149207e0798c4c903b039c40e4687803e4bca062c07100ea3a1497e8e8300e639e4a398e77285a3a2c35886a90d0d0306374816f005e05b40648ef7034a01b2012c6e90186030401280c51dee215240dc2eb06ad03ee0d380fa8f17069c39347898dd2216a3c3c39d0a311a2603880731af509ce13989948d0f1894323898284e7233c139898a8cbf1bfc48a427384e6197c3438c810d111a360e588a28d1322a4332897a8d0f09cc32f881b0f6a22a4332897b0bea182444d465f80ea01bc03986870cbe208440f878d0f121a34138468780de01cc343868904e11a1e03a806f0f161e24343846484e709cc331893684e709cc4bd478582063b72304c1e30c1109ce13987850cce24c464085f510361ed430481e310fd1e164538c810bea206c3da860903c621ba139c07100ea01bc03981e504e61e1c3c287b50fe61da43048c810d2e169c4b448c98b1e1b9a346c68d08c9229637e88c8913f160c289488d8552534a43dc8070eed219601680190405211600c802f07ba239c1ed48118396088a401c69b0a0d1f4e06d80028f770bac1ac478381ce0282001c0030fa51d9e25a8765835a172a39fc73f1d3a46ba38ac5a90a2919f607485ec8cf733643368cde8bcb0d7413b87c28b7b0edc1da8aae81f703ec9984511839a0802287c0691615139e06b849501dd13263008032872f0d741bd43418c6a19d2163cf2304620b1a18bc0f326710c4e18983171372078c4e3431783be07844eb4313934226bc0f289a2842b06a41bc41c78cf6032c33e41078092026a031c5610aca15ac694404f80e2015c290819b277a1eea00ac6250f05003602c8015009e018c00681070826042e099915a820f016422a84071b823f1c207840b1f8a3f0440883970e29022e09b8fb4802b01640278063011600547da8407018a02cc272841100b2456200ac00d0266022c0278063001a101c06280b300b2009400a810b1efe05ec0e384df020e3f141ec83130a22062a0e3c00d009e01640858f7f02f6022c20381310626261c7e241318b66062a085c04f00b2370404584551122018c2038f3b020e3f1418b81c70dca3ccc7dd880300b2016c7dc8407004a00541ed861d1f6e08a4446408b809e018c00684070116042c20681310bca016422a86f5102204cc8aa413180b22114731410b8116016402784551122018c6e0875f080e2044098408b809e22440318407020e1b942878063009e041c02c84070116211422a86f4820f016410a840d08224652076c5af0a31013e006812101da16f40068891080e047c32286e5020e013c2f185e51fce371c085404f801a03b408f804e820f1b942038599080e031405986e50b3613dc28c85af09be013a076c0ed023e0032076c5bd01da041c00642d989da141a083c407108a031405981211fc6204427286450ebd03b6006811f00c6104420388450b7a0034076889109ce13243228f830dca0c5c79985990b363f5c28180e3020e31bc2de8eab1121041e02d8fd5052a02cc012801507b6027c04e86050c3a09940b98fd30086070411481eb0ece1d9416c8793020e0b3417b83408993139c26480628a1f186432b44c9880e022c4228025002a191426484111f061914203808b108a200a273c0630972101c2de889110ca144443d889f0b1e143c27386568a1f191420388450a1d227e2888411080e009400a86450dca22941ed8619113d229625c84e71c91227e00a8407004a0f6c03f88450c3a3ccc7e9828f1fae09b445284bb113d219603f886510f700940628ef690cb101c43d8025002a0f6425c92eb25dd20fea2f87811d251d7e2f286f48e7f05ec0ba90888b7b003409085bc8e2b3a0406280c100ba01642e5854e8b7b0034092800d023e3f92287c025002a132677583da872f) (ReplayFast.packedGroup 6 0x34628e5c4d909a20332822c5b10a293d36822832d171d331666282f89caf07947a68e569dff45b477f45ff8db21af4264c5ff09913e063668f80a15b0ebc85651bb806208025cec32f173945761908b0a816702cc6ce483f838a0a4c41f50bb81c61a2c14c934a9f030b941928f3e9e3b0b941928f1c9dd74b3475b4d8b900e46ec75b44d78da6135a5b2cb731b1502ce5b280b31b162d940598b738dfa369a5b2cb6523ba3bac6cb899f22ba3bac2fa8ee11aea2dcc0f28d5709e230d417283231e3a1b4c6ab4ef59d8e142a5b2cb651de92f1e85d879696cb267c8ae8eeb16ca34ac77084ed16e630d48fc81e506460b9466989570c9a36425b2cbc716c9135e08784d69dd73e048ee899f22ba3baa7bdc1e51ef53bae37e8ee11dd635ac6238d850bea1b4c2dc84f105ca472a7c0c99f22ba1bf47708d3f188e3b446c24cad876e0ed46564ecd9a4635c617283231ed1347608185751d9933164578e5689af135c2d14327901e1dec1934c239d06395a5e3cbc7184633140f282e50646255c3268d70998b2f1c6118cc51a3a079419181031f0147e61da85751eb5059e0168166a3e30794172870b100a3ada04bc09702610b4e03e82d28d3b0ed434e5147a28e366a8eec6bf016616c44ad91dd0cd146661728323233140fe0f1903ea3db052c0c251d585ca040c8ea51dd8b664c828eac57111e1472e3c893089ef73dec58f51bb83ba0c228d8c40506013a563748e95209946be0f28964970f0ca45c347458f321d12843c5f70da219b4314c2110c51135e843852e899f133c26b4985930a196a280c0310a0146ae2858e8312493b4617283231da1465e33486f49b8310ec2304915876a040c19189148cc310ec1db82d91b821f9c0a5877f0cc20d72888c56d11c924560f28914a1cb302c0878d10a12f13c484b4cff8dd241341ae802d19fd425e2dc909728c933fe018850103b1266e741860e816736740598d2b232e266c0a5864f222242947708ef51aea33fc27681030fee1d1c872499b81664294888899f0c9e457c6958d7509da3b8408191ab030a1bcc4cd82e305f61e7c3c790e5a1ca142a8d5c33106462a2a8afc2eb067a457a8d0c2c30d1d467e17284ed1d99466e172810307623b22649cc930dfe354a8ccc10305f544460598d2b214a367432786fd1a163614775911119c5465e8ae899ea32b15ec2b28cb0997b15d42b08cbca32315ec65c44df8192137a8c3c0f7023146162608069209545d684392bea2db12b4386516b89461c328afc7c3060945761759157867a0c1a85dc7f30b45030e175865d006642ec06183791035452e3f990f69f930b940ef8fc8a29313c42dc93089bfb0d746fe83589ed3040c7b451478cda364267fccff21ee35d2894c4ad089d266e1ae83590562266a2e3c7f70e8e040c2e35121839a42da888c4ed087615b41d884bb0a0e1184882c7730fcd43de27692c69337266c12e83d9803600c41ec50e599fe0ec46694949922e236c19289489d534bf42a64abf8ae215d466848b185ca1b3418c478781761e1a2b3c07700fa02c405f8ea88ab7003445843a98752156c2be80631a310ea62b38abf075142ee87290ba8acf343c694856719652afe2af85731979197603c802920990ea6668855d1aa902ce2d880b3079e0f0c1ea83a905d60c240f98abe831317dc336865c816716c485283a905d614640c4830909f213ec05943a987523b8287acbcb0b722f12872c0c304b902ce96a81fb0166027c0c550c786b20d6c03d90b8a17f01e403d835aa17742e4019816782ce413255fc1890316061455f8167016600ca85cc2f105e600ca77fd2fd0e1a3bfc2ab4f3d9e7a122285bc2a704b9429e19f86e687530ea46ce87350b890ea61d490a51dea367485383c909ba42dc37e8d851a16338c39a843b097635ac2dc92bca16f0f2439a90b8a14f36742d890a70c9e137485c86fd1b0a342c6b58ce3087616e485b50b999fe35d461a8d5708760c8c66985691b3633fc66984dd097a4a2437292baa16f12ec95e50b583be0be2857c14b258d42b62748512a14f13dc2c285128f0f031c0d6930e875316c4852845307521e1a852c6c10cc63eca84bc7f70f6e4c22849c39d08a53a2627b8e88a10f1edc3fb494f81fe253a0bec1b302f9420e2dc8c2094c307945304e898b0a3a220a4c069029141361ae835905620972822c32506662a3281fc1e514bd407617280ff06464c340bf500f8db21af2459c8b3060121ee43d823c9337266c12e500d83ca077c5664fe786f20d5a7e8c4ed11c93f2e27588e5876a254c472880c9a9313ac6a44a5b83ca078c52d4cab876e0ed4655499b8bfa266a7e4c32105f13ece37492ce9bdb0edc6f64f8f876e3d6e7ad87e70a0d2d8e596810f16c53e0e08a85568cc309143304f818aea1832764cec90a193d2e7a5880c9ef7078c5354f79876e181a7bac2ff1ee71e743b58e0a9edf0b94368870a922f003448b4f6d85ca0be27b5c8af06012306460888a9ed33b243c24f658fd61d240a44f618d7e256a7aec10f0fd61d240a24f5b8ed62492463c8c712493d6602380a285830ea41604a6183c629827aac6f9179d3d4e023809c9e9b22bc17f4f4b8f1e14327a3c1e31c153d1636a86469e831b643234f3d9dee128c2454f3b81920de2799c5af07a2146255acab50e022a8a791cf230dfa))) (q (ReplayFast.packedGroup 6 0xbb40194b9d846e08a47ff4b85970a463a5ccd01f222e04cc8eb4b85824240ca5a2c57123292ace914833920292aae5ce832f06622aaa4ffc5ad10652526623836319051ed607a85528d3b08445c2456d8ada4aaa2d1c36d13fd13662d686f482cf2f0c68d85691975030e0b385750185059e6478569190d030e2b08c888047059c06180230dba50e405985ad0ab217a45a286dd1f9617bc26a84d109b22e6444385a30ae62eec4a491cb06da0e24559831f05c61a722d1c0b30b5a15642f48fcb0bde134426c88870f6a168c559c38b06ae0a9c55987c6968b02cc2d685590bd217bc2bf8fcb0166221c26c87b5071639a440d47b589aa0db449391ca8047059c0118b452871008e05985ad02ce15642f485ef1f9616dc26a84d109b22e645a280230b471a9c32e8fb28047008c783814b1b0e13b467285a30fee1ed44a94b45816616b42ac9238967f2ef42ba8561198106760ce92ea889334f42b08d68833b067422492f08a0f15dc2bf8b448187030c72f446b88d61bd216ccb810dfe2d0a061c0b30186059c16c923f0ab202cc2d686e91066141c35d82f105e63ccc28983bf08ea4bdc2f38fcb0b9d141e2ac80b30d7e141c0b28b3e85b3030c16c923f01650b660b38bc9244a02ca011c359209a008c1ae40c382ce030c5d182d917932df45e1c5750ac2330a5decd190ad232e25d1c1670ab202cc26a925685b348ec72f4167816616b437482d90d861bd40b38668971b25e417c416781660b645cc8581171a059c49586dd287217d421c932f17462ed637b8c46974707943668f1d0dee13c46b54b8d8dd202cc2d682d90d861bd45c6866901662e642c78db50b1e2e8c8ae8c489747163c5c188c718912e3637480b30b5a0b6436186f502ce19a45c68b998dd202cc2d686c30dea17bc2f484751f96144c27b8b3e971b02cc2c7892096ff154c532854c96d71b346234b558dba195a59fc5ad22ae135a011c0231c5d1e1e05b80b506f1141e05985ad0dd237f43c38506967707940f18a6889af16b42f443d187361002169c4af05a5059e16c80b30b5a1ba417583071d62062c334847f0a36163442040c385d60c243e1816502ce02cc72d86c30b5a1ba437a866916761c5428d84d709f20f442e780c3019607347f34b3b85d60c1c059858f0689135e28d84750bcd0b6626b941d05b123960f08eeb0dbd135e16c86f7188e0b6436e8f070dee135c5ec88e51b09135e16c86dd1e0e1bdc05985ad0dd23ac43348d8509da135c363922a89af16b46b58d3b09ad2ace011825c938f043c8c4491585560de2472c4ed0bea3e02463c2e5235d198641b86de8a0f19840c342d985b2141c35380b30b5a1ba48cb8b7f1e0e50e405985ad122a1b1e2c388e88cc316b437a847b1219141e05985ad0dd220cc33480b30b5a1ba441985070b1248d232ec47b18b1141e05985ad05d619743308cff24460d4c70e8389063e07fc3638bd70a0e331c81f860d82061832363cd1516aa2ed460781e5021e1b948b3466192f6197605985ad05d60b8c3308cff24460d4c1c4831f0d8e197446389c709da23945a449c785c646ba463d03f0bea0be4662879d076a1dac3048ab28cbb197427688e517511b1e5dd869da35e2d62330c0b305d61abc1718b7d0d3a13b43638661118e489c5c048c789da079461183b5244e338a363c593214d1a7634e92250d8e480459d46c799960ed40818e568d3b489432e466189da17d43308bc3174e2e44369869c8cc31bfc4728b988cbb17d45de8b8d174613ac369935d12a5118633689c685b30b648fd943905b247ec33086c705b247ec05981670b5a1ba469c8ced1a4210ec32e84b9167e32e41d988c708c12cfe2c384d30cd21c347b386f48cbb33b469c8d21087616b448685ef0b82161ca46870d07ae32e41d991eb2326047c89542d98d8e48eca1c865d01663c1c16c84d5122b361c27688e519c90b6605985ad121a17bc2db8587030a052c16c8b6b1792309c48a8cc885b313b416c465d9cbe3c1c6c386c5016616b43748eb10cba24cc62684d909a211ec0c38165167e472a626c4ed016616b448685ef0b6e14cc29d85871d2a052c16cc5a30fee1d1c16c83b519c9308e61182d8967f0db4626835696772cfc7e88b3aa4af02cc92ac5ad0bdd48fe19f88fca47702cc2c485ad24731ba441992358bde48c623d81308d8f1b1c8fd92311b6a19866c386611a1948c636391fb1a8147c60f08b0aa2bf0b9468e46c78d8e2dfa7e5c1650f0d2dfe5bf94389a7716dc48685e909aa165a5bfc0b30b5a35b46a08d8709d6239467284d5121a16dc62484d789d647b426b491f867a0e22363c0b31f961b1c283c5ad244634ec5bf8cdf09da0ed428387e70ed6247c58246c79f961b1c91851578b9e13442f74cff81662f862d681848d8f02cc2d692230cba457c2768be10d8e23945fd8b4923e2455c5d44be181661afc67f816511ca2f845fd8cc3246735c45d4515f81662d6468d894b182613c436991f117760cf48af83890296059426b836d0b6e472c48651f18bea47c2918c97b1f9602cc5be84ed244a489c915c8e519c5489e37f88e5191548962d692229f9702cc2d692231b06348c6a58fcb1995488e2c988e897c30cf41c4838d06da2f8416e890d240f02e42e74c999932480637f8d84a3f702cc2d686e90cd220ca8eec4ed09e2) (q (ReplayFast.packedGroup 6 0x1b140e5820287bf012436086c3073a0f7a64bc6bf0d8a0d1c1978e36898f50fc2634a2186ba06941ab49d99442040c4ec416d834e05b2635c10302022782552c6b906060bb417783ad009a00ca4d3caa5037606cc4d34aa5954a06c44d64c6981f205a2505cc69143a15d45054c698ad215845044a6f982631a41b18c90827331ac6108363192d04d65378a5b154d048e09c8ee5026a3e5c0918fb488df11bc8945315803600c41ee484b8bee212a78ec6cd1e394b3e275855f0a11468e27681010a11431639f90c48ffb01dc03c87fca1970f2444f4dd78b5216346eb49858b1a1c522d0c43b130a1682861c26b04d243b2846c667259d422e8eb812722fd3e2e2788f6e805301dc03d8029051521ae43590c2880b422c8d1817921a100a603b801700f600a43328203050d0546202826e829b05340a8870e9df305e48464ed79df23b5a7c4cf8921963e141338f8aa19709a41358feca017521c8654feb80f601e46f74f899f123fac136900aa6273ce417e42f5806200bc17a400f8b5e0f3c0078dd0926f19941ea8936a6230a345e6c0e501392db637c86f718612c6636086c52621036e06e80db1e2d08660e0822d043129e653c8bcd03c22c62483c04b120e0f72530ca6116da077c5754adba7122b6a988c27f03fd4ab634c82f8a01b403436086c3255a2972806c6c10d864032956c1e316a511b623680e725594c3e9ae86069e430a8c14a8f20a61b0704984c295042d4c16008821687bf11c41ef52ff88ee31ca43ec0d707d6116c43e4d29947e041469449df944e040c4ef4351848e0d42314c6d10c51321ea258c86a5f71d8c3cb4b7b8d862dea97cc1e306424bde1728964a5eb4bbc32352f39146075418252f18a721c42977c2b502b520f600d883ca5db0bb418252eb8b5e0f3c28952d780a24b5a96dc0db25b5445e3758289222d4b6e06f80e31fc54b5e02980571f854b3636c92c38a6e056a8d3c6f305152cde0238dfa961f2cdc58781e314b1438e25a9404971f438c5c78179234d46a62d88518913f13dc44f50e382f62e3a86fc17b02ea41f2027c0df009d4376068806aa197064c0709402a1930acc1315091894a100a840d08102f205d48485081a10205ec8d44ed79dae41a25e8cbd120b9431683790cf02ee438a83fd0c902ee437276bd0df02ee432a5e8d0c502ee434a5c7d08f02ea41fa3f4c49f0fd129a657d8a7f03ca29a2594c1df03c22f42586cb0d171e077c5944b0d83c60784586472d8e961cb20a0d2c3028204ac094902882834b0c7de81411f8d283e76b8a0ea2fb4b3409f812722f94b3696b8fba9d8f4b3409f8ec6a5af04ac80d52cd9ff204ac7db52c3827e04f40939188a2f745f47dd841322f54af601583daa5771bdc52952b7885e17ba957c02d02313e4e0958f92a55b128c27052538c621af291fc0c1136548ee21784e0a4730a843d951ef872a125c1f650a1816a032427049e9803227a23e3c7c710360d0a51ec1ab023504d609a8a3c9ddb47bc8508f9e947b04e477649e9805e0f6a157c9e9135a084451e41d383a60abc451522f83ae534c07b80c7022948ae36a86d72453534c063811a801712ac1d18248801300241f6800b00221f7a913d227193606cc5025227837606c45205225855a2a742aa5129873a44a2911c1a90235481e082888aa40b040428652018d761abc2a851ff89fe154a754d2f11d51431e02c90c701e600ca3e9c2950fa547ee33382da84a7038c1294e4380a2390a0ebc1d704450fae24b839507d547be099812721611f263f187c89d8f049c8b34e07a8623b1c7034cc581b601aa4bac1e31989223e4478974a3d745fc2949266a35f49c431292668a5b13ac29651979ffe1894811495f8b56257a717c5ab2445251e33389469ba3198c6e8485b8856216a242c6e91c5d120e24286f309051fa631287e90029465616b82d50199464e1778306a3234c9c9859430a31f0a3c14682d504c531b60488c6ca2bb01240c1448980ee01f424451578aa633b42a8400181aa0002850c133023e3eea67fc4ed0a150dde0d6837698470f546114cc988a601b2654ccc919512aae917822d203d137e26f85ca865f2aac1978cfe991307ec644426f848e09ba772c1391fb23b947d0503f88a240fc2234a7394ea29c41d88a72a13f0f0c27c85189b8f1b646e34f6780fa3d9a84cd09924a64284135920aa1334264133826d213d426684c82692409445e228806d040a1332853c3631725096e153825a869b091c1a644df816a137a81fd35b274e09a49d04fe785d60c1a7e8c06920793f2e0d293309f03091c5ed4c75805a31d27b3c39d00653bae19a833b15013a5622985fb073a1882085c10b21c63eb409390bc8217396c0858fc69cb7047c0908fe49caf47bc81e8133225d14ae1588262840b081429547cb8f96154a717c031005a4cc49b380c91a933bdc0364d3ba052497411892369a4302d49034cff866a0cec5374ced89620ffa0b1c1630309332664283631891331e9988184991f47746a48d20970b2e148914c89984e0c1a3b0c39b0ec12ace1cd8c2686732acc7f7833923fd321e0ef823c989b03dc35e4c2785da0bbc0194c2387862e8a404c04910112e7606483fe8a87150c29b86bc95672e745594bc38aee15f46594251854609425ded26b0bba475a55fcabf232234a25d1c89d0612) (ReplayFast.packedGroup 6 0x129c834906d0c4a504c7be41b581d600b425a84af20e241ac14882ca814f03cc82b80f501d600b41b080a7099e1d442df84b5095e41c483582cb069606d22dfc0a701ee03d46fc8df70c5a1a0c05345bb8a924cb2267c0a7099e03cc82b81990152417402a807101ee03d4009802f1bf237dc22285bb20e216fc248848f20d241ac2a4863f001516fe01780f501ee029c0799057033201c400980a920ba01542678445004e0084001848d0b7641c43b88361005a41b421f90611efa08c4341862312e606d22ddcdf91bee124c24e90690c7e388c33a44cf8042009c00180cf08520334254906c814f03cc82b819906c203d40758021004e00b40019073099e033c21480cd20da129425384a320d241c4835859d014e1f3c2eb81b58bca417a053c42920da129c83884a320d6167405387510e8605742dd81b520b1133e83980f320ae0664054905d00aa01c4009867f0e6211146be8743276e1cf428e84cf20d2189443783f100221f7c0348f7c899f14740799057033200bc0108027000615242a0907120de16fc453859d20da41ac59a84cf08991cf6001811a8e6303d407984a1093e126c838906920d603f4005467f800619fc36c811a8cff188c83980f320ae06641b080a920ba015407b80f5002600640168df91bee1af42fc85e520be0d7c0e2834b0cfe0a7412a82650cb241ac3988a9b0402416c0f08c788e6303d4079802f0042009c001848d0942125424f844f20e241b483484cf01fa23fa33fc07100264f2ca3b849f093641a497e906a8bcb0d6413142918692098a055cdf71bf2000c08d86d924a5004e0098291015300b44514013852200bc00c8021004e41741519073002641647be80ab217219fc05483559bf237dc31640aba0ba0a548308003004e0a4400982a120ca0084066829b20be00b439882d71b8902a607b87f08027417414d905f052200b413182a320e612bc83584b320d20e5425a907100420a6c82f829520c20a8483280ab015203ac0178019004e0d2485c835520ae0b2c3a785e520b60704009803b1ef9190e95582ca874b10ac47f436984623312152c53d147906f628e811a81db0e1482c813d20c5000e7be82a5037a41b400190690192105c8338ad90c6a03b483942a5837a41b4152849320e206ac52c42a59efa4164152807120ae068c3f842a58c8641741b4800320d203b48398635037a41b421483a50c8641740c68ea30466418c152842d0fdd10a60709058874b3df4311800320d206f4836864320ba01540c680c908520e941ff83e1071e0e6c835906700ea395401e82a51afa390c3de82330776418c30288408853190c82e836985420da21d2c3a505490fb656c9066874b000c2169068800706f4836864320ba01540c680c9018e124499390550352068c0d5906520ae41c482c82a100e203846be93b71efa10441d280030a4241bc729907329724782001c64320ba4c9c82a81a920ca0a840c681a320ae01c40de906d20b2038402a8f7d082212446be93b70852000c312873d20e5000e00183ed045a08cc1c8905b20c6210c833473d8192031ca5c44c3807a419a1d2c64320ba4c9c82a81a920ca0a840c681a320ae01c40de906d20b2038402a8f7d082212446be93b70192031c1d243ef8812279a1d2c3ef10de188c98d41bd9efa06f41b4d30520c906f6261905520b203640d1905700e206ac838864320ba0a8402a818d019202d46fc8df701da0a9409e90730866418c27286e50ba20e94834849d088a1cf4a4b8743267641841bf81bd06d205542dd533b8866428406480b509ca280c333875ea60b06a4978c7f120b14b0e0ec8262a55f037c82c46439efa29640638df91bee03b4152907329a64abc32192c2a59b18f41104e5381da3df252cd0591efa1fc6093905484cf417c82d9061050e099c52c4429854a3df2076c0ed054b41bc09f905881db41640638df91bee049c82a80ed20ba534c96692ae81db0324214812720aa04f483186e5074a41a406c818d00a206a483282a50346415c03884450e8635f49f693b703561fc4729851d01da101c8f0c43123c20fb2729c86f07e201a498240eda0e2415c0c680c90b32165c2e885bb0b3a41ac77b870d073a13e407643a5885a150421283fd0b32165c1d285a90a311fc631186250fe241a2214c4a1085241c40d58e528853127c2508495093641a4838906d20d610a4978532d89660922995c1a9022d4abe95788a290631a2c418425189360942626c0f518994ca69b1806aa64f130c7be531f824e045482a4e23885641b23d9c193052e1eca1cfc39f1c454c6e3419072a5570d241bd51e18722419a06ec0dd00d52a6e0398a9aa2b708c47be51558c4a127c9db93ed07da004400a5137a0ae42a60c79058a0f306a408d853d20de104c7be46339b9a50ba316c6330c5938d63328f309787109c1a04b8f8122062a59ccb39207a10449554b39881210348254abf957e15fc5e148d3971e234a596cca318fe0d8c61f4b15987632841b18c7893832d0c59683631671050e0a18fe523c204b48ad41439c6a04bc0a1915084d704bc09d813f215109a6134826b04ce41e2134d07504d2458a4dccb151382040c4dc4b1581fe040458a4f1f9e3e04f4096915488bb3954896445988b244dc22e906c88b3117c22c906aa62f17ac2cd4de79bbe0f7c6f351298d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407a3f7d1e5231a049c81646018c02098a3efc5771a351f3e2bf856b0aee32c23c0cb45197a32cc2b48d0e8b9301cc9c142698b9209a483b4771977a49b23b6c5f9201d1d5617a8b688ea70844087831c828b043c0a24751a9a60ad41ab474f83c61d2e7b983008e8b18643294743867a1cf618286af0dcd1cee2f98f788e631e8417e472b87c6154a34fc5b1031519fe29e8e1c8ceb32b465b83b319d5190e37b8b0a8c7f1b746ce45d7831616b43b345cd85ce2e321c9c4ad072515f602e8ab2836b126c0da41db8afa076c56145c980fe09a48b0826d22e516fe19b832917d516f601b803f00823fc22ddcb6907f9076e0ed857d07622ada2bec5bd03b5152e4ec810101fe2eca267c3631915130e24c8e448313091c0c444ab876e46aa24bcdc303ee099a249c6e51fcd051607f8323028a1d14445444596d21002221c1e3116511060fb843d8de6308c6f8830888531a7c35492e287e30fc42148fd7045a471a214c23704523f521f8d1bf1fa608c48de43ed805a006410043e5876e25d21d2c1e312c90e7e333828e87270e7477b435f8b5217ba1a4c3490202040c4ee4349944a03fc5db406380c60d242bb857d1a1d0d2603183491aa90d5626a92e68693018c2b88d1885971b0440a42b39672105c82142a78cce138214ed0e31ca10a4629c84b104a9050e07492e0828305040a142678cca188212fc2e51ed109560d685cc843307d418441eb81ce026a0dec6e916f505762389092800b124c06b845b0b3a05743aa875104be1cac2208005011106d61c9844282c301247b340fd81ca09e473440f787360ff206ec03d082e0372079c6351cd503b6025861d11ee0e7a06cc4e100264b8a067c22d038200ec06e81eb0e961c82055c219015300ec99440098922102441140039efa41640048003263d029e1cd8bc2802b138400980e912e1004e27085ab09c900460ca8e8680133df4978801301d600bc079905700e20024054801120e60ab415c82b3056e4184832905f20ba4abc1a58055002a029c83485bb20e222a483582cb09324dca053c003023600240089073056e4174159905f038a004c00c82ad20c2456c02a80f320ae0ae4832834b255e03d41af80a900e203dc075802d1bf237dc13380a702c21d4c3a88781088a0a7424e826520e208042a5896a814f00240089073056e4174156906122b60acc82f80a7038a004c10b8f7d00aa4abc05480f320ae01c4055871d28ee125c24883e520d641b41b485c9098502ae004801120e60ab415c80f501e60acc1af905720ca417c1a5801920c20adc82e915b04ce07140098f7d019600bc01693cb0e760a7412a826504023bdc302861d20d6419c1ca843b081a00f41dd40a78012004483982b720ba01540799057055a418495780a9019601c4009802f27da35f424b80a6802b004483980f701ea0d52008c0a9001203cc82b807101ee03d40098df91bee004483082a9015600547be80cf0c7241a2067d05d00aa127c06c9476802b02ac3b6800900224184154905d00aa03cc82b82a720be0714054807100261cc4a3b80cf20d200540338f7c819f002400890610552417402a80a901e6415c038801301561cc4a3b842920da032c017896e815703cc82b8009002241841559065054e417c1a582a920ba07140658013005e4f2c12a8659014f3bdc83540118022417407a80f7005a02ac1114011a2b64abc053907109423df4054805501e6415c03880131afa4edca1a93570006033c8348625002a00440de83f0819f02a4079905700e2004c00480cb01ee03d40178df91bee033c20387d4819f3a8c7218623007a0fb2053c02f019e125424f906d014e41a2067d2af1efa02a402a80f320ae01c40098d7d0012032c0178003019e41a48aa8413105641ba067c54904920ff431184071d4502a60799136814f15241d24009801241ac0768021805e3bda004c1b520e6126c0138021000603b406680cf014e4194054905d00aa03cc82b807101ea004c075800920d20a4407e837b20e20d240cd937305950a460da90730936009c010800301da033406780a720ca02a482e80f320ae004c075843d0b9e41c2004c1b520e602a482e86250522009c010800301da033406780a720ca02a482e80f320ae004c0758497087a41c48549079001110f602a8071099d0a460138021000603b406680a720ca02a482e915b20c23df41199063070a1e1a0dac0f501ee03b46fc8df70c5a1a0a076c0a720ca02a482e80f301ea06d4076829122b641847be823320c60d745114291836a03b482f80f320ae0a4483484b1095612cc838906b20e6167432c8ae485230a4483680a920ba06d4076905f091a029c832805501e6415c038801301d6000c21e9073096a12bc838906b099f066c22287510c8510f60e2848d01e6415c00980150c4a1dd454d94870336133c8388395095a41aa148c1b501da417c24680b9014e4194054905d01e6415c0098027094a10f4253906920e641c4312819b153506d67be80d981b24162076c0f320ae42a424680b9014e4194054905d00aa03cc82b807100261114a1a8d7d0ea24d5c9db81b520e60a4425584a320d241b431284cf002200548ad906105be03b47be44cf8f7e3df2148c0f320ae01c4009848d0152417402a84450ea206d48398d7d276e03ac016906b04c60d2416590710962) (ReplayFast.packedGroup 6 0x149c54d506d8006430c86a506b9c3a1eea834c28920c20a2a833c5cf12191f7e2b587dea0cb12942dd4bc7978e50c2831c6f71b4d398627e85fe977316045dc426f83c209ba55dc0990b66061a34fcabb01321a7a62fc0c90025312e2d58aee97d73984672400d910e003426b44cf98be2fac62f84cf1895317e62f836317f54186023820283b30764130505f96d21f524abc2e512ad41760258dfe828b06cc2b28144a0b709a40978f88978f05545e3505983ea07bc01950578b62146c0c580491c2d3b1e7638897238a04bc8a64ba583be07845d25055871a2a841c45041a2f2459411b8fbc957716c428a851b09f20f6c024818a95732ae437b8aba9d4f06a42ab497d834a25f4486847b1d4d40fe0d28184a07705ac1f68de4a0732fdc37b8bf891ef0394050432783c23aec15f8326801b003447b4441801a110224bc00d092d132600684c88bff00342ff443d801a10f20b0c00d02c103b600680ec954b00345524e3d801a38f23e3c00d0f8d403e00691949ecf00347b34c89801a32222d1c00d0b45309e0068c26984700346114fed801a472a5d1c00d17453dce00690b890c7003443149bd801a26f221fc00d087d3dae00692d48d4b003435240cd801a033277ec00d258900ce00680329bff00349604c4d9032204a577c6671d612766453802292fb428448646619bda19824a5c667106524e64578eba9267040c7b54927a34604046ff426f9d6e09bc407491b81ea4ce20acc15702b21c3a280c02d0a01245e1ea85189227184c35e48eb8a5231a23edc0e90fb5236e626811688c317dc23048d79c2e062a466c663118716ac75848b9a50648dc312929491570b9417e48919efa0c22447c3090d7646a2444c3090d761452441d22120a208b492748758452373a438cfd920561764813436585d208341b283188ab7198c4ec425f9fda0c2202ec5770202121a02dd0ff1f3e08b4876400d801a0c7c4484059810a09d2006c9331122403c0068913067a017402c891b122e235c12f855a80b301748078913067a2bbc326805b00b222e44618871115608444be405b910624e44be88da80b301743268aef00b2040c02d88890ac2042a02dc05b1dfa441a02ed00f111e244c19e805d00b2162436b855309d2249c327894b119a40e47b9810310ea23ac34cc699088540e61728f7380b2040c17d879f0f1e14241358f931ee5403e44789270b52164495b8e4492fb016c02c810f22e2016c02c810f12fa3ee2493c00d124d3fc610890d29fdb1aec38a4fd1827604bc8584fc187e245f409f812b1d8e08a47dc4fb5845a45a27bec6bb0a313dee3328b7a9ee701641358f1f9f6a04947cb4807900e1e649568608873f02641cf4ec18cca27fa751d1a90d760c1a743cf1f20412bbe2c9888e93272bbc908491392261bfc4c94c63845e3fb262ec6d50dcd315e78f8fc102523f72577c625242929e611b900690d71bdc37c8aee897f21ac62b84bf18b921ae25d84c118c520062d8851a880b0404967417b90020c720bcca6114f105de0bd886a82eb05d40bc817721c105d60018175212905ee202817b02ea41ea000c17700012f3e87a8bce8f1b001c6a4426f8f1a09ba693cd99199e349a72dc4091bf139560378075210900462ec80108cf32e0415f8ca6892b125414c868b0cf1394e3278d9c956f1b2c55b4e458b1a390e2d4851a9bf30e446fc4e238cda2c126fcc057093e4ee26fbc6f71a1537c637594730515377692d852522f137162488495091e4aca6e1cb2f019632ca2f3c5890bcd0a7614e806c9afb11f4639403780d600dc01c800298e3451c6c94c6987de31c460a4011891e038400887d686a706941a98c688fa710443e94bb7816a032427249fd976e27f2305c5f303c6182a68cc5b919852f0e5e192e893f327e454081e103c62c7a418c4951061343e86180028347068c0c14cbd9f96060a659c0e909c932c60f28956995b0c04256d44b0485121e1db8f4b1ef100860d384ad00424cca083c487020e120220ec55d26061f2420e4c79878e19520a4c57b02910e6e1cd8cec98d7005c95e4a2998d628a407f8bba978733b479b48178096187440b4bb7976e28125dcc4f71c01277e4ef810101fe2ee25ded0a7172d2ede1b189f0968b49ac92c868b24e10e9617383a481df03540774b3f884e188259cc6af0d4e1ad435d92c2958703d499540f981f205ba55bc6cd18412ace3698c4891ff1ba488b4253892a094a011c605004500060cc80008d5716a447f46a38d461aaa214c5ab08510fbe24883ee95374df481f467180ee19c201bc03721b929662c18ddc8347068c9a84025a6660304376802500f200bc6a4818b05563b02512c0e725fd288e24a90ba93171b544c549f985ee3dea128c05504a122c60928e5a840b1ba410247cf8f9e2cfa363c5ab0d8d0c9619288b093cf16ac2f7439d80920e7423883da85670acc59c8413081e102c81d42b38566279c20c84152081279e953841b20710ace15992a89283250494046ab8d561ae4358844493b30f1c24049c7856a534a4bac0b30cce3eca4b8c38304e925be3c585528e830b8c3a048ff8b1e145247bc5ad13f20e22459c5f91ba122a61da8fd0914f199c4ad46298be618a2437c56b138d210e3c185ea90571b0c70242b385664ad2411cd8502aa294a40acdb11b6e19b46da47f1a116)) (q (ReplayFast.packedGroup 6 0x6265618189063e165c5814bfd847608e411991fc97f30ae49fd4bf7999634646694ac38312247c18f83071586048a5f6c645025211525f4c6fd19a519ee33d8ce297bf012c1854bdda09e411c32c9010960b129c2f44af18b521b1432b83cf0c323ac44ad909300da4d0443684e10bdd2b467f5834e958f173c2f44ab381d22fb22ddc5a90c3614643598eb086eb0dd42dd49418ce619ac204866e922325044888f03204d0efe1df8ab294a32e8c6f2834e947f198c5ef4a138a524a1a4a9d4610615118637e8c34831306242ac8b050f9d0626509818917d6284c0c485970d8a118400a8d6d1892043c4a940158236488c51e80c7016a03241c585ed0cee00524a9d3190c85234e5f4927888c3284c0c48a511ad234f4080893d0fd61d246228b07021e01a40a341898312330c19e8fe7067a06242308649197613ac2ed88d3189632bc7c78cd691a70cf43f744618312234c19e8ce7038e19ec8c68bfb021e330a0c4c33d1fce0cf44698189147e192467384611aba254c51944618bb613ac3f78c4b08c2043c8fc8c3a947f0cf4568865283130cf467381890c92176c51f8c4b14892abe17587ee947f0f5c23090e517fa40840348a11950e043c56341898ca628444c88fe71a36043c0c44a11838e2abc8c649538202254a230c3d723023ef403481da831330345ee8b2508c231340c448d3867a339c4698a1117ee32fc65b8101021e42ca469ca3f11a628c40808af112a6356a578c33d15a32644522cfe70fdd254e1da8f4b12a5234e19e8ce711a627bc0878a451369234e19e88d2947f345c19e8ce71822043c5228ad29427303c19e8a3f0f0233045098cb919a22fe40d9893d02023d7251fc33d18661e047918cab067a1bf451f8af115a224f408080690fd61d240a34cab8dfa3552619c781160e33846cc8a511ad234f403481b302023d9449e4c0f9b3a16545504ad1821e30ca488c91108124082389c1ad0e2609524bdd0e325e9234e48f88d3071910865eb897b084250e419e890315a215645814ad1867a240c5688ce72312310c0878d6695a336cc2c98ad091a70c2c8b093cf11a52fa6814840d250510864bd842117d233742ba85690af634e46b288771b292fa62ac8b05867a2a82581cce7028110864bd9439084236ca577c61b0ca510862108ad18dfa365a210c33d08422a8637386af060d108619e88fd0b1e10846208d371ac6336c79984eb021e14243f58749028e01a458147ef871a0e243d882ab17d1108621081c7067a23f46738b051ace1fbc33d80691f7a043c6214421867a23f42c78ce70842303c65a8d1515a229160348fbc884319245508aef1a0233545228af7097a01a42104aef867a19242c78aa107ae23f46738cab1d0d2a862d5833d071a0e242ed8aef15420c1c05a82eb0f6139ce08087c98be6121a210c3b1020210843e4850c999f39cc7f2441d87620f9c20e4579999e15e465b4d8b879e1ff2627cc4f060d1d0636f88370bea1d046c54891a13e22441ea8ba28c0f17d430390ad0e151106220894303ee08646f4909f07aa309a8e3c1a7275d430e72290c303de097a8dfc6631e612ace55983069edb078c7b651bd857e2d8259ec2c3167946962cd91469db30a3476c828ea3270ba43a9517d8462474a59cc23124b12c4659c828894b7296c09a81e116213cce0808a4c969713045a54c23898233ea24bc1010206274a0b1c11902c6046a10cc89d092e099c35c821895671aec7994aa98bf22aa24ecc5b313b11b2e3658ab2911f308c3fec7fd111d42ee3fe90ba915b0c8c45648898b62222273dc6ed031539560388e549cbb063c73d819102e239720a6c07102991f1e2d187c6954b1aec5524e3d8dd238f2199c333088520c614c88308f67037c3d940ab845a02aa863d0bf218d11064a18440892f250c24b44618d9e1182644cc890615339e8c9811898471ff46114bfd876a0ecc5fe810f19cd160e36c86b922fa309a1fbc6d907ee13dc2c18b7ea32b430c42a45798dba15e28bec3f90c8d04c63938dfc8127024c0985155805e0fe48aa4f339e66309a031c5590bde018a68ac10f1a29430e1e589859bfe261238ac58d0e292426a5e89091f050d461748350911f223c8d481fb21851c561a1800c850b16342d888890e2a391462c86b321523ac45c78284952706b43d8432d865a2a4a8bcd09505c309fc1704a9386762a4a437c32d10dd45ce08c84fb0e2945c69118388a2a315dc60847b58f6a1af286fcd6b09e23612847c56b0aee345a5f3c2e517cd23ae8f191df211e47648ed88eb22a1428e1e5851a800b49ac934926f236600148514ef98546071432c85c897a32f4486f8ef92349435636490d4908f13b442351698aee34c28b0c353060d0cd619a832d14d93196646836318c9456e017915589fa2dfa8a3c6bb05de2dfa89bcc27060d445e1c581ad0352153a87fc78b0a9d43d61768308a1bb0edc64650d58d961b3460d5079a0f20a22764c1051d91430e0f98dfea17716c484f88890a2a13ec7b550b99046320a858ca9b071542a692a880918b1340e1d88d02a14f42546fd818aa12b011c0c5508b8dba3c1a693c6f7161115e62bc8d26a10b41bc036507b9c3a431283ccf530515268684c89a0978716e46c84aa98bf62f0a380c701155141de00c809ea0e713dc2ab50718d861af43768514a0df) (q (ReplayFast.packedGroup 6 0x68e0c78a34832b06440c480a7067a00540ca859b18de21020cac19f157e19da0c8c1890d521ba435980a7002a096c0368385268221b43228451032a2fe4270870924aa24340c882a508a9065635986a904b601b41c284510c8a1ba44368bf90e1206340ca898e83130624053821d11ad0626053801503120e1446b83a908b24c041ec81a30b5a0b2c55990b7121a206c2e18cc68347029c46b83a908b20cf42cd81a288b3223c30f8b7a8347005456880a711ae0ea40cf93010c3a379418486af228e15f4024915d03464cc40d392008753005419e80a70312235c362845915660ea448685ad09b2170c62c81851c2e425422e445983ee38d21d4c015067a2b4405388d70ffa2afc2cd83a90de6061440f810a87530ea435c83030c410ea6362845906110e4e2f785e901d2129c2704189814e1b1446b81890726186426c43938312235c30e818911ae029c568833d002a223c980859b1bca0c2435791470afa01241d4418991ae029c00a86c5072616b41c584d9030a0b2c81f845d0606062430b9255121a14cc29d86bc88bb379471383088727235c568833d002a1b141c9830308b10e4e46b80a70ffa0cf455f859b06120bbc4044189966e3162053c33d002a06241c280a70d661aa4376806d25fa096c210865708ba0e4c23383cf262d117637686b10d521bac31093cf28c2122ca21898688434bf45bf802f1d51096e77f802f08a505b60d3854e814f2b4419e80150d8a029c181845c814f2b4419e88d713422b4446b88910612062419e80150d8a05b42cd86a10c321bd405380e51af9029e19e801503120e1446b8de515a2224418482ed186605b42cd86a10d8a18643af86f50bbe463c32a82ed05de1abc35d8de5063e096c2108a03014e02d47c144219bca03e435c82f71e82150422684210a1e216c03487ce90b7190c4da450f97a22ae4693850e8843263421087cf8f9e40e2210ca530dee108450d84bd17b91a8635c862104ce23843798e17156617ac29c916d154905b60c4830905da30cc35c86af15a2235c4488de5070a0cf400a914710b6195431a858311c21864024918f0d5e451c1768de504b611346ce85ed184a05b408586a1157240e44ac87cf941a281c4f98a0f137d1a862bf86a10f9e25665e8898c91c3099c47b804c91273c141168f008a0f4a8420b929a8313062446b81fb03ee141c1c590b12682026a283c18911ae07cc0fd801506062b4419e86c50a0e19523e7c5750afe289a350c57515a9141e2fc83c288bb235c22cc1fb03e6185432a83c39b8e398401943bf91c244b4206913286a7224c7d5426188b2117489541898f9e235c0c486a1119906266f280150f9e235c1df833d0caa0c2435d86b505de160487a86c50db217e40c4826115a20e2c619933906a60f0c29c86350b06141c1958beb04d229ac03483f11dda210c4ac89ce90873e641148f9a84d33e241348121024e41b2283c621009a1bcc42143c38db225ec2ab43bf91ae1f3c19e80150caa1b642fc83c30612451c31e87cf002a0c2417786b51bca43d446b833d0d8a0e2c99c83532402170c1bd80b70562062405083bf14a2339482d850694a329442bf850f1f110efe53c83be878700541e18bb894a3141c2ba8b56934346fc1e083d3174525f601783dc8f9f0cf456887cf0b36235c448c43d1121235e19e86568ecf1abc2c183f90ece41ca3e7c33d06120bbc3e78abf10130e2c99c810a8f9f0c2435d8ad1067a145421e8656877f43144d043a9997a0e2a00ac015077e0cf41d485b3071a0e247f38e25030916660d6897c875300541df833d07520e342d6830b22f231621d4c015077e0ea42ca85b1067a0c1c35a8eb11d462f7c46b8caa877f0ea400a86c50f9e166444385ad071a0e242cb8ea3031606145ef8e2b09b20efc70b47cf875200542cb87cf1b16195a3e7c0150752165c2cc8c590b622b4432b87fd088222440fd8809013e34842f543a987520cf4581472da33a38ec7e341ed8b760f5c635883d1112417428a415f807e09b40af872d03d90ea600a865721761f3c33b83a90c321b1426c8d9c875300541d492551b390ea632b801510020ea426b84a70f9e19dc46690a10b9e135a1d4c01510020ea433b84dd0b66195c3318eb08b7716c42d983d6802b2c4400a833d0b7607cc32b45bb96220054018801b14a10f0e19e8af0802b2c4400a83c30b752f460bb822d17a10f0e19e865707aa18741e18a508b772c4419e801515a2195c2dd8f310de622422ddcb1115a20cf400a865703f616ec6ff85990a2d336e38f87ee99ab1b144a992ef070d33467f58904905320a47478386861f3fac187432d8dee0cb2660d0030816400265cccb9200a10649214cb9883610548004cb79e8a4bd439b8386996b349c5854cb3a44641aa655c33d071931161088bd098671cdc9b8838a94f329e47858ff90462482a53cd22d14f2480a487c90f1e012d9e8039245082e4932437c61d10dd08ce69d8b67045e08cc80d4b67a00e08ec9164743988a401a00ac01516ce30cc3a1943898670054a1c8b670d8a0cf496e81f714892d9e2cb833d1623339c091486fa3760f7223ec6f7188e21bc6b5418984ce199437a918f009211f46be8bcd16ce02dc58840159866062436e85970f9e1b1400a810a988b49142069248986718fc0c44c0f84ee4482561c4a51965) (ReplayFast.packedGroup 6 0x222c17d8e751821169e2bf856b197d139e09c84cf07ce2cb210cc2a309cd072658d89cd129e2caa02ec05d043201744a181c88a63005437d43f78f8e0e2a0a3c4d70866243202ecde5028e017437d845d0c421bcc1fb830888bb1ae418443f785de06147138fcb079b031c42f430b8b0e49520a3c14703931bec00a83cd077a2e8a02ecde5028e1b7402e86fb002a192c2d386b1119a36720a3ccd10df5017619681c90dee051c685830b07ee27c4609805d0aee1a4433043f78d9a0d96783857710c50c2e61d8a471a621b348b486df106e1f8c8d18d78828f051c0e48e5f002a0fdc32841c99cbe1bdc62381470392349c4bd801521ea088c37b8f071b3a36bc52985870aee040410891068393296400a4169a2063e8c11690f0828f0c2c18482ef028e04644da8169139d051e1858a551a1a2e0c0428b0b190a0c2417188911ada35042758c490da6266452a867106521174080893d0ac21f843f587a30fda1c2c3a4875b06ca0c742988399028e05fc0e4849d00c2019c0a6440595564832185c30b080a1f7a431c6f71a7e19846fb47df865a1f7a202c3091cbe005435d82ed232a3672185c3090df600543258863080a0c2a431c6b905de0bb400a88630c421bcc7be47df956e1f7c78386f71bee19846d349b594aa34345c18671136a021483a49cf990a29546c38671136a05548a249bf80d23e324dacda923e22e0a4d0c5b71b7d265e2b58d6a932318bc79b45a78cc6169a0b4c0a3014200640b4498f858e400c114901890bf02d442f4987a09a097439347b185d60d74510903a8d431b4c35042e1808e0b82142c28500290ba617487b08e8313b43a04899887622624bdc64b0029254e2fa85f715e9226644c8c4d210d247e37b8ad29213088c40892ec913b1f843d1831c8f231bdc60846a18f224522202c31f0809169e63c862088932234a6982b50715101620286f70891101686a86df106e20d43f187f50f461bdc2d384050d42468c526843b14311a8669b843b19d5169e86a84050b4e345c8d18a308b4f13c435085a702aa26d44f79193149110166a38d1f080a28da1fbc89d07ed24162fa870a91eb1bfc6d347e58fca24f2470c4bd1845235e840907f0005223e6fa8eac90b713b43b348418be61d9a0b4c0b502d1202677690d71fae04848a747cf9a1e43aa243c5f5090d1a8663386a10a111ec62bb84ed1e7d0976063825d14411d9e1db8e851ef11d7e40f8dfd03520d62095c75f027e04ac7df475f9fb604bc8a9473386ae28841bc4449a11e1122352c0cb04411a864fd810118cd19c66b6810f1891187e09991228a772fdc89291e9026640d20cbc61f032e14ea30fd299205e104c94d41978832102c81840f1830a187c0c54005832e45fc8d980f10009187e04f80b5266117fe0658f3a8bbf31dc64d83631869166e05b80b90d0506760ce8d908b074c44144457d8dfe338a2b3d2a12066104494f45078a0e40ca2abc7f10aae04f40948fbe8aaf454c0968fda8a7740cc206929e89a3183c70583b71a091326a318d7888bb35b46a087d114a9116640a88f4874319b46d1430f9a5e4c746bb41f582ca0dbc3dd419d9afe16e46b040658d5e1aec015c551085a155a00bcb690aa50056032936100ca005c4c880151fd6195c05d802a802b005432b80170d8a019436b80b1006200bc00e84fd0ca617fc26483f905d632dc36b8cab123e00ac16b89bd1d4d02c618581f5226d005e00b8cd100ca32242fd801d005e005435286c501620bac73086bd0dae19520cac4c1180502c603287ee802f019418380b105de0bac1768201008e005a0c8cd031a5d062669283b119f5005e00b8657197a247a03ec3b3076a33a200bc01700ca005447e8459032a01941c68065060e0bbc03e82ab05ba02d408a81228163019466d407d80ca0e2200bc06526c2005a015c45d1955005e0328015002e1ccc03e899100562f7c437830a8057019400b807d002a2644015830f0d4a067433186d70d8a265c30a8aaf0d7901f6329802b80ca0c1c0ce801700ca291401581f5061500ae00a86d70d76335452286670c921ccc058802b07ba01f2058c2eb05de1aec36b8c270b060fe40c8940512120b541c3407d80ee159c03e80b1017e004c24140178caa067400b81890afa019400a83f906160c1c17783a0831301ec03b8feb120a469c26840178afa14ec0ce80651586005c1858307279e0bbc0c4848307460e867b58656802f005c03b807d1fd624142418943074115f632a853b00ca0c1c00a86d9234913467f584d1120914ee0ce801518de195a268c6670acd06760ce806508b21344655450f8dfa2a2a268cfe7002a1ccc3f782810b6a20ca22ec7b1123d1166032830a833b19540ce8065002a1b6418583070d760bbc176845884b71bdc4da419d8caa01940ce8953060e0c2c00a8657088207ec759825b0711116603280150b362dfc32b83f9132207ec668803284b7309c17793390ecd0676032838c832b07dc32b419190da247a0c4cbdf0af9029e65c8b6680cb005428e80a703121bac0c8819504b60ea41c2806d029e10dc3828459121a19cc1c082a50b8617040ce80210922115433889b300ca138a22cd2fd0dda1aa435985e326b2155c40f8186875319140d186e9071611445fc870884b7191437686a90d6617bc21084d100da50141c284510e12)))) (q (q (ReplayFast.packedGroup 6 0x185435e898706e627ca4fdcdff0a2d27764e780151bca27741b982db13f642442828a0b832e27f45968a6f02720f9c0808575226914160e383730cf6133c9529263224e486494e90370a0a08dc5584a03a13227024fdc3090d720bbc31081190de617bc4cb49f3899e2f2495249ef8cc64b224eec43d0a35273e6f481f70d72099a4e6c98f241126fe08580c304d6282c0d88f1e936b0b248de48979f3e04948bd415f82162024135898d112e057c00181251efd265e3c0810a92ab43847f1812122b1234e4aa88d2930b39bc8874981930212ec25e8b7093032d2c5a644a989521a0a49bd2bb14a90a6e02a829a858b0b1415f9322858b298c1628af89187230c6ce48558bfa24dc42a497186c201b24abc1c71ca10a6e0e2829b0b9105d60ba91ad02ea3a7c866494f8cca3b62330c66113bd17f633285fd03e2188249bc6b7126e37fa083cd21020d15e6309857884771bf44d64205840a133211cc2390475250e3028650923f4c2c0c04917820a2b5247bcb090dfe2ab2472c015133d231e44a8b0890bf231c42f8a66918f07840f28a7c825b3a0c3c2412982523f4c096914c913f000c687826d221908ee876823b1f3108e611a82391f3d08ae115889e827b0c7c62b4129825204f47db48bd8de6062a44fcbfd18c63fa2115c235045608e47fe48958dfa2bca448c14b030d218e77083bf820634aa1a9c3bf06a5045e46d8603022d20ee2ba88788feb242c1ed85168adb13042b647b19a1a0edc6a04107a75e041a353c60514b515de35a86a7211901f68e2921f243648842ec807c812f025c1ee43658df60cb412d886b0aee18fc14283648aef1b74435825b0aee367404c8e7b189515de12d886b002a18fc14286c7156e1b742bb94388f2310b43234741a6da0e22102c20508a11b3663d88948d271aa4652456b8bb205e2288c09918b10f160188ea0862f47b4a1742e9862e061212dc32d0df6144412d801505d21b345b686c7156d0ba636e8d9d0a221d04333825b002a1b142d58c4b0f221bdc17483c50ad50ba62fa86670d8a16ac4ad8693190634fc1748d848f23293c3fa92de8e8318fc12d80150a22507437c883b0aed1be626a85ab0b1a17ba2bbc6dd1e0e4cbc693857711c91a4e6098c290aee1d0212dd41d04b61a4c37c8b6d25f22bca349cf5504b7144412d85af0d861a4c3338e05114e218c06086dd13c22e5c5e58155068639f2349c92b283a1bdc62388c71701096ea0e892b04b61a4c97c87b1123d1a4e3c886930dee454212dc92b283a224497c825a91231bdc4f747f58dea28d40aa8d828f6315dc349456ba5962152288c6050c7e37dc37d832d10d600543fa83650b521634851851103de22f44c2451186ca16a443580150fea163485186f71eb20fb42888a53265e02143d890b902de42242b588771ad521ae431892a90d30b9c5f348638dee1b746938c4725f250e2423c3b70a151fd636e8e5f065a0cca3e9c6f7132d0c962c685a9035a17bc19284d3113e173a3c1c3211ed91a56118869482b301c40ac469589221f4a1f2c2e505ce2a0a199c63f06660f940e487f505ee211a1f2cd270f061fd436e8df71e0e50e434a83e486671fd43c18d270dba1bdca1c8a530bea03fc19948478dba211a3fac63f125600543fa878306cb1b7437b8b6b06c91a5634a83648f070724831456f8f0615bc050485f83c62c6a423c7150cad20ee37b8b6a906b0edc1d98cba8feb163412f47e383c6255a0c4c07d03111a162b98f068cfb0ae41c546618dee0d221fbc5a307ed0b7e16f8d210cf9160e58285ee8b031ac431045798d6e46a22b7c5a90bd617bc2c08d2088fb3a54036433b809a00ca19ac6dd0dee248478383490cc10c9621892b68393017477581c886370d0c2ed41c9976a072418d886a83930c940e4805d0ab21beca37800c864b1bdc0e483250d9a1b7c41b87f50b5a36cc6c28d0b10ee061486f90ae864b072436686df106e1fd42d686f70dba422ca1c8df7066a361218dc63f03921bec192858305ca1b3402e86dd06860e2400683610ab216042ed86df08fa3dec41a87a316c60c6a192c6f7064a0cec33281c90b060b9436086dd0af2099c35885f909b215ba2bcc3250ab20cec33281c90df631b42c182e50dba1f8c2bc864b0adf3c8c366856f1b2635cc6c784ed042217dc63886848fc7135c92a84a724750c960e4833b0cca1b042c18e950d9a1b7c41a87a3064a136431f432580da0d8419285db27d64e1c228433b86761bec02e86dd0fbf0d0c3f7433b8392160c059833b0ab2135c2db932f1f921e5c3f986f71a1634fc6d988471b090cee2c1847d265d0cd68f690f68393072402e833506760722349c1050cc31a4c73b86de8393072402e86f70fbe30445c889ef020a2dac8a886df106e1e643f186608fbf0724845805d0dee2f6437b8a530d9a481c3d0883b10d1169e0828ef5240d160e02e892a899725c43ce447d8d9a26047e441c98c7e01742d481c90b1a432c36e834322e611f20e4c5a90392199416586b30d623a5448b826700da160c9a081d3056231cc29384ca8393072402e8eea83931bdc02e86dd0fbe23dc5b58d27068607243d0883b0dbe21dc2d341c98392217c0ef8fc9060203fc4f7485f93ba2eac5d38085137d1f7e02e86fb0dba1d261a1838c8e17484c814823724b91a460d685ce8cc3) (q (ReplayFast.packedGroup 6 0x11b422380010c8906660cc8251003a1ac4354802f00620a8c29380af07f10a8e0cc84e31ca20a8c02a82510dd200c422884cf00da0fa41b9852b093600549d088ff0c8a4f840e28659266e068c13285c8899f1ac4354801d005e00c421b83f9a5fa3d9c3828647128219ac2058be50ced0666128801d005e00c4a39873726e2228c9d08451036e053c03680c701960adc9c6843725fa3d9c999870d1ca21c144a0866b1366115c02b849f08da06643ec844684a31ba4018825126e2053c61984ce84a31ba41288bf9297a314c0a7806d05a6133c156838a84a3138c35886a90dd200bc0188e510cf6188c32383e307f20e8c382806d0a4e14ac7e5932b08a24e849ef825089f313e400a84fb170e29c227dc33106462a1227cc57d0b7e2a8a26fc5a9264113261c9838a82f70b94108817b1f9111fe0fb805c88d70b0c1088c871f910b161628c9f154e0b0c5a04469a5b2137a019c1f903e200ca227d0430a463f0a1ddd2490a4645ba1a2c345002a0d0a1c8c45f0377102439487bd276e0e4400483bb0c46250a09ac17903761a9c09a8b9b03be2d02220c137027e3e8a19cc541023108ae115833887db40941ead02b0b3a3f321bac4c91ab90d8e388909107a212021afc37300d90bb636089ee85bf421c97d888a858f31ac4f4883d01d90a0602387ff040109ae5f685da826311a4235410b8262042c1358229131e14947dc426b9fe614947db410b858e08dc1188f268117042c135825f1162022a12fc26b1f263e5a0ecc5610aca2b2a098c9cd0a4a458c7da8fba81873f0453c4079802a0d14372801501861ba41b986b50d621acc1a280790daa41c40a78677099e15d453740c3802a0d1403c8649002a0d1409880c30b621b1437286f51112411440084f900960f6c0cbc47f0315030e00a834500f21b5436281d90606271400a83450dca01e40ec83030262065c65989970daa005436289ff0b5a07b412f837520ca0a042ff8787207e1384153949d13b2030a140c6c520ca00540f6881b0f7609f40b2949d0cd2008c061cafd00d2030c80d8fc720a2410c29483ec818701a40618569136a225a12fc9ff0b5a005412f85ff207e2b1a12fc81b04fa19a40118cd6832f1b5400a837304be1e040cb84cf0a7628f45fb92a2832f00541b986c5032e2c5453788a911ed065e2839065032d097e2d681630b5a00541b986c50a760dd4832825e83db0a0416d41d982620c2417781190d76379400a834500f21b5436286e505be16ec0f686f50aee47ec23f81d907aa14ea16fc015068a1b9403c813106120bbc08c82ed1bca0b7c31e83630f020d7c22783730881113e26e92311e691106053872d0a0e0c542ef8b15027229bc2759111076a15b46204363802a04c41a286e513fe16b416f92350b5a19a492a84a5171e13821afcab5099e0d8c1b9921720661cdc116923c85bf00541a286e506120bbc08c8de50a760dcc12fc197162a29bc22083b51cad04c600a83450dca00541a280790c920b7c12f813106be0f3e08c9187003200bc3fa435f821615a42bd8c92826300541e78cb30261097e00a82df068a01e4324825f06061b141af89bf0232046c8c3816f176e18e4159435f8f02005427d8cb3137d0b7e00a834500f2192412f86c505be1aac72184f90b52012c37a83db08ea0d7a1f6c9b5167a325216fc2df1966159a16fc015068a01e4324825f05be0fb430242df802a0d1403c825f06061b543628c4b0ace046c2829187018e02d437986bd05be180483c425f84be0c241778119002a379422783ce84bf0c2412f82ef0c0b04642b3c015137d0f561b9844114060f5229dc373099e0f52282ca3d0bd10dd61ba82b286e3074c39982b510350d8e267837324c2485c11b9032850f0b6c59780e9050d04ae0658a9c81e3005405ec57d191501e600a80790dd20dcc0368437029e139c382407981e23b0c07880bb1fd6005405e8371004e046403b8079068a1b94085812b04d62634427885106c6214a098cbf70b8a04c21e7c4cf06e60f3a27dc4cf06e611768f3861f2065113e085844186e604ac2b48138887b386c84885ec87ab04ac5c243cf8b8a14ea195ccd7106a32ba160c7330556206a078c0f10ca50a1e06582a683e7074c446828682df00644be415f8582113a098c10b04d63962078c015068a1b9409880f1217600541a28745043a27fc98087810232042a098c015068a1b9407883d1002a04c46f481f70cca110487a82eb1db228940b7815e826303c430e80f1002a0d1409882db0dc607cc1958a7911ed0cae00a86c5245e26fa0f9c015179105be1b981670ace27f45968a6f027204044ae415f86e6071c33d81f282630f541e7832b0c3a005416d860505ee379421e85151bfe13ec0df811902de057a078c015068a1b940988015068a03c422e821d09ba186c4ff445d8606071c00a83450d8a27cc33d89cf002a495c1b981f3899e4a94893813b206d03c600a89cf05b604c43fe8de508ba0c241b9821d0c420bbc37981190a0a03c48488197165a29bc09c83e70aea3bc482140f185b603c4159850481e3100400e80f0826300541a286e513ba07ec0f989fb060600541a286c5130e27cc84886e30c2a186c35e86f5141604c405a8c5e94170dcc50549f385661b8c2224987838e273c4ee81fb03e627ec33d8015060607cc1a286c50dc6) (ReplayFast.packedGroup 6 0x1e9c3ac92c70b4a35ec0bf869709e613d4125824d0106020432d84a10e1d191e11880d68c3f19e458446059c462c22300c12b140112b6256941a8baf0b0c0ef84ad216917263278ccc8b7f078c30788af05f9086610882188b774474372913a8afb1b9480a45779a560ed441d453f83c60b2412188070eed14d61d981e312f21e0a295c9390f05034637285da806f034471880368a4f277c12dc25b12fd131e2c685911b39130e8ba9148894737440e4449ba4460e2a24cc49b09321284959449ba562126c95c448f9dba21e41d88cc289130ebc6e04481874e4cdc59a4423800e0b2a1d3cb3508460e9c310447b8d9e35b2227d25f242a08dc81643bb877608b4227447786de0e2a233cb39203d111e0238de487df1b043b643d9845a264a1d6cb0d14da295c0f28a8c874727e457e8b7903be2f4a1bfc70115d90dde1bb832916150dde1968c4886cf2e4c19884fa832b12ec0ca433797e20cdc54b434193be000a169c58d21850b3e08080ff1711055e0738156857745b48b5890c84af095c1b6835a857343ec884822d1f5d0a9e37f8c468537311c61f866d188509ee1bc81a90281093e816823124bd08e68cb902c8437242406b42198652035a0f8c42707a106e653b81e1162d06de8b28fef024e47020dacc2f16de037c6c6419b847243bc88782371f41063e0fb82da82af11ec1538dfa8113124422f840901110446252811081df1294a1d40d781de4722044c0d7098e0222077c0ef1ffd054ea348c1482a303d408a411d885a14fc29a905e822310ac3ea40ef82664402071c151283503864358f4c81bf0b0c0f08329042221ec75d40a58c9a005204ac5fd0c9e0f6203dc9a901fe29d2002ce9b0009014e036933d20dd001e37686e91c2a115c132800711da014c0f882770c3a09ec29590c918aa044421b92fd0e0a4ec4335923f08a2111c728849f0082086c07740538dd2001c4768e150182031435a86b10d521acc22b866504ca125c1e383c1247e1334271805500a60a3c2238527007e119c9fb86870ce639440cd821880a71ba447684e300aa01ec22b826502ba025423b827900da0fa43398451091e038c114829500a639441a089bd0cde1c0c1ca84c303360b3a029c68b14462b9c0ab8a9e800f1ac44a386e91c2a19941328007051a38841b5815d08ee01b429393a107d213341c081af014a0d9c0e181b91ca2115432c829f00a61722003c6ed0d621aa470a86650c3a122408e800705163154245944325fa128c0748e510cde03343ed923f27420aac2718647029e18941a593c0800f06bc70a93cf0cca047404a826501be001c376861d09024bf421b80e102a64ec4228923f2742053c33983810e0a138c1a58491107d054e1278e5081c34f3c228923f2742053c339834b1e9d001e376861d09024bf49e780c1018a063c72880070576054c7898f191d2e39747878ed50c4a038472d41539ca2054c0d7c1a30c89063e15c82d282a71bb430e848125fa4ec406080c508ae2504418867281bf4f3c9ac806d247e4e84228864507d250440c780df1ca2001c32c849b0536138a08ec6650dda18742448e150182031422b80c7016a03240c6811d005e3cf46a48ef7279e06b454c8481282219ac9d084510c8a115438183e91ca21e3415d81b501be014ca4d82ce823b1994376861d091207c470a8265006615dc9e7811d035e0e2c0d680010bd6394a08ec18d019202d406386b10d664d641d6806d07d24e842288645259a06b454c9411023a037c72881531df2138a0d7c61d279e032405a80c70dda122406080c50dd2120421b83a306ee06dc0d78a99247e4e84228814f0e0619cc322837f18a106be06080c50c3a4f3c0db86e906e606ba0dbc0c90b8a1d940d5851d036e1c14335814f25ae19cc322849120160fba1bbc0c70dda1ba422b85d10bd606ac1bb870508a2053c96b89410ce619141c084910f661f5a2bbc61d0dda385422b8665051631542459443086e394422387050cd648fc9d08057093e010414f8f2b0c8915b63748e812665159e07f88ad0366247a265c2c31f92077c265453b86863ae20fac0150b0e0c2c26b800d094e07d21fbc80f05ca0c8439841f5802a07d426d83f68a0f005419e890289f72a041918a96899f4a5c509918c892f1b0431086eb0d7911b693792670a4249b2160c2eb05810fe61fc89d302022e821fcc49701fe2822186c61d07ad042e0858a78854715a4992426b880e0f442009091005e04643964251913e1f3a11ac23504a23f8c2078fe484a3104420991f6846b47cc7ef841b23e908be4de80770bad087e36086508333066453441fda12a07f20ccc19916522cec58e419995f62ca45bb400184a20074374802f006200042ed819904464dc439b814f00da0e1c22892fd1ece1bec47b8ca9046a250432484cd08da37c410f4199803a00042ed82510d621aa4017803109c606641178527015e4bf47b387050c8e19ac4a0840b01d2128c27286770caa162408c826a845f00042ed84e303323944374803108a208bc151806d07d214ac9c793a08547394427186b10d5210dc97e87050c8e4fd20ccc6e9005e00c45fc90c9297a314c0a7806d27424ccc169830d13660ab41a58451045e2a0a000c251003a1ba401780310332071c5fc90c9297a314c31a814f00da4e8499982d31ece26cc156894108a2))) (q (ReplayFast.packedGroup 6 0x13fc2a38115293e445a0bdc6230ca61cd470a8095044605ec0e3832100d21a1c829852ba00e084414d43218c462fec33d82110642494224fca7900b60fc609b83f086331acc37687b282f7221c26b85c11d82170c80783a8825f2d24311873516b201ec329831f0aea040c33b821d025e16b426b92550b821384073818a825f13744c085ba821b167c327807b021a0c7c18c819f025e1afc0bd8b78861f0b9436887a30ec63dbc18e862b09d20424395417b8be6078c30487e3101e2c943d0810328361ca459089d9164504be03d831f03be04bc0bd8301020610a4695417b8f3a1dac75d846b187504be0ef8623025e30444998744825f077c36882111f9205ec3ce879f0ed61de43c78ebb047e0484097830e86330c6424f8c1f0a56356a24fc46b18410c6659387e316b904362cf807b063e1afc1be86e30c9e1f5c0cf87691b4e078c086908d25a60264266842100a50436086823d83c6304436882e504221ef2086c1e30be6043460181031c1622bc394410d84ca084417286d103c617cc0818a1f11564c4c3bb87a510261e740288067047a0c7418c86290c561dac14b810d093e3de449a82d0900f04fc869476980f61f5c0cf864f0b3e0c7c3b487e300f60c7c698810305be36921a7d0bf069d201635f908d25a6108403647699876188c2f98609100a1da470a8c431852301c14d884a8faf193c3eb47fd8206411468b47bd8f7a382a3ebcc210b3e01ec18f87e31ab91ef6402880f0f461dec3d0831d047e04843de47cf903e045483b81828c0700b400c86031c791f2e376867702c6511a3d9c0010d52108403682e90f951aae43293390115182e2138b7e8b3f01ec19e8ee1085316b40c28323903e022a190d1cf026e442a0cdc2111725020e03d833d178901ee550807b17261aac03d8c5d1502020c10c407b864601ec584819b0662447a0cdc323161210a4355807b0dce1ab462e8ea50b3e38040cd8321183e1584608419b902222340cd459f96121f5c60f856518610c86108832101ad10a62cf83230d5601ec62e8ea50c1630e460f864f19c60f44214460b86461aac62e87d71611167e19183af0d5601ec584860b0abb078c40787a106620c02214c3e70ad244d2191c6ab0646193c62e855d0fae2bf42f98ea515ba0b9421483af0e960034579859f15d11d2e4db8afd115a158e45789228647157421486ab00f6317475283d10ac61d2c3d98d5707ce0c8c2b492828f673a9403d855d0852158c3a586e70d521304191857b251a137423a847310651d2e6618cd30aca1d2a23ac47509b9158e2b1855d00f61d2e191911e8ac710a435f92dd0dce1aa4752861902ce16a4419455d9d4a30842ae864f17f615a43558ea51842193c5fd83e705ee31742b1455d98761aac17b807b152e078c1b3874a88531aac37386ad1d4a10a4610855d187617cc54b8609101a1e3c2308e010f0a304a2aec4291d4a308417b86ab0dce1ab462e864f17f60f9c2ae856386ce1eca2aec5630aba30d47008c128f674a0c735829b252910a6355807b0dce317475287b30c9e0c8c3e788c70d5a38041728add15ae2bf427585f30ece32c4562842914d51ece19187b28e871d0c660841908264902352c401080600c435247b398ba1aac3eb86ab18ba3a9455e88d3212239ac6de860524fa105494846ab8d5631743d947f389ba11cc4a547bd864222aa355c6e70d5a1aac3de47d99ac230fc69a8cd9160213ac2ae832111811ef63de8c5d1d4a358461f8d711a691ef655087bc80b30b0c02c47bd98ba2f523c6c3b71336211a03dc07b0dce1abc1838c5d0f7a152c3ec86e70d5e0c1c3c647db9496041469a47d98f7a01ec62e81031a691ef637386ad00f6317435587b39b221bf46d7407b8f7a1b9c35783070fb205cc3ed87b300f51f6e3f987b38fb60ca43d947f38dce1ab435588c68fb71ecc37386ad18ba1f6c355808301ae084446347cf84221f3a3edc7d902e61ef43d986e70d5e0c1c62e808301ae084403d47d98f7a1ecc37386af060e1ab43ed904515ae1f645dd47db8f661b9c357830718ba27843eb89b68fb331743ebc21106421f3e04180d68f7b1ecc37387bd0f9e040c3eb8561021e0864194922b23111f5e00686e70d5e0c1c08089a28f9f040c3de800d0dce1abc1838ea5020227523dec6e70d5e0c1c0818ee08f671b9c357830717261ab462387b313e2041460986ab08c11ece37386af060e2e4c35690450206304a3c6c00d1dc11e0e0ef8b5c8d4316e451c459fa12e130c2cf86a08edb39347e8890e80b7016c4218237046243a23a2cc391d7630f2399c21117fd1cc68e28fd302764342396cd891476311461542c791ce0b1c6ed413d827a3a1a394c2fd0d361d9a38ac28320a91c3e33388330d62133432983c50e1e01b46a492fd019612bc3468f448e1f2fe4436933d13151b267d2912d083644ba353c007147d1a1e2ba8d2a8cf301ec08081031345196e35986aa8c6716b4165446b864211aa0f9c81103e50f261e4885489fb03d408c447b8d9211ea00bc4fd002d169614287148113012c43740418082022227aca3d011505f607f817c89e7349c58344c98dd2276410e8cd6894316b42c484c8870f13b446f8cfe849b0004664424b938e3f5480381371f35020e44689c7070d020621d8155232218cca1881930f3a1e5c3cf877f0fe6) (q (ReplayFast.packedGroup 6 0x7e42a7854d0d760db20fcc07b067a2bbc32981f918ea299404541f98dae185430e807b22b60cf435f80290bfa07e4145838b1c7a0ac40d6837a86db1afc36b807b067a112c16f84ff06234ce41c542df96fe25ac432424d8c3a2712008c08f012a093412586d71bb6022c2a38549002201ec16f820305420f8422586bf062200b401780f50d7a194c30a894f00b60e1486343118d7e0454064865301b20b2c24185ed0b690b7e225833d0d7e0b7c08a80c907fe06243aa42df867a00bc63a83ff2842016a101c0b501720c4408a401180f60a842a386d7067a1afc008809b01ca080a150c019003a097e5ce8114802301ec19e83e10a8e1524225824d1bb6015436b86bf04060e149e78283057205a432983a70dea0a840e385ed0b6a115c008822d00d219ec87e40119f5a3ea47cb8fab0d0e0042101c44b00b60e2c0e880472672080c07a896a849b1b5c35f8ad9019212c4225832b09fe154407a89131089092e7cd8241900e441a086d0710c261fd204accc3012a023c03d833d00d204340d982110372088c01682058232022a0dcd007026e3f520d9cb8b01fe2792086ccc3012a01ec08680690d7e3eb4225857b0dc6305c1088f9b245e022a086c07b067a2f146618069012a023c03d831f021a279410882e52626078c0ef8a2d138619940b3cfad089615d44158a1c821b330c034810d02af059c7d6410d998601a404a807b063e04340d98157164d06ce2d4807b063e30740dc83010f3a1dac75b81b2837316a40f181b39832196c165410d80f616a46618069012a0c7c10882e5115a092c989879d03ba078c3bc877d04820af408681b30d661bac358824d00da144c1478dd1073906ce1658d59210e356a086c2e5198601a4108931303be2d8416f8b5e812b330c047807b067a0c7c5178bc1183622b407f879f0e3202540a48d4f0b5204320a4c1b302910436661807b067a2f040478a2f18360c7c034809501fe14547d6918704bd02565e08a2f01fe330c6898575233e3512047c07b021a167c04a808f03720e1410286cd1575081635f807b067a1b5c324864d0b660e1417482051d86455441681a507262dfc2a784f701f6025c264897506da3fb4159439380f60cf432485b3070a0ba40ff863d018508162d984ff10ca21cc8ff839f040a18e20dcc6d7011e201403d834f0b661afc1c5949f284206e4195c115011506e60168019005e13fc4398d49078618e40c2881f1e6d023e04586bf103e023c19581b907150cae17493390dda067a0dcc07b103e19243268735063e0af41c284a1063206e441781828633078c5b241b983721a1c18c8137027e32b218cc3d70656470a0dcc3d71ff2486c034832a811f1b5c324864d0e6a0f5c03d833d063e1adc2f886b10d7218bc3188e7f16fe023c43284dd0566335c0f186090e62203c3bd87a1283606e415e838504860d64099813f18ee12fc2dd41b994f204dc02d419f81ea371a0c4d49f08ed025604a810d0b3e01ec18f8189033e1cd40dc8ce3187a34cc6828575233506e604a810d033e1cd40c4859f06321bf40dc43198b5a49540c4819f09ae170427080e907160ba418c84490ca61afc2358468837301ec329831f19fa172426e8d2b097a040c34385ba833f06242cf864f033e368a0dac6fd0369067e03d819f063e078c0dc8c0d1802040c1db83218f1a1a6c2df41b9833e34d403d831f02060b942df83b71a0d06d661e8da11a66078c08183f709a106262cf81b50c9e062461e8da125f236aa0dac6530c521acc10e41898dae01ec19e86bf0c9e38bc0c486fd1b1106260f181b5211a02640f98188836b1bf461692f90369062635984cd084207fc04c908482f701ec19e8ee0821b043404a864d1ac104be17285d6821b330c03d833d021a04bc0bd86670cc607fc03481890af63fe411f81b9177d08fe0f1878283133b8460b8d5125f235320bdc6bf12ea01ec2d9833d063e4b4441986770b8a1e0438192eb0a262f3c1ba83af0af6078c2e68c76825f01ec08685b30b0604bc74e800107520e146a4412f821a197492a410d821a16b426b858307261a441c5410d812a043432484dd0f96330c0bd8b7b0f020f5c034812f031240f20bdc07b09ba330c19e831f0de6058c092c069025e354c7708d4d19de0ecc25e904b1f8a049460b82e50b7d04be2bd904b098212ec67b410d89ba330c6af8cf31a9e01a425e8320812b188c086812f1986194c034817b021a04bc66186230d7e385433287cb16f613643c0809509ba088c82590070422065460b417b825e0434311817b0d66461c329821d047e16b44198393089211ae30d80c2847f05ec359810d00f6188c329821d025e330c2cf8069063e137411f8b5b13020c862bd904a847f077c11f82111e723f2211fcc1f0dfa305a0bdc10d025e330c03d859f00d20c7c822817b02ae1ff4081846b181105ee8228cc30c461afc5938b4f042215d40818677220e1b8c0eb415783be0c043ce8779047e090c10882c3183d04be086859f0c46194c0bd812f03be0c840ab8629843a16cc3d941578c460c640ab807b0d7e188c36b831903ae194c19e86291552154c2a886bd19da02cc17a462980f60cf440f81830c520e2c99c8c7500b61cc409b8a788c53527c07287ce864304340bd83210115055e26b808f8b8216b492a883318b2138404781568643) (ReplayFast.packedGroup 6 0xcf418f806700ca2874081816680cf03fc0ab4029810600443268cc30c92023c03d831f145a30646ad806901fe22b4172879d0f3e175c3b9871916ba05246a680290b5234442ba8fac805319246ad864d19863eb42258d590aea252c6888cf11c8612f42448d428027330c2d485af09ba0492008c01300f60cf4008802b0026023c014808b1c3a0464016822312b228ca008c64f002101964ea8a2b13ca28748ea8a2c807f022ca4f811a80572194102402980260044047802901161afc91181190236006401780b50192026c1248d490cce252c6f08479086900a6009808f0116009e08c849b00322f32009c011011e004c01489ed09ee193c36b807b067a1afc9908ddb0dda109c1e581d7009a154c7448b7f035611bc013886500560e145e6895902d2000c72a8043007e0c4c132900f091a01840c9805080c3434c1168f9680a3034c043824b0e4a015491c404380ce3e62014c6bf00f61b5c0458013067a023c225922f103e00a4008864f063e018415e838500a203f49e7807f02d2092c04a806500860d2c8678f95027e430204ac09528620b9c3cf8759014e34d45258da311e206040f1813f0959029e17382111e2a30ea028c07b067a193c35f86d7089648bc18f80510496019404acc7f04221d3c5f140658d3a2e52028c07b067a1afc36b844b245e0144125819b17a9014603d833d0c9e1afc36b844b245e0c7ca18806500a1019e87c813f21a101960f194310f3a0b9c4b2876b1e8e36b2030c38b00564ce2028c81f00a23e6c4c68a43042227aa028c81f0f3e1e3c3ce8717000601bc2038067048208b41188051097210ac2178061042227ac61c8ed70c4a1a3a030c81f1486368461b8ed702ee235c347820d10ca37e40c6811480a30904033806100a2019421a83af014e290c6968c37240a3b5c0ba850b041a082404a40a780ce0184028820f0422082c4f58c0b240a3b5c0ba850b012b04fc24884ef029a4302032c4270a9217b439688d50ba604fc6968ff11815010e7ce822d21d500ae01688650446016a014c08f00260044021802907ea0fcc213864f0dae1afc04a90bf0716180c807802b00c9025603d8033067a0e14355805a805301ec019864f0dae0cf435f804d04ae029c1c2836f0052025402d40a78dae1afc85f80a680cb03ac1ad8357103e069c03240eb84b203f419d40a7a2b6180c5bf86bb06b239e487f402ba17e403c6078a2106b61aec40f81a70055025643293390dd22dfc2a786bb0f16073c1cb80ed04fa10d425392d90ec9010e03d80330c9e0cf40ff8043070a016a026c81f0129010e03d864f067a07fc01986d70d7e42fc021804d06460d6204ac96f0a9d013635d86b905e60bc45bf842707e6016c71e80fd0099010e191835a8067089c41087508027023c0098ddb04a201ea009c08f00f60cf4514807b0dae0044213842f067a023c3278013080e1afc27b89ed26420f2c7448b7f0aa61bb423780eb103e075c01980950276010c5e683f08087010c4ac8e55014e080c02b83eb072a07e43e0810d2009080e09b8fde83f3015c1f5839510fa1f047c3810d83821c1a053c1371fc102560218a79179a1cfc04a822d1f22410c824887d209502569269249249621f484e403380663fe409991c4806704dc398401390ca28a427b860b1bb50046047807b067a1afc04a80110066004c0868ddb0a960fe403b821109c6029c3a184a5166a4cdc4ed834901b219b42cd925120121064923410d8c3a194a03bc2cf13c6040c4e8401380f60cf4009820701ca28a49908d7d1bb5004e045807700f6081c1c286d7103e004c1ad83590d7603d45bf82031cd1004e03d820700ee1b5c19e81f90ca601ec1c286d7067a1afca4f9421022a00bc27f810d1a920ffc1fc86bd0c22184c37a82b301d2004a03bc07b040e0e1436b86530cca0a3403b825f231e01ec329833d005a17f4532811501922b647448a2884bf207c12c83590d761ae407a8b7f04ce0a843b0407780f61b5c03b8251867a28a2103c033093d043627f802f003204346ed41f98d7603d417a825f16fd05b61ae891b06b501de27b8ddb0aa60e6c2a8403380f60cf4113882104462044a69888d003600b401880b7018e032c019811503e6202c13489b88023025436b808f00f60cf418f8011040e089c4108223138e2044a69888d003600b40188357016e031c065811507fe154c2a7880b09d216dc01981f304a22c7c03b816d2862272c4e489bb0f2e17dc187416d80ee0b9c5e38b471a3a2d4203bcb211662457c599403381360dac04e4011812a1b5c047807b067a1afc1258011089600cc03b816d16fe154c07a82de82db4f3c27f81138622022a03bc0330dae016c03b8b7f0d6e022c02d844b022a031c072865305ba0b2c3328d7d0c4101de07280770dae112c35f801909fe47fc5e6809b0a9a044c33382d5087e378470782b30cf6439c7d8813f228500ce329807b0dae112c0fc8033070a1afc130866505ae0b54146834f16fe0cac27b80c901b20dec4ac8e7902d90dee04581ab0bda2854157836d8d0e23521a7c02d23fe03d440f85e484c31b5c22581f900661afca10949f065613fc8ff82b10a9a207c309861112b21bd422583ab0b960bb42f082b304c2281a019c07b070a0d3c36b915b0d7e194c30a82b10066527c19542b189fe1ed20fcc6d700b6))))) (q (q (q (ReplayFast.packedGroup 6 0x23c87c90ab0a46171487d40958ac234aa047c1df03c629845878e0716a5006e008851d0036193c3c04087816e523a041c5af0a2a004428e8067a30e022a02dc2e50da61d4a024c10f11263f1a014c07b067a2a0403d801100ce15a455e864d0092193c014831f152e0b944db80ff11161e743cb876b00b62bd45718aff09e2241202dc01100ce15a455e864f0c9a016c5708af712a63e2a02dc05b00f60c7c008802900ce15942b48abd0c9e193402480830b520b942f98f8b0c0e2b92041c2e5135a2b7c5768aeb01fe222c27885f31049019e033805b0052004428e808b230e242c0414067805226da02dc029136e016c008807b03b20cf401486791dc201947748a8a80cb35c4695405b80f60cf401486790022147402d8067010e29b44d1810f0fa242f42db811900ca046a043c01100f60cf428e802900b6019c3c287eb0f4219e418f888b152d020e008851d004e41ea033c6791352284485e8119023628f4032d07b0bd2006405a85ab0139016e008856115ad012636786d3151d006e33b821c8023004456e80138022004c032806711ce2b5c03d801b0c9e2af4324833d00ce239c33c831f136e01242d585751612016c8cf850e80b71bf456f404980f62af42ba8e4b0cc60cf418f894b1ec23eb41f28ec9082e103489d84812269006e03d833d00ce239c33c801b009226a44d7808300b62af2041c575076a44ba02dc04900ce2c24717823a809301ec19e806711ce19e418f804900b6020c543888b0f2e239c03d8a8705ca2b3456785f3110a220422b86d7063e2b247b7830f0426194c20383b903ce3dd2041c04900f60cf403388e70cf20c7c0418a8d15c2467c768857515d638bc55e408380ce0ed455e8b091c5e225202dc0490c9a2af402d83b515f9016e03d833d00ce239c33c805b0cce112c04a405b959a07fc52e81e50085012600d807b067a019c4738679063e44bc71f80490c9a2af42ba8687159a16ac4fa894b14b9012603d833d00ce239c33c801b1c7e44bc18f80490ae2016c0ff90f3075a1d2c580405b8cce021c74e84ed0b4e2a2a024c8e70105006e03d833d00ce239c33c831f075e112c00d804900b6020e5678a8701062b3202dc31f00b6021e5708a8913ea0b9452f8ec90cce15c474e8ade80b70c7c27685a7151a46ac5484049934a26a44d789b105ca1b442f983871355006e04580670dae239c326816f022a031c064804916fe1adc8aa83dd0036228c3408f408093019c03d833d0dae239c326915507ba01240b78abd0cf2112c317808b103e152408a9339018e02d41c582dd00b61fcc34388d5218a26b2033c067118e137c56b40838ac6222a033cac5010601ec0818a97136e0c7c903879d0f3e1dac3c7806715f9020e081864f157a2c2456285750a0612f41d8913b225e4284980832a80cf3de434b884680cb0044014c429118d004e008807b067a2a02008c08f0022004c014817b10ee01ec19e8a2900f60cf4032806902f621dc7d685751775019603d833d0c9a2ea202dc64d0d7e067c08a8a65016a032406c85ec8053004c008808f0052022c03286490c9a335c03d833d0d7e207c033844b0106016c2d5894b03fe279c2f48a650032067c0f5863112b201a41898f9880b701ec19e806500ce1924326831f0d7e112c66b80a7010e2994432816f033e0d4c318814300b5021e66b8e93010e13fc08a8bb7046a23542ea85dd2279029e66b862f0a92067c08a8bb706da021e6958c2b1ade1a1c8cf40838c92193466b83d701061374364819111c201a47d5408388961b548aa86490c9a1afc041844b0a9229942e082b106a62194270863101d2016a041c6bf0bda428408a84ff01ea044474540678c92374c2d48b6480cb1b54324864d00f6455419e897f11ce376c27b83db13d22dfc02580490c7a022c40f8959148d00a603d80110daa004c324864d011e0cf418f81e300520194033808307f201dc17285d71372021c43280a7076a03fc045881f26720e2c15e8277095a05b44fb40a7811e004400980830daa1924326807b067a00a40328067063e01dc17281e31719025674e8d2a810f078c7fc81e3026e3f4a041c08f0022004c03d831f03c600a450f877704860af419e86491f322194089406783c60c7c27b915511ce376c43b87f5075e27a426e804b0c1e2dfc7fb880f0c6a1dec7fd868b0485019601481e300f61b548aa86490c9a1afc671806509ee019c4738ddb10ee1fd402489e909ba012c7c28b7f1ff23fdc2268ff501fe15ec22d8a1680cf078c6e986ed058e3e62032c07b067a0d24032867507ae3e92032c07b067a0d24033844b00c9019e67183b518224be469b406580f6338c19e834900f60c7c4fa81e30d7e0c043ce879f0ed61e3c45b92c90aed00a600f81e300f61b548aa86490c9a0c7c35f8069005213dc4738ddb058e27a41d78b7f07f61f5417185bf02661cc2014c07b067a0c7c1fc869903c60c7c17e879d0ed639c466f4013802219346618069010600a40088649011e01ec19e831f002607fc0f18f9901fe06cc518812f1385004e041802903c60044324864d00f60cf40098065011e004404180290c9a330c03d833d063e019c2fa92f90366110a033cc1d0a6a33d2032c6bf114e1c3a009c0110c9a192403d833d063e01941e7801280cb01ec008864d0de6020c6618649011e) (q (ReplayFast.packedGroup 6 0x233c00085590b12164c00a808f04ca034c3f587a123322134053c0a701b309cc4ff40d3800215640818dc90b123b744a840a780e60314a0a93a0811f023c3ab879b0e8e029c08285090d36019c17d40a7927a22ea047c07100de023a04ac977133a029c19e80a5121202544c140a7814e034c452827300ea036495f8961000216144a640d980021afc038807500de1fdc3fc87fb0f6e1dcc3ad87af02fa1a2406c898301d603b4074858510b223e448c8975125212ec23240ed80ea13c42dc84c305462362075c00100ea16442c580ed12750366075864d01b103b626188dc81b3000448c80d90b0a330a075c0010d7e01d4037840701b203a42c2885911f225d449484bb08c60ecc324894481d324ec47d81bd10b9036600080750a3a130c2ca88d1037a2132069c8cf00ea01c42e38c7c814f00042ac86bf00de22fc03380d312a216142c5893f123a09cc08180d91202238c0538567125e3ecc43040a780ea01bc05340d99b9a1a22069c067117e0004038807301a624fc2c8891d01b224043448bdb0f561eb40ee87730efe1d640be886101d2003c4b48c8112cd03a62d8807500de24bc25d846304e60ebc5bd86b30a31036645f80d3127e1ba4471814510c209cc5bd40d38f0a1fac3d0919911c5029e25d83b10a1a4414231409591e6086444d408f820205fa041c2eb06e101f67238e330d16393a033c06709f501ee2c48ee080cf0ca41b340658b263b82030c6e906bd016e447895480a34c84024c8771b39010e6c78211186100fe17c8bd880670f6411c402b9c6e38e437a40278db2455200dc6cb1ad900461c88c148003009c36a80010c62006c3268033002214743c086bf0cee03aa014c1cb20c1000603d80110a3a0cf40138649005601ec01980290036004428e80270002193426e864907ae1e0419e85c511062f3c1ba8bf703c601f2013c033003600a4008807b067a0c7c01f864f1dc2010c695878502061f843d1802717e6016c666404380f60cf4008801b00663b8403280110052000400d8033007e193c26e851d0f02010c5fa91851879010e000803300221bf46718c111806065420e403f80f60cf401f801b1dc100fe00880290092014401f807b067a004400d8033063e00a400080430092014437e823c80a301ec18f833d002200a4000801b00662dcc021404980f60c7c19e80110052000400d8033036a010e7708d2b09d6010c6c48cfd03c6040c3c640438d9e00fc615878505ca043c108889c807f04b47a34033807e200401f80110a3a16c40b180430c9218640f8803316f5010e02180490c9a1122024c043000220f46194043807e0144324864d00f6010c008851d0b62058c00d8029067a3b1c34f804880a3010c01f80110a3a16c40b18001005207c4019810b20ae2dea024cb0d02f21594024403f807e010e03d833d00221474021861d005500fe01f8043802214740338516807f006c000807b067a00fc014801100a2018404180430c9e0f2c5e6808f1d8e0c64770408f8a3a38744ac808f0d422902047c8830572159409d82af0371010e03d80110a3a022c37180428107004428e86d50c9a010c0454061911a1cdc324864d1079014604580110a3a126a021d18709fa0f3c3099070807f004428e85c50037006c00080110a3a022c08d8a3d016a032427085ec804f01a42b48fac8037004428e84f5007e006c2d485ad0dda193400080290022147403d85ed09a6136c01383852446271c077810a804f0004077838b0aaa01ec446833d0dc610bc514838b000200a4008851d0d7e05a415c81a10106387427e811b004e25640af949f0006010c72a82650b7a0184028849d0931020e4b183bb0a52148485e403f80f60cf4008851d0c9e00aa00dc0110a3a01da000c07b0022147404185ab0a0a000401f833d003600a47178e6d1d8e0bb45868e63174a2c4a041c07b067a006c770400180f60cf400d8ee10cce004428e85ab1d3a14142f784d50066029c000896c8037006c008851d0b5601de282808a807f16ac008851d00f60cf40ff8c750c92193c331811906c60bb4019c67708aa1494337401b80f60cf4069803f0036193c0ff401b807e1934069801b0106193c019807b111a0e1419e8011005203b428e949f0236025487c92172406459c18a8076806700fc32680d30036020c00880950052004403d833d063e03a40ef89b9222608a4883864f0066023a01fc0d30036020c01480110a3a01ec19e878101b200fc086811321f201dc2a583f907ce084490e86a52405044e0ef89b9222608dc7d6410d8c9203a4076c313161a051453040e9a1f2482c4dc82c3069100fe06980110a3a00fa06cc0110a3a01ec19e8c750409034e06980d90dda004428e807b0d7e1b8c074861501d7022c8c384fd0d7903a606c80110a3a01ec19e802a81b3199c00d80830022147427a80110a3a0364324864f0f0203a40e9888d051103a601480110a3a220c0ce8bf701160f9c034810904d6410a06cc0290022147403d833d063e036407481e306ea45047d782b90f0208dc326888d222903a6008809521f103664bf807713b6078c97b40d38036020c01480110a3a01ec19e894b0b8a001c069844b099a078c4bf40d38a3a219408c80a78e0619dc29184548037385403d833d0052020c00d831f002216cc35f89750a3a058c1df81ff0a3a) (ReplayFast.packedGroup 6 0x1cbc0dd86570eba378c20382530c6a37ca004c6c5005251e40be81cd18c2012c01a86c103fe09940bd80110d7e13cc01d80091bd636e46ef868b182a117c6f981bb0c6a378a004c6ef0de2122c36086bf0d861b140048e191e92391c0ed8407006e05cc12d80748013188c34580091db63d4434a86351e85002631180dd0e361c749bb93d90012305470f86351c2500ee0c08f171baa3824786815301b900a60c080411d6a004476981c11baa00ec0be80db1e2e1afc01e84f302f6188c36086c30cae00a420382650c8202ac067871b0e3a4ddc9bf8739042e07a479086f705ca18d456a8f1110fe00243df86d309d60e6498740418d7e004401e84f302f6188c0be81810d821bbc02080a91bd6373c345930d1be61dd432b80290c6a521c203828f01ab378c8f780091bcd02a60bd86bf002200f427980410c4605f40c086c10dde036c0548ee70d163bbc32b80290c6a101c1478edf0c821c6c9bb941300123b8c1ef8eda815305ec35f8011007a13cc020803b0c464c349bf871b015a0da2020c623002205f46e58eaf1d8a1a543458ebf0c6a3b2a01ec03d0082372c1188eae808308dc43a403d8302375475a822d1da500a60bd86230d821afc32b8407005200440c086c509e600f475a86f7033100f6311868b007a372c7578ecb0d2a18d475f403d8d821b141d14029802205f40c08deb1dce3c5c76280db046202a498640118d821afc328801102fa1b04362863d005207fc01e8deb1b9618dc6f9868b17b22c2442f81df16e900f631e80ad005200440be8041007902b636086bf1c91010631b80bd0d7e1b043628e5f06fa07fc3118431008202b43458ecb1eee08dc01d819901aa3d7c2af887e81ab1b0c362900d14e902b635f86c5161203ac11b853a80833dc47ab8ec5053208dc01d81930e361c849bb879523de03547b183df1c3100f636086c50c7a00a40ff801102fa18dc0ce818d0c461b0435f8657080e00f47af8f511d9600240568192807b1a2c58482371d7e00f475e40298022188c0be81810dde00a431b8df301c237ac6f18ddf007b00243e2802b8e9a1252014c01102fa00a47ab86371ebe1a2c584823703223afa014c63704ca0044311817d0d821afc3628657080e06540ce802b1ea200f400487c1290e4f643918c150326387c0148eca8057004437886c10dde1b143458bd9161203ac11b817f1d723c940148e0d005603fc020419d8d7e1b1403383431e5106560c086ef01c306540ce401182fa06043778f170c7a3c4400880e1033b074c14440e1830205f431e8f111e2e004475a86c10d7e1b140cc80e103373c240bfc6bf02fd00460c086c10d7e1b140ca9129005207fc78680351c1209940084195809644a20c9c237198906360c68ddf008a372a0c8c1810d821bbc36281cb03a641a40ff417d8d7e05f40bfc6c5068505f636086bf02fe376432b843302f9063601e803b1d7906060c88193031a06046e5418d8322063436286bf032a248435f81e31969065636086bf1b5106360c986bf0d8a06341a3817f0d820ccc70a83a2831b05fc0c641938de22c640c541918d8a05fc37886bf0dde06441a1802a83231b0435f86c30d8a149a0c6ce990de21bbc6ec81330055060674681331c5105fe362806682fb3a6409f8f2c82f71afc10f41799b4a19b46d341759b3e0e846d040f18b5a3d8205ecce317d22fac05e80010b12330c2c780f102e905de37489ff016505d665d923317f505b60a1863307160b8400340d581aa09b41664169961219e40338984807f1b7c41b87990dee00fa0b3c2ad0cf900fe01f892a82c72c2c0f08da882bf08548634157a2fa3f620a6c7db0fb105263129284828b16cc3d482ed18b211c44b88316828716ac211408189b2061424281fc80df01bc040413d80de0b42097c06f269904b630f941916860b24535411d823a0ff2092c3c30bf20802089c3b703c603ac190410d83be3e02075c32901d5042e65090dd1921001e332800708f904162ff825481d703ac077c32d06ed03ae62380ef01d613e4000859308c103be37f8bf081db0ed409e40898112312c18640eb880e019c00a833680b3077c02c40e98dca244206cd2c30a02098a062c58f0001029e372800080cb019400040a38872361c05180011931028e0518bcb185210e46c380a71996162c2c88ecd1a95028e5748c290652028c64c40a7814e10e46c340a781b2192464c8d791b0a2ba40538407002a00045e5806703c618340628d2281b3326400086e515d2101c00a806700d236146bf81c71b0619b481640d38afa406a062c58f0dfa35d2053c5590afe15a46c38d4b00263262051cae90872361c0528095042235fa04ac33d014a086a047c537230d01d648b8a7e807f21a401f407389ae051c2cb4071888e028a037c06f0dee2652037c06f0cbe2652037c095133a00042c9801500de01d403980d90dd203149d083e91d5615b2037c095133a00042c98015014e233c077808f0002164c2c4855900de03ac07680e880df01c4037884901a62282077c0c1018903b6038806f0206372424788610fd61d6c6c040eb8b56252a074c07100de215c49680d38fca3602053c095133a00042c78593002a01c403780d31169023e0008593002a163c038806f011e22d405380d390b2407446e40a78002164c00a8265014d023e0008593002a))) (q (ReplayFast.packedGroup 6 0x18fc02e800f0cc616ac02a80350a6213542ad84d50b56054c4868021030900d601a800f0b56017433186dd0df600fc3ef4055806a003c2d5805d0cc6349c19686dd0dee4cbca1c803f19060154490882302190156298805500bd00d6007814300b9003e02e81c903ba1b74051800f08fe00d4495805d0df6001c23f805d065a1b7437b94391e0e01d462384ed017a3c7432585f71cc9014e0038e5e801f003c2d6805d0392425415d861b007e03440368053267e027a007c0a300ba07247ac8d27065a1b7499786f71bee50e45298c47087602140078e651022084406b909b0e1a114c06580c9005e4cdc67c816b060641f41ae90b8801f0174196864b017a14c4007807480bf198c2d583c706aa135404d85eb016a1b1c083405d86ca418a02bc04102b501560fd805c8097001c6ce4005800202f437986eb110e012c1c4838d0b3200141558fec808b0ec405e404180821bac022828928e609941be845109c6015414a93eb035e0e2c9f08709011a04ba022c04100be0b540208007013209e49d0817d099a191402281710896047c22a40458c8a1c0c0e180a30dd226cc3dc859d0e1a4d640ae949108a61c142468673070219ac728838f00ae1764022829f02b231da02fc6ed0dd61ba476c8485030d010602085db01d61e241c682d504fe09dca30806700a64e8427180af002a02c4a4881c50e0a101c1c787e91ca101061be8091029e01b402086ed2879010621b870500ae09942288297271a01048b5870d22da19cc24684af00be04f43458e5080831bb470840078b5a018c1658c59000e09fc1d44007800e16b403180150596029c0208000814f16b403182cb1c2a072462c816d06ee176c048c3850751001e0318e150b5a0b2c07c80910c96072422c80068123018c2d682cb031609fc048406383260e2c0a381ad0b5a029c07c838d05d20c7c288888701ba0ccc03185e31dfa0ad40618b0a81bb064c04885ad01ba3162031c147014e0c2c07c85ad03260e2c19280630a2236a464787b11a823d6ca1c4147828e029a048c38b0c8a068c54d845101221c240b3822f281e24320c9c0a70a2205a40a3817d8dd245b4549806c82d316b4068828318b103e62c98000814f005432b806718b2029c2d6838d0bb60a0c06840ed8b160002074c66701b316ac06840a18dd2199c461409d83de43d2034c6310c76033a00ec0690179001600280e901d60664203801511ed0016372819d0bd616ac37686f3121a1b842c4858f080e1c440d0819f002a0dcc0b4801d0c5e00141fe802f067223dc07680eb203e499420b926a800b101c00a8373019602e4064812b01b2313c0be907911ee03b40508004803b0dcc203871108061a8c0c984010172032407c801d013a05f447b80ed000b03ac0024169880e1b942c4864908061a8c0648168835749ec93a859d236906860ce890d0b1e1b947f3819f80ce28a4733419d854a1b9409140ed962a03b4537419b856610d405e419980ce03a20b4c17d0245020611581688013002404040d98012036208ec009023904960048124832f0024126411180120442098c009026106560048280822f002408b40178012005a0c9c009088906460048638831b00242a141818012371a0bfc009107105f600488da82f700243164173801248ba0adc0092119054e00484d8828b00247d940e18012056a06ec0090ffd036e00481d081ab002496c40d180121bd2067c0090d7901ae03585910002033c4af899e819f01ac2c885af13da23a42e240ad8002267a055ceb71b6902a61a1874080fb404c8e8812722ed01ae37c8d9c807f00244ad400f801e01ac2988b550c7e00242d481dd0c3618744ad8bb90fa62adc01f400f96aa003c03e8579094501f65aa800f00d614c405e81c90b66198c36e86f71242367478390a5043a1a4c98392d116d615cc64186b5092e1b7c0a28836801f2d540e4800f00d614c405e80758dba1a1419a406b8a623baa025c009032e1362020c06701a100f62bd80bc807700244ec4039897a02f201bc3b5017900d6332882b1dd60c6a014c0791621004620a80bc801300440be81810d821afc0bd8623001200a401a8dd51de63b4c06d897326fe1c6c724818100d600e471940358d7e00a4004817b0c4600440be81810d821bbc362804103fe099483481bf006a036c01d8ee7052a4c249f6937f0f261c6c166837d1c9200da01dc18101b61b1437786c103fe41a40df82650d7e13cc31180ad00760df401e806b007238b403e86950c6a390201ec71b0e424dfc3ca9309059a0a4c767403b815a1afc36286ef03021b040ff9069037e188c19780370e364dfc984834701ad00de0358039192d00d636280090dde0604360804103fe41a40df828b0d7e00a4279817b0c4600440be8deb1b9e1a2c9848df30eea195c31a9487080e0352014c01101d600a401a817f1bb100d61188e2d02663a42014c18101d6066a004c17d03021b0435f86c5005207fc0e6947904ca318401a804b00123c5c6ea8e091e1a38cc60a845f082e06ec05e8f11027610b478d4009801200a40e68c61009600d436086c503fe0994a3c817b002205f435f803704623b9c7018edb1c5a305422f84170cae1cbc0dd875d1dbe04ec1298635085a3dda01bc17d0d8a00a4a3c81cd18c2012c01a86c103fe09940bd86bf1bd636e46ef8c1508be) (q (ReplayFast.packedGroup 6 0x23499a82c300c601161379438801b0034490402b808a00ac6ce8f0700ea397c006892112f604f400480b9095650e2022c0451cbd00ae00689210142018c01589371b3a03a405180c102aa26ca015c0571cbd00366ce800d016a397c004802b00ea0bb409e9439008f17d40d08cb4805703bc046802b266a012c49b8e5f001232d40ef91b100b100ae006808d016a397c004804b05ee011c074807502263c1c49b8643027a03ac02e80a309da00ac2d3400d85ce012c17b8e5f0cc203bc78382fb1b3a1e7c3c7807f266a011c062807502260034325813c818b112c074407f80960bdc33080ef011a367465a82e705f61e741c18f071ed2015449b805900ea1b1c00e81748097397c0258e5f011a36743219335001216b407581df05860c043ce838304ea01fc0c540c390ce0d3205fc015119a192c06e8956817313b40514053802600043729171024501460298050813f061c47b407d999e3f8c0e48fde80b7016c1f681c300ef4a148db859d24fd01b65e18d6080a7014c81081c324e5014e0e581bf204501160238d9c804305443af400f801e02cc72f81671242003c029807d1cbe02cc00981670de6028c3318077287201b400480750042224404f400f801e0232015c64b0089003e72f802b0dd2003c99a80b901d6190a05cc05d126e3674a1c864311161e743b584cb1ce20094176813c801f00ac00980090dfa003a038c2eb0f8602e412e816a805700ac49082eb00e21ba472f81891bca1f0c05c8125003205aa015c9210dd2397c6ce89370ca200241768025005502e601682f1039e0734510816a80bf0c0417f80eb05ca017a058c6eb0b01014693b9027038a4a02024c12f2669004e02880490b521614009899e81531514299819a813f32d407581df06023c1c8a5879680fb1ba40a98d9c80e33fac05840539b3a01c4029407782ca23ba039c0730bd1014e02985ad0dd219a406840738b06173a038c053004501b699a805380a6367202dc1d92511011e02d8651008e028a02dc651001201b402d80b90caa134c05f83c9000e07dc0a18f53023e123413285d101ba071c89f8fb100e21874898407188be3054a1f87cc80db0434a1c85f7017e194432a83c9028616dc2e080a3018603742d0807480b70434a1c85f70caa134c328814301ba071c02d85fb0146114c25b83e307ea11ec31388131032212c03a405b89a619943108b3f077a114c25b4047828600240e3943901ba1c3489c843b00e900ae0388002804b4cd40428074801b06ec022850c8013002400680f900ee3c1a004c00d01f200240808936801b01dc00a8a29001316b462c8887000e061400685eb01ce05f401286eb282a4d64999806d0032027c7f684d50556005400488fe804b00342d68c5909ae07a4372800d004a01dc0394025800e16b40c2817d18b2135c2c38589002a00862d6834307124dbc0f4400d98b2003401080b901ca0e2c01285890d21009662c802101ca0e341c580b9267e0d0c0b38690804316b40c2802518f616b40c2800d18b20094054867f02460084003834310da111c011809e804316b40c2800d18b2009405480db0b0e19fc09191c70bc60e1440492db000e008402d8887137a069c2e880cd0b460ad41a180fb018a0c24023809f08ae156c0bf86db0c4601f42168dc503a200ac3ee40c58d5e1ae406240db800e16b4010834503d10086a0a8021053a4e841f48659287102a662c85ad01f2005403380a90bb607a2054c6e50019009600683890dca001c1c582dd0b5a06140d39421004a054c15682a918b200341c4867f110e1f1c1a280db0d5e06140d3838b057a052c03f80a906120774a1c805d266a018c1a88dbb04e9036e0c281a70716508407d802501fa02a406286b90612185c06d8194818b1e4406e807da87201f4031824726690036062838b18b249542d68185034e160c0128153103a0064073800d0002221c3e39330818b316492a80e70b5a160c0c281a7000e221c2d180c509aa37ec00c9330818b0034000834480ef03140cc81e700ee03fa0f4c38d01a2039438a41e790ee16a40c281e59c3a048a0ccc0c5068a39142c6819903ca01de43b85a9002a163403b41e5818a03fe49080ff126d0766947859d2371075e226806083a71e1c2ff84e48293052494b41d1880e131205ec41f0179072e20480bc8393103c05e41c5881a02f20e1c4110179070620980bc837f105c05e41bd883202f20ddc575017906e626080bc836f102c05e41b5883602f20d9c569017906be1f380bc825304a40db41ad818a16920d1c0eb208106860758442833f03ac1d2419d81d614fa0b3cfeb02cd066600390a8832703ac12140138a3a004a0c3c0eb0bb505f60d283cc812f025c1eb417980ce3b920bac3310bad05c6075846682db03ac22741678a0e07d20b1c0eb0e150576075840482b308b47de414fa3b61b948fa4147897602f2089ccb500ea24840898f06801f003c694413d801e36a2055c00f015504be00781628037003c00d411f801e0d02086c00f1b61041e007867081bb003c40a40c3801e477205ac00f25c902c600788ca815f003c4cc40a7801e301204dc00f175902660078d088123003c50d408d801e36da03ac00f1a19018e0078c8480bf003c54a4023801e008c8528da880bb003c6244055801e35b201fc17902e900d615f8bee801f) (ReplayFast.packedGroup 6 0x2e01a800b01d6231a005c00d002a002c015864d160100ae0068055001600ac38f83730a0e029404a8ce71ac230fc0878159025100ae00680150c9a0034036868d01ae015400a800b006a00ac2c5922300d63f9c3898cab0fde099413f8431086610b4475803b187e0164051403ba316049c815402b801a01b402a800104f5005603680150d1a4bca00ac03b00c6011480f801500da035c0159265009605c4597812b24d603dc02f404b8bb600d4584804b09ba11d42398eb08097011480f801524d606d40e1926d24ce03cc212812b168900ee0318045203e00ec93581b5038649b493385410fe100ee02280630056499401a84dd08ea11cc2ed8eb0805700ac0318045203e005403681c5037e499c9358b2f0c7a496432388f68057018c022901f002a002c036803529a6035c0159265037e49ac597817106fd00ae0228063203e012c933802b002601b4a698015102e00ea025c06d29a6035c0318045203e00540058035038649ac597817115da0054380402b87a2424402e92648017002c031801500da188ca6980d7008a00ac9388653009605740c781708057188c01584b30d0500ae022901f0c46499c0e184a924d5002e0068903001a188c036804500e201cc000800b0d0617fc25a84b308d9002e00680730002011401a800b020a49b48eb813f203d002e006862300e201cc037800b000201b4022802b1c3a08548d9926924de1674051402b80e201cc0378623008a00ac936917f0a4649ba015c00d00da534c06b800b000200d41bc81a5014600ac949928b23c604fc1ea402b80560132037c00d000201b431194d301ae011401a91af042a0414037407380e201b431194d3006a15640398ce7085a08e42e2800d00da188ca6980d7099e18948c18127029d01ce038806d0c4601140398683019212d4259811b23d649ba039c06d0c4601d2038c07300e101d63418fe710d901ce31181c680e3339c036862329a6035c022803500e601d403b9271231a0a44038407781ae1894216918300e308e4093807080eb0034036862329a6035c0228035000204146ab91af08561dc2039c073085a0502039c06d0c46534c06b80350292355c039843300e217649408625252101ce06b88b90baa01c68ed862523c901be06b88b90292148c290918280db003402a82ab195601ae02a8fe706e5018e00a801706e5017e0e1926680bb06fc9354059801a141c052802b805608440364055973201161b08389008901368418c3480931924006404797e20b246234045933e00d67f3800d006a011c3268811008a012447b8b2d01d6035c10882a717e100d600680450092011c47e8017027223dc04f80eb03660074814858f14de00d458a80370112408201ac00d008a012400b88f7003a03ac02381f70c920b6c4e08811165a405410c82c3006901160248044809718145804049801a03e400a4045801a23f4022922306e6005c2c98140808b003447e8045060d011e00680470b261cf2023c00d0e3e005404f80490daa1924373858f008e29bc47b8b1501d6007401b8fef204207841eb8c4b1381012600680150e3e23f402388f709ce03ac00e90230d4a100c095822a808f003400a871f06e623f4182804585de04642ab403b82ba23da015cadd0b722bca012c0eb203e483411b925880470fb40e28076802f003424982eb002a1d7c6f2800d0dd20bac0a080790dc6005c0098feb032e008c3798025033600ac27f905902ee00340a080790dd20bac3718013032e008c012819b0056005c7f584ff20b201c2015c0170322455a012c00d0de61ba4175814100f21b8c00b8015004a00ac2d581d3176e1eec0268727022100ae37484dd214203546fe87270aa1009600680f1028a1372011c00d02821ba417580790dc6005c00a80831fd6034430d81ed0ca626440c0905900460094853803b058a1db447b40258dd20bac0c080708047003437482eb028201e437180d10c36194c4c880cf0026065c05485e711c9006e2d480ad0019003e2f790a100e5003672f80a30046367400d8007001a50e40078921001202bc49b8cb500c603ac0cf806f027a1a9c03a4023801a367400d9439001e24842d480090dd20b2c023813c80374cd400d802500460122012c00d0056003c0129439124201140ee88b3074501166ce80ef00120c043cb87a700c60b9c06180e2804b011403a401b8036003c490401b804a36740048cb503be017c3ce8779011a077c006806b0586006a012c045001e026c0488099014e32d401284ca808b115c0228049801a36740078013035a03bc1a185db07120e345bd859928422acc8334045801e248465a8937010a3674004800f03be017c3ce838304ea0af43a4402b8caa00343288dd71b39006e00e8192801f36740068015118a0b4c0068285126e00540358075001215bc99a8085000500366ce800d1e0e003c02a856109d6041c00d8049196a023401593350586397c0048edd0fce1f841c187170fda468429784b90b6e24342f580a3126e16ac012892704e2052c0aa82451bde018a007c00d00ba32d472f808d1b3a003c0868651017e01d4a1c88990145003e72f808d001a00ac99a8cb5001e018c16180150c96011409e4049801a397c00a80490c960372024c02b009204f47838e5f0096003c02a80ab101a36743c780091db9012e015813d196a)))) (q (q (ReplayFast.packedGroup 6 0x2b486c403381d60132018c0d702ba00cc058401181ae05c407b80b0801f033406a4001801e0004004800b00ce013444680d7008e0092007c09b0016019c0088f2f00020104039808d111a033c03c80ab0ca6100c31988b917aa003c0a64011800200c403986a90022005406d80d101b1004604d80450016019c0084031813600f2000c0450002009603286ff1b5d0006012804d0016019c00081c701ed0096012805d009a002c033800101ae03e4065842b045608cc00a83c50492028407e85dd02ad009600080f9019602dc0058067009a194c119822b01e2187400a80f301da1392000c0f9056a032c000800b00ce496492e822303aa00c4113809b06ae09249148ddd017d000607c82b50196088c0188d4903aa2044113804d01ba00041ab81f3013603ec02e9229102203e415a82b7009a002c0b1816d004a068c01f80bf00fe147c77d40fb8196002c033804d0ca601042fe863302c603c4512801481f3534c02682330016019c06b821101f203ec80a40fd9b361bfc03040fb8276443a07cc001009903de06b824f047218944c4402b8056137400a4045811a01ca008c01101ee07c40229282802303e400881b5204103e693c81bf205103de0e481c3205103ce0799023037a49ca079c1b703824082078c011036a07248108827204503b604d843c80ff2ef403f407d81da301a006c07d036a070c0064081a9a601dc04040ef815e00dc059404784220a9c03740018002011a04fc001013d00360a7800c80fb01f4006402180020082076c00118c903a6000813481cf0004a1440e58002057a069c0d30019038e000810a81bb000409640db8002180206ac001122903460008286819f000409540cd800251ea062c0010581030e0008dc2818300042ef40bf800204e205ec0010ebd02d600089fc8167000458a40b180022cb2057c00114dd02b600089a68157000491240a98002489a053c00105b10296717800c814323f4006409b9d4a003204cc58b001902562c4800c81271b8400640918dae0032046c6d5001902260008c8c810b0004502408380020dca03fc001173d01ee0008c9c80f3000416d407780020cfa03ac6e5001901ce373800c80e300045a1406f80022fc2036c001194d01ae0008ca080cb000465140618002326a02fc58f00190176327800c80b3187448340578376000a02ac001010500560058067204e477c099911c801f003400080550ca6004c014858f0b520cfc00a86ad25d6003a02ac001133e000400686d5002600a419f801480a700342ac86e5029e333c0e291d8809b000447b404b837640ca022c1b5204500f60d9803d1aad0106000899e80770004498401591920032004c64d0019001e006801d1f421b947d64005801a000436b86b300c2075c8b6854c80072df4000c00d00021b9401d8003008a04240bc4003808a019c001851d22e242ca001c0150006346c0068003002a00042c48d2a80070014081800d0012193c0068005001203b407c804b008a019c000804d04ca10cc2168431223a3e8488d911918d2000c00390ef03c62b6c37e8d5a800f01140338007008220a49e780d70462443a026c00d001203b4025804500ce00140ff823f21dd0026006804b008a019c00a8001009a16540048052809b00340258045002a00042c48863008a019c029404b801a00040268adc8083003402580410c9a001c00280010ab2011400a89b715ae2a5c01b82e500ce3b22025c00d0082192457e4041801a00ec075864d00a500ee02280150012218a01ad211241e07147f7402380ce008a003c38d00aa010400382e118b21374003838d00aa0b8462c8035008a019a01ac00d00aa001c020801500021654186803a800f010402a8389002a001c98093390245001e01a80070082015400680150002165426e804500ce00ee0288541024500d60068041002a015401d838d15660e249aa8001006a31642ca4035801a00541eb804500ce014400280010b1214e401a81db003a012c4388a6080770e241c6805500824d5400a803b260231640598cbc807702c41c6838926aa00ec45e862080770034000838d284201540208ab3008a1ae42fd811d00750106020805707120e3415582dd01ca060a020c00d0c9e000437080410c9a03b41c481230352045a02bc00d01da079202ac05707120e34155809305b9012e1eb920f1fde00740ed403583fe483c8ec92770ad649ea002c00d008a019400680010dca00340228015009600042ca800900ce00d488c800500a700747d04005800a011400a8a72806b00340228015009600042ca800900ce00141eb8fa10c92007453d83d114ee06bc88d4005801a012c00a800100a601542ca86e5001a011401a80051d39014e0298055801a01140324053801a01540298649008a2f4a02ac0530096011400a8055175e2ec45d98663035e3b8400485ab06c629d400e8fa680ab0114540804500962f1400e8bd5001a012c00a80010b2a16ac004804500a606bc02a893d13ae198c1b18fa680ab00340d786cf000215643f387e10ede1fb405e89a10a59014e006804500ca00540228053006e2eea029c00d009600540008595001201142ac8bd7124a20343c7850d177501362c488c680970034022807b00010116006833d001500ee03380508047008c0d5403580ce176a015c1b900722b0200ac0530019) (q (ReplayFast.packedGroup 5 0x134004803b006a005c00cc19d1b5d005e0008007009a00246d082c9203602ac01f9052802b1bfc016400780ba000601c8017004601340058019007a06ec00e80010092001c05882c900560054446852a800300043294007809200e400c80170162008c026801d007a06ec00581c701ce19b482940018072002c00b8019007a06ec026801d005201240138001008e010c00381010169006601c80630016013400c801a8047006c01c8063002e01340168022808f002c81e4001800203ba022c00101c5010e0008096807b0004057403780020892008c0011a7d000e0268001007a000c0088037001200d40324011800200f401d81e30c1e203c3d08010807b00d403d8009007301340008003037600ec0818006806b00e401a8012807300e4000805d00ad00e6026800b00ba00ec00e8fad0206006a008c0110206000a00ac1bb002900d600d803b020600ec0268f47007615740264015803a005405590528067117422090db02763f6a018cc0f018900be33680e6805b2524036402b803a005200dc0010005004e47a806a800300ac00084c7003610bc28d4001802600a4000402b808216a402f85ee804700740dd800b2065006600e804a800f00cc00340158066034a008c03306010036019831c800301dc000400b80ea00060918001001600440098091012a02642a0853d0a6e207c00c809f00ce008c00a805100b205bc98a8115018e033407080a3001a08ac02d80ad02c2060a011c0010022002c033809f0032048c29b8541013202540488013176e021c26e80c3022a03840b78865007208ac01a80ad1c2a03a200cc0110246000404c809500462edc08a80f5013e063429b83ef0186021c01688a30016019c26e80130c2a08ac01e8e150031008e09180010022150404c80950122002c00a80670bb60144024861d0c2605cc0c680d701ea00ac08a83d3078202ec06380c91ee61a0c018804c8023048c000808f2446046c08c80c7019200b401780f51a92004403482208033002c3298c75008500460008123011e046c06380c9023203d401792231a92011400c802d1c3a002c0728023030a2f842d88595001210b403380cd00220132022c17b0d05008e0918119005e488c08d80c91a9200041528e1d001601141fe8047176e4284098805f01460bb40b78022808f048c08c802f0236032402283fd00020a9470e800b00ce3bdc02d80a2808b031c000800b098e01740048433019a2194040402183520084041404380920004091809302e608ac026403980a60002015c039008600ac0dc873319f9010e5848d050422300a01cc1470072010c5844031810600c201ec00b0cf2) (ReplayFast.packedGroup 4 0x1e943c788030019004600f813b0036010402685f302a602e43b386ff011201bc33380df00e10016012804d0be6000c00f800500da0044623832702762e040ad800f8146216c685400580da000c00f8025009a004462386d1064e0844053815b1b66342c7c784871bda1a6c09087a50019000e00380010012001401d80350006001c02680191b45001600285d10081001600a8559000a007440f80210f7603040108032800b000400b80150ab2002400286c7003a207c010800f0f76031c06485c30d0617b42f48c5b085e10ac2d680a3004e3f6c80b8fcf205e40d40279030803b007400a400f800e00542ac881f004204543dd8037006600f4059807d076e3f7409b8fa4800b000400780150ab2002436380050146008c0148033004f00f405a84ed0202009a014c2eb00620c22013c007016202cc420807c804705a403c401d8ab2022a00bc017010600542ac801b0ac202fc0194017802a1564659808a802b002c0268001002e000400380150006002402a89c728a240cc82980b1005e01b200bc015001201948038015042201ba00ac0010012013400a9033002e271c803801d0422311a00ec001001236bc00bc01520660134164800f20350056000804d0012005400b82eb00aa02f48038fc7062a311c164901b01560a6c82940178002))) (q (ReplayFast.packedGroup 2 0x2e02001c005004a000c00f86ff000200d400d804d0be601bc04280df020201c404e8223001a15c403080a50146216c044400d806a013403780df00e20844042800b003639cc0448c4b01524732002c007004a0134001801f000a004437f801b00de1b4410880df00e2056c04480450f921cec6f68121101a) (q (ReplayFast.packedGroup 1 0x4a001c00300da000c0128035000a003404e8223188e01342f9821114a6000400d81010362002c2b88d9b014a003a005c00b239900360268c47064e) (ReplayFast.packedGroup 0 0x40048003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38985 : (runProg 6 (evenMask 217) (s38985,get4 s38985 0) p38985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h63 h64 h68 h74 h76 h80 h84 h91 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38985 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R Z6810 u68 68),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4983 u109 109),Z7494,(R Z913 u84 84)⟩,⟨Z1815,(R Z5459 u91 91),Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z262,(R Z4149 u84 84),Z6924,Z262⟩,⟨Z1115,(R (R (R Z5087 u63 63) u84 84) u127 127),Z7749,Z1115⟩,⟨Z1971,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1971,Z1971⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6264,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4391 u109 109),(R Z7097 u74 74),(R u12 Z453 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2131 u109 109),(R Z5739 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6476,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4704,Z7249,(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1615 64),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2269,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2269,Z2269⟩,⟨Z3524,(R Z6715 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R Z6840 u68 68),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5016,Z7561,(R Z966 u84 84)⟩,⟨(R Z1844 u52 52),(R (R (R Z5480 u63 63) u91 91) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2611,Z6100,Z2611,Z2611⟩⟩,⟨⟨Z297,Z4219,Z6988,Z297⟩,⟨(R u7 Z1146 7),(R (R (R Z5114 u63 63) u84 84) u127 127),Z7787,(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R Z6322 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4486,(R Z7136 u74 74),(R u12 Z548 12)⟩,⟨Z1396,(R Z5208 u91 91),Z1396,Z1396⟩,⟨Z2194,(R Z5766 u109 109),Z2194,Z2194⟩,⟨Z3357,Z6530,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),Z7287,(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5353,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5854 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R (R Z6738 u68 68) u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z6864 u68 68),(R u1 Z42 1)⟩,⟨(R Z995 u52 52),(R (R Z5041 u63 63) u127 127),Z7605,(R Z995 u52 52)⟩,⟨Z1893,(R (R (R Z5503 u91 91) u117 117) u120 120),Z1893,Z1893⟩,⟨Z2656,(R Z6142 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z327 71),(R Z4284 u109 109),(R (R Z7053 u74 74) u80 80),(R u71 Z327 71)⟩,⟨Z1194,(R Z5141 u84 84),Z1194,Z1194⟩,⟨Z2047,Z5678,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6376,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z565 12),Z4562,(R Z7167 u74 74),(R u12 Z565 12)⟩,⟨(R (R Z1442 u84 84) u91 91),Z5241,(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2224,(R (R Z5788 u63 63) u127 127),Z2224,Z2224⟩,⟨Z3427,Z6600,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R Z7401 u80 80),(R u1 Z814 1)⟩,⟨Z1744,Z5385,Z1744,Z1744⟩,⟨Z2432,(R Z5962 u68 68),Z2432,Z2432⟩,⟨Z3644,(R Z6756 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4091 u109 109),(R Z6890 u74 74),(R u12 Z155 12)⟩,⟨(R Z1074 u117 117),(R Z5066 u84 84),Z7701,(R Z1074 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5538 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6200,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4334 u91 91),(R (R Z7077 u74 74) u80 80),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5166 u84 84) u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5705 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u116 Z3105 116),Z6424,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z625,(R (R Z4619 u63 63) u127 127),Z7203,Z625⟩,⟨Z1553,(R Z5282 u120 120),Z1553,Z1553⟩,⟨(R u12 Z2246 12),(R (R Z5810 u63 63) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3488,Z6652,Z3488,Z3488⟩⟩,⟨⟨Z877,(R (R Z4951 u63 63) u127 127),(R Z7449 u80 80),Z877⟩,⟨Z1764,(R Z5424 u91 91),Z1764,Z1764⟩,⟨Z2482,(R Z6000 u68 68),Z2482,Z2482⟩,⟨Z3707,(R (R Z6787 u68 68) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z6817 u68 68),(R u1 Z13 1)⟩,⟨Z919,Z4992,Z7515,Z919⟩,⟨Z1819,(R Z5464 u91 91),Z1819,Z1819⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6058,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,(R Z4154 u84 84),Z6928,Z269⟩,⟨(R Z1124 u94 94),(R (R (R Z5094 u84 84) u91 91) u109 109),Z7754,(R Z1124 u94 94)⟩,⟨Z1975,Z5589,Z1975,Z1975⟩,⟨(R u64 Z2887 64),Z6284,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z493,(R Z4408 u117 117),(R Z7104 u74 74),Z493⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R (R Z5191 u63 63) u84 84) u120 120) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5750 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,Z6494,Z3320,Z3320⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4716 u117 117),Z7253,(R (R Z703 u74 74) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5317 u91 91),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2274,Z5838,Z2274,Z2274⟩,⟨Z3531,(R Z6719 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z6844 u68 68),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5020 u63 63) u127 127),Z7578,Z971⟩,⟨Z1849,(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),Z1849,Z1849⟩,⟨(R Z2635 u52 52),(R Z6114 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4251 u63 63) u127 127),(R (R Z7038 u74 74) u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5122 u84 84),Z7799,(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),(R Z6336 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z552 12),Z4515,(R Z7145 u74 74),(R u12 Z552 12)⟩,⟨(R u12 Z1402 12),(R Z5216 u91 91),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨Z3375,Z6550,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4911 u84 84),(R Z7299 u80 80),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z5362 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R (R Z6742 u68 68) u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R Z6870 u68 68),(R u65 Z68 65)⟩,⟨Z1034,(R Z5048 u120 120),Z7614,Z1034⟩,⟨Z1898,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1898,Z1898⟩,⟨(R u116 Z2694 116),(R Z6152 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4303 u120 120),(R Z7060 u74 74),(R u71 Z331 71)⟩,⟨Z1200,(R (R Z5149 u84 84) u109 109),Z1200,Z1200⟩,⟨Z2054,(R Z5685 u109 109),Z2054,Z2054⟩,⟨(R u57 Z3020 57),Z6392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z572 12),Z4582,Z7179,(R u12 Z572 12)⟩,⟨Z1447,(R (R Z5257 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2233,(R Z5794 u109 109),Z2233,Z2233⟩,⟨Z3439,Z6610,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z827 1),Z4932,(R Z7413 u80 80),(R u1 Z827 1)⟩,⟨Z1752,(R Z5395 u109 109),Z1752,Z1752⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5972 u68 68) u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3653,(R Z6761 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4100,(R Z6894 u74 74),(R u12 Z161 12)⟩,⟨Z1079,(R Z5071 u84 84),Z7735,Z1079⟩,⟨Z1952,(R (R Z5550 u63 63) u127 127),Z1952,Z1952⟩,⟨(R (R Z2821 u117 117) u120 120),Z6212,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4344 u91 91),(R Z7082 u74 74),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6432,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z646,(R (R Z4635 u109 109) u117 117),Z7216,Z646⟩,⟨(R Z1577 u63 63),(R (R Z5288 u109 109) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2251 12),(R Z5814 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3495,Z6660,Z3495,Z3495⟩⟩,⟨⟨Z885,(R Z4959 u91 91),(R Z7458 u80 80),Z885⟩,⟨Z1779,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1779,Z1779⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6008 u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3713,(R Z6793 u68 68),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z6824 u68 68),(R u1 Z17 1)⟩,⟨Z926,(R Z4999 u120 120),Z7524,Z926⟩,⟨Z1825,(R (R Z5470 u91 91) u120 120),Z1825,Z1825⟩,⟨(R u116 Z2587 116),Z6072,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z287,(R Z4170 u84 84),(R Z6938 u80 80),Z287⟩,⟨Z1129,(R (R (R Z5098 u84 84) u91 91) u117 117),Z7762,Z1129⟩,⟨(R u7 Z1984 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6298 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4450,(R Z7123 u74 74),Z519⟩,⟨Z1349,Z5195,Z1349,Z1349⟩,⟨Z2173,Z5755,Z2173,Z2173⟩,⟨Z3325,Z6506,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R Z4724 u120 120),Z7262,(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5324 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2282,(R (R Z5846 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3546,(R Z6727 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R Z6849 u68 68),(R u65 Z33 65)⟩,⟨Z976,(R Z5026 u120 120),Z7589,Z976⟩,⟨(R u116 Z1858 116),(R (R Z5491 u91 91) u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2643 116),(R Z6124 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4266,(R Z7042 u74 74),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5128 u84 84),Z7820,(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5663,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4539 u117 117),(R Z7151 u74 74),(R u12 Z556 12)⟩,⟨(R u12 Z1408 12),Z5223,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2213,(R (R Z5778 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3382,Z6560,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z770 12),(R Z4916 u84 84),Z7325,(R u12 Z770 12)⟩,⟨Z1723,Z5376,Z1723,Z1723⟩,⟨(R u126 Z2393 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R (R Z6747 u68 68) u74 74),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R Z6878 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5054 u120 120),Z7629,Z1046⟩,⟨(R (R Z1921 u109 109) u117 117),Z5514,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6168 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4315 u91 91),(R (R Z7068 u74 74) u80 80),(R u7 Z335 7)⟩,⟨Z1206,(R (R Z5153 u84 84) u117 117),Z1206,Z1206⟩,⟨Z2058,Z5691,Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z605,(R Z4591 u109 109),(R Z7192 u80 80),Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5269 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2238,(R Z5798 u117 117),Z2238,Z2238⟩,⟨Z3446,Z6626,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R Z4937 u91 91),(R Z7433 u80 80),(R u65 Z847 65)⟩,⟨Z1756,Z5406,Z1756,Z1756⟩,⟨Z2454,(R Z5980 u68 68),Z2454,Z2454⟩,⟨Z3670,(R Z6775 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4126 u84 84),(R Z6898 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5076 u84 84),Z7740,(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,(R (R Z5562 u109 109) u117 117),Z1957,Z1957⟩,⟨Z2829,Z6232,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),(R Z4364 u91 91),(R Z7086 u74 74),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z6448,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z651 u109 109),Z4654,Z7223,(R Z651 u109 109)⟩,⟨(R Z1600 u91 91),(R Z5295 u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u12 Z2255 12),(R Z5818 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3503,Z6686,Z3503,Z3503⟩⟩,⟨⟨Z897,(R (R (R Z4965 u63 63) u91 91) u127 127),(R Z7465 u80 80),Z897⟩,⟨Z1791,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1791,Z1791⟩,⟨Z2507,(R Z6020 u68 68),Z2507,Z2507⟩,⟨Z3722,(R Z6798 u68 68),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z6832 u68 68),(R u65 Z21 65)⟩,⟨Z941,(R Z5009 u120 120),Z7538,Z941⟩,⟨Z1833,(R Z5475 u91 91),Z1833,Z1833⟩,⟨(R u116 Z2598 116),Z6082,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z293,(R Z4184 u84 84),Z6955,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5107 u84 84) u109 109),Z7769,(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6310 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4475,(R Z7129 u74 74),(R (R Z543 u76 76) u91 91)⟩,⟨Z1363,Z5201,Z1363,Z1363⟩,⟨(R Z2187 u74 74),Z5759,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3337,Z6516,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4729 u63 63) u127 127),Z7273,(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),Z5340,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2293 u76 76),(R Z5850 u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3564,(R (R Z6734 u68 68) u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z6856 u68 68),(R u1 Z37 1)⟩,⟨Z984,(R (R (R Z5035 u63 63) u109 109) u127 127),Z7596,Z984⟩,⟨Z1876,(R (R Z5496 u91 91) u120 120),Z1876,Z1876⟩,⟨(R u116 Z2647 116),(R Z6132 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4278,(R Z7046 u74 74),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5135 u84 84) u120 120),Z7831,(R u71 Z1175 71)⟩,⟨Z2030,Z5670,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6362,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z560 12),Z4554,(R Z7162 u74 74),(R u12 Z560 12)⟩,⟨(R u12 Z1413 12),(R (R Z5234 u63 63) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2220,(R Z5784 u117 117),Z2220,Z2220⟩,⟨Z3388,Z6580,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z775 12),Z4921,Z7357,(R u12 Z775 12)⟩,⟨Z1734,Z5380,Z1734,Z1734⟩,⟨Z2402,(R Z5954 u68 68),Z2402,Z2402⟩,⟨Z3632,(R Z6751 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R (R Z6886 u74 74) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5059 u84 84),Z7688,Z1054⟩,⟨Z1925,(R Z5524 u109 109),Z1925,Z1925⟩,⟨Z2735,Z6184,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4323 u91 91),(R (R Z7072 u74 74) u80 80),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R (R Z5157 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,(R (R Z5701 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z6416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,Z4602,(R Z7197 u80 80),Z618⟩,⟨(R Z1496 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2242,(R Z5803 u117 117),Z2242,Z2242⟩,⟨Z3456,Z6636,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),Z4947,(R Z7445 u80 80),(R u65 Z854 65)⟩,⟨Z1760,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1760,Z1760⟩,⟨Z2463,(R Z5990 u68 68),Z2463,Z2463⟩,⟨Z3690,(R (R Z6783 u68 68) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),Z6906,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5081 u84 84),Z7744,Z1105⟩,⟨Z1965,(R (R Z5576 u63 63) u127 127),Z1965,Z1965⟩,⟨(R Z2850 u63 63),Z6248,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4383,(R Z7091 u74 74),(R u65 Z430 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5180 u84 84) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6460,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z657,Z4686,Z7238,Z657⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5302 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2259,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2259,Z2259⟩,⟨Z3512,Z6700,Z3512,Z3512⟩⟩,⟨⟨Z909,(R Z4975 u117 117),(R Z7483 u80 80),Z909⟩,⟨Z1805,(R Z5452 u91 91),Z1805,Z1805⟩,⟨(R u121 Z2535 121),(R Z6032 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z6802 u68 68),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z6811 u68 68),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R Z4987 u117 117),Z7497,(R Z914 u84 84)⟩,⟨Z1816,(R (R Z5461 u91 91) u120 120),Z1816,Z1816⟩,⟨(R Z2556 u117 117),Z6050,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z265,(R Z4150 u84 84),Z6925,Z265⟩,⟨Z1118,(R (R Z5088 u84 84) u91 91),Z7750,Z1118⟩,⟨Z1972,(R (R (R Z5585 u63 63) u120 120) u127 127),Z1972,Z1972⟩,⟨(R (R Z2876 u120 120) u127 127),Z6268,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4392 u109 109),(R Z7098 u74 74),(R u12 Z456 12)⟩,⟨Z1316,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1316,Z1316⟩,⟨Z2136,(R Z5740 u120 120),Z2136,Z2136⟩,⟨Z3317,Z6480,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z4707 u63 63) u127 127),Z7250,(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u64 Z1616 64),(R (R Z5312 u63 63) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2270,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2270,Z2270⟩,⟨Z3525,(R (R Z6716 u68 68) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z6841 u68 68),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5017 u117 117),Z7568,(R (R Z967 u84 84) u91 91)⟩,⟨Z1845,(R (R Z5481 u91 91) u109 109),Z1845,Z1845⟩,⟨Z2613,(R Z6104 u74 74),Z2613,Z2613⟩⟩,⟨⟨Z298,(R Z4221 u109 109),Z6992,Z298⟩,⟨(R u7 Z1148 7),(R Z5115 u84 84),Z7791,(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R (R Z5646 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6324 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z549 12),Z4494,(R Z7141 u74 74),(R u12 Z549 12)⟩,⟨(R u12 Z1397 12),(R Z5211 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2196,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2196,Z2196⟩,⟨Z3359,Z6532,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4905 u84 84),(R Z7293 u80 80),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5355 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5856 u63 63) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R (R Z6739 u68 68) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z6865 u68 68),(R u1 Z43 1)⟩,⟨(R Z996 u52 52),Z5042,Z7607,(R Z996 u52 52)⟩,⟨Z1894,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1894,Z1894⟩,⟨Z2657,(R Z6144 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z328 71),Z4294,(R Z7054 u74 74),(R u71 Z328 71)⟩,⟨Z1195,(R Z5142 u84 84),Z1195,Z1195⟩,⟨Z2049,(R (R Z5679 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z566 12),Z4564,(R Z7169 u74 74),(R u12 Z566 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5246 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2225,(R Z5790 u109 109),Z2225,Z2225⟩,⟨Z3428,Z6602,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),Z4928,(R Z7403 u80 80),(R u1 Z817 1)⟩,⟨Z1746,(R Z5387 u120 120),Z1746,Z1746⟩,⟨Z2434,(R Z5964 u68 68),Z2434,Z2434⟩,⟨Z3645,(R Z6757 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4092 u109 109),(R Z6891 u74 74),(R u12 Z156 12)⟩,⟨(R Z1075 u117 117),(R Z5067 u84 84),Z7704,(R Z1075 u117 117)⟩,⟨(R Z1946 u46 46),(R Z5539 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2815 126),Z6202,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4339 u91 91) u109 109),(R (R Z7078 u74 74) u80 80),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5167 u84 84) u109 109),Z1235,Z1235⟩,⟨(R Z2080 u120 120),(R (R (R Z5706 u63 63) u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u116 Z3106 116),Z6426,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z626,(R (R Z4620 u63 63) u127 127),Z7204,Z626⟩,⟨Z1554,(R (R Z5284 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2247,(R (R Z5811 u117 117) u120 120),Z2247,Z2247⟩,⟨Z3489,Z6654,Z3489,Z3489⟩⟩,⟨⟨Z879,(R Z4956 u91 91),(R Z7450 u80 80),Z879⟩,⟨Z1765,(R Z5425 u91 91),Z1765,Z1765⟩,⟨Z2485,(R Z6002 u68 68),Z2485,Z2485⟩,⟨Z3708,(R (R Z6788 u68 68) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z6818 u68 68),(R u1 Z14 1)⟩,⟨Z921,Z4993,Z7518,Z921⟩,⟨Z1820,(R Z5467 u91 91),Z1820,Z1820⟩,⟨(R (R Z2584 u52 52) u58 58),Z6060,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z270,(R (R Z4160 u84 84) u109 109),(R Z6932 u80 80),Z270⟩,⟨(R Z1126 u94 94),(R (R Z5095 u84 84) u91 91),Z7756,(R Z1126 u94 94)⟩,⟨Z1976,(R (R Z5597 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2888,Z6292,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4418 u63 63) u127 127),(R Z7106 u74 74),(R u12 Z496 12)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6500,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7254,(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5318 u91 91),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2276,(R (R Z5842 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3533,(R Z6720 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z6845 u68 68),(R u65 Z30 65)⟩,⟨Z972,Z5022,Z7581,Z972⟩,⟨(R u116 Z1850 116),(R Z5488 u91 91),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2637 u52 52),(R Z6116 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4254 u91 91),(R Z7039 u74 74),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5125 u84 84),Z7808,(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5659 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6340 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4518,(R Z7146 u74 74),(R u12 Z553 12)⟩,⟨Z1403,(R (R Z5219 u91 91) u120 120),Z1403,Z1403⟩,⟨Z2209,(R (R Z5773 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3376,Z6552,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4913 u84 84) u109 109),(R Z7300 u80 80),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5370 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),(R (R Z5863 u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R (R Z6743 u68 68) u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R Z6874 u68 68),(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5050 u63 63) u127 127),Z7619,Z1038⟩,⟨(R (R Z1918 u109 109) u117 117),Z5509,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u116 Z2695 116),(R Z6156 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4308,(R Z7061 u74 74),(R u71 Z332 71)⟩,⟨Z1201,(R Z5150 u84 84),Z1201,Z1201⟩,⟨Z2055,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2055,Z2055⟩,⟨(R u57 Z3021 57),Z6398,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R (R Z4586 u63 63) u127 127),Z7185,Z599⟩,⟨Z1461,Z5261,Z1461,Z1461⟩,⟨Z2234,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2234,Z2234⟩,⟨Z3441,Z6612,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R Z4933 u117 117),(R Z7416 u80 80),(R u65 Z840 65)⟩,⟨Z1753,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1753,Z1753⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5974 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3656,(R (R Z6764 u68 68) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z164,Z4104,(R Z6895 u74 74),Z164⟩,⟨Z1082,(R (R (R Z5072 u63 63) u84 84) u127 127),Z7736,Z1082⟩,⟨Z1953,(R (R Z5558 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2825,Z6216,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4346 u91 91),(R Z7083 u74 74),Z387⟩,⟨(R u121 Z1268 121),(R Z5172 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z5714 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6436,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4636 u109 109) u117 117),Z7217,(R Z647 u109 109)⟩,⟨(R Z1579 u63 63),(R Z5290 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2252 12),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3498,Z6664,Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z4960 u91 91),(R Z7462 u80 80),Z887⟩,⟨Z1787,(R Z5431 u91 91),Z1787,Z1787⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6010 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3715,(R Z6794 u68 68),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z6828 u68 68),(R u1 Z18 1)⟩,⟨Z932,Z5000,Z7527,Z932⟩,⟨Z1827,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1827,Z1827⟩,⟨(R u116 Z2589 116),Z6074,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z288,(R (R Z4178 u84 84) u120 120),(R Z6939 u80 80),Z288⟩,⟨(R u7 Z1132 7),(R (R (R Z5099 u84 84) u91 91) u120 120),Z7763,(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6300 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z532,(R (R Z4466 u63 63) u127 127),(R Z7124 u74 74),Z532⟩,⟨Z1355,Z5196,Z1355,Z1355⟩,⟨Z2183,Z5756,Z2183,Z2183⟩,⟨Z3326,Z6508,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4726 u63 63) u120 120) u127 127),Z7266,(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2285,(R (R Z5847 u117 117) u120 120),Z2285,Z2285⟩,⟨Z3547,(R (R Z6731 u68 68) u74 74),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z6852 u68 68),(R u65 Z34 65)⟩,⟨Z978,(R (R Z5028 u63 63) u127 127),Z7590,Z978⟩,⟨(R u116 Z1861 116),(R Z5492 u91 91),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2644 116),(R Z6126 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4268,(R Z7043 u74 74),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5130 u84 84) u109 109),Z7822,(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5665,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4542 u120 120),(R Z7153 u74 74),(R u12 Z557 12)⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨Z2216,(R Z5780 u120 120),Z2216,Z2216⟩,⟨Z3384,Z6568,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4917 u84 84) u117 117),Z7353,(R u12 Z771 12)⟩,⟨Z1724,Z5377,Z1724,Z1724⟩,⟨(R u126 Z2394 126),(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,(R Z6748 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R Z6880 u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R (R Z5055 u63 63) u120 120) u127 127),Z7639,Z1047⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5517 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6172,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4316 u91 91),(R (R Z7069 u74 74) u80 80),(R u7 Z336 7)⟩,⟨Z1207,(R (R Z5154 u84 84) u120 120),Z1207,Z1207⟩,⟨Z2061,(R (R Z5692 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z6406,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R Z4592 u109 109),(R Z7193 u80 80),Z606⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨Z2239,(R Z5799 u120 120),Z2239,Z2239⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),Z4940,(R Z7434 u80 80),(R u65 Z849 65)⟩,⟨Z1757,(R (R Z5407 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2459,(R Z5984 u68 68),Z2459,Z2459⟩,⟨Z3675,(R (R Z6779 u68 68) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4128 u84 84),(R Z6900 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5077 u84 84),Z7741,(R (R Z1101 u30 30) u54 54)⟩,⟨Z1961,(R (R Z5563 u109 109) u120 120),Z1961,Z1961⟩,⟨Z2837,(R Z6236 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7087 u74 74),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5720,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),Z6450,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,Z4666,Z7227,Z652⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5297 u63 63) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2256,(R (R Z5820 u109 109) u120 120),Z2256,Z2256⟩,⟨Z3505,Z6688,Z3505,Z3505⟩⟩,⟨⟨Z899,Z4967,(R Z7469 u80 80),Z899⟩,⟨Z1793,(R Z5447 u91 91),Z1793,Z1793⟩,⟨(R u57 Z2509 57),(R Z6026 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R Z6799 u68 68),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R Z6835 u68 68),(R u65 Z22 65)⟩,⟨Z942,Z5010,Z7542,Z942⟩,⟨Z1836,(R Z5476 u91 91),Z1836,Z1836⟩,⟨(R u116 Z2599 116),Z6084,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z294,(R (R (R Z4187 u63 63) u84 84) u127 127),Z6965,Z294⟩,⟨(R u7 Z1141 7),(R Z5110 u84 84),Z7772,(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6312 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4478,(R Z7130 u74 74),(R (R Z544 u76 76) u91 91)⟩,⟨Z1364,(R Z5205 u120 120),Z1364,Z1364⟩,⟨(R Z2188 u74 74),(R (R Z5760 u63 63) u127 127),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3351,Z6518,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4730 u63 63) u127 127),Z7274,(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5346,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2294 u76 76),(R (R (R Z5851 u63 63) u120 120) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3566,(R (R Z6735 u68 68) u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z6858 u68 68),(R u1 Z38 1)⟩,⟨Z987,Z5036,Z7598,Z987⟩,⟨Z1879,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2648 116),(R Z6136 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4279,(R Z7048 u74 74),(R u71 Z324 71)⟩,⟨Z1177,(R Z5136 u84 84),Z7833,Z1177⟩,⟨Z2041,(R (R Z5671 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4555,(R Z7163 u74 74),(R u12 Z561 12)⟩,⟨(R u12 Z1414 12),Z5235,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2221,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2221,Z2221⟩,⟨Z3390,Z6584,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z777 12),(R Z4922 u91 91),Z7367,(R u12 Z777 12)⟩,⟨Z1735,(R (R Z5381 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2425 u63 63),(R Z5956 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3633,(R Z6753 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R Z6887 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z5060 u84 84),Z7690,Z1070⟩,⟨Z1928,(R Z5528 u117 117),Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),Z6188,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4330 u91 91),(R (R Z7073 u74 74) u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5158 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2074,(R (R Z5702 u117 117) u120 120),Z2074,Z2074⟩,⟨(R (R Z3069 u91 91) u127 127),Z6418,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z620,(R Z4608 u117 117),(R Z7198 u80 80),Z620⟩,⟨(R Z1497 u94 94),Z5278,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2243,(R Z5804 u120 120),Z2243,Z2243⟩,⟨Z3458,Z6640,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),(R Z4948 u117 117),(R Z7446 u80 80),(R u65 Z856 65)⟩,⟨Z1761,(R (R Z5417 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u64 Z2464 64),(R Z5992 u68 68),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3691,(R (R Z6784 u68 68) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),Z6918,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5083 u84 84),Z7745,Z1108⟩,⟨Z1966,(R Z5577 u117 117),Z1966,Z1966⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6252,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4387,(R Z7092 u74 74),(R u65 Z431 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5181 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6464,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z663,(R (R Z4691 u63 63) u127 127),Z7241,Z663⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5306 u63 63) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u12 Z2260 12),(R (R Z5828 u109 109) u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3515,Z6708,Z3515,Z3515⟩⟩,⟨⟨Z910,(R Z4976 u120 120),(R Z7485 u80 80),Z910⟩,⟨Z1808,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1808,Z1808⟩,⟨(R u121 Z2541 121),Z6036,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3741,(R Z6805 u68 68),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R Z6813 u68 68),(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R (R Z4990 u63 63) u127 127),Z7508,(R Z916 u84 84)⟩,⟨Z1817,(R Z5462 u91 91),Z1817,Z1817⟩,⟨Z2560,Z6052,Z2560,Z2560⟩⟩,⟨⟨Z267,(R Z4151 u84 84),Z6926,Z267⟩,⟨Z1121,(R (R Z5090 u84 84) u91 91),Z7751,Z1121⟩,⟨Z1973,(R (R Z5586 u63 63) u127 127),Z1973,Z1973⟩,⟨(R (R Z2877 u117 117) u127 127),Z6272,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z459,Z4396,(R Z7102 u74 74),Z459⟩,⟨(R Z1336 u94 94),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2151,(R Z5744 u120 120),Z2151,Z2151⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z4708 u63 63) u127 127),Z7251,(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1637,(R Z5313 u91 91),Z1637,Z1637⟩,⟨Z2271,(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),Z2271,Z2271⟩,⟨Z3527,(R Z6717 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z6842 u68 68),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5018 u120 120),Z7572,(R (R Z968 u84 84) u91 91)⟩,⟨Z1846,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1846,Z1846⟩,⟨Z2632,(R Z6108 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z4226,Z6994,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5120 u84 84),Z7793,(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z6328 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4500 u117 117),(R Z7142 u74 74),(R u12 Z550 12)⟩,⟨Z1398,(R Z5212 u91 91),Z1398,Z1398⟩,⟨Z2198,Z5768,Z2198,Z2198⟩,⟨Z3372,Z6538,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4906 u84 84) u91 91),(R Z7294 u80 80),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5357,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3574,(R (R Z6740 u68 68) u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R Z6866 u68 68),(R u1 Z45 1)⟩,⟨Z1023,(R Z5043 u117 117),Z7608,Z1023⟩,⟨Z1895,(R (R Z5506 u91 91) u120 120),Z1895,Z1895⟩,⟨Z2658,(R Z6148 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),Z4296,(R Z7055 u74 74),(R u71 Z329 71)⟩,⟨Z1197,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1197,Z1197⟩,⟨Z2052,(R Z5680 u109 109),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6382,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z569 12),Z4567,Z7174,(R u12 Z569 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5248,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2226,(R Z5791 u109 109),Z2226,Z2226⟩,⟨Z3433,Z6604,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z823 1),(R Z4929 u109 109),(R Z7407 u80 80),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5389 u63 63) u127 127),Z1749,Z1749⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5968 u68 68),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3649,(R Z6759 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z157,Z4094,(R Z6892 u74 74),Z157⟩,⟨Z1076,(R (R Z5069 u84 84) u117 117),Z7733,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5541 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6204,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4340 u91 91) u109 109),(R (R Z7079 u74 74) u80 80),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),(R (R Z5707 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u116 Z3117 116),Z6428,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z628,(R Z4624 u109 109),Z7205,Z628⟩,⟨Z1564,(R Z5285 u109 109),Z1564,Z1564⟩,⟨(R u12 Z2249 12),(R Z5812 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3491,Z6656,Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z4957 u91 91),(R Z7452 u80 80),Z882⟩,⟨Z1771,(R (R Z5427 u91 91) u117 117),Z1771,Z1771⟩,⟨Z2491,(R Z6004 u68 68),Z2491,Z2491⟩,⟨Z3710,(R (R Z6789 u68 68) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z6819 u68 68),(R u1 Z15 1)⟩,⟨Z922,(R Z4994 u109 109),Z7522,Z922⟩,⟨Z1822,(R Z5468 u91 91),Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),Z6062,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z271,(R Z4162 u84 84),(R Z6933 u80 80),Z271⟩,⟨(R Z1127 u94 94),(R (R Z5096 u84 84) u91 91),Z7759,(R Z1127 u94 94)⟩,⟨Z1977,(R (R Z5607 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u64 Z2898 64),(R Z6294 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4420 u63 63) u127 127),(R Z7107 u74 74),(R u12 Z499 12)⟩,⟨Z1346,(R Z5193 u91 91),Z1346,Z1346⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5752 u63 63) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z6502,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7256,Z705⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5319 u91 91) u109 109),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2279,(R Z5843 u117 117),Z2279,Z2279⟩,⟨Z3534,(R Z6721 u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z6847 u68 68),(R u65 Z31 65)⟩,⟨Z973,Z5023,Z7584,Z973⟩,⟨(R u116 Z1852 116),(R Z5489 u91 91),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2640 116),(R Z6118 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4256 u91 91),(R Z7040 u74 74),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5126 u63 63) u84 84) u127 127),Z7809,(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5660 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6348 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z554 12),Z4519,(R Z7147 u74 74),(R u12 Z554 12)⟩,⟨(R u12 Z1404 12),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2210,Z5774,Z2210,Z2210⟩,⟨Z3378,Z6554,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R Z4914 u84 84),(R Z7302 u80 80),(R u71 Z751 71)⟩,⟨Z1706,Z5371,Z1706,Z1706⟩,⟨(R u126 Z2390 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3595,(R (R Z6744 u68 68) u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4063 u91 91),(R Z6875 u68 68),(R (R Z87 u68 68) u74 74)⟩,⟨Z1041,(R (R Z5051 u117 117) u120 120),Z7623,Z1041⟩,⟨(R Z1919 u109 109),Z5510,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2700 116),(R Z6160 u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4310 u63 63) u127 127),(R Z7063 u74 74),(R u71 Z333 71)⟩,⟨Z1203,(R Z5151 u84 84),Z1203,Z1203⟩,⟨Z2056,Z5688,Z2056,Z2056⟩,⟨(R u57 Z3022 57),Z6400,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z602,(R (R Z4587 u63 63) u127 127),(R Z7188 u80 80),Z602⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5265 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2236,Z5796,Z2236,Z2236⟩,⟨Z3443,Z6616,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R Z4934 u120 120),(R Z7419 u80 80),(R u65 Z843 65)⟩,⟨Z1754,Z5397,Z1754,Z1754⟩,⟨(R Z2452 u127 127),(R Z5976 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3663,(R Z6769 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,(R Z4105 u117 117),(R Z6896 u74 74),Z194⟩,⟨Z1088,(R (R Z5073 u84 84) u91 91),Z7737,Z1088⟩,⟨Z1954,(R Z5559 u109 109),Z1954,Z1954⟩,⟨Z2826,Z6220,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4358 u91 91) u120 120),(R Z7084 u74 74),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5173 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6440,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7218,(R Z649 u109 109)⟩,⟨Z1581,Z5292,Z1581,Z1581⟩,⟨Z2253,(R (R Z5816 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3500,Z6672,Z3500,Z3500⟩⟩,⟨⟨Z889,(R (R Z4962 u91 91) u117 117),(R Z7463 u80 80),Z889⟩,⟨Z1788,(R (R Z5439 u91 91) u117 117),Z1788,Z1788⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6012 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3716,(R Z6795 u68 68),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z6829 u68 68),(R u65 Z19 65)⟩,⟨Z938,(R (R Z5001 u63 63) u127 127),Z7530,Z938⟩,⟨Z1829,(R (R Z5473 u91 91) u109 109),Z1829,Z1829⟩,⟨(R u116 Z2590 116),Z6076,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z289,(R (R Z4180 u84 84) u120 120),(R Z6941 u80 80),Z289⟩,⟨(R u7 Z1135 7),(R (R Z5100 u84 84) u91 91),Z7765,(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5622 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6304 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4467 u63 63) u127 127),(R Z7125 u74 74),(R (R Z540 u76 76) u91 91)⟩,⟨Z1358,Z5198,Z1358,Z1358⟩,⟨(R Z2185 u74 74),(R Z5757 u117 117),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3328,Z6512,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4727 u63 63) u120 120) u127 127),Z7267,(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5335,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2290 u76 76),(R Z5848 u117 117),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3550,(R (R Z6732 u68 68) u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z6853 u68 68),Z35⟩,⟨Z981,(R (R Z5032 u109 109) u117 117),Z7591,Z981⟩,⟨(R Z1866 u68 68),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2645 116),(R Z6128 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4275,(R Z7044 u74 74),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5131 u84 84),Z7823,(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5668 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6358,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4543 u120 120),(R Z7154 u74 74),(R u12 Z558 12)⟩,⟨(R u12 Z1410 12),(R Z5227 u109 109),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2217,(R (R Z5782 u63 63) u127 127),Z2217,Z2217⟩,⟨Z3385,Z6572,Z3385,Z3385⟩⟩,⟨⟨Z773,(R (R Z4918 u84 84) u120 120),Z7354,Z773⟩,⟨Z1726,(R Z5378 u117 117),Z1726,Z1726⟩,⟨(R Z2396 u109 109),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3613,(R (R Z6749 u68 68) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,(R Z6884 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5056 u63 63) u127 127),Z7645,Z1049⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5520 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6176 u80 80),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4318 u91 91),(R (R Z7070 u74 74) u80 80),(R u7 Z337 7)⟩,⟨Z1210,(R Z5155 u84 84),Z1210,Z1210⟩,⟨Z2067,(R Z5694 u117 117),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,Z4594,(R Z7194 u80 80),Z609⟩,⟨Z1487,(R Z5273 u117 117),Z1487,Z1487⟩,⟨Z2240,Z5800,Z2240,Z2240⟩,⟨Z3449,Z6632,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z851 65),Z4943,(R Z7440 u80 80),(R u65 Z851 65)⟩,⟨Z1758,(R (R Z5411 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2461,(R Z5986 u68 68),Z2461,Z2461⟩,⟨Z3677,(R (R Z6780 u68 68) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4130 u84 84) u91 91),Z6903,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5078 u84 84),Z7742,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1962,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1962,Z1962⟩,⟨Z2848,Z6240,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7088 u74 74),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R Z5178 u84 84),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),(R Z5721 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6452,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4670 u63 63) u127 127),Z7232,Z653⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5300 u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u12 Z2257 12),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3506,Z6692,Z3506,Z3506⟩⟩,⟨⟨Z907,Z4968,(R Z7470 u80 80),Z907⟩,⟨Z1796,(R Z5449 u91 91),Z1796,Z1796⟩,⟨(R u57 Z2512 57),(R Z6028 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R Z6800 u68 68),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R Z6838 u68 68),(R u65 Z23 65)⟩,⟨Z943,Z5012,Z7548,Z943⟩,⟨(R Z1839 u52 52),(R (R Z5477 u91 91) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2602 116),Z6092,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z295,(R (R (R Z4188 u63 63) u84 84) u127 127),Z6967,Z295⟩,⟨(R u7 Z1143 7),(R (R Z5111 u84 84) u117 117),Z7775,(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6316 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4483 u109 109),(R Z7132 u74 74),(R Z545 u91 91)⟩,⟨Z1365,Z5206,Z1365,Z1365⟩,⟨Z2189,(R Z5761 u109 109),Z2189,Z2189⟩,⟨Z3352,Z6520,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4731 u63 63) u127 127),Z7283,(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2310,(R (R Z5852 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3568,(R (R Z6736 u68 68) u74 74),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z6859 u68 68),(R u1 Z39 1)⟩,⟨(R Z992 u52 52),Z5037,Z7601,(R Z992 u52 52)⟩,⟨Z1885,(R (R Z5500 u91 91) u120 120),Z1885,Z1885⟩,⟨(R u116 Z2649 116),(R Z6138 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4280,(R Z7049 u74 74),(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z5137 u63 63) u84 84) u127 127),Z7834,Z1182⟩,⟨Z2042,Z5673,Z2042,Z2042⟩,⟨(R u121 Z2964 121),Z6370,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4556,(R Z7164 u74 74),(R u12 Z563 12)⟩,⟨Z1433,Z5238,Z1433,Z1433⟩,⟨Z2222,(R Z5786 u120 120),Z2222,Z2222⟩,⟨Z3417,Z6588,Z3417,Z3417⟩⟩,⟨⟨Z782,Z4923,(R Z7398 u80 80),Z782⟩,⟨Z1741,(R Z5382 u109 109),Z1741,Z1741⟩,⟨(R Z2426 u63 63),(R (R Z5958 u68 68) u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3635,(R Z6754 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R Z6888 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5063 u84 84),Z7693,(R Z1072 u117 117)⟩,⟨Z1931,(R Z5529 u120 120),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),Z6192,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4331 u91 91),(R (R Z7074 u74 74) u80 80),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5703 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,Z6420,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4610 u120 120),(R Z7199 u80 80),Z621⟩,⟨(R Z1498 u94 94),Z5279,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2244,(R (R Z5806 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3469,Z6644,Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z4949 u120 120),(R Z7447 u80 80),Z864⟩,⟨Z1762,(R Z5421 u91 91),Z1762,Z1762⟩,⟨Z2472,(R Z5996 u68 68),Z2472,Z2472⟩,⟨Z3694,(R (R Z6785 u68 68) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4146 u84 84),Z6919,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R Z5085 u84 84) u120 120),Z7747,Z1109⟩,⟨Z1968,(R Z5578 u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6256,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4388,(R Z7094 u74 74),(R Z436 u74 74)⟩,⟨(R Z1312 u58 58),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2123 121),Z5733,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6468,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4698 u120 120),Z7244,(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5307 u117 117) u120 120),Z1606,Z1606⟩,⟨(R u12 Z2261 12),(R (R Z5829 u109 109) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3519,(R (R Z6713 u68 68) u74 74),Z3519,Z3519⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4978 u63 63) u127 127),Z7490,(R Z911 u84 84)⟩,⟨Z1813,(R Z5454 u91 91),Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z6040,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,(R Z6807 u68 68),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R Z6814 u68 68),(R u1 Z11 1)⟩,⟨Z917,Z4991,Z7512,Z917⟩,⟨Z1818,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6056,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4152 u84 84),Z6927,Z268⟩,⟨(R Z1123 u94 94),(R (R Z5092 u84 84) u91 91),Z7753,(R Z1123 u94 94)⟩,⟨Z1974,Z5588,Z1974,Z1974⟩,⟨(R u64 Z2886 64),Z6276,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z465,Z4402,(R Z7103 u74 74),Z465⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5190 u84 84) u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5746 u63 63) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6492,Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4712 u117 117) u120 120),Z7252,(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5315 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2273,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2273,Z2273⟩,⟨Z3530,(R Z6718 u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R Z6843 u68 68),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z5019,Z7577,(R Z969 u91 91)⟩,⟨(R u116 Z1847 116),(R (R Z5486 u91 91) u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2634 u52 52),(R (R Z6112 u74 74) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R Z7037 u74 74),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5121 u84 84),Z7798,(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6332 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4510 u63 63) u127 127),(R Z7144 u74 74),(R u12 Z551 12)⟩,⟨Z1399,(R Z5213 u91 91),Z1399,Z1399⟩,⟨Z2204,(R Z5771 u120 120),Z2204,Z2204⟩,⟨Z3373,Z6544,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4908 u84 84),(R Z7297 u80 80),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5360 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5861 u63 63) u120 120) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R (R Z6741 u68 68) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4052 u84 84),(R Z6869 u68 68),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5046 u63 63) u127 127),Z7611,Z1032⟩,⟨Z1897,(R (R (R (R Z5507 u63 63) u91 91) u120 120) u127 127),Z1897,Z1897⟩,⟨Z2665,(R Z6150 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),(R Z4300 u117 117),(R Z7058 u74 74),(R u71 Z330 71)⟩,⟨Z1198,(R Z5148 u84 84),Z1198,Z1198⟩,⟨Z2053,(R (R Z5683 u109 109) u117 117),Z2053,Z2053⟩,⟨Z3018,Z6384,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z570 12),Z4570,Z7175,(R u12 Z570 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5250 u109 109),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2230,(R (R Z5793 u109 109) u120 120),Z2230,Z2230⟩,⟨Z3437,Z6608,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z825 1),Z4931,(R Z7412 u80 80),(R u1 Z825 1)⟩,⟨Z1750,(R Z5390 u109 109),Z1750,Z1750⟩,⟨(R Z2449 u109 109),(R (R Z5970 u68 68) u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3651,(R Z6760 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4096,(R Z6893 u74 74),(R u12 Z158 12)⟩,⟨Z1077,(R (R Z5070 u84 84) u120 120),Z7734,Z1077⟩,⟨Z1951,(R Z5548 u120 120),Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6208,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4342 u91 91),(R (R Z7081 u74 74) u80 80),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5169 u84 84) u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z5708,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u128 128),Z6430,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z631,(R Z4627 u109 109),Z7211,Z631⟩,⟨Z1574,(R Z5287 u109 109),Z1574,Z1574⟩,⟨Z2250,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2250,Z2250⟩,⟨Z3493,Z6658,Z3493,Z3493⟩⟩,⟨⟨Z884,(R (R Z4958 u91 91) u109 109),(R Z7457 u80 80),Z884⟩,⟨Z1773,(R (R Z5428 u91 91) u120 120),Z1773,Z1773⟩,⟨(R Z2501 u128 128),(R Z6006 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3712,(R (R Z6790 u68 68) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z6822 u68 68),(R u1 Z16 1)⟩,⟨Z924,(R Z4998 u117 117),Z7523,Z924⟩,⟨Z1823,(R (R Z5469 u91 91) u117 117),Z1823,Z1823⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6068,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z284,(R Z4166 u84 84),(R Z6936 u80 80),Z284⟩,⟨(R Z1128 u94 94),(R (R Z5097 u84 84) u91 91),Z7760,(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z5608,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z6296 u80 80),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u12 Z503 12),Z4422,(R Z7118 u74 74),(R u12 Z503 12)⟩,⟨Z1347,Z5194,Z1347,Z1347⟩,⟨Z2164,Z5754,Z2164,Z2164⟩,⟨Z3324,Z6504,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),(R Z4722 u120 120),Z7261,(R u7 Z707 7)⟩,⟨Z1659,(R Z5321 u91 91),Z1659,Z1659⟩,⟨Z2280,(R Z5844 u120 120),Z2280,Z2280⟩,⟨Z3545,(R Z6724 u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z6848 u68 68),(R u65 Z32 65)⟩,⟨Z975,Z5024,Z7588,Z975⟩,⟨(R u116 Z1856 116),(R (R Z5490 u91 91) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2642 116),(R Z6120 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4260,(R Z7041 u74 74),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5127 u84 84),Z7812,(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4523 u109 109),(R Z7148 u74 74),(R u12 Z555 12)⟩,⟨(R u12 Z1406 12),Z5222,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2212,(R Z5776 u120 120),Z2212,Z2212⟩,⟨Z3380,Z6556,Z3380,Z3380⟩⟩,⟨⟨(R Z754 u80 80),(R Z4915 u84 84),(R Z7303 u80 80),(R Z754 u80 80)⟩,⟨Z1712,Z5373,Z1712,Z1712⟩,⟨(R u126 Z2391 126),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,(R (R Z6745 u68 68) u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u91 91),(R Z6877 u68 68),Z88⟩,⟨Z1044,(R (R (R Z5053 u63 63) u117 117) u127 127),Z7627,Z1044⟩,⟨(R Z1920 u117 117),(R Z5513 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2706 116),(R Z6166 u74 74),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z334,(R (R Z4311 u63 63) u127 127),(R Z7064 u74 74),Z334⟩,⟨Z1205,(R Z5152 u84 84),Z1205,Z1205⟩,⟨Z2057,(R Z5690 u120 120),Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z6402,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z603,(R Z4590 u109 109),(R Z7191 u80 80),Z603⟩,⟨(R (R Z1470 u30 30) u61 61),Z5268,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2237,Z5797,Z2237,Z2237⟩,⟨Z3445,Z6620,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4936 u63 63) u127 127),(R Z7422 u80 80),(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5402 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5978 u68 68),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3666,(R Z6770 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u84 84),(R Z6897 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5075 u84 84),Z7738,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1955,(R Z5561 u109 109),Z1955,Z1955⟩,⟨Z2828,Z6224,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4360 u91 91) u120 120),(R Z7085 u74 74),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5175 u84 84) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z5718,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),Z6446,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7220,(R Z650 u109 109)⟩,⟨Z1582,(R Z5294 u117 117),Z1582,Z1582⟩,⟨Z2254,(R Z5817 u109 109),Z2254,Z2254⟩,⟨Z3501,Z6680,Z3501,Z3501⟩⟩,⟨⟨Z895,(R (R Z4963 u91 91) u120 120),(R Z7464 u80 80),Z895⟩,⟨Z1790,(R (R Z5440 u91 91) u120 120),Z1790,Z1790⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6016 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3719,(R Z6796 u68 68),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z6830 u68 68),(R u65 Z20 65)⟩,⟨Z940,Z5005,Z7535,Z940⟩,⟨Z1831,(R Z5474 u91 91),Z1831,Z1831⟩,⟨Z2593,Z6080,Z2593,Z2593⟩⟩,⟨⟨Z291,(R Z4182 u84 84),(R Z6942 u80 80),Z291⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),Z7767,(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6308 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4474,(R Z7128 u74 74),(R Z541 u76 76)⟩,⟨Z1361,Z5199,Z1361,Z1361⟩,⟨(R Z2186 u74 74),(R Z5758 u120 120),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3335,Z6514,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4728 u63 63) u120 120) u127 127),Z7268,(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R Z5339 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2292 u76 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3563,(R (R (R Z6733 u68 68) u74 74) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z6855 u68 68),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5033 u109 109) u120 120),Z7593,Z982⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨(R u116 Z2646 116),(R Z6130 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4276,(R Z7045 u74 74),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5132 u84 84),Z7827,(R u71 Z1174 71)⟩,⟨Z2024,(R Z5669 u120 120),Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z6360,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4551 u63 63) u127 127),(R Z7158 u74 74),(R u12 Z559 12)⟩,⟨(R u12 Z1411 12),Z5229,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2219,(R (R Z5783 u117 117) u120 120),Z2219,Z2219⟩,⟨Z3386,Z6576,Z3386,Z3386⟩⟩,⟨⟨Z774,(R (R (R Z4920 u63 63) u84 84) u127 127),Z7355,Z774⟩,⟨Z1729,(R Z5379 u120 120),Z1729,Z1729⟩,⟨Z2401,(R (R (R Z5872 u63 63) u120 120) u127 127),Z2401,Z2401⟩,⟨Z3620,(R Z6750 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R Z6885 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5058 u84 84) u91 91),Z7654,Z1051⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6180,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4322 u91 91),(R (R Z7071 u74 74) u80 80),(R u7 Z338 7)⟩,⟨Z1222,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1222,Z1222⟩,⟨Z2069,(R (R Z5697 u63 63) u127 127),Z2069,Z2069⟩,⟨(R u121 Z3047 121),Z6412,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z615,Z4596,(R Z7195 u80 80),Z615⟩,⟨(R Z1495 u94 94),Z5275,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2241,(R (R Z5801 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3454,Z6634,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),Z4946,(R Z7444 u80 80),(R u65 Z853 65)⟩,⟨Z1759,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1759,Z1759⟩,⟨(R u64 Z2462 64),(R Z5988 u68 68),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3689,(R (R Z6782 u68 68) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4136 u84 84),Z6905,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5079 u84 84),Z7743,Z1103⟩,⟨Z1963,(R (R Z5571 u63 63) u127 127),Z1963,Z1963⟩,⟨(R Z2849 u63 63),Z6244,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4369,(R Z7090 u74 74),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z5179 u84 84) u117 117),Z1288,Z1288⟩,⟨(R u121 Z2112 121),(R Z5722 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6456,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z654,(R (R Z4671 u63 63) u127 127),Z7237,Z654⟩,⟨(R Z1603 u127 127),Z5301,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2258 12),(R (R Z5825 u109 109) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3509,Z6698,Z3509,Z3509⟩⟩,⟨⟨Z908,Z4969,(R Z7479 u80 80),Z908⟩,⟨Z1799,(R (R Z5451 u91 91) u120 120),Z1799,Z1799⟩,⟨(R u57 Z2518 57),(R Z6030 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R Z6801 u68 68),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R Z6839 u68 68),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5015,Z7557,(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1843 u52 52),(R (R Z5478 u91 91) u120 120),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2605,Z6098,Z2605,Z2605⟩⟩,⟨⟨Z296,Z4210,Z6978,Z296⟩,⟨(R u7 Z1145 7),(R (R Z5112 u84 84) u120 120),Z7778,(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5640 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z6320 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4484 u109 109),(R Z7133 u74 74),(R u12 Z547 12)⟩,⟨Z1394,(R (R Z5207 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2193,(R (R Z5765 u109 109) u120 120),Z2193,Z2193⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4732 u63 63) u127 127),Z7284,(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5351 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2313,(R Z5853 u117 117),Z2313,Z2313⟩,⟨Z3569,(R (R Z6737 u68 68) u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z6863 u68 68),(R u1 Z41 1)⟩,⟨(R Z994 u52 52),Z5040,Z7604,(R Z994 u52 52)⟩,⟨Z1888,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1888,Z1888⟩,⟨Z2651,(R Z6140 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R Z4283 u109 109),(R Z7050 u74 74),(R u71 Z326 71)⟩,⟨Z1193,(R Z5138 u84 84),Z1193,Z1193⟩,⟨Z2044,(R Z5677 u120 120),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6374,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4559 u109 109),(R Z7166 u74 74),(R u12 Z564 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5239 u109 109),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2223,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2223,Z2223⟩,⟨Z3425,Z6592,Z3425,Z3425⟩⟩,⟨⟨Z811,Z4925,(R Z7400 u80 80),Z811⟩,⟨Z1743,Z5384,Z1743,Z1743⟩,⟨(R Z2427 u63 63),(R (R Z5960 u68 68) u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3642,(R Z6755 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4088,(R Z6889 u74 74),(R u12 Z152 12)⟩,⟨(R Z1073 u117 117),(R (R Z5065 u84 84) u109 109),Z7696,(R Z1073 u117 117)⟩,⟨Z1937,(R (R Z5531 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z6196,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4332 u91 91),(R (R Z7075 u74 74) u80 80),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5165 u84 84) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2078,Z2078⟩,⟨(R (R Z3095 u52 52) u58 58),Z6422,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z623,(R (R Z4618 u63 63) u127 127),Z7202,Z623⟩,⟨Z1499,(R Z5281 u117 117),Z1499,Z1499⟩,⟨Z2245,(R Z5808 u120 120),Z2245,Z2245⟩,⟨Z3472,Z6650,Z3472,Z3472⟩⟩,⟨⟨Z875,Z4950,(R Z7448 u80 80),Z875⟩,⟨Z1763,(R (R Z5423 u91 91) u109 109),Z1763,Z1763⟩,⟨Z2481,(R Z5998 u68 68),Z2481,Z2481⟩,⟨Z3696,(R (R Z6786 u68 68) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z247,(R Z4147 u84 84),Z6922,Z247⟩,⟨Z1114,(R Z5086 u84 84),Z7748,Z1114⟩,⟨Z1969,(R (R Z5580 u63 63) u127 127),Z1969,Z1969⟩,⟨(R (R Z2874 u117 117) u120 120),Z6260,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4390 u109 109),(R Z7096 u74 74),(R u12 Z452 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5183 u84 84) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R Z5737 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6472,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4700 u120 120),Z7248,(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R u12 Z2262 12),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3521,(R Z6714 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z912 u84 84),Z4979,Z7491,(R Z912 u84 84)⟩,⟨Z1814,(R Z5457 u91 91),Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z6044 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z6808 u68 68),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38985 ok38985)
