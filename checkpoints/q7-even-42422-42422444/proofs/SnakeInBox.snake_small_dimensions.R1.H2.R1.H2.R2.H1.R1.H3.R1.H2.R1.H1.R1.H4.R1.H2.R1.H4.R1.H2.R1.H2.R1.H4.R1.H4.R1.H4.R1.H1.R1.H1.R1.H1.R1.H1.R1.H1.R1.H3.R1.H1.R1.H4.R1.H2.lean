import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 7010555471708161441828) (lf 57349)) (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1117015860944044084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 134702523777060) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187977) (lf 3391869) (lf 1071957878195994672) (lf 1187977)) (node (lf 12550791339) (lf 8412670146501176623132) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 105565599039546) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 1103512764146368586) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 954857684640038919) (lf 8560289168072744091736) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 8456339496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930389) (lf 1117015860944044108) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826438225983) (lf 8560262102494514708488) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 8486457131592242069548) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 126458870415456) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309861) (lf 7674728321559367811092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597573) (lf 3391835) (lf 8191246171619522560036) (lf 1597573)) (node (lf 55528894341157) (lf 1106046) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637979273) (lf 12482723894) (lf 15637979273) (lf 15637979273)) (node (lf 9076870067985174806694) (lf 1103490771497566246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 1105931) (lf 999903583229689918) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 94561490010152) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933443) (lf 125356808634426) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 7674512142180183867400) (lf 958517) (lf 958517))) (node (node (lf 29139004465157) (lf 116553870114827) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 1117015860944044072) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350227) (lf 8412697198885266473044) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 1116998269764829248) (lf 10537361549) (lf 10537361549)) (node (lf 12953575609) (lf 1026915281496997932) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 1103472077786349576) (lf 15101272273) (lf 15101272273)) (node (lf 3457325) (lf 6494001593950499291158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 999900283486847014) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 774704901304713244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 622646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 1103489672657010736) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187975) (lf 1026906483658555403) (lf 1071967774337515594) (lf 1187975)) (node (lf 8707709976289488486540) (lf 5771788328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 116561118134336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 8560027915313891016712) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 105562176487478) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1116987273641361452) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 1035947767908483158) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 7674638245168773726220) (lf 3260685) (lf 3260685))) (node (node (lf 1302683) (lf 1008922873824018516) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 954865381221548084) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 666609718919331852) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 8191210135125922136086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8560262118987189125158) (lf 1105927)) (node (lf 57727112224777) (lf 981870486713974812) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 123153758814262) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 134705745166440) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 116557292929064) (lf 8191327250706466537534) (lf 3288473613)) (node (lf 12819243183) (lf 954865381221548072) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 1008922871206674508) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 891813890416492552) (lf 1007675) (lf 1007675))) (node (node (lf 1777813) (lf 125353654517814) (lf 1777813) (lf 1777813)) (node (lf 12953559197) (lf 864785691555921964) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 136347898544214) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 828752501322055700) (lf 3277079) (lf 3277079))) (node (node (lf 1581213) (lf 704523) (lf 1581213) (lf 1581213)) (node (lf 15369543875) (lf 622644) (lf 15369543875) (lf 15369543875)) (node (lf 130307497435301) (lf 1103490770289606676) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 855785094605422618) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3375445) (lf 7969786163542802956324) (lf 548869)) (node (lf 12013854883) (lf 123154363039840) (lf 12013854883) (lf 12013854883)) (node (lf 13356277897) (lf 125352782102580) (lf 13356277897) (lf 13356277897)) (node (lf 131407277777063) (lf 1103492970386636836) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3506557) (lf 8560145030894435418160) (lf 352267)) (node (lf 26941055131685) (lf 1035913683047989276) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 102263037722682) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1103503968992739416) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 1035944469373550632) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711885013) (lf 125352782102604) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544365527102) (lf 6124985642184786214924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 1116994971229945914) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583390) (lf 1008900880974135340) (lf 105565935583390) (lf 105565935583390)) (node (lf 12986944728738600517712) (lf 1117015861346893920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 7969930269934786052116) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3162463) (lf 828759099599880230) (lf 1597575)) (node (lf 125905692565637) (lf 136348771008632) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143113) (lf 954868679756480566) (lf 15638143113) (lf 15638143113)) (node (lf 66527500754985) (lf 1103512761730449446) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774698310208405636) (lf 85771235524636) (lf 909834889216999492) (lf 774698310208405636)) (node (lf 95119232770189) (lf 94563100622888) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 136351925076026) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 6493929528659879837704) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 119852807651339) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 125352782102568) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 6493947545257412608012) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 119852807847947) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559295) (lf 11543756844) (lf 17248559295) (lf 17248559295)) (node (lf 1859683) (lf 101164197568520) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 8191102048734865047574) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 7674701309857208188966) (lf 4630683653)) (node (lf 1035923583015338118) (lf 837755296490618908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 1026937269984591926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 129757540335786) (lf 1103500667773452336) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302667) (lf 10470121500) (lf 1071971072872398928) (lf 1302667)) (node (lf 3288719403) (lf 426024) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785989) (lf 119859653066816) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267224) (lf 7305658325498614562824) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 84023517546408279781031942) (lf 116553870131211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 94563100704812) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 1026943867054456918) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 891813890684928012) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 14227767307) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 105558217064500) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 1103475376589717516) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244351) (lf 8191291199919214952470) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3506547) (lf 855785095679164458) (lf 581639)) (node (lf 10920940892388331913224) (lf 7084387479601361141788) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449747535) (lf 125352782102582) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 1103496271069052996) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 123151745089547) (lf 8781650085962545086532) (lf 5436219409)) (node (lf 16040452267) (lf 102263037575208) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 116556688949324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711434936395595868) (lf 1044936277747367944) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1777801) (lf 1138742) (lf 1777801) (lf 1777801)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 9150593986731289870426) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 7674593213570546450452) (lf 3195163) (lf 3195163))) (node (node (lf 15101075613) (lf 9329164374) (lf 15101075613) (lf 15101075613)) (node (lf 15369543813) (lf 1008922871206674484) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 134702523662358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 8560145018799807512602) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 891813892295540772) (lf 286739)) (node (lf 1351717) (lf 15301959780) (lf 1351717) (lf 1351717)) (node (lf 15638143175) (lf 1032244) (lf 15638143175) (lf 15638143175)) (node (lf 135805726941383) (lf 1103509463061299236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 3408255) (lf 8191291214212866113584) (lf 1400971)) (node (lf 59926403964941) (lf 8412724189696705167388) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252525584) (lf 1035930175722405946) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023603) (lf 1103512766159634536) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 3624304651) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 123151745466408) (lf 105564995944592) (lf 105564995944592)) (node (lf 2040025) (lf 136347898544204) (lf 2040025) (lf 2040025)) (node (lf 141303889002688) (lf 7010429357724455305228) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043618172539877081226) (lf 105562176667712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 94566456410156) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 15301853284) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457321) (lf 8191327227616722354196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7969786164642314584102) (lf 1335443)) (node (lf 125355399856260) (lf 864776894657396764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874094915720) (lf 1035933474257109046) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136904835916005) (lf 1103490771766001706) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 864776899422322716) (lf 936857586492899398) (lf 253969)) (node (lf 130304007577765) (lf 1026915279751708712) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 105558888251456) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7674539163777948139528) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 125353654517812) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 136347898544168) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867210) (lf 125358553464916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 125351037075467) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559281) (lf 116553870131252) (lf 17248559281) (lf 17248559281)) (node (lf 1876195) (lf 1103492968507588616) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 8191147084731138834454) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 8781505954281794551846) (lf 11074084997)) (node (lf 26940786663461) (lf 1008892084880834588) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 125351037157430) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 134703329247300) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 85771236130844) (lf 1044957171689521246) (lf 1433735)) (node (lf 3154468903) (lf 105557411676200) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 125357211287616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956185273) (lf 828759097586614280) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659209) (lf 9328836662) (lf 10134659209) (lf 10134659209)) (node (lf 855787295844221082) (lf 1116987273641377836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 1035953265466703958) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 999900281742016524) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 119855827861590) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1035933474257109044) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1103490769752735756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 6272631660065350516762) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1044936280029069354) (lf 1630343)) (node (lf 10994520702001000833034) (lf 837755301054070812) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989319) (lf 1032246) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1103492972668338246) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1105960) (lf 8560262136579375169606) (lf 14026940557)) (node (lf 1450033) (lf 12885426216) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 8456421452) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105533) (lf 8560145008904202862600) (lf 2105533) (lf 2105533))) (node (node (lf 32437673631771) (lf 864793387331960843) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956063) (lf 954857684640301100) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 1035947769519194202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 7305703368091958116372) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 14630871130) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 116556688949300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 1103509462121775126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1044936279626416164) (lf 1106053)) (node (lf 29140078370853) (lf 126452897923174) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077637) (lf 981886979388424246) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266394278) (lf 101166210785318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 882809992917844030) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 126454307012636) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751184) (lf 8412724206189379584058) (lf 123159329751184) (lf 123159329751184)) (node (lf 1108019663920054450) (lf 7674476113383164837896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 105557411659787) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 14630469672) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961242) (lf 14227783764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468620) (lf 1008911878976176192) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421881) (lf 123156845821996) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 1103458883646619656) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 6272631657866327261206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3440993) (lf 891813892429758502) (lf 1089541)) (node (lf 56628003282983) (lf 1008892084880736284) (lf 56628003282983) (lf 56628003282983)) (node (lf 50032947060803) (lf 5771984950) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 1103512761998884906) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647199) (lf 85770967367708) (lf 1071965575314260038) (lf 647199)) (node (lf 130303739076749) (lf 3624304680) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 105561572606016) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7010501413119470108680) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670533) (lf 136348502523956) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 954857684640104492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 136353669906516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 116557292945492) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 136347495350324) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1103509461182251016) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 972878684648833046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 7969903258232626429990) (lf 13221601413)) (node (lf 57727649128487) (lf 837755296490635292) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140365) (lf 14630469686) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676909) (lf 114361558327376) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 9060139048) (lf 8191246185913173721150) (lf 1695919)) (node (lf 7449468967) (lf 442408) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 136352327729216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9187586568371679461560) (lf 7969786148149640167432) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1777815) (lf 123151745204235) (lf 1777815) (lf 1777815)) (node (lf 12953559227) (lf 8412553061706957799468) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 15435874390) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 6493929535256949604372) (lf 3326229) (lf 3326229))) (node (node (lf 15100797085) (lf 125353386082390) (lf 15100797085) (lf 15100797085)) (node (lf 11953868503918561476612) (lf 5771984948) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474425509) (lf 1103464382010146836) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 6494019610548032061466) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 936849889374634032) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 1008892084881031196) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8043645209526441345082) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 1103509465343000646) (lf 1007699) (lf 1007699))) (node (node (lf 1450129) (lf 9060728872) (lf 8191327257303536304202) (lf 1450129)) (node (lf 35737416572945) (lf 123151745384488) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248486510676) (lf 1117012562409111628) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1941725) (lf 7674755336560062316552) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 102263641784378) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 11543347244) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160269373646) (lf 8486529217773582450784) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490077) (lf 8560081965106489327636) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 119856096591962) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 8456421428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 1103475378200330276) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 7305703376888051138596) (lf 90117)) (node (lf 12013838499) (lf 15033171979) (lf 12013838499) (lf 12013838499)) (node (lf 14027382981) (lf 123153758814260) (lf 14027382981) (lf 14027382981)) (node (lf 128108608643239) (lf 101166076616740) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1138699) (lf 3416479) (lf 7453340386469849055280) (lf 1138699)) (node (lf 12550758563) (lf 116558702215196) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 9150449853951027707962) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 1103509466014089296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 8781695136252470034526) (lf 1812111379)) (node (lf 106114751783085) (lf 116554004594728) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 123153758814284) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 5534689831825006821388) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 116559775957036) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 1035951068054077536) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138823) (lf 3440987) (lf 8191327236412815376420) (lf 1138823)) (node (lf 55528894275589) (lf 1032203) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638143185) (lf 1116994970222805046) (lf 15638143185) (lf 15638143185)) (node (lf 1908841) (lf 1103496269055787046) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 1044939579503476798) (lf 95118293049477)) (node (lf 97318390292645) (lf 94561624227880) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1026922978078392378) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 8559955857719852957704) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 9060401204) (lf 46732801187861) (lf 46732801187861)) (node (lf 102266595197074) (lf 1035953265466703912) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610379350219) (lf 119860995244116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 105562176995392) (lf 14832345243) (lf 14832345243)) (node (lf 141300197744825) (lf 126455380754476) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 1103473177297993736) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1044936279760633894) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 94568469331996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 136347495530550) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248842) (lf 1103490772168654896) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302673) (lf 1026906486276390940) (lf 972891881070067792) (lf 1302673)) (node (lf 8707709974640019669132) (lf 119852807651368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 954868682575216704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 6494001586253917896712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777031044682629126) (lf 9060319286) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 94566456131628) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869853) (lf 14630469718) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 8560081960708442816524) (lf 3293453) (lf 3293453))) (node (node (lf 1302679) (lf 1008922874092453972) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 12482723892) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520133) (lf 1103472078054785036) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 8191246163922941165590) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3359091) (lf 8560289140584953397286) (lf 73735)) (node (lf 57727649128457) (lf 1026906483658768412) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 1035953265466703926) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740299874350) (lf 134706147819630) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957261) (lf 116553870016523) (lf 8560262132181328658494) (lf 5435957261)) (node (lf 16040468655) (lf 1008908577555300392) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 1026937269984591948) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007725) (lf 936849886690279432) (lf 1007725) (lf 1007725))) (node (node (lf 14563844233) (lf 126452897726518) (lf 14563844233) (lf 14563844233)) (node (lf 12684992669) (lf 7822284272944942678060) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001999) (lf 8412724223781565628506) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463))) (node (node (lf 1843357) (lf 136348502523990) (lf 1843357) (lf 1843357)) (node (lf 125908377182403) (lf 136347495530548) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 1103503964429336596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 891813891624452122) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 8191147092427720228900) (lf 155659)) (node (lf 15235080355) (lf 123153758814219) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 15435874356) (lf 14564335815) (lf 14564335815)) (node (lf 128108608413863) (lf 1103500666968145956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 614411) (lf 3539325) (lf 8191246178216592326704) (lf 614411)) (node (lf 26941055131661) (lf 10469687324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 116560715481146) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1103509466550960216) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 11543085067) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 14227767336) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950553) (lf 15435874380) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 6272559594774731063308) (lf 17249018081) (lf 17249018081))) (node (node (lf 6862900449933387776138) (lf 105558217064459) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 1026915279752052780) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348696) (lf 126459138850916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 8191291198819703324692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3211615) (lf 7010555472807673069606) (lf 1204363)) (node (lf 94569074278532) (lf 85765396955164) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766020804) (lf 105558888153142) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 66527500738601) (lf 1103478677137915946) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774704907479523466) (lf 85770967105564) (lf 936856486981271620) (lf 774704907479523466)) (node (lf 130303739125901) (lf 954857684640038952) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 12483280954) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 828744803935240200) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645083369476) (lf 123154362794036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387172460461703188) (lf 15435874344) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 119856096297036) (lf 10537312397) (lf 10537312397)) (node (lf 12953559217) (lf 1116987274044571692) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1103486371437723656) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 828759098526138390) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7969849215037097885734) (lf 4630814725)) (node (lf 126455045701766) (lf 864776894657495068) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 1035944469373550646) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857051963562) (lf 1103503966308384816) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 999917876880851032) (lf 1433739)) (node (lf 3288719399) (lf 136347495333928) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 123158187999296) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956300009) (lf 7969741112153366380552) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671546515) (lf 116557561364534) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 954857684640120876) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 1035951066443415638) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 909828289194442764) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 954868679756480564) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103478675124649996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 8191327228716233981974) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3252619) (lf 936849888971980842) (lf 1122439)) (node (lf 1400875) (lf 8412553052910864777244) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 15435874358) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 1103500669115629636) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 125351036780555) (lf 8781560015069509140550) (lf 9731940489)) (node (lf 12819226791) (lf 954868679756480552) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 125351037157452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105589) (lf 1071957875511640072) (lf 2105589) (lf 2105589))) (node (node (lf 1777849) (lf 136348502523958) (lf 1777849) (lf 1777849)) (node (lf 35738356211759) (lf 8412580083304722071596) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 125358956118106) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 8560036929110215540756) (lf 3244315) (lf 3244315))) (node (node (lf 1843345) (lf 1008926172627337306) (lf 1843345) (lf 1843345)) (node (lf 125908377182341) (lf 1035944469373550644) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 1103490770423824406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 8191327230915257237530) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 936849888569327652) (lf 548883)) (node (lf 29139809902627) (lf 1117018060974129252) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564253833) (lf 136347898544180) (lf 14564253833) (lf 14564253833)) (node (lf 131407143297191) (lf 1103512761596231716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 3441023) (lf 8560226095687728234544) (lf 1663115)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 12482953274) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 9328574516) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 125351037157416) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1008922871206690900) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 105562445103168) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 119858310889516) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 136354877866086) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522857) (lf 6272586621870053474326) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3342687) (lf 8560081975002093977638) (lf 1597587)) (node (lf 1026915284114751620) (lf 85767007567900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766020744) (lf 12885426230) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257893) (lf 1103492970789290026) (lf 15638257893) (lf 15638257893))) (node (node (lf 385041) (lf 864776894657298443) (lf 972886383511928902) (lf 385041)) (node (lf 103915728511117) (lf 11543085096) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 981890277923455040) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 6125057697579801018376) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312389) (lf 1105972) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 94561624293420) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 9150611997831264501844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 6272640659568023879692) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 125353654517836) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 5771804724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1103496267042521096) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 855785094336987158) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 8191237165519779430438) (lf 13221568645)) (node (lf 22542605918217) (lf 10469408796) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 704566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 134703463465030) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 9060122664) (lf 1071978769453793374) (lf 1695879)) (node (lf 4228243499) (lf 5771804712) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1026926276613275712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 7010555456314998652936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376981) (lf 119855827861558) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844155546) (lf 94566456148012) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 15301640278) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 1044936278015803404) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 119856096297046) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 12885426228) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678058756990325784612) (lf 1103492968776024076) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408193) (lf 6493992588950267789338) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3449251) (lf 855785096081817648) (lf 1122313)) (node (lf 10994520702000933650442) (lf 105563585773596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 136347898544182) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1103496271203270726) (lf 974931) (lf 974931))) (node (node (lf 1187977) (lf 327691) (lf 8781623065464292442182) (lf 1187977)) (node (lf 26941189365801) (lf 105561572507688) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769431) (lf 1008926169741606988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 7453367386077380771848) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 102259682131979) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 94563771973676) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424395685918) (lf 136354072559706) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 125351037157428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 134702523695130) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1071957877390688292) (lf 1138821)) (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027366537) (lf 1008908577555300406) (lf 14027366537) (lf 14027366537)) (node (lf 8781695141208057757862) (lf 134702523793446) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 9060024331) (lf 891817192172601406) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 1035913684658733084) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 6124985639985762959368) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 5100699659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 119855223881768) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357895706) (lf 1117009263874195540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 1026926277217255488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 1008900882987483180) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321425) (lf 1103463281693196296) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 6493992586751244533782) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3490145) (lf 909828290939273254) (lf 872488965)) (node (lf 56628540153895) (lf 10469310492) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 119852807847990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960203) (lf 134702523875376) (lf 16040960203) (lf 16040960203))) (node (node (lf 647215) (lf 85771235803164) (lf 936859785516154954) (lf 647215)) (node (lf 6936768500368374268044) (lf 105557411659816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076821) (lf 954868679890862144) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 9060728884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 94563771777068) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 14228111444) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7010528436916257636364) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 116554004594699) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8456159284) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1103512759717183496) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 999900282413105174) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 57727112241161) (lf 864776894657511452) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 1026943867054456886) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 134704671424600) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 3624206347) (lf 8560181067388035842110) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 136347495350312) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 12885934144) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854496202495295672) (lf 8191147077034557440008) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139159) (lf 123154631229494) (lf 14564139159) (lf 14564139159)) (node (lf 12685107373) (lf 102266124582956) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 126452293746774) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391))) (node (node (lf 1581215) (lf 125353654517846) (lf 1581215) (lf 1581215)) (node (lf 11953940561512599404548) (lf 119852807847988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 125909316706469) (lf 1103472078591655956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 828755800259641370) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972292462395396) (lf 3187075) (lf 972878686393663536) (lf 1188972292462395396)) (node (lf 11611234467) (lf 1026906483658948636) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 8265006138411358617658) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 1103512763877933126) (lf 1007667) (lf 1007667))) (node (node (lf 1712273) (lf 94561490010123) (lf 8560262138778398425162) (lf 1712273)) (node (lf 91880723694654925561987088) (lf 125351037075496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297302) (lf 119855223881804) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1941693) (lf 7969903241739952013320) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 102260353220619) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672799) (lf 94566456328236) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926708908190) (lf 125359358771296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 936849887495585812) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 1026943867054456843) (lf 6644097059) (lf 6644097059)) (node (lf 13893165251) (lf 14630469684) (lf 13893165251) (lf 13893165251)) (node (lf 61029808136231) (lf 792723702222815268) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 7010528450110397169700) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 7453277329477995986980) (lf 155653)) (node (lf 15235063971) (lf 15033524320) (lf 15235063971) (lf 15235063971)) (node (lf 14564253893) (lf 15301640244) (lf 14564253893) (lf 14564253893)) (node (lf 135805726957799) (lf 1103489671851704356) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 3441021) (lf 7969849220534656024624) (lf 106507)) (node (lf 6862972516324592599178) (lf 9150539909450900865052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 12482871354) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 1103512764549021776) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 981879282806915083) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1008922871206674472) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 1035953265466703948) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529086) (lf 5682263784414951669772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073885339) (lf 12482723851) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 9150539918246993887276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 8191246162823429537812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3490139) (lf 8560289139485441769508) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1138814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335753) (lf 102263037575222) (lf 14564335753) (lf 14564335753)) (node (lf 66527500755045) (lf 1103500667102363686) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6346382602072256233604) (lf 85770966990876) (lf 1071961177267748926) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 837764092583575592) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 126456320278586) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 6051207670890045292552) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 5771788299) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 15301640232) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 9150566961834990714964) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 116553870311435) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575601) (lf 1035922480751755308) (lf 12953575601) (lf 12953575601)) (node (lf 17248821457) (lf 1103478674856214536) (lf 17248821457) (lf 17248821457)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 1071957877524906022) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 8456339510) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 1103492971191943216) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433745) (lf 10470088732) (lf 999913478834339920) (lf 1433745)) (node (lf 8707709976289488437388) (lf 123151745187880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726246480931749908) (lf 1008911876090413120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583272) (lf 828753600028393480) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777044238822162438) (lf 5100716043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909018) (lf 837764092583657516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 1117012562409111638) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 855785093665898508) (lf 3326221) (lf 3326221))) (node (node (lf 1564831) (lf 1026937269984591883) (lf 1564831) (lf 1564831)) (node (lf 15235326147) (lf 1116994970222805044) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520101) (lf 1103473177566429196) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506491) (lf 8560181045397803286550) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3391859) (lf 8781650069469870669862) (lf 188423)) (node (lf 10920940892388331929636) (lf 10469425180) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 15301640246) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 1103490773108179006) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 9060401192) (lf 8560289153779092930622) (lf 3288473609)) (node (lf 11745452199) (lf 12482723880) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 14227767372) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007709) (lf 972878683709308936) (lf 1007709) (lf 1007709))) (node (node (lf 14564139157) (lf 1105974) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 864785692227010604) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8486511200076538052698) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 6494001592850987663380) (lf 3326231) (lf 3326231))) (node (node (lf 12953297041) (lf 9060728918) (lf 12953297041) (lf 12953297041)) (node (lf 15369674949) (lf 8456339508) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041039229092) (lf 1103509461987557396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 936849887898239002) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 8560081973902582349860) (lf 286731)) (node (lf 15235113123) (lf 123154631475296) (lf 15235113123) (lf 15235113123)) (node (lf 15638077639) (lf 126452293746740) (lf 15638077639) (lf 15638077639)) (node (lf 131407143526599) (lf 999889285082234916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3359103) (lf 7969903263730184568880) (lf 1155211)) (node (lf 24741897609229) (lf 8412697168098940895260) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 954865384040333370) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023651) (lf 1103512765085892696) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 11543863340) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 1117009263874179112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843417) (lf 16643981388) (lf 1843417) (lf 1843417)) (node (lf 17249018049) (lf 6493920523659648335884) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 954868683179196480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935485086) (lf 1035922479141011500) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348688) (lf 1035953267077333092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 8560226080294565445652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3244383) (lf 7305703377987562766374) (lf 1335435)) (node (lf 125355869642914) (lf 85765531172892) (lf 125355869642914) (lf 125355869642914)) (node (lf 972891882010476680) (lf 1008911876090232886) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1621353597059760168) (lf 134702523826218) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 774704907278172292) (lf 85765531074571) (lf 972885284000301124) (lf 774704907278172292)) (node (lf 103915728511141) (lf 94563771711528) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1116994970625966138) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 123154631229492) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 16643981352) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 123159530176596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 6493992581253686394892) (lf 3383707) (lf 3383707))) (node (node (lf 12684861581) (lf 123151745384459) (lf 12684861581) (lf 12684861581)) (node (lf 12953526449) (lf 105557411676212) (lf 12953526449) (lf 12953526449)) (node (lf 6778806307) (lf 1103489669972656136) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 7674638250666331865110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 8191210143922015158310) (lf 9463472261)) (node (lf 126455515504774) (lf 85767007666204) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162635) (lf 14227767350) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 1103509463866605616) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 85770967695388) (lf 1044953873154637912) (lf 1695883)) (node (lf 4228259887) (lf 8456142888) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1008911878103760960) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 8191102041038283653128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86871553228934) (lf 9060401206) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 1026915279751790636) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 15033172054) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 936849886958714892) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 116557293273172) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 105558888153140) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 134702523580428) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 8560262110191096102934) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3375481) (lf 972878685991010346) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 126452293746742) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 1103509465208782916) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187981) (lf 125353654517800) (lf 8191291226307494019142) (lf 1187981)) (node (lf 16040452263) (lf 105558888153128) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 126450683002956) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 7969849198544423469064) (lf 2105581) (lf 2105581))) (node (node (lf 972878684649324680) (lf 9060728886) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356211743) (lf 105564659515436) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451415) (lf 1026940570264436826) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7674611227969055965204) (lf 3277083) (lf 3277083))) (node (node (lf 1843393) (lf 1026940568519524363) (lf 1843393) (lf 1843393)) (node (lf 1026937276495052932) (lf 14227767348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1103500666028621846) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 8560262112390119358490) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 972878685588357156) (lf 548899)) (node (lf 55528088969251) (lf 15436144742) (lf 55528088969251) (lf 55528088969251)) (node (lf 15637995657) (lf 102259682132022) (lf 15637995657) (lf 15637995657)) (node (lf 135805189808295) (lf 1103475378334548006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3473791) (lf 8191327243009885143088) (lf 1155085)) (node (lf 59926672416805) (lf 125354795368476) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 119859250413626) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 102258474123275) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 704552) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1026937269984608340) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 981890280943468608) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369022) (lf 8412724198492798189612) (lf 21475369022) (lf 21475369022)) (node (lf 123710025179345) (lf 15436071014) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 828747003898052630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3375457) (lf 855785095410728998) (lf 1597603)) (node (lf 125355869642884) (lf 954848888546983964) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766004360) (lf 1116998268757737526) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712016103) (lf 1103503965905731626) (lf 16712016103) (lf 16712016103))) (node (node (lf 647185) (lf 85767007469579) (lf 999907981276201030) (lf 647185)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 1008911876090331200) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 6493992579054663139336) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295474325) (lf 425995) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 864785690750517292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 126458065109076) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 622603) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 125351036895284) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1103500665089097736) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 891813891356016662) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 7969885243834116915238) (lf 10000375941)) (node (lf 57727112241189) (lf 1116978477548339228) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 136347495612470) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941733) (lf 134703731900490) (lf 1941733) (lf 1941733))) (node (node (lf 1433759) (lf 3489988619) (lf 1071984267011932264) (lf 1433759)) (node (lf 7449468971) (lf 125351036895272) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 126456722931776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812360920) (lf 7305703361494888349704) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237129) (lf 119852807667723) (lf 1237129) (lf 1237129)) (node (lf 846779546229620890) (lf 7084387488397454164012) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 1117018059967332438) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 8191327223218675843084) (lf 3195157) (lf 3195157))) (node (node (lf 1302685) (lf 123154362794070) (lf 1302685) (lf 1302685)) (node (lf 55531042086981) (lf 105561572507700) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1103500665357533196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 6272640667264605274138) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 891813893100847152) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 864776898818342940) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 864793388137316410) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1103500669249847366) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1138728) (lf 8560289158177139441734) (lf 11879456905)) (node (lf 35737416622121) (lf 116553870311464) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 1026940568519524428) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 7674728314962298044424) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 954865384644313146) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 1008900880974053420) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 14630764634) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 7969786154746709934100) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 119855828156506) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 704564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 65427989127239) (lf 1103509462390210586) (lf 65427989127239) (lf 65427989127239)) (node (lf 3195211) (lf 7305658340891777351716) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 8191210142822503530532) (lf 1204357)) (node (lf 55528894308389) (lf 16643981323) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143173) (lf 1026922976333217846) (lf 15638143173) (lf 15638143173)) (node (lf 9076843046387410583718) (lf 101166210834470) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 9060139019) (lf 936853188446388286) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 136349911810076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 6493920521460625080328) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 9328754740) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 116556688965716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 1279072873654419468) (lf 12886007872) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575613) (lf 125355869110316) (lf 12953575613) (lf 12953575613)) (node (lf 17248821471) (lf 1103464381204840456) (lf 17248821471) (lf 17248821471)) (node (lf 3326251) (lf 828752501456273430) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 936849888703545382) (lf 1409359877)) (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175202411205714526218) (lf 123151745384502) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906660555) (lf 101166881923120) (lf 15906660555) (lf 15906660555))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 972888582535184458) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 5100699688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 8043735284817523802176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7969732104954111623176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 102263641554998) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 1008900880973856812) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 1117009264277127252) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 8560054939110678544396) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 116557561380948) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 864793387331960884) (lf 5570617411) (lf 5570617411)) (node (lf 1859747) (lf 666609718516678668) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 7305766419586253045782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 8191291208715307974694) (lf 13221666949)) (node (lf 26940786647049) (lf 85767007682588) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 1035951066443415606) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 118759604838488) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 9328574504) (lf 8781541996272953114686) (lf 1187857)) (node (lf 11879702699) (lf 8456159272) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1116998269160849472) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 8560081958509419560968) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 125353386082358) (lf 1220745) (lf 1220745)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 16643981398) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8191029990041315360788) (lf 3211543) (lf 3211543))) (node (node (lf 1843359) (lf 126452897726550) (lf 1843359) (lf 1843359)) (node (lf 11953940565910645915652) (lf 123151745384500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 1103478675661520916) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292932182022) (lf 3219847) (lf 999900284157935664) (lf 1188972292932182022)) (node (lf 12550774955) (lf 10469605404) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 8412580091001303466042) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 1103500669518282826) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 94561624227851) (lf 8191327260602071187536) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 622632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549304248956297300) (lf 1026943867054456908) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1810621) (lf 8191291192222633558024) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 1008908580172857402) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 954857684774584364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373598) (lf 9150612004428334268512) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359011) (lf 999900282278887444) (lf 3359011) (lf 3359011))) (node (node (lf 87650737709102135901454371) (lf 1026943869671735392) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503777987) (lf 1026943867054456884) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 1103478676735262756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 8560054952304818077732) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7674638258362913259556) (lf 286725)) (node (lf 11476983971) (lf 1117015861950873696) (lf 11476983971) (lf 11476983971)) (node (lf 15637995717) (lf 1117018059967332404) (lf 15637995717) (lf 15637995717)) (node (lf 131407277777095) (lf 1103490771363348516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3473789) (lf 8191210149419573297200) (lf 221195)) (node (lf 1417261) (lf 1026906483659030556) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1116994970222952506) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 999917872384557144) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 1026937269984591912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777877) (lf 15301640268) (lf 1777877) (lf 1777877)) (node (lf 14093884496544902398014) (lf 6051198665889813790732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073901723) (lf 12483387450) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583406) (lf 954857687458938924) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332690018385) (lf 15033417824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3539291) (lf 828755801064947750) (lf 1335431)) (node (lf 125905692565667) (lf 136348502573176) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077577) (lf 105558217064502) (lf 15638077577) (lf 15638077577)) (node (lf 57731273498665) (lf 1103509463195516966) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 702640716170477700) (lf 85771235426332) (lf 891820490707484740) (lf 702640716170477700)) (node (lf 103915460059301) (lf 864785690750451752) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151123) (lf 1035930177333149754) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 6124994647185017716744) (lf 2007253) (lf 2007253))) (node (node (lf 10182836931262867980292) (lf 119855827861556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 1117018059967332392) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510733373595) (lf 981901275455766612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 6051225687487578062860) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 9060401228) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 136350985551916) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005191888) (lf 134702523547656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244337) (lf 7969741119849947774998) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7305766428382346068006) (lf 4630618117)) (node (lf 95668720124038) (lf 85765531271196) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698504387) (lf 1008922871206674486) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 1103496269726875696) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695889) (lf 10469212171) (lf 1044949475108126800) (lf 1695889)) (node (lf 1433647) (lf 125351036878888) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 12885606464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 7010510420318724866056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044239291965446) (lf 116557292929078) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957843482) (lf 864785690750533676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 119855223881814) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 1826975) (lf 14228185172) (lf 1826975) (lf 1826975)) (node (lf 13624729795) (lf 102263037575220) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 747674512212148236) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 8781541974282720559126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3424627) (lf 8560081977201117233194) (lf 319495)) (node (lf 10920940888539839889416) (lf 85770363125788) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6376005711) (lf 1117018059967332406) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 1103509464806129726) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 119852807553035) (lf 8781695118660283990078) (lf 5435957257)) (node (lf 12819226795) (lf 1116994970222805032) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1117009263874179148) (lf 52232641372183) (lf 52232641372183)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 1515657) (lf 442379) (lf 1515657) (lf 1515657)) (node (lf 35738356244535) (lf 8043645201829859950636) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 123159932829786) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 15100780689) (lf 8456421387) (lf 15100780689) (lf 15100780689)) (node (lf 14295801989) (lf 981901273039798324) (lf 14295801989) (lf 14295801989)) (node (lf 9003056068993060733092) (lf 1103478675795738646) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 999900282681540634) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 855785095276511268) (lf 548875)) (node (lf 8338730055520019054755) (lf 15301640203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 16643981364) (lf 14027382921) (lf 14027382921)) (node (lf 127008828350631) (lf 1103503965503078436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3383707) (lf 7969930285327948841008) (lf 1269899)) (node (lf 59926403964965) (lf 119857237147676) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502292496) (lf 1026922976333447226) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 1103509466953613406) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 9060139060) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 116556688949288) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 1032268) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 828743704692031500) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618172539944263818) (lf 954868679756480523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 11543429164) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457315920) (lf 136354743648356) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408169) (lf 8781587009179482718228) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3277151) (lf 7674638259462424887334) (lf 1597579)) (node (lf 1026915284114751620) (lf 837755296490520604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476048404616) (lf 1026926274868150326) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1621361843598311464) (lf 1103489672254357546) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 139275) (lf 85771235541020) (lf 909835988728627270) (lf 139275)) (node (lf 97318390243469) (lf 1008900880973791272) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 954868679756578880) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 6272586614173472079880) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 125351036878859) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461588500) (lf 1032232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 8486529211176512684116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7010501415318493364236) (lf 3178761) (lf 3178761))) (node (node (lf 14832345229) (lf 123154631229516) (lf 14832345229) (lf 14832345229)) (node (lf 17248559289) (lf 5100716084) (lf 17248559289) (lf 17248559289)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7969786155846221561878) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 8560145025396877279270) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954848888547082268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 116556688949302) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1103512762401538096) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 85770362912779) (lf 1071975470918910040) (lf 1302663)) (node (lf 7449485359) (lf 102258474139688) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 8486529200181396406336) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237141) (lf 5771804683) (lf 1237141) (lf 1237141)) (node (lf 855787295844221098) (lf 11543167020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 1117015860944044118) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 116556688949259) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1026926274868150324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 101164466003980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3408249) (lf 999900283755282474) (lf 1368199)) (node (lf 10994466657705893576714) (lf 9150422815860589019164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 16643981366) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 1103512763743715396) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 126453166161960) (lf 8191327255104513048646) (lf 11879456909)) (node (lf 16040583343) (lf 1026926274868150312) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 136347495612492) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 8191210127429340741640) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 864793392096739386) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 864785694911365164) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 126458467762266) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293467) (lf 828759098391920660) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880251736208) (lf 14630469643) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 1103503964563554326) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 6272640672762163413028) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 999900283352629284) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 15435874315) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335813) (lf 954865381221548086) (lf 14564335813) (lf 14564335813)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 3506559) (lf 8560262124484747264048) (lf 42334217805837)) (node (lf 59926672416781) (lf 9150611967044938924060) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 981886981804605498) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 105562176487476) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1008926169741606952) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 1035944469373567060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873654468628) (lf 1008911876090232843) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369008) (lf 8486511174787770613804) (lf 21475369008) (lf 21475369008)) (node (lf 15101321433) (lf 16644030584) (lf 15101321433) (lf 15101321433)) (node (lf 3195179) (lf 6125057705276382412822) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 882806693175001126) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 981870486713860124) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 116553870311478) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1103509463463952426) (lf 16712016101) (lf 16712016101))) (node (node (lf 385035) (lf 954848892238331932) (lf 1044943977549987910) (lf 385035)) (node (lf 103915460010125) (lf 94566456066088) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 12885524544) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 828752500516749320) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 1138740) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 94563100688428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 1035944470984310868) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 7674593209172499939340) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 136348502523980) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 442420) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1103503963624030216) (lf 1892579) (lf 1892579)) (node (lf 3359031) (lf 936849887629803542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 8191246172719034187814) (lf 11074117765)) (node (lf 26940786663433) (lf 85770363109404) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8456421430) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 134704134553680) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 9328558120) (lf 7969885257028256448574) (lf 1695903)) (node (lf 4228243495) (lf 126450682740776) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1035933475868033088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812229816) (lf 7674638242969750470664) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1515671) (lf 119856096297014) (lf 1515671) (lf 1515671)) (node (lf 855786745484361882) (lf 837764093791649836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 125352782102614) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 8781650055176219508748) (lf 3227925) (lf 3227925))) (node (node (lf 12953313437) (lf 123154631229526) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021381) (lf 116553870311476) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 1103509461450686476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473729) (lf 828753601236353050) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 909828291610361904) (lf 1188959098322862084)) (node (lf 11745468587) (lf 954848888547278876) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 7822284280641524072506) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 1103503967784779846) (lf 1007715) (lf 1007715))) (node (node (lf 14026940553) (lf 136348502523944) (lf 8781650087062056714310) (lf 14026940553)) (node (lf 35737416605737) (lf 5771984936) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549291054346977364) (lf 14630469708) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007229) (lf 8191246156226359771144) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 954865381221548043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1026915279751970860) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 1117012562812010586) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 8191147083631627206676) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 119855223881739) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 136347495612468) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273252903) (lf 1103473179177041956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 7969741127546529169444) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8560145024297365651492) (lf 1335429)) (node (lf 55528088969221) (lf 16644137080) (lf 55528088969221) (lf 55528088969221)) (node (lf 14564237449) (lf 1035930175722176566) (lf 14564237449) (lf 14564237449)) (node (lf 9076870068535266164902) (lf 1103489671985922086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 9060401163) (lf 972881985465417790) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 10470015004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1008908579568877626) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 828743704423596040) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 116557292929076) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 15033172008) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 8265123246295321624660) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391))) (node (node (lf 10537361557) (lf 12885426187) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389105) (lf 9150611975841031946284) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 1103466580228128776) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 8191093041535610290198) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 972878685722574886) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 85770363011100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175256455500821782538) (lf 125351037075510) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040878283) (lf 1103486374122078256) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 999910180299456586) (lf 1187979)) (node (lf 8707655931444491223180) (lf 116553870114856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995510293) (lf 8265096213702441074752) (lf 51132995510293) (lf 51132995510293)) (node (lf 16645021926) (lf 8191093033839028895752) (lf 16645021926) (lf 16645021926))) (node (node (lf 47832447049751) (lf 102258474139659) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 11543150636) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1026940568519524438) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 981901276059746388) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 102259682132020) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 57727649128485) (lf 954848888547098652) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 15033172022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648386740300070990) (lf 122058139721822) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1140957193) (lf 9328754728) (lf 8560199081786545356862) (lf 1140957193)) (node (lf 11879702695) (lf 864793387331960872) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 981901273039798348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 855785093397463048) (lf 1007707) (lf 1007707))) (node (node (lf 1515669) (lf 125351036895243) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 837764097147093036) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 1032278) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 6125057704176870785044) (lf 3227927) (lf 3227927))) (node (node (lf 1286289) (lf 1106006) (lf 1286289) (lf 1286289)) (node (lf 14295802051) (lf 125351037075508) (lf 14295802051) (lf 14295802051)) (node (lf 128108474179749) (lf 134702523645972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 7010555466210603302938) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 3375485) (lf 1044936280431722544) (lf 1122437)) (node (lf 11745452195) (lf 8265096193911231774748) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 8486367067296275890234) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 1103509465611436106) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 94563100622859) (lf 8781650092559614853200) (lf 1204243)) (node (lf 11215908654132681342992) (lf 136347495530536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 15033172044) (lf 15101272277) (lf 15101272277)) (node (lf 1153055660864929980) (lf 8191327221019652587528) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120407194837147) (lf 1026922976333217803) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 8265096202707324796972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 1026943868799320160) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 7674701299961603538964) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 15033171975) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 15033172020) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 792723702625468452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 828759099465662500) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cba391c06301161c8c91c52578ed21fa292ac3bb088146ae16891aaa4a7161424c52518fd21fd643e87f4a49f024416e80daa49b018c03cc0bd0e8e21ec3978079000e48ba925c0632495473605e91cd0285492e03b800907e14926077924780de0b7c06d5245818e036418552438b0a124a3c5c3330f15490619991e2a47f00ec04e523d818e0c3a91dc7330f3148ce072846b246548e6231806307760fca91bc06307e51d463a880bc86ff1c041bf52358e66200a919c2630e37018c38d52318e8e02f2917c2350481219644188650d052b3e1b48acea3a7018c129803f00e91e9e39987a6a34b469403e51b780c6010403b478b80c6474c418878b047e004400391b6a3a7018c39b876323a51f2e42d87ca860f0a1c183479b90621e6a916c7ff09251f8e43587e2a457080416047f18f9e1fc2914c39f061d489e02b82a9244b080411547498e9202f28dec341017a46f40bb522386de32aa910d1ff072d487e03180df013201dc90ec7330e7d486e083814084db0d0413652198a7a12942af8518a42f157c6bf51f580de47d290ac2e10715481e06a9206a4270224136521184ca1e4443a51f18d3647c2907c2f7072d483607c83ad2401482e1b48392a41322443e0c8830f81481e061830ea3fb03bc8fe520581f20c3a901c8070f9e1d123a1c79b10621d0a900c2df061d029604680ef055e02928ffc8710fa947f6157830aa3f70b7c12351f98d8a47de374886f110622023c8c8610f211ca6394880ea3eb0b7c8d051f3a2be162a8f8c6ab0d89460e4488821910620823dfd1830f7d21c643988708e9f1d3c05e480b9106202a8f7c6a1062e0caa8c4c39323121efa383c6b50aca1c1a8f6c317065147ae18e837706892236447888d232d1d563aa887d0e6147a623e80daa3cf12242bf51bb84de1e5e05e91bb0f2d1e5643d8794a3cb07dc2fd82448f0f21ac3c3473390d61cca8f1c065017a47340a451e1911e1efa8efc6a10652465436247a58f2e1e9417e473d90fa1cf28d3d1a705f9448634186e92242218a8eec72d0e0d46be34191af1081029602b80a4a3af022403381f723ae09bc8edc785239721f43cb47eb80ce475a3c1c0e105260bf2392c04d009e06c2391c7f1017a1c943a847158f061e2c38a87230e5e1fbc8e5474b8e9602f238dc0bd0e8e1d2c38a871b0e5e1fac8e5d1cb00f1476643587eaa3af07dc12051d58776139c1fc51d380ea00140a047a590fa1e928e8c093239f11dc06d471f8e3e02f23afc86b0ebd47363af886b0e951c7e38f874c85ff02f43a782ff0f531c8c3d451cb80120fca3adc87b0eb5472610e8b3ea38f01d48d2c0bd234a1cba8e2c2eb0edb01bc123476190b61db238fc71f0ec20502053c08d014d46ce8d98782a38706d40a051c190f61e0a3b4c87d0ed146fe24085828fcf21ec3f351bd8ed246ee43e8748831f023c0c751b98ec2216c3c451b7828201d48dac75b236721ec39751b190fa1d528d7c88f10c546b6391878a846b1e2c05e87230e9d08b6116801f046946ae0fb823ea3530bec8d3c0bd0f46469643d8746a34701bc17591a183fe091a8cfd1150d85467601080350455445e382872d911a1cb443fc87f0dd1064604781908f7b1aac88b4389890a169a1c3c38901aa0e1a395c72b0f7945de8bb87be841708241058698a33708ec7d351998d46141431a86d4864f084419347298e5221da8cbc6ab22f545ae8b587bea32b21bc3d6c8830f591c9e43887270faa0e4a8c9c2f10725464638a918f8ffe12428c6c0d90b0145f6374858d22fa22028c5d13d006d462639687d0a30f080402b822ea30b1adc38351838e5a1f441ca5181872a0cdc8bfc7d10f6f223c3db517d910620da8bdc6dd0e0d1ebe3d783950e4e1f528bcc88d22ef223c3d55175865644fe374913f0f5d1b1e34d86c6a2e70c5411d833490cf219c341480d90e6203240fc81f111e1dca8b8c825107a1f128b7c88f103d45b640f916b911e21b2404c4e91012204e4478812a2d321cc3d7516786c21bfa8b2c2e70509458e36191618b12457e43888731071457635285e30df213428adc6b706de0cd28acc20304020d528abc201054e0a128aac4852271167e1e3859ea2a732943148ae48db71c2c36d515185fa1e0c43d87a2a29f0d6c1aa514d890a07442bd514b86be1bfa000c009000a000423284df07e2050c8a4c7ed228f216c3b0514583a205328a1c0cd01a600da8a0c69d0bae21163748845227f21cc442513d8406081434c513b80e21b5435e84009f0b122406d4f5d9f223d7426f8f84a273071c2bd51378e1a1b6a89ac6bd0db144ce2b0858c905321ec41451318182033c0f7512f8d461b6a896c30f225703540f7512781f20eb418745a585c619b22cfc09308fe11222ccc5a50b3e1bfa2c9c5990b261bfa2bec0930782449a2bcc57d01ae15e2894c1c70b3611ec2bf512788ee1122892c6e90726220444187d2a247145c374881f2243223c43f511f8d361b142e8886f1087220c421429d853a447637487a110c2221a88dc613049d446629e8518892b125424b80daa22f1b14382911590da444e447888ca22304640c6510fa21e34b42788d4ca21f13cc27a8d18a21b1a6c35886c6a21712ac2568036a2131b8418e83670685093e10382e5049d441e29e86df0abe129428b510584760992361c69b0d85) (ReplayFast.packedGroup 6 0xc2a987c03f00e94a062de9280a61b144c2bd530b88f61602308c033021a043c200860d8c1a184434c43cb8ab61bfa1e4c3cb07921a628dec08905a646f23a6c08905a60d043a65309a36609028f5c05523d54c1e170839f25f94c160d7930507570ec41d586fea60b06b42cc830f2607036424c5301856a02a28c2d18504e54bfe24f8516a52703bc94952fd81fa0c3a97dc06d039e036a97cc03b08ae4bde03b92f5a43a026a979c80709254a4e1579292a5e345fc1c952ef8b62178a976c53d0ef949ae036926a8bab16ac2ea52eb874a0b8490252e985aa1d2a973c59b03dd4b960e98384a5c70d0416987670f2a4b8c0088272a5c70d040db8176a5c30e7c96fc2e1061d0e0e1c180daa5bb0b840e992629f0b074c7c252db8cda4b662db8648a5af0edc1f85283839e01b494152d58a961ba2969c241002a0fca968c48925654b3e00a83f0a59b0b2c2f986609f0b0bbc7c252cb8b621922964c5b70c394b1e3b38178a58b0c5c1a152c3a3da45dc1a152c188ae026a95fc3290f5a1f4c1c952bd82864aee8dc8244a573050c15cd1470e390ade15c82b70dfd0e8e1d186fea56f20f43a8872f0fe201d400483f0a2a3454412052b589ce0522959c2ef0cd94ac625e8128a55f456411552ad9062198a955c3bf08014aa60e291dca54f07dc3ca8273254b0cfc1c252a38f520c02950c5ed080147ae0d591eaa53f03948f25185a30a1e6294ec3b707e54a6e23c8400a5330134053529785de0afe24380da85770afc37d82baa52b08ac1028648a527015c0545291809a4a3e07680a8a51b015c945c0f1014d4a2619f839107094a1e04c873f24cb1ccc03a525581e202a291fc65705811d0e04c874304dd48de37492338fb60e521e2c3c507861a62918c1b9107948be02b82b90151487e02b91eb81da029a8f2c46909214776177838ca3af0cd48eac7b70f551e96164828903ea1e9413751858f0e46aa8a2c067245d44ee36e91dca25b03a42485119811648ca391c46b0e451c56034871484db0224136488f81ce123a445c08b24a9222603491e4910f11b48ea4885810a487a3dec6dd0f79220e351913a90fb03e4896487b80e24992439c465246d21ae042923e90d30b448eb48678dc247aa430c6dd2309217e036914480eb018c03a407b80c601ea03bc06300ed01f6031807c8a3f1b7c28f451b8dbe146a28bc6df0a2d174e34e85d28bab1a742ea4177810e05da11fc067047d0276042809c84df02241374179810e05e20bdc08702f50fd603483f487e701a41f94099810a026221ec08b08790fc603483f087f301a41fc43f780d20fda122c0670489090603382408487019c121414980ca05220a1c065028505160328144828f01940a3414180ca050221dc08b087510fe045843e8137021404d432d8d420cb2195c6a106550cbe350832e898f1a7c26344c58d3e1312261c69f09850ca6350832884e70224139444181161102362c69b0d891c0e36e870286871b841a1451d8dbe147228cc6df0a31217636f911886931b841a443478dc20d1a1a2c6e106891b2634d86c889831a7c26047058dba1c12384c6dd0e1109c604482708baf1a742eb45cf8d3a173a2e8c69d0ba1216e4398866909f21cc427481790e6205a3ddc8730f75215e44188688ff7220c3fd479f91061e7a3bac8830ee91c66435871890a721ac429475790d61d5a41ec87b24611c4e43d87128fe721ec42b47dd90f61fca3edc7dd0fb51f1e3ee87c68f6b1f743da47938fba1e4a3bdc7dd0ef520ee41e883a904b20f4412480f907a203a3bcc83d0ef1214643088508ffb21843fe484790c2211a390c88f0e4107f644781fc8f9f1f3c42f48338f9e20ca40ec7cf1039201e3e788068fcb1f3c3f248319062217242ac83110a91e064188780905f216c417481b90b6206a38bc87d0e2d1f8643e87e08eff21f43bf46e991161ba2440c8890dd121a644086e890c7221c374477d910a1ba2341c8690d051c86431868283fb1df40fe40178e42005a38ec71d002d1c6638c80168e2f1c5c00b47138e26005a942c341036e0b4c1be51ab80ce46aa8e1c10700ca470a8fdc06f23f547b635091eca4331b7c90c47078dba1c1a8ccc6bd2331459604891648db71a8c36d51358d4644d28abc09122ad44de35191368893024c22440ad811a02b2054c08d0151179635285e4a23701bc88d424b80de092a124c06f04910936037824c850b024414246d58d461b52269c6a709a50536036814c8157023405545e38d4a178a2f5c6a50bd5179e35285e68bd31a942f444d98d4e136226ac6a709a9134635384d089af1a9c26b46d98d461b6236bc6a30dad44460479110831b023c0c6418b811e062a127c06f049d4a0e17791e8a50316ec01b47a190c21e8293fc25105f9486e0db80670666486a200c071080149f62cb927b838e16023e6c8310f991fe63e787f88ecf21ec3b34235846a091293cc08501c20a4c0228098848f01bc0188246a4ef0b0c93ac0ef061d49ce01983eca4e3087488f51a180de4682937c1ff24db0bb43b6526b8386036a934c03507d9499e0ff82308f2f030c06385828e9b1e5c13940bd8e9a02f2932c0fd08f2036a931c0fd24c311ec06d4a698062009c0a64a5994b20dbc534525f85c60c3a92ec28705f9464604491e28e8f02f48c88746a4b703e406d52598fce)) (q (ReplayFast.packedGroup 6 0x153496589fd0ca21ba43da88b712591a0e34188bd901e1302457c54b268922a60f48a0485330784486894b053250b434d86e1117a14f445786e90f6a256c46188a9116f08848f648af8126024432892cb11850a660f088a7115e1ac434d86e1011a024445b854509ea22a4363886f0f5a215c8f68299051e3ce2457c1e1115d252e486869b0dc2152479989b312c2252c43f942d22de255c0b9921912a126ce7998549121a1a6c37089b30ca2215c43789f1221a13cc4de49f1921a1a6c2a486e11366194442b886f0dd21f1c18e942d13e20d140b9910d09e6274a4f8d42d1f2605cc4f84f93a85a27c41bb890d0a921a6c37089b30ca221fc8b7921913d1276e336864a93671ac42a4869b0dc2024c04889b310ae21bc36384f32596276a4d9c65313653cce2a4890d0d361b8427a895b1e661ac4363886f10ae19445084f3b8cb61c12799c4f50a921a6c4b0885710de1b1c357895092b7024c04892ca914f229c4ad890c9e4f0cac757c7b510f21b1a4adc3ad06be023404882c105761964a0f491d89fe1342489c5d111db211c3d848df862a0caa453c8a7130d2376418874e91af1a6c1bb87bc914f50a419d8a1f050e0eb41d08167114e235c48e942b1e4d235e065802d0eda02440478f931faa3f647ee8eaf0666235a453c1e103da229a46bc25711b9229e1d083ad019600b43b682870126023400d80910456229c48988df06824b2c46b88ec92271b8434d88dd12b62584489854904323c8e89f91ec91bf0a1c00d802d045602340488f9911be025c7998f2306663cea7f7d42d13e13cbe06680c90126023c2c085349e5321bc498c7ad23d92476046808f051a0a2479448a7850e006c016822b01961db40468091115e229c45482191e4e3e641a088ed9e5e0a2c80048d791ae086411088ec91af235c10d893091bf237c10c891c9367024c048865113653e667fd8f9906663fbaa17c49f098550b6049808f0aa650b27e9c4c306563f463da88109e4f0234048808f1e4e3f441458fd2a85b12a429b542b803600b41155429819200ac0a65427a64e0b0aa12c863108e173aa11c9f906ee255aa10c2c1019602fc187532b88d64caaa0fc01b005a08c2a0ed4150d8926ce96589b2a8371b8442b54198c5623d2a0bc7c10f7150063da9400a82b1cac43c4961812602443288960a8270c5c8ba54118ac21462a07c03b281b01dc90e886a92c34b2c4b0540b8d620c741b39180a813216c4495407819602fc1855365a6ca1df2a02d3850981500e42188570cee1742a00c8790d894ffe16f93f6a7fb016405453fb8d421eb442b8299065d4fe604482c90e9d4fde0ff8248a7eb16049f9c0c30931494623583bb07f2494422053f181fa12629f7c06703e61c4a9f6c46f077617ec1fc53eb820e47329f4c08b08da20f29f3c26320854f9607782a501514f8e0e5834d03154f8607c93df838a036a9eec3ad06114f6e07c93d9838e036a9ebc2dd06154f5616e82a3050b0804142488d911a21b29e9d3c301b6023c1aa53d1889e112c78953cfa30614629e6c4490c953f1e07d80ed1e313f167e28fc70be63e929e5c44f01354f260da810702ed4f1e91a8490a78b20ec44052b180924ac29e1c09105ce036a9e0c4bd0eab1d5403b53bf8202041c78247558eaa04a28e6c06523994ef602f85df04614eee0fa828d24254ee616481f5051209ba9dbc4730be20fca0e4c1c9022205329b0c1cb069a4d828b2c34d22c94ed61b2826b069d0c4615a80ef01510c2618880c506114ece8b487d4a7630ddc886911522f54ebe60793ad959218ac60253ab8a1e1b6a9d4c23b20694e9e27785652742202c9d2c8370b154e8e2d585d0a743127427784c2a73f20ec44b480d901a224a9cec70d0dfd4e6e2ab84d0a733042c0c5539789a21a4c2f1539585ce0e329c9c4a909a14e462809380a71f1224336538d81e212629c5c70d06761b5a9c4c6d50d1a17929c3c3150f6a0ca29c2c80f11014e0e29e858aa703154c25484d2a6ff202c42185cf0cfa13029bec54b07aa117a28fc56d0a3d4dee25484d6a6f30da41a3537787ca13629bac31506de0cda9b9c27d229d4dc6278936709854dbe2d88642a6db0d941a853698aaa4da29b5c80b0aca20dc2c45369830a14ca8aec3e522b9146e2b0851aa6cf203c43b86c6a6cb203426153638d561b1a9b0c2e707154d769ae832aa6bf16d42d98036a68315249a0535d8cea1b1a9adc35b0dfd4cee29f933aa6b347fc1ca41d983ce076406d5357826a134a9aac12303354d4e2789344a6a31a1c322534f84fa19129a6c6e90cde1b1a9a5d1f70d854d2613e834ea68f0c5c1a45345a3ee1b1a9a1d33d0eed4d06043808503314cfe90c8823267b21c4363533b893e147299cc0670fde47648d6874b001a090299bc08d01da036a99ac01d04554cce02c80a6a663016c11852e781f64b9a997c73d0fd14cb6131932b877644461f9925900e914ae24281c1222214ac0f3857aa4c3071c07d9260a6530194273888722920522993c6a504614c9602080e504c601d2991c5b70c854c8602083f324b201da98fc01d014d44462959110a63b17c4330531b83760ccc0a053198bbe0fb420e855309a54c5e08581c1033e062a3a1c2d103ee1d0a98ac0e3008e115c04e52cb8caa4b2a989c72f00e9461616881f706820ccc8c2531181fa) (ReplayFast.packedGroup 6 0x27c632b89f092a30cec4a854c586de2182a61c1d323b94e862a293a0a5cf071c973530181e24c02435c0df10d54dbe32a936ea917180ca4554c18bf61c52a5fc185297b14cc34b8354a977021c0449346a9731224a5bc2e901b552d6110829ea96721c436254b1830a5242a57c6f90dda134434786d6a95b1ad438154ab8c4e086c32893a2a9530b7c12654a78062007411854a583fe092aa51c449259552862d886550bc9527e0728714a93b0edc1fa511181e202aa38ad1110e293e660fb8f98a937016c09d54998aae134aa4bc0f5061d4a1e01d9286a92b07cc16b823ea53303ac94c5493840208baa48c4a90a65467e355919f0e0510ee1dc844b087551d61c7838d06b20d52943c0df250d3fd67fa825728e9523e240852d0afd523613e82bca9171a34343869304160b7c1244f2b8c9e173a4eac6ad0b563cac36249c193aa270427989b893ab13d427889d4a84717eca1154898342029aa43c53f093e1302a42c703222a1b1aa41d1ad04814c362ca930ca90314b40c6547fa2920fe2452c8e1114a048c469547d81a2033c1c6547b80da05b2a3cc1bd09ce050aa3bc1bb28a106b60d686fea8eb094c80154738d26135aa38c293013951be2d785e2a8db1ed4197546b8d5e1b1aa34c6c528cf4654195546581ca095c165883d239a1cbc0028074a8c707dc8a254618ca2088419788ed0bad1fae16887eaa8bf22348f8545da802237a74ccef908a63a62a2dc62113b950be29f942e9d5f3abc8f7545984a6404aa2bc675065507ee3d688de83f307ec0fc8720a8ab1ec43c882669dbb16bc2f24ecf9dba3b3aa29c5ab0b9d514616b878a8c3f1eb4197461b8c3e1a3430d544f8d561c0a9f5c1b527d55136437944b8f5a0ca2a24c21d23d9511e2a488c4a88b15142c55111802a001c888544387b64afe3f0873091b3144446c48bb8ca222ea8e9c53d227543f6997809aa1ef196437f48d9a1ea2362811d1d30e5e08f441e492b893a130246cc8d900de01ac00c80271dfe417c478825304b6408c88090f704612366478807100de01b446c870d067643d482086d7216a3eec35e92be91b32364245807100d624ac219863521f94afe26f9442a2070c5495f50f78c6243f2495c8d900e201bc87b9445125643d482b492b891601c403584330c6e440c49584ef1245440e00c802704620304068830f00de01b4a238fa11fe2137c881544780de01b412e89df1f2f137c7cb5321876e4c82a22c06f00d643d476650f791b2122c36080d1018201c4037806d00d6006401384330c6e08c41879445288e43dc7535447a88a1194037806d01ce511c7cb84df09f2206c925544780de01b412e803f1f4201dc26f8735103613e2a22c07100de01ac7648ff59fea097481648d9a1ea2362881c21d13b143f64b2823b142943b612882531db13f2647683289def1e9c17e48d9a2060cec2888ef700de417c0368fcb21fa277c75680d1019e3f2446c8333071a43827e4c25725fa425277bc06d1dee3f2406980c10931422e3f083d89def440c19d807113be137c87685111d5a23c4037807120ae034412b92fd21153ab6038806d00d63bfc75684df1ded41361b7904ca207144487a9102a88727744a6823b11c9440e8658071216a01b47dd90f789be277a87ac0d3019e1602832d0f520c6415c2f89064a1eb440c87a85f321ed440e2fb85fb220551061b78861287f0e4ca1ec7db11313b761288edca8770344060830e9ef3155437f4e9d9ef23a7412d8f64a873095c1298ffea86f01c403794358b5e1872a19c25720e9509e37b9426a4971cd43f6924a8e2b1c541205431a2fe0e52543ca8709e62a42a15c1f328470b6412053c58ab61342984c3f30176090296cc48f24cb4994401529b804200a4017803522161352939c7e30fed452e2db864a9ff70f042244fef820606540bc4fdd84161db27edc51502f50dfe0df82db06fd3f660da810702913f5603281bd0e9d3f4e296859e9f330b441224115822a05323cec26f0f3a1f3c33048dd91ba19827c9c3eb00b617a279cc6af0d62314a799c06f049200b406d4f2b90de210c2e7481f903e0662791c70f22952836218929b0869281633f832c93fb19cc33a8fd293f307149e148c98b5e23224f8c5b104ee19124f4c53d0ac2145a4edc3e107d200da4ebc01d24e5274e328821b05ee0a824e1c36f072926f628193809367016405649878126024496c49618d423c8a4abc23b2085254638685090dad22a6984807485230a444c34813902613aa148c8a711521c3c14888d1125b0334065809301221a3435e89da91a3143c36b42918522287a464c6330bc522a614888a9143d22ee10d85d69153078446888bb1152234445388c9019a032404789d30af624b2454c8a7115223444e989d70ac227a24a5c2d1107923460f08969114e033406580c9011e23242bd838f12963f9c8508377284605cc468494b929627ac2b289f89297157c2b68a0c925b05cc7f348c3805a1db2454c70d1152230a464c8a91191243634986489193229c38688c38a221b5a45bc3230d3122a606680c90126023c34785810a710a669e2858a852325a4a1488a7121a0a6445488b711923fbc34d80cb011a0244016808f0a8605cc18e86e11fb63cac7ca82910dd21f1c1a283330eda3f5a45bc90d053222a4464869b0dc2024c04881ed1386))) (q (q (ReplayFast.packedGroup 6 0x58568898f3aa9a71a6ca695613a3621fa2b08d16f0a31583e288833b226d583602c81b0ac17276c2f15609abda14dab03d5e5272b0d549ca8350ac0b550446c56038a8e15145eb560190ae224438455ff8a9633faafec54719c94d4e2d485e4a51f0c548ba51618dda17aa679c6af26a5337e6798cde9a3f45843634ce1a51e06c266fcce10a8e14f466f4ce199c2150468f5345a69a1ed4194867b0cea4d12a08c49f282157ee18a86b1066957e617b8392a8f701aca3d55f7811e008caf444c78a8a131aafad5e5069d57ce35595a8abe315942b08d42abdf077c9fe81b0abdb12042c055eb959218a460551f78d3647daaf4c35106a60244af255e7811e02441a955e5863e0c8401b55e3811e02340d855e18d8e30ae35886af185545d63509174a69b21e49a655df8a120cec89755dd8c621b62aedc55b026a141c26c553989361a04a9c543fa87e1c12aecc219065152b62b694acabaf54b41b7943eabab04747935539aa72135aae9c21123bd574689e822aab9f144489a55cd843255daae5c6b12ac5563636f958cab931f4c1cb55c785260cbaa76d4ed0cde19ec79355c5a3e2512e88f886f0cfe512a7e4c6751f91570e08e84ed2b83544436447778d421ddc3bd91690dd256fe33d832aab7b15240cb55b38ca256caaddc4a50a2d34fe2b08d3e99eb151c29e8cf4ab730dbc38355b78442087455755b5ab6a150429e8d00ab6b35a42a38cf8940b45a450255b38442566aad8c221043a2ad26a7c56d0ac2353aa76c69b29d956be34d9344ab5b40f412b8ee2ab5733f42a08d62ab531ab43578d5aa6971a6c9a555a78d2a0d3aad2d1f30d8d53b6ab1877d0cea53b2ad1c21916395686489832eab3f141c2694a919522151c2a48a7a9473153c51c4a9199fa153c5484a51ab3e2f742a78a50ab3f151c2a48a4cab3b154c254805f00b6135a9b6d19702de4db2acdc6a1270d56661b79124ab2f1a8442b47278e4e1b12acac36f2205346e2528d1a917b194442b4849917a2122ac9c221043a2a9aaa9d5530d85564629f854b19e9563e32783d52809563624f94049a9315b46a44cf38a7e152c2a28cf2ab1709ac1614f51812e3d42ac4c6850d0e185aac3c21d156d56162b28702ab070c5435c8720a3270d948c95531aa6234a2ac0c8ed065d55fe2b2913aa9ef53dc9d054fb8aca53ea297c52f0d31501634f9404aaab5554886544d862a5134363557d8dba1ba2abdc0950339559e3569566aaf30884abbc315065152fe2aa835d297d51b6a3686e8aaeb13c427a8d48a70f4e1c374557389ea29fe09189fc94ef55ccaba8a770a8e29faabac5490a9e3382ab9c54b0a8a153453c557180ae029aab7c36f246d55b617882bca9af13d44fec9fd29ad547e1b7951ea32b4654361556b824627f4aa755698962062429955678c4a1b12ab2c7b30f6a203c37486790989275632789d4a9ab048ca6a84c4aac71a849a2552faa5e35f2ab0c5650531557e06c838caabb07040e28352aab7453c1a781cb031955663ba87d2aaaf21142e85555862a5132aa9c86f1042441aaa8d1ef06560c5460e554faa221b1aaa6c0932216134426983c1026200daaa5c6b50ada44eaaa4d39f0b11551e06b838caa8b162c8af86c29a7f159469f533d8d564cf29cec35f2739550e34d869d180d53d61b394f4aa832884a9fca010aca277aa9ec69b0d4224e2a66c6af299954ee0e5838aaa7304741955537862a0cb2a9ac6a30e161bfaa99c2f1072d488691086c6aa6313cc68a552f89de3552a96c6b706de1c12a95c1d501b554a68bb92c4a8271b843509412aa4f083410085e4a9e353c44495525a2f21c12a91c4f117e9535e363886f0f5a202ca6b5521a89a1b22a8fc7af11bd539e36e94e6aa3b21bc364545790ae1df4437916928ae1b12a8dc6310b5e545aa8cc123153151be318946ea70b4e1426255178d7a185aa8ac7ab0651544e288842aaa23187c437516d893e27a4355916caa1f048ca85550d8ada352aa85c8df27660e5aa84c56d21411d1e0748746a4e318ac9385507872e47fc3625371893a4dc2a82d1691045540e0108230a2db45b436255018d0a1bfa263c4f5098d53fe18282c4a73b1a8c9ce488d911a1b1aa7ec369192553ee383939f288953e631a8618a6e3048c3579370a8cf13c4a3354f790221ed446f5467862a048ca33910ca9eb4d6488654f3845217a2a78c87123e153be54e81231a7153b68b4832aa9d71a6c34f8beea9d3070406d54e790ae21bc8f854e58bee467aa71c2dd061d538643786c2a9bf10343108638a9bb042c09d54db838207baa6cc2010461535e26194d58d020caaa69c6dd0d564d128fbd1f70d91534635586b11775533e27a84ef17ed53362799344a5b3039c96c53b18d6e4ec2996c46b26594c6602f9318a37b06dc8de474d836e1d324eac62513a9509e3799426a497039c92549578c52255a9fac47b27e94ca60de9328a63b11cc98e4611890e1842a46c46922591c8e0738722a8e3195ca464045808a51c27edc1b91fb54b0607192c0a7c30b849f0451f894a147a28dc53d0a354be607192f884db0b4c13654cb88de1102445c46b1115222616a8888910f01a44434885807622123dec69b0f7944ce29e9132923b155c48e54b18aa652c2a64c209049510ee231843aa91f0734a475481839a5202a63c2e3224d) (ReplayFast.packedGroup 6 0x51361b7836918451c261b4834324121c22a1bc7bb11254aa62ac9534a537144436a51798d5659528b6c1df2a55344ea5e902904b63b4267cd1ed06d254a266fcf2923e1305e8bc952c8d9708ec8ad410d8cae16c436585e5044e178c02f8649078233e4241809306c61a9460c855525361bfc388810d182d30966388367195504362aa85b10d4a1af433594370d3200dc0868117036214cc0e39336982f33e432b85b10c921b2c2f185e500be089c60c855507824a6c24180930cda034406a80370306305a60cc3c1116f120c22446cb8cae344c67c85b10cae192424185df0d9651bc30281a90d4a195c1b187110dfe16c43248555089200cc11383cd116d1b2e2d886570c92120c3368229044e33e42d886570c92120c049865b01a2035417186cb0aaa111c01b81830962305e2c085328d970d8c32b82c10b62192421b81a9089200cc1e686ca979b54148f646cb844e188c35283230d321aa45e686cb035e0ada5e6c2110e220adc2ad8bcd182e31bc66f9576982f1b1443787ad23da55dc60d8c19184a45b460b4bcd979a303a67cc65719f2344a911c5412a95347625885329a371b148f895a89a270d8c16182bd0142497a67cc1a90d4a195c1b185590dfe54d42d886490906024c32d8211044e08a467c85e30782112494d8d131a3a19ac68d86a9255251341f29222a89b31bc6cb959519b1488ea2695d722060d9c91155d7989a314c2789220a89b331c619963d19814aa66088bd32bae2eda94dc48301261a3c258803701a250dc3364d1d86c6195c2d8864909060a1c0d485592a6a1a9437f8227045233e42f183c108920cf410880930cb6344c2f6866b0eda346c3548d1d25364aa4a5e83e5165a2b645858b1509e25132a5ec25904c63b12954d04320e23ba412b8868a53701ac0ec4d1d867a0e1c6078d1d179922be34d84f1115d34765e18c1115922edc1bb82592069346ea1b81d899f3120c0498cf9088e3474258803701a2346a68ec4470906024c2d886a51a2619ac3028699064600940ec4d138ab2120c049866d01a200dc0c1859d0a6533e624185b10d4a112401983cd06461a6430286be99bf1eac3da911310f21b146378d972a5a33625e6cbc31822235c5db41a986c616c432b827d0c8a337c0d481850aaa52f4a618352835316c432b827d0c8a192424184490782178c0148093179a18cc1b1866d256603140d48352979b2f3466f86a50b62195c13e86450c92120c22483c106c61bfc388946f0b4a4acc68e82c0979b2f3432b85b104fa1924322848308920f0435283cd06c61564a9a86ff0052024c2d185590cb6134494d8cf906a605bc6b98d971a4a35725e6c5b10cae09f432286490906024c22480291a264aa417181d897672f341b78bb2ab6b129428e54f1a9e2513a954c27d0b62195c3228649090611241b18d130052024c1608d1d25370bbc0ec4d1d83420d4a689c6570b6209f43248645090611241e085e30052344c0628d1b8c6619b2689ccdf0b62195c13e86450c92120c04986c106c61a94388935b03524aa41a941a986c605f40d480db05c60b0266fc5b10cae09f4322864901261a94b36966f0d4a59b413e85b10cae192432284832cbe59ac34b8363012610dc32d8cdf089200a41e0838306a605bc0be80db06060b040d481a5273a135cada8d731a36147441288971b2e59546a7870299bf4a6c13e85b10cae192432284832cbe59ac34b8363012610dc352844900520f042f1838306a605f406d8303058206a40d284d704fa0d8c32b965f07060d4c0be80db0cd657cc31186c310de20840b7966d0cb6337cb16851d26761294689851b1a3958b6af986c310de20846b3962d2be2467a1c1c381070559beb2f8363030a1554a5e835321ea3e1294dd29b0d4a443cb36c6570ab23c8ab35c09306c6453c1a7817d030a0e0406d80290891597e1b180a1060a0b0294dc4ed0b62195c13e86450c92120c1b186a50ab61bfcb2f8363229e0d3c0c283a7058211240d28ffb2535568611095a0acd318ac55956678c4a302ab32c56d17e9571611095c4acc7061429b528785264a1ab30c0c501860e32b2fc69726ad59761f6842aacb70b841c656599a461504672565786de0e4aa32c62b15e142168428fbf1dda412c03281bd28c95846b08887eacab1ad435b8c54aca71fd440056518d7a1c2c28593cf8c6a1b52692c6b50ada12949e7870299f333e429f854119cd33e6692854b19f1346e24f8d1aac9f156c269564d862a5934ae554cd8d365332b26c4ed09a604748ba4fc99f921742b25c6810a314db6437886d1042444c9b68518911b1aac446564982de4cfa99ec707267a224ab23c4f309ea2df2409c81310d92bb63158aeca67f13cc99f56458c562cbab21c4370a2d59063158ab6ac7f0c5435b885aaa3b13d42a2869d268a215cac685cb2a3958f6278955497bb152c5ee563b9fa21312b1cd6110f5558de05e882f0ae158d635a84a50ada4f3c8bd55878442561ab18c55b2c6158ce2af8d5eac6325443479626ab0f561c5a1562f8ce62172b16cd752432357ab15d4c522f345e4abb56298d6a1adc5d95627826a1424269562586de2edab11c5451a615886359913aac3f4ecc195561d847617f21e7c3fb079d0afe03882beac370f242004fdd85da3f72b0cc5e300be08aab0bc6c7222a1c1299fc6af267d)) (q (ReplayFast.packedGroup 6 0x1af44b68511127925be85985f7207d24f62b28a1900de01b4b5f919a922f28044d088d9134615944c848b18052260c48b893d0aba2804354868d0d1e26544c889412aaa0844363886f10160c54aaa8f27023a22c4829898c91631514091892b11620f449b4896f0dc2533432685cd0bd2266a4caca01132a157c4c84983927a27d449e80291305273645c936912f1260e89886a90d8e21e43ed83950aba1a3c9b4896506ce260a4a9c54710ad24f606989df019e160450086a90d8e21dc41d8f552d4600a4348868f139a25b44558ecd111a0da44a3893d0a8a12741ae936926da254a4e6cf5514021aa43638877107621b488980290d1e531476694451399163e43c87db10ee20ec2c780e9072d129e08084a709d5238650488e09eab280401486a90d1e56944c68ecd8a0e4d5c89849bf93220dbc4a649758c8a09ac9a346cda14a17ec84d423d886e190a014d4471d9a550450086cd0d5200a411e86c710ee20ecb3a888d06ee25d4a2289b892eb1a44b6189bf12ea14f4252835926d908f6b6289468053034c06785810d1e0304038806f00da01ac0308029004a0064283905f1f963bfc87793570892029c0c690f91eaa3fac04583bb08d600ec06f81b500ee1cbc3f3875b107a0fcc11e91c2a88f1b3450084f313bd4d5e2ad93569d9b3b3450086cd0d1e575427684f313824e4c9c089e50aa60f9409a86dd134e2764a23964d1299575676686cd0d525b1cb65896d0a0e0c54aea9380ad975b1c06980cf0b025504366888d12ca141cb64c06f00da417c1998fcaad8f550450086cd138e5b1635486c72d8715148f95675ab4a27328cfc1732431418e09188dea0bb156c09a959e919b141c50089cd2742048c0f088cca0af048c08e89b920a7141c9c04fc3863a0cd27d4c49d09d13b363668a01124613cc06980cf0b0224ec2b28ecd00de01c482b806d1f862234199890e9d9b2804491893b0aca034c06785810d9a13cc360806f00da5b0c82f8fa92cea418c8cf847300de01ac7668423083a417482986bf01ce17b499056759246139427986c10c46248c49d85650a0e59d448f56c38d52243c409849d09ca247c03685071f9553962fd94e490272234199881328d55b0603683331f753e9e09181e111951b367d386cd14355ae624e854500e201bc036806b20be3f2cb5b8891112e202c41d84c10b120f44245842cad6f1aa48bd833312d559d62a2807100d65adc4488897101620ec26096750b115ade354807100de1c0c32d861b0d7d27d650089f50aca15844e846cd819e01ac01280192c1e5ae4366519ba33623e27d3ca0100e201bc0368a1b11b21af4b5d850513be1594b5f8a1911f208ecb5b8fa6ad7f01c4037856509ce137450c88f904764152b5eca270aca278ab5dc94d0aca25b2b26c64f2c9921164228f2aab4b151427a95a4ad73078409d53ef9d8a17ec7705313807e4fbc98956b789b63e92b5ac31d06ce0cd2b59c86f101624aa9a4c35b269151ce32c94730bd15ac69a7827d2b4d4d3e32b934eaceb0f44245842eacc70f944644a079382272c2778a06a497119492556278aaa598aaefc55b2c4d572638695dea8e30d6ca38404581c2011268ec5551a39571e32c9674992f1b7464b53938aa64e4aaa1c6a12a85408e03390228e3f019438f530581e24c12953c2d1254d4fae04393eaa7f701448c54297ab8e1b8c14b93fb2b91571e42b877d0fa645a4ae38396917b1a7445e539f8b124e7c8bd54038d3a500ab57c3050606036ab56c5410ef95aae09191eead5303ec8f456a78a0652629acd3590d895a9617193daac3f587cb3956a38a92162aa7fc56110c1028605094fead435954185569f811e024c29b569da196139c859569b8d1e1a4408d55f786ba0324065838d2bed16ce2d983e30bc5563629f958ca89b5794a2656998a8e5332b4bc4a9095a0642b4ac55b026a578aa26d10b289a00dab3ac5b5044e179266ed67519b95a4e81a82531dbd5a4601b81812bd154961b4952523d95a160b79684ad1f04d44de4c978dbe1b8464b568d87c612ac26b46758cea45eab45c701201d5a26047809106a95a060499680ad0f074c1a8568584d64de25a2c36f06d22d12b41c369068934760c18d1cacab0b741718644a66b16c42f296552583017c2f1508d808e4b0282cc03126693bee82c8efb04ae4232b40c3c1006d35a60808142879b0f34224410d8b6204326a2cd4f1a8a15946b4567f86ca59f63d78328acf73b9483d8257207d53ae35094eaacf30bac12453758d6e4dd2b3bc4e727d559d6656836718e559ce1b48394ace3111c9b7566fa13e432c38090ceac5b55dc8ea937482ff05fc299544daa0a04c40c08159023530d6a268c34a87300f403b4af38ca60a82574cadd15d20d9c5794acfac5a2b3c5684a0994123adca1c8ff2acd70bdc14d56558b62192491285e49da306fc84f4a0994123b42086c10d0c8958f68448ef104ae413ab16c36f06ee2b7ab0bc2ed04915216355961699071aaca424c3599060ddc61a55d7a07e40541298ee4a413060c29b434786d245ec9048346941309741288ec493eb28244fa855f13c925f64ba897d09de25e2ad4c9cd09de2792a95cee920fe095c82155058ab6442c01b813109a552f60d881d5032151be1b483428d9b1b3c366814d02d93b4681494391da130a663b83771851) (q (ReplayFast.packedGroup 6 0x1f943a24e8780a208c41158e5f8cb2178a513c3630cae4aa250cc5af0c621792509c20705ca1db24fac0f5240127ce23f83c708012776007801522892766171923d0b49274623a84690b11139632a84e4939b0194033833885730ce44cd80650571272e176824c937f26fc3388fc8937f512c36249b781ca3bdc03a49a78abe4e0a394c72928d508ce02f92690465268e2318490934313cc99e499b866a0ce40dd8142932b10dc32d826b0c8d2646a04917a931b1204224482b8ae205e43b4882a912b442c268485190a222524c4c4470a61260e34d854f29cd25f602f96808a171c2c28586d48a3345c428c497989e25acc9b149638d6e58b24a0c5fb0be642da49ec2cb293d249e0e0808f01f6473a47cc1c1031506b60d781ac91cb018c8e3420b8416092a46cc401006a092a466c1bd09ba35a2465c47125ad22e623284df25ad04ae3ae91b1025522c604882e501b522ae23583bb07e1228e22992f6913f0444a40489d807a4f0241ac3a9073a1bfa2d6c1bd2569163e1db84bd07b1162e0788477014e008422444e58b62191221cc553292108d6072807483f7094c9894029805224ca0fcc3e50cb22322014c02903f610e44ef816b09da2804a35886d222621bc40580d3019e16040fc82350b16233211ac4ed03f22804a35886f1016034c0678581119a01c40378565190642d4820865b29ca258c2db862083f32804a35886d0d5e1a6c06980cf0b0201c4037806d00c216b4b5d889d12da250472f8c83111a3eec85a90410b1e0b6c239837109ca53940fc82348b5b2804a35886d222621bc3d686af00de01ac2c589a32aee084491082f1141223e22c5c06f0aca239438344a78b6e4d3a21cc4392c0a278a21cc1fb09da034c067858114025814a9e96bd127210e428389ca8873289c35a88a300c2151424e858b106e20e4405881712564e8427584e900923e9c25389a1115624f20fdc1fb01a6033c2c08a0100e201bc0368a210dba10e434d86ab0b5a4d8c4369113106a159438390ef20be3f2c7ae96c905ae1394a728101037605040fc92ba906b10e451085ad140207ec06980cf0b02248c41a89f5270226e42a2936310f21f6c43b883b10de202c038806b0b2227f42459057085a22e41e881e10982264424d9673139920d6038806f00da43bc82f8fcb1f22320c44694e508e60fdc08081bb0fda451c0a145ad944210e4355869b14021b740fd807100d613cc4e0938113ea274429e85ad07ca269c4ec864f22fa539c2458623086516b6218842d0c46122c362915f0b1910e65008a210dba07ec06980cf0b0201c4036883513be159427788d91d5a3d744e5953d270227cc29e843906ca16b42c68837104248640b7889f2bb6135426c88cb0d2e1bf40b983511311227e1f289b71426193c8be45ad927213bc4e5807100da01ac00c8027091610b41f28a1311ee08c410e902109be3e7a21cc53d007a228c038806b00c21c1cb1a8891112e040c42188211076441c899848b01ce10cc21680770c460f441f2872f136e284c21c8f2b0b5a1c4a41aca2103f6034c06785810052280441a89e311b215a444f80d1019e0304037806d00d64e2c187838d137e421241aca010dba01c4037806d00c2159435a88d91d5a43bc82f8fcb1eba3a1c451803d09ca040445589cb270227cc29e858b106e20d4410911303f2441c90c870707760ae490d48ab89ca1ad42b286dd0a8a162c41b88351016444c0fc892b0e0e0edc15c931a83f7288406980cf0b0228040fd89df0aca2364503815f2195204e2a294d683f700a445589f511b2204c49189e3129a22c40fd48e5ad8241020fdc11d232e07ec44848b1929a1aac08e80cf00e201bc012836506ee26fc4bc8359026a063447288df06a21eac3da8695222621e4a2786c50cb618a4a2d4813915627d446c953d01a6033c2c088b1102627cc2528a010a7a1ad446c86dd023a25ac18a88df22ea1eac326911322de1c8438191070b52245e32d823c902722c475686b514020474067807100de01b401284f321de417c7e584e51026245c0c9818d1fd6470c3b191ad111a553c1299494922f1ad450084f300de417c0368fcb00e243bc2728813116204740678025026a06347f581b5020e470c3ae87691d5e05da458c6b511b228040378939124e13cc25288b120bd22ae50080d3019e1604038806f00da54fc46c89df0d6a22ac49c84f321de417c7e584e51163204c48748ab91b212a49c98a0111562634500854911b21b7408e83e5136e284c3279175062a25aa455c6b50952154c299816f023a01c4037806d09e643bc82f8fcb09ca204c45884a926ae22aa458d3432b7900a63478983132a577c4c188d913ea1a3c87a89950aaa14cc0b7936914025aec45880290d82245cad4897d10ce1f043e99672932b00a48984983805244c445889830d1e13b49ab89c0930700a489888b10d1e278c2769357140d24f651380d1019e01bc4b5838d209922c64c1893d11b222c45138029122e28044ca89cb12d60dbca7d4995916224f44c1850701a6033c2c088d9144e2804347806f00da5ae482f8fcb13965adc44b883b2d4626369ab88ca930722c449e88d913c524f601488b1122e280406880cf00e201bc49e89e30d7a0e34b5d89dd13ca0dbc288909f21ae412c36785f721c524f649e88b12d7a280249eca010aca) (ReplayFast.packedGroup 6 0x17c423280691b7a3704429862d0c5e194498e87cf0fe61d443ff912d0926151c2b384f305311e8e16787a30fe64c7263ec1c91e0930c62fd83b708e60fe2617d5f92766576260fc4d326ae4e6260ec6510c9e2dea5b7cc31194e0d9c6364b5f98d2334c1b38ca296ab2d4c617837718f92d4e1b7836918392d1e618836f06d2307a5a2cb45168e2d541bb8b6e968b2d145a9836716bd30d661a8cdc98f744346344c2d985a0ddc63d4d1386b6344a0bfc55502fd5b1eb638f8708a63c62b63c45708963c5a932c0e724ca45aa933c6a524cd5b160d5952aad873a4473c85fb1c4d5b0626f9490ab6f017c1f6540f81be503aa95c055027553f602c92698d4a1a9c93454f9889645aca23c80128331fd421e537780ba04ea934c3c107d945ae22589a29d831a94353801f24d135f607395b696435244586c6a30d4e2c3459084ef09e62fba590cb0d0d463b04a7e4b0d8d4a1a8c58694fd09e235f410e8b20961b1a9435186a709de13cc5865019960e2c9c2788b129bdf137c26d8dee9ed737ac73a8de1288e5242774c487080138a671485f30bee39ea714ce290be23882760c4f118013ade90184909d67004c1f84ea39d3a406482182531dd13a7674e825b04aa3ada74ecff304c23b12689d14f03960d3a661cd132a550d2e34c834b0c91306e1b4836f183532362bf8f2f01b5313e74e8c4f1d46095c7b54c4fa9f2096474d492d9d8245ac4968eb31d8245ac4968eb495df313c646836719852aee55d959315dd45ae760825f04c209547614eb384b23aca8afc653053d203640694868a47148c8104a118806178a457c6af115d008e4ad802293d744348b59108935f155c27f93768047008c50849ab93d626bc29e89aa93d715042a389ea80475064011490da2be5312441c0930122023c79785390df22432011ca1f00460334017888308015afe04680910dda1bc416154f984b6098c7b248838c46583c44186bd2d7e033406480bf01260234015808f0c46144436a86d90b021bbc378853502be52f40f748838c46220c28886bd019a032c04980910daa1bb496d48838046188ca7c80cd005e1bc42888882a9f31af40658091005a023c1aa86950eda53e2b5fc023019a00bc50f965108015a261ac9688ad7b195c4c35171a2e214728a5c0930122452ab5dc6910d2a185ab0fd2db0c8d3fc618b961e925b096c13182611fe1008e50f80cd0196032401180bf118624b43118511019a032c049809121f21b543768646ad730ddc89d56b78122023c92b56a98122023c1ad8352a4af0d641a94887910e495c7ed56a5861e0aeaa2ad45506595446315821d2a2247c2191c03500660c8aaafd55f0b015a8e1ad82a505c20d540e580daad0f1b9c99ec62b267909e61ad968704f257d2b43c037031257a2b3ac5b1006609f4190934f2596453c2418189089153ce32c83eb29e5599e13e835b28e25936161831b81de029a08fc31b023e0caaa45c24f29161912ab6c6a52ad958be1778644ac5b120c95942918d161bdc3798091011a5a241608290aa7f599c6025491aa7e52443518d5ca92313d4a48561d8bda18e2b02c64f137d575607380e51c8d05160808144961b34cc10e8b0cab8b1ac4a009576ab6f01dc979d2f30e7156a65628bfd04362cf2ad1d5b72b462e52ab6c2af0459550633f8328aa7f1a9c68c553d8fce206259cc21b167153f635286a71a522c1410e8be8a9f7496445553838ca24e0a8d7d1af0b9d520e3f781f30596520aa72c1f305960902a70d25900f5535e3f387dea89710c4a259332a1fb100c2068e6c980f038c455844f21f92a5e35286a3180e048c54b54c18b565092a4fc0e7236d52466a68bf503c6048c545545b8c56354aa25c0f101d610ca2c7c0490b1d15ee37a8689019a5a7c2bd544789be137473b54438cae50f62db8644a82b087466f54098d7258729e0c36722120e4c135956ca7171a9c1b183caa5870c5c9615383844226fa9bfd37f29c14d0e13c914ea67b08744df531389125a92819c3770d6218a47e1941523e13fe60e696869f8708ec7e14ecf8d4a06b432c93fc9d833fe47678ec09ff33fe412b825320193fe67fc825d20651e9e7e5825d0f4d4bde35586512b894b2635385530dfd4aee2b0944ea2c71abc2af9162a56b1be437e82c0912b156c44a5273877210f493983daa4370174268480992561274404434386ee0c741a1452f8a5e0d5266bc55b09ad31fe04882e92d5130c666b8c7f06ee30c290cc4732981473e02083b908a6510c8d4c0df00e9466e35c823b2d6946268848367231146168c2901920fe09448215185a30a097c12a9028a30b3ffc12c8ff28e071584889916f2c5e1c0a8afd43d1385451638585010da944ce66394fd1abd43e6964866ca1c743bc8718b2c95972c9c5658221156943d610c821b180d43be87790f516492cce5998bb504322d32599c21d04362cca87ac625165543be314862b1b15438e6c786271b25230e46180da9f9700fc7e5508584c601f282fc03f00ed415e01d8098a09b041c0a1504b8c5628ea13fc66b04fe1912810c4811ff53fae289818c8f4f1e9c17d4fcb84ba01d27e4c2d710793e9e26f84f69f3f0eec23583f29f2300ec03b4f5d83a204527aac31d06893c9e7888f031e0a3c248c28f0a9def0224164828923513b3616483009d5f40e4199909a9d5b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c9508f9881ef337478181bb06ca09ac07f816f01ee05ec28988310ed63c24793825704b23a4c20a8f1e9063121423f8f1d0a2a3c5a3b5c77119ba3c0c0dd80650ed64fe44188033250a3c84b9097238bda19823b5c03308c21dac942c61308011dae790846f0b3e3c5a07bccdd1e0606ec04480650ee21dac3b08733017a1dbc78480f705da3c842348f190806103c2068f131d264c9478f40f788c200cc012802b0366036c20086131e4211a407b476f8ede1f343cd876b0f0e07dc199826d047e0bdc942572180661002b8fc60f08015c7678f84071e255c4678b85ed13e54c1e9838f0eade3096c03e54478366096412d8f0d2dee3a4a7edc5130b051fe6012802b0366037498880db08fa3c6230ac4db2de1183e30786150d311dc616380310eda3c2416b8f1105963c340158771004a4f823b8cf0905ae3c4416381b3071e0b6479084831e2e121c78a83bb09123c741688f0b05ae3c4405d80ff067e0d3478285151fb61dc43fc84409b7b018c23393111b794f4601a840113e63ba423084851e2e3c8478e808b288e3c249e882071e160b540ff8f071e3a4c4478f8ca31d26098401f8357037a06fc78197111e21511e2428f1d08c207c49e88f1f19a619962f982d904b609043c688070f9e19929e8c411082a101c78d8e931e264f442c383b9288e223a7ecc2d909ce17ec7ec571b88d211cc2378f191e2a3c5c049887aae3311a416d874aa8873c440dd81571e05483612b8234a3d30b8c8f45127a41a3c2489396db1e19483602083b708e617b41f987f10e72483478693dd81ca01da893c65b1e1e449c9ee82dd28855c563c691c10fe21cbc1f9800900f55b7e16a826eadab52a4784553381120a248d353bfa35a3e62417d1b71e2506ce4178f190366119cb6a4dbd8e960a3e39991b6836720bc78c9311051e3c240d981c3038207146de8f02a623039c6694dbd9e223c149df82d706665c52417ccd31b7a5c641478f09066620bc1478f0901aa1d8c8d6931104ae3c34a4ad1271e1d4c461478f09066606cc06a9451292a46ac0728f071e163c3415193109f9716dc32086189b831cbc03e4dbd838a3c42571c0e519a52a961678300945f03947e5482f83860704b6f8f028fb3182c124435788ce2392147c0d50eda071478881c11e0a20bc06b80d5019e03246de8dc1041207fc1038f071e160d5c1a081dd22da076c5718a2f15be15240ce877b0ef21ba43ec828f154a54cc15d482f994620bab8cc1c31e0520be74980c301aa1db40ff8f0704ba3c341878e931e1e09741d68f0c8ae7136c4658573105e1fb2b8bc4e707ed5c56043871eae27284c0448f0aa59b0a8c18551e380e2008c06d93c3058e0bac1708f0b1e123c340fb91e304821e343e792cc8ccb0b6412d8461090a11e423f86651e3a3c6478b80e72d9a15ac24957118062073ab87c5f129c20fdab86c0e711c95c2e07c8f0c839f073c0a6570989be05ac78d56d183765bd2a3fc0f924d54af623183b908794a5ea3f8146a3c7008c2fb85f31e2a4a5c79048dd8bda004478c82e51e160b7c78682ed1e42019416393f91062199406c80d50e020916b688f1c80230b94785808905be3c341768f2100ca0b1c074846911b9002e0dd80650666002c3a591e30f0e0044122400b8016003495e570785d65b647845705858e0b7c1708f091e2207dc1998fd9848a46e47ec570385920a2417e5289873e530a3d3c2c905121e9c9449212ae03139cb7453e9837a3c0c0aa93e91d255bfe3f3911b049e3c542f683f681ef037478c80f7081a3a4c8428f1eadfb468c78356fb802600540a191b904815be63f687ef228e46b40a1801104815bde03580f501b55bd604482d30e955bce23e85950b015bb67e396cb88ca118c23384691e2a3c5c78e8f212d9627ca8d9d1b300f94fa60348f0d01d2097401f80750e5e5bb478482cb2dae3c8424484831e3a3c5c9f48c7d837a06e463e56ed9e1a03a412e803f00ea1ce440387370f521cbc3f396ed0bda5bbc790848909063c7478b88ab09ce136c78196f182b23c6ab77cf0d04ba03a4167824f05fa0a2478556ed88c203a491c8f1709063c84007c00f09255bae0798fc71d26097401f96e4add3053478156e7875a3c3ab72c0e700e94c760748492a4ff0a2493f400f88e621cc91c83f7001e3c5c2b3931d1e395b8e03d825b04c23c24b70d1a11e0d1e7616a879cadbf470c78254638112518ab6ecf0b26c23c1263ecc7d1e055b6e12c82571e3e3a4cb6c84271e315b6666996d781d20b6412b9218adab071c78e56d384a20a2443456d18b361602b67d10f165922a6001800d11515b2e0e3848500e2181c78f80230cd65b2c06d56cd8116118c92656cb838e12140f58580ad9301f4749478b8f163c0a98ec4652d9221648ec83f3076e4c7478956c9859e1194330531da04214b478281b5225b3c0c66ec1571e1d003e1dd8f17076e3c4c004800f076a1e8c78f82cf01d2119403487510e9e201c3e7879b0cc2198c2f685fb1e12337478e90210a524c6478393b9049e3c2a66ec0e909260b3c2c387011e363c440b482eb1d264fdc472825d1e0d1e8e3d1826319a73a4c651c1671e1d1e8e2f882cf08ca1e8c1f987ef10624c723d1c2cf0be211943d183f710a71fbc41886608f470b3c2f884650f46216433047a3801e0b3c07487a305fa) (ReplayFast.packedGroup 6 0x3c44199860f0b59184e66e8f030f2e4c443098f1906664c1c788479781ee3c5438f8f210bf60fe47868cdd1e06139c3b8878580163c44787839f24091c7e1fc8f0d19ba3c0c0de80f71e2a139c3b880ff05c61fe43b791cc87f3334c5718cdd1e0606f407b8f1509ce1dc412b83f90bf63c8438f876f8112022c78587498c823c5a38fccdd1e061dc40de80f71e2a139c07f91cc87f34ce44ee83f8848703dc78a8cdd1e061dc4043871f1e1a2b8c1218f1d06fb11c4b3b424384863c44015871f1e1a0df401281b30f0a3c840b780f71e2a00cc00e874908d63c5c32087ca8e93090c788802b0e3e3c341be802503662b8c3e680db19ba3c0c0da808700ca1dc407f87490ed20e3c19f817b0a261e5a121c71f1e1a090c7848cdd1e060ccc3b7471f8f0a3c841218f0919ba3c0c0da808701ee3c543b880ff004a00ac0d982e30ff21f3406d80fd1e32119478796770e3e3c7419992891e211f363c28f2119ba3c0c0da808701ee3c54032877108c2120c24487511e2e3c743f883bb09ce0fc23e5c38f2bca51d23e4d2d11e391dbe1be8ae30f9603dc78a8025005606cc23084651f8e036a1becae30f0a3c841218f0919ba3c0c0da80f71e2a1dc407f81b301b20bbc1748f111e160ccc1a0876f0f9605ec238851306f91e161218f0919ba3c0c0da80f71e2a1dc42fd84730f9a1e147868ae3194620bc74983330f923c423c2c7cd01b203dc78a82431e1217ec66e8f03036a03fc0d982dd05c23c2c78881f72e0a0d041998fd909be22244178f1d1e361e1498887691e324c340bd47cd81ee3c541218f090bf6337478180ff004a00ac0d987cd01ba4c44571861301b63c64786833308f611dc7888f0f1e3a3c5c1cf92a5110d1f3607b8f1508e6090c7848cdd1e0606d404380650ee21d3c8d687cd1e1a5b6c65194231d26001c8e347cd99ba3c0c1218f09105e3c3c1998f1103661f32417c0f7105e3c52309c0f71e2a337478180ff004a00ac0d980dd2622036c78c847b08ee3c749948f168487090c301c0310495090e01891c51e22090c78f86030c12184a417c4730f9733747818087036a03fc3b8871e8c2703dc78a8f2108e6337478181b5010e01943b880ff006600c41bf8f0d15c61db4509874901b23c2c3b4834102f6144c9e6437d8b063c72121ccdd01ee05bc311824305da091a121d69b2d76185c349811a81ef328c749837d0bda090c66e8f030ee2009401580f71e120ccc7888f0f0c2602c40de81b51e3a3c1424283a126c24f847858f0d03ee095c8d982408c273374781824301ee3c2478783331e22328c749861306fa17b43b881b30f921f2c78687cd873e0e323e5cca31d26184c1be85ed0ee22b8c12b88a924991f2617082e71e1a3c2c571825728c503de6518e930c260df41218cdd1e060194018860b23f6284c3b68f1f1e1a3c2c1758ae304c63c440dd80f727f20d9c3d48ecc8c27334c309846106fa090c66e8f03005600c40d987c9018a1f2c78f826304b63c349238f088f97182c3038f091e420ccc12b84691e223c349838f188f9306cc3b68f0904b6095c78f8f0d0c0e5c6c79046138c2602d403e46138c265b2c78c461388c203fc05c8cdd1e061cbc3ad81430486102c2068f1b1e3e137478e860d1e1a098cb7687370f521cbc8e080b508c20df41218025005606cc06d87c91e12184c17588b11e423c447858aa506ce03da3e4c37d0bda090c66e8f03004a06cc19987eb1e224f0c785460d99ba3c0c012802b036618321bec03306fa1002306d2dd01fa3c4492383331e1114ae02092651fa63c5a1beccdd1e061dc407f8461090a11fc23c8f1d1e2e3c640de808b2622473423c8f1926223374781806508c2121478e81bd0ee211fc78b808b107a1cbc26e8f1b080a104c78991b71d25090e12184851e3a33747818461037a11e478c931101fe1dc423f8f1701161c7a121c243228e1cd46518e9306fa3c242958f0d15c646dc842971c8a5700c40d9852b05be1f221becca31d26090c8a387350ec646b43b8860d06fa3c3405a852a86fb1dc41be825b1e3e101c417437d86fa01d2306c257241a0df6003823e848733747818033036636fc3e58f110f9a02c405c81bd036a14ac78e8f051e1a328c08b81191d260df478482570802090c3068f191f8e3c8420691e31e3d090e3b88033036610042f682430f1a201c24985850b010df6175837c8f9b337478180ff02811f2e66e8f0301fe06ec0a0476b91e62392295ccdd1e0601943b880ff006614ac17182df05c20b747908f091e223c2c0dd80890ed61d2c9888f19081a3c7c2f98f99235a1d8c98d460fa3723e62295c025005606cc92d437d805600940d980db19ba3c0c0188dbf037a06d478e8f050a56045c307824881ef03dc786837d06fe3c223e4d71b1e42184c124437f85be091a1beccdd1e0606ec04480650ee20ccc4188461090a121c05e8f1d1e421f2c1bf40f799ba3c0c0dd808900ca1dc401980f71e0a3c9c78b92851e120ccc3e6876b0f921d2c1be846308da0e4478c8f1d25ce060c89447cd88c2121424393f91e3a1f34790528581ee3c1408c8117006236fc307928501b209223e6c7cd06fd4a166df80f71e0a045c08c860f2e413c9e07b8f050232045c0198dbf08fe3c9cb8f8f089e4f11fc418ccdd1e061dc401981f706661dac3cc82728ed7)) (q (ReplayFast.packedGroup 6 0x11cc78f828f260e3c3c78884230832055c78d8f131e06137c1db833303764a5a183c78b1e2a0a3c0d98f190f9a3c5c1838f0b0122493c9238f090f9601b47818ca31d261e5c39182d70f011e5e0dd8780860f3c541478f19060e1fe4784879722591fe63c581b300de0b7c46143078f9a3c5c78a8f19060e1f669008f08860f0a3c6518e9324721fa48e581f705a21c8c92f8f0f1e42510cb6f82e1060d1f3678a8f1908ca328c74993110f16018c00581b30126491c78496e70f963c2c187925f1e1e0b847908f1128865bd43c3888906665ba23e5c1b32876493a3cbc46519463a4c98880631e1e0e7c788944306665bd43c38f988f1b284c8fa82c28f170364a4a4781874a3c42147d6e724be3c840a08f090bf63c540028f1f2dce497c790840d080e3c4c2f689f31e3211a49888ca31d263c5cb6383b9087a0a3c3fb4665880e3c4c6518e9318fa36f215fc25303e600fcb7282250f021cda0a0c5ed2951001600285ed2daa001401181b30be617dc7908f1505c60afa002cf0f028200140689228800b328c749806f1e12096c03680051e220b5c1bf414199463a4c0a0825b04c21e3478441418f163c840118ca31d2606cc3cb8f090cca493c06d8f0b02821e968d987ea8f2f1e5c3c58f210046328c74981b3248e0ffc78a87a51e3211dc78b83bb276e1fc439c91f51e0e00fc03d47a5a6221e943c647978f2e5b523d2cca31d2600fc230800b03664cac03a8f170e5e12043f38f1d2e020fda3cbc78b1e42008c65181b30cca493c06d8f0b02821fac8e0872f048d199616c802319463a4c0d980d908c21e5c38a8f1510f6121423f8f191e3a3c5cb668665037206fc0fb8f051e223c2c1a693d503e63c1a3cbcca31d263374002478b804606cc17180db0366008c07b8f1919463a4c2418f17090e3c5491c87f10e724c443c58f0900ee328c749803f0f1b47d4783478b99465bc47494789806e0efc1e38f1322d63c5a3c2cf0d1e0e1dc616e92cc86170c2c14396de8edf0b2c23285f7263a200c8ec878725a51d8e232929c8c2b3c5478482cb00d24c44230800b03665b64790848309123c5c78e808b077618543a591d92e020fc230ac1bd1e06328c30a8e9311561fc439c807c8e930bc479084891e3a01a4988846103fe081c7838f0b05924fa4a99471f9e1a2b8c12481ff040e3c1c785825f0f49184e9e887d88c1b121430684008c1f4c4417582e505da3c447858f2103760224b8c460da6220ed41df83c71e263c5c23194f88c07002c0d984df2dd10fe612b8ae30e6601f21bfcf0303761e2a121c2cf15c6529478496db243105262d885e8816700fc1678ae3243201d4784872f00de1e540d982cf2772486478588b11e1101ce0398f0d1e3e3c3c23e81b3194603ec74980b304ae3c2417686091e6502ce07d8ae308fa05241238f0b0e5e1e541218f0905da02ca123cca32d91090e0d991c12356055c78183331e220bbc1d092a68293328c74980fb08fa06cc04882e918fe49ac0388f031e2a108c78d84df00fa49644558748816706cc037860911624fdc78593b91e0d01cea638f0e800b008c5718f0d26223c640d98073028221ec78a8f030c063c0c0118ae31e1a4c4478c81b300e6050443d8f15016a02c405980051e3a498c23d806f1e12511c2fb96fb2df20fca002cf0300462b8c78693111e3206cc039814110f63c5405a800502925c5c03785f71e1100163f687f1228e1ce4a3c80052dc505067498cdd1e062b8c78682df1e120b84788833304b60b8c79085f305ba3c2c3f591c10e5e1e248a380b10282001403d4149836603749888f1900462b8c78691e91e4221ec06d8f1508ee4edc1dd8f1681fb284c785879501fa4ee4b7e40fd88de1fcc7869723295103de07e91e88057024c0118f171e3e11ac2068f14801700cc07b8f1504863c14005846108e211ac78e8f170a5a1122005c0f71e2a091c784802b004a0524790837f1e3a4c4c786860d19463a4c49e85ed19ba3c0c3b880650c26002c1fc876f256e06ec9688f108c1b052479082471e120dfc78e80250056328c9898e9304ae3c320a4c00b06fe3c740a48f0d0c26337478182471e120fe43b880f71e2a17ec3c2414981ee3c541238f0906fe3c7400580250056328c9308e932dae3c62005c613048e3c2407b8f1519ba3c0c3b8860f02921c7c79085fb00163c4417082e71e1a3c2cb6d97070fd63c643c687f127da30c478b857d1e25052606c8613048e3c241bf8f1d01ee3c5466e8f0301fe02c49888ae31e323c3430682e305ba05247908f0b0ec617ec9df471f8c26091c7848cdd1e061dc407f82ef05d23c4478581bb06664642307c613048e3c241bf8f1d04863c1466e8f030ee203fc2968f170116183c38f8f2105de3c440dd92408e3f090c782837f1e3a14b478b85130c26091c78480f71e2a17ec928460f81b2184c1bf8f1d19ba3c0c07f80b126222b8c78c8f0d0c1a05243ae87f50c1d184e07b8f1519ba3c0c301d7091e1d091e123860305be3c345718cdd1e060bac78881bb11b9183e1218f0501ee3c54289852d11163c5a2d6c48924f90fe6012802b0366037498880db08f63c621bfc03107f23c248e28f1107f23c241bf8f0d15c6337478181bd0062092c46e876c87f30fe478680f71e2a1c7c79085fb0c2603dc78a8cdd1e0603fc16e82e11e16) (q (ReplayFast.packedGroup 6 0x1406e8ca300ea3a4a015ccdd1e063c446518e9304ba5c4c784833311b500462cb948e801f13cc27a8cba800b004478a802b000a121463e8f1c800b004478a8ca31d2600140078f0904ae00ac66e8f0303763c440d9807127863c2c1658ae300e61cbc39b91c10f521fac17e927f0bda0a1c783919d080101ce6518e93000a003c784825715c601f2015c02b00223c54002800f1e120b2c6518e9304ae2b8c0398f1300822394454808b2e2101ce03c8f0b012200ac0088f1500e200140078f090596328c749825715c6018c0d980730e96022c78b847f01b60ba479080fd0bda22a207ec0111e2a003c7848407142e17cc78f4079805600140078f090596328c7498ae300c602243a5807399463a4c002800f07f23c22015c0111e2a01c4002800f1e120b2c6518e9304ae2b8c0d9846119ba0dfc78893c31e1601cc78c802b1e42100c789804100ea10343978f1f238217cc3f5407380e63c74002800f1e120b2c5718ca31d26095c66e837f1e22004478a807108d2118c7908f1701263e12015c0731e3a00140078f0905962b8c6518e9304ae33741bf8f1100223c54038802b1f0901ce002800f1e120b2c5718ca31d26095c66e837f1e22004478a80710366119c23a846d1e323c8478b82ef23a1004600880b900f100460078f0900223c640398ca31d26001412b82cb15c61c52039c5fb0bee01cc790407980223c64002800f1e120b2c6518e9304ae2b8c0d980790bda03f4790847d0e2a11c412240fd99463a4c002800f1e120b2c12b8ae3243101e6002800f1e120b2c6518e9304ae2b8c03180fd1e4217ec2398a1700f103f60088f19000a003c78482cb19463a4c12b8ae300e617dc88c8f170c821e94785401187de00140078f090596328c749825715c606ccb6b861508ca3c8438a85ed00223c2c04882e901b601b478180fd113602ca07ec1bb045e3c42008c00f1e12328c749800504ae0b2c2328ae30e2a17b4b6b8f2107de18540fb80111e220bbc07e822f1e064bec04780931e0a3c5c1dd83f90f321fdc1398175088108be0de87c881fb003c784808908ca328c74980050596095c57180b380c64692008c00f1e1202242328ca31d260014165825715c6018c8d281bb2259003e05982ed1e4200141218f1908d20b94785808905d63c4416380cb00de2b8c6518e93001606cc1478f0703fe03f40078f15045e3c7430685ed029a3c0c0dd8010845f328c7498063001606fc1ab883d00721ffc3c4400f801e17b4a52400f8f463c7c007822e81fb328c749800501660b1c1728f0b04863c6404482631e3e0c1c78a80fd06010c1e30586650c1a3c72180cf1319463a4c0028f0f15c602cc1728f0b051e3c1c1218f1907de0edc21694a519463a4c03185ed10e6056c8ec860f1e05090e05982e51e160bb4790800515c6328c749828f1e0e0c041318f1f1e1e103420c8f151e26449c1214301858e0bb479082e51e160bac78880d915c6328c74983011b8202245718ca31d26018c0d987950fba1fcc41e8663037e06dc1bc8f1d1e0a166c2bf8273291e144c00a94cb1e2d0c0616382ed1e420b9478582eb1e22328c7498ae308e611bc23a8f151e2e3c7420684031e3e3c4c992872f0e6e1ea418083910b364b9c0c992e3291e3c12147c03f04ba01d439b82498f525c0a07ecca31d26097478381ff277902ce037800519463a4c0d982491e32474478b80fd1e2a0c1c05940fd84923c6403781b308f2036c011840d1e3d02ce1248f1900de00146518e93036603f478e847b01b6008c0398f2101663c1c8a593f681fb11ac04582491e3201bc0028ae319463a4c14780731e420b3c07e871b11ca17b401f93f71e0d03f66518e93037e3c4407e8dc0851f00146518e930366008c06d847d1e4217c41678c7d22310926037800505e206cc1248f1f0046036c38f8f1f051e0ffc78a428f8bda328c749800515c61e8c79084831e2e48e43f88739210909260028ca31d260a3c78a82490bda182479082cf001e08bc183c25d2dc108be5718ca31d265b9401c8009008200fc4398f131e0e1fbc2ef81ff0f524974117400f88ca328c7498ae30e5e1ce43f38807001d09261478f15000a0bc46518e9303664fdc783803f04ba5b9439b87a92dde09243a48f32851f182c30940059e1a001478f8307051e3c2430594a8851f1c8c78c8f0d060e01c40d98771051e11a42318f211e2e0b8c04980da851f1dc47878f0d060e01c40d9828f1e420b8c92f80db114e0e7cb5b428f9e1a0a3c3008f0b05a21c8c78c931119463a4c031878501121d2c3c38f990e9e1e6c3a887cf03ee0c2c170866704e60ddc78847859e1e3c3497094428ee3180478581f705a2328c7498f0f0e463c649888f0d060e018c06c8461090a121c78e8f210616055c0de8f02861702243a7879b061518066518e930c02094c3c246018e463c649888f0d060e01c414781b31e1e1804927877108c2121423f84871e0e3c7478b8f21011650ac16c91ad0f2d180678787231e324c44786830700e20a3c0028f1f03663c2c04482d10fd61e1c8d6878b0c02036c23084851e3a1e5e0ab8fd51e051806049860111dd1e2e78580892622328c749806305c60b847908f1128865c62300c6010c0e192a3b8c7711e191e0602092648e473c340028f1f081a0c1eb7387d91e2a001418380731e42) (ReplayFast.packedGroup 6 0x1ac4a34512d8d36515a893c6ad0c521b1288fc6331db944661b49118a23b405483d8251207d446e1b3831d0f5e0caa33ac827104a1f1c44b867487131bf43788479071144661ca91ff23e143de019802102754216642864f1941299e00c802500d6299a833c66b2645415eae3960a94231034508504d82e658e48f745198a323d5253ac6c106791e260b985430f11296652d8a5894cf04ec0b64a5b94ce29d41bb8a5a993b0e543e987d50f5a21c49ae46758cea5a0a537cc9d0a9229ba7f8c3671ea9299e1b4836714cd3f466458a6d94da048c5e142d782463fc2169c2d705a6409a196cfd106592d7e1b4888c94ff2a546028d3114fe363a5aacb5516bd044e08981ce89d312942b684e8a0470ddc3834ffd86ee21827ecd1790d7631ca6bbcd451aed04be0978137006d3f560e996f28edf09643b74fc78d6a56127e1c62b28293e46072908481430d840504f0b8dba3c2a7a1c54d26a906662a481989e7b095c9f34f3388964af2461c5571185239628388e48ee301ac3b84f3188ca4b5a794c2a9230d16e6046924884ff16e413f4f2781be3e422bdc0c90af53c8601d91a89e0711dc9c648cb89b6232a017c02f1e0518560cf86149e3f19549774f1d81e24cca78dc6dd2add3c6603593fa99e71a7c67946838d3e1a0a78bc35d2d213c5635093449e271b7ca8e4f118d364d32787c69f2ac93c362a6956a9e171a84b1f4f098ca252d2783c55b2a993c16072932c9e07006cafb4ef58a7e5042779c54d2ae53b363218649090e52da756c0ed26653a4e07694889b83016c8c54dbf836a41326dec28b20ad0e9e0e593c287370e6c1d386fe9acb155c280870b0b4d3506175824c99bb151c1ea84f526fd334e2b2939e99471eec19a4c7d8aca2432618c5bf0c712b8e35c8fc2954b1594b5c49dda3e651aa479c6bd2a3650d49378edc91df10d4955843291db12a482e48e5826e0f9c26a48dd8d3a44ea461c50109a522c61ef84d091531a6ca7348a78b56502244ec6a521ed226e31a95ce911735d40b98a9e8543025c2a7911d0541222610c821b1809221e1ae8555030a338243dc6490c86213e174866c879302248dd432386460f22418ca13049a0bac1a7482f8d3e4d923fcd17f06691fde35887ef8d3647e20a4c65502911f661bb8b5c8f9f08742e847cd8dc20c7443247cb909e50223e4c04707b23ab404d45d18d42218c37488470f6a17423d3c6510442210c3d685d1aa8217423d2cf2926c51e8e279946a8f3713bc0d947978c12272a3c5c6250d5a477a3c4d19711221f04410964b06891e1e77a844f1de51e1607680aa8ee303cc4fc40b58fd21cc41f880b500ed1d262cf874908591d3e13085cb00f64afc1ee474988ee1122391c10311391c7e06b93f28363016c02b81b08cef02fc06481ee8b9f1df433b85ce8e370d6c13e96750352556a38ac6572739199e085818c8ccb01549454615821607040c6461380aa029a307cc190c9118366a28d8882ff15dc0bf4603843a14ac19746018cae09f41ad82c28b5b1a84892457f8cee447a295c8ed0ba511be02d805102d91106049848127b100ae0158f431e620a2479e43f98dda1bec1d943cb99ee193c6b5437f8ac235321bccd410aca35921abcd672be235d2185cd810ac23652183d6170c890c0632d84e485fb44fcae642478cb64dba0bac35d02e9091632a828313b64bba121c33709ba2182120c1e10e2108fe1b795f8845f13c40d9c49d07aa152c2604175a6d2589c7fc95ec81fb074c2c040bb8cae09f432440b386ba1a9c1e5407988ce06fc41e407385de4f7a015c02b20ce0a34806402b85260a2c7fe400b80b25a02002c66d09061922001c003000a03e478682c91e160b3c79082cb1e1202ec66e8f0300163c54015872f2dfe180c2738f1b0b5a3c72015c00501f23c3400182cd1e220b2c78496eb2df9002e00182c91e160b3c79082cb22363c22001c0052dda000c0398f09001600146518e9323463c1c12e970a8017001401581750e5e1e5466e8f03036a3c1400180731e1203f478680dd018a328c749800b036602cc78580792df902ce9f181e526c101e60fa87a68057000c0398f0900f2001406e8ca31d26018c01591c680f30014062800b036636fc044808b010e3c2c78b8f05040e0d348b281910cae149c41a838480e7000c78783a119463a4c0d980b31e0e07cc00280dd018a000c03c822f0e5e470411f879501fa3c343d38f0b04823374781807326c2408c0da8f04816701e400280dd01fa3c340598391045e4a8c39b422f80f205d2059c0fd1e1a01e40018cdd1e0600146518e9300e602cc0de8f1d1f8e05d439791c1045e3c54b6b94c31e4108be0028cdd1e063f1c0de8f1d036a3c1403c80c7018202fc6518e93001608bc2958f12845f017c1df803703e209042f692aa82eb001406e8246816701e400280dd194602cc74940fd81f2001203cc00519463a4c12b970a80e7022404396dc80070014b858ca31d26000c12e825700f23c1c0ff8f088007001406e8ca31d2633747818f110376000ca288f088007328c7498003005700fc78381ff000a03143b6400399ba3c0c78881bb19463a4c031800501ba471c7888cdd1e060014062808900060034785802b1e0e080403c80730e5e470407e91a11e1103f6199823e80f300140628ca31d26095c3b68f0880e7)))) (q (q (ReplayFast.packedGroup 6 0x137c7b848a184763e8481684df2061211650a91312ca2286a41fc64f19b91ca627887290a9a4a2241bca7500c10a5e32785ab10890186030899d107e0a5c41b891f140226e43d188790fb62704037806b072e0bc44a395550422238241bc0cf0182141ca3d813503dd0a5e14b89230a1a51ec08e899d129a547c4f24297852e143449d8fbd121d0a5e41f806d0a1a078ca3d811d00e2299ca3e883711420a5cb4e48a180e201b47da8fb909b63eea41bc6af00e201ac973842d08660f441f2862328d21b1433f831510de250c4ae88431e550a5e4ce829700de01c40358eaf09be13744b68ee1207242d4973842d21620f94073895d2a2251da14bc07100da32748ef8fb280c328840308939052e2804259850d13c520461b38394852f0a5c0308922852f12742a284f528d621bc40584c31256012443b883b0b0a018406780c100da281c2c88811293e1cc48d881ef03264be4093810102063c940d08f9480c328844ce806d00d6018414b811d024a27f4500854502da13b441b883f24c61b1c910887710f220ec3ed8591072a119c07481bf059a277c40880770e5e228441e483f9442286a41bc06f00d6511441b883f0f5a1f6c1cb82f1140e25acabb8211141223da503d2632b4927f608e850d28f52046038806d00d63aac2738ee0852f12cc5108811052e204c50089e380da4a8a14bc99d1442204434f84b300da01ac01289e302da299cb62819303c6280450385451dca39747a7829711092046276881113fa15142868a009023278c2868a01274220443da88df12d53ef64ce80d1019e0dbc1c68fbca547078c5334eaf9f7a01c40378eaf0666137c81f4fbd80da3ef47d984df213d4a5e94b90109f7b01c4037806d1f794a8635e86d6944303449508635133a033c1c6806f12ca288450a88f106de4ea27deceaf1f794a869d58028a53b40447f992978bf6406a945c5570b4d4a26278892a9f9f139c7e7528584ba3b2a7dfd0d71f7d49fe34b91e324fb0a0c1aa526b80ba5832932c27d26e60d4c34a81d323ba4d3a931c6af0d62253256bc6ad0d622b5a7eec6950d221a5c30e8fdd2d7549767ff86d320114946787832b0cf61a049c251618c6e0f9428286d50dda1bbc9cb51058c4e44122f3c63722c218dc36a868d0bcd49362ad84d8a2bb1a34347850522b949262da81ff0bc92e26b238b8909e22dfa923d5a32b51490604794e89e7f49047a680e91e7d490607080e320f114a622b8047076e1d8ca6b83da879b14a424083cca46313c469d522997520bdc66d520386b60d3a900c2f7174d47fe231844f091e480c04e51a98d8246a28fdc4ff23f3155c26c51f3a216135a870c37719010df6043837ca1af438427384dd21ad438686c84df21c118f626f863ca3d304bc26a43dd897a01241ee51e3896212bc01b51df89be426a8e3c4f109ea2c428ddc1ff20ce07fc3b682ed2373284c27251b7a0ea137c7d550eb88ca11a423190eaa357137c85851a999a2519466c5115808606549e550d588d2124a833c05104613cbe0e385a69e3316c4833887a9aff02ec241934e9a93015c1184a398a8e28e2656d6ab1a612b9e36e86e1195929c68878d851aba13bc69c4a5b9af6354c2b28d9094b307dc168826e9283031c06185809107195c2de827b0c891dc612786448e4b0d6c13e923e8df71a842a6812328d918f6798932f2629174e04894b88a73021c918452589ba36fa290c0df24310ea652c8a5b14e10e762d5821d0ba50e3e6a48d7e87170d641a74381a21a4454a96434ba1ea2b9a148d587159a083610d821d1685014e02983ec823743544a09042805705bc392815d02ce05540b49381041a032c17082e705de0bac272929906960a442a881ed07021a4c34a86870d1a16dc31e8533023616741c38f190dae4d6c015438182de1c9410682e705de0d2c14881ed0196071432286fb00d601fc8d9402b8c72438c8c2802b219a2ab455a84f115550d2e2dd84470c950a460b78725041a03cc0e281ef07520b9c17784e505d603640ae81692702059c14886f30df218f424c85810a661a3c34b86d70696186420a86208697586c31c807f2cb90a4617382ef019605540358f2f0c8a191c29286950b7a046c03f8036841b05540ae80f3038a0e2c0f783a5073a0e3c0358291041a1a5c25884af28ea0a0c1a5420d888a14dc29c86f90912190c3238695041a16ec08d834b80fe450a148c0db07024f4c049888305221be429086910d2a0d2a1c5c0f3038a01ac2a881ed23521dc406d80932d3e1a4c34b838b0c921bec9e943818702036c9e986972d3d46a622291a88c7b1a4c31e85369e5f0bbc1739351106923762a788dc8e4b03cc035816f0aaa46ac8d68f2f012601cc8db85330d261c928dbc16f235601ac0798555235a46da3a3c4690e8d46de0f180fc8e4b1c9432251b3ac0e0e1a797c555235a071429b86930c960bbc0398f2f03d20e328d6c0cd088a14d429b8f850d26192a8d5c55501e601ac0488771088a14d429b8f850d26190c392c6fb0cae1c940ae8ce0a35315442ba8534a34b11cc99051a389be22aa8cdc08905921d2a8cbcf0f0655464696b804129c1462e26d84dd1f79461e328864f16f145fe1b18a9c8ba7189c2e947f98ff20e528bbc36725e2466a1a2c7c110420d14340885ca2cb237c8bb8ff0a2970d9c3df8ff0a27f) (ReplayFast.packedGroup 6 0x18a4685516da2da2aca95fd45b16294af6698862b161533de34d877d10e251acad786b115a52a3667b8a8ca56f057421a52a99ab218a458a52a78f6a57325ebc92b1515293e62f84f518991896632862518d529365eb8a4f0a9629325ebc54d0a9e2f5a679ccf317e94a9661f854f14c54a8e51d8629153130a66148ad8a51331943158ad8a5032c7c2798b14a4ff34c42788d52a4ef2ffc27a8beca4cb1abc3588c50985318a46354aef99162bbc1b48c28a4c70ffc930c0fb093144ae18a8c209507482c672854f15053f760e591dc9ac72534458c50709a6141c458812e871f34fc1c74d218d621ab46314ce3886610d41fe83ec96df2d1c3148ace968f2d1c5b74cb98d163f72540d59119c615046904a7b94f62a02623d5752a610de61bc85612a1930f6b11912b19f92a066b18a8097d32dec2a38b9a97bb580c5ee8be895f332e41b38c88947328e461e854b188d28e62a38545186d28ce51c8af90a9228ca53dc54d0a9629ea92dc05b006d46ce283939294bf46cc61b854f14bd46ce2a6854b14b946b68d9854d2359465e18a812307aa465a53aca750579493e07682c099ef150c6b54a7d99ee29f42a08a8e99ef153c2a18cf69117222c65552418a9e150c61d4a8d951a150453d52218d561c1290dc2192aa920be2a6882ea41715342a58a7ca3e71eac3db915aa3d319e426051e39fa20cba8efcb0b0c5234d2788d2331e213ef65e18c111f7a2f4a396c5470e5a3f1a8e9ccb70ca62db28b3c5590e1e459a8e8d1d12bfa34b28e8c5452bfd17ae4a685eaa38f152c67b48af915e2f828d9caf50a9e28d28d6c54b146545b63148ba2a2c718a46ca4c9d8cb23272885c50709a134ae06293028747471c885439987320e8a2f5c12f2d4d135e00e83eb0bd6188c2d986a50046178c349868d09ad0c1e1278306997f031c4774b1187ca576a582cb11197e13cc5824b1189ea13c46a5862916212c166958629160932fe68b86291605003e0078cc509e232fa53ad571058117ae01186230bd617941f58a74a28b031c06b81ee905f048c41749e387be278a89fc64f12a544c62a886fe9ac7153c671438f871e358a895c54b1a51448e29886f50d31442e58184f316094416b208ba0a1cf16040e68536a1bb0af46a482c09b83486c26944d79b82135a86bc1d301b5250e29e8942a177129482642a18ca60a82826c543209942a62a69370a0af47b49d9920aa0a315b425284f10a7e4db4a35502d826200da7e0c1311e0d3ef61b4948489871b7488b432d893a048c19684c29f6b0d6cb584fab862a574a7d0c11d19ad3e56108958a868b0ddca7f856102e60d144484f5586ee444c8f088610aba3e547aa4f9d8ac2474a7cac16f08713e162b0890c9ee3506c4374f658cd219ac06d4f5f8d3a50924a1c4f31285207e40f851c9eb325342694f53818a44aa7a3c17d140d3a662ad938109a612b4a5e4e979ea63a5c227844b1e8d3a5e85484571e951e1e3c38e990896115c74b4f539e9a42ec22990aa9e9f3eac7ce825d1d551d0e7a9803b01be1d0a798c53d22c53cae13d86489e4b49dc15e4f17ad0e1f3a3c9c21b29560bdc42587932209006600c927e9e0f00648f945d38032174a766c01924813b0e00c91e29d5f00648f44dc180323702097c019025d3a6e00c91ac9d2b00648d94cdd80323b3264ec01920ad0e9e00c83a6848b0064122444180321102646c01923a1002e00c800a92fb00644be40f7803203da039c01900e531fe00c96a284f3006413c4a7580324d7a533c0191919288600c925a912b006444a4a1b803231fa50ac0192be9281e00c96ae924f00644934a0180324c4a4fec0191e2d27e600c916c93cb0064a26438380320e0a4f1c0192a09277e00c95e493bb0064af449db80323c1a4e3c01913b5270600c89f893730064927499d80324f6a4c4c019278525b600c93e092d7006499b41d9803207624b2c01924c1257600c8f8481b7006406d44958032125201bc019006d253600c910a928f23dc9a749438abe2772424d4050ce656ba41fc54b07aa20fc338867310923caa49dc21d0b560c54ac19514927317342e4952092670d6c932492384fa569c05d40ad815a26cc02b8148923f0d747bc490f8032478c4c4803691ef0064940430184d60c02478c6570dfd238636f9122831f0d340c748d381f2538a3c3c7871d29148616c8520918b0844aaa48a5a16640fc2fd90ce908b193c037483788ca4c82301c12329ed00a61288da28033006401445838cae19121decf31019e0ef4260401983da0062280c55326f5034e1298fa081a34514280868f2931033e23283f08183144c2244071a1ce41442fb90dc80df1b7cb56406da1ae3f02035c4f313b9018618a913e804f16ac3014019804e01840af80cf018207bc00c96a702d64e048fd868f01a60cf428584190b06359200cc9c70032009e0f18028804b0d8c32c92a8803320dc2598965019e03044228a1b0a2207bc2c2806d003223140918932803312cc00c802502760344060830f00de01ac01388f10476313c74d863704ba08c47af406d8032009409d80d101820c3c4ce806f00da3d9411d950b11a501b6038806f00da01ac452823b1f423b0c8188101007a13ec40c881b0eb61cd40a188a1816201da038c019004a04ec038806f00da238445088a491c301c40368f751eb2)) (q (ReplayFast.packedGroup 6 0x1ac4a3e8bff0d8a13d4437880b12562fd21decb3f0ca62f82056c0ad28fa05249fc8a5f176e3134a50863318d61ab4532812307a20ef49e58dcf28690ef68968f0f2b7d0afe091963b20c502b635881492942101c20e8633084210641e8936527f251f4362886f10da1eb440587b7015a29dc15f8315296e0ef48318a9309ea2f5a1dec6b10d8234d4696823b067229c468c905509ce551215fca7718162ffc5648a5317c22fb411d84f50e523fdc82d8ecb20aa123482f9259077902b6a3e86b10d8a21bc3e087ad02920fa432a93f9057e1a940568315296e5764521835f1b9e4ea4387888a815b4fe4541947d0d621b1443787c1294218cc0a483e926ca195415f86a518162b24529823b015a0d7c6e793a90e1e2f0c1358bfb02e65252056cbe114a602b459f8653012e371c3f7488b84d64f2c4458fd094872e0c8318a42a96f2c2c8318a3a9d5f141c75751958d624654ae654b5a8025732a59d4352b9a2e6280ad0151dca097483d53cba8d2517418b8c20a01f2fb4a178bfa91170d0c44594949cb309f430742bf82920afc6e78387050e0f44a5085bf0d824fe419e9365083210849e5900e9c7b1bf41624dcfa432016430042bf857e18cca504b1b941205a488e4b01960201bc58d4da98432571256bc16d0386053215fd3f9057d297652e88df26490afe0a489b3294251f42df86c10832108419e9365061251ec8d693fb15ae1fbc71e8e031b9e38746d482bf1cb1526633794b2857f0a4c15f51e9a3d2215aa4ad34706920c745db513184f60432807cedf206a427415f900e8e1f1c3c89851878c9e19445a44ab1a30e2ac2a44c6ab0dba47c43f7886f156222f43278aa8a8fb188ca50547ba94205242108309141151de2a88532a8eb0f545c54ab19562194c57d5473ad26403aa23d44716b5519612d9030a8c709ec3075201a4022cb2a2dc6e119153b5676a8698a8af057421951db8122023405f80cb2d493b56107894c95ff34ac97e4ab5a3b6296251eca3d15fe025c55a4ec99fea3b241288ed4a403480466c54519a260632a26cce50ca62e0aa23c65319095116a22823b28855046a088b24a88b342c3278d8aa8875054632543b84d610dc9655435969e194c620542d84a20cd2a15c21b271934cea978d32a8431a4c321429787aa0a5aa0ac64f188150463278afca813155cb464ceb8ca2194c67554058caa092c9b29248a7f72acc3298afca7f30f940a453f38c463c7a9edd3e1174d4f4e13e93d2a5cb0bbc97241eb83d64f6a63cc6df0dc231e2673cb8519ce025c54253ed87a224729f4c3e70a014f9e32286470b7611229f0c6531a194f7e90c80550c0134266bd864f19fd307660e8d08a5cb54ec9728532a7b7077406d5231a462357a9ecc671271917f62d585fc9a2b122443d4c9f8a2e56ec24f8d14990733042788cc693a327442b48c82985b193c3744c1b993e306c6164d099a12194c5d053d58d3a53029e9c3550396199a9e8c36906de30829e6c54b2b1d0e361a7838d03970d3c0e58354a7970ea457791330e5230d2186d6550619305660a837706de31d260acc1506d2309a9e1c1850aaa12bc2238536a77f0364aa350478be617c48234ccda77e363a64fcc9f199a0d9c630537b818a031c3364ca38d6e1c1465188929aef4dec6bb4d278dba1b7c69353c1878e0fec43d53bf8c9e34329d4d64d05794e7e2a89568a73b1b84655539799e230e41b78cb0a71b1a74aab521799fe13d46724d6da42e35b29c2d6090a654dfe8c38b9d0ca6341a9bdc3791ae2157c6ad4d7786f2360a6a2d5f30d8d18366a2860d1aee157c6b043339f6e4274199903c95e7025c57953719ff621ea095c101025635a29b6d01f209e094c778536594261e5c27252a18e1a4a829b0c5571e454d7e9af85f30bee42e29afd0390be241129aec0050c894a1607c96a0a1db1914323809311ed3af694290ed1d7a095c8045285a0624a147fb53559fe63cd41469026a6a342847dd833320814d3601e803b00054d2e34b84d490a321443824357a69635346c3856d06ad4d2eaf8963306ad4d162aa889ca38f471cb2c5339952a05cc6b54a798a86150453c52418d5e13cc9a54a618c9e22a252ed24114ba15045304f079e0e51ca527ca4f23ed173e362886f10e2210c2e7533781220234a1053358dc21fba783c2291e0d4cbe75682c4a65b151c3f7532984224f024d5d42d13554c96529854317f504fe1b6813f066d46fe29681cd237d4c4e10e9576a6230bdc5c7530d84ae41ca3bfd5931576086c59a42258efe0892983c5470fed228e06f88a2907f13d441f511581c6445286ac0e921a93f663578fd889d31ad42744dbd81be36f22bfc66f0afd3cc62798f30831f072c0c7492386b6248a8aec63722b9090e35a82428c1f183c32245cf8d3a173a4c8c6dd13211d3e01f874ea60711ccb874747859e1d1a63fc08d18fd228e02388a2905706e441548f38c6223ca122c091048915fe371857e8ae711c42b94c1fad2e307a978c1d32abd486632b96669d9f03b476742d985b24862977c6a12b0524f612b893c92c31b844b052e78caa4cd2086c657021909e6b548278942b579c50a4cf599ea56aa7e0c05d07d9135e011862307ca156c2d984d71f8200da970cae50c56328296ec6ed0de20af28e3c53f238d458e8b18b2ea5a706149ca52cd95fa) (q (ReplayFast.packedGroup 6 0x2adc3158aa101422aac4ca88d715892a8645e8ab70c56006418087a70dba07b41cd86c1154228cc5558995158b533458a4ab780320c0445e87a703da2b140508ab6958b1b0400c8301117a2a840f68ab79af63284944837713424afa550c02328e209f490c83050042438c2db84a71afe2af47b28383030e495a11bc2370f3922f655088bd07362ac499e8b2e9563193c6874aa1917a00646c8499599363f0c58f48bd83c222f2050c65728e21804050808d01462ac41c18d7f0d2a23dc0c09372917b0e6c00c81ed154222f44ca8ab71557193c5559410932b47c4436911310de20843e087ad152222a4684864d210a47bc08e905307964ce495d9347132a146a557c27d2432373c9ef801d0042140455e869528a24dca550c1ed23e221bc3d6839b060200645508aaf156d2af605d8d7f08912ade4548b7114652abea08931328292a8635586dd00322a4455787ef003234246e793df0a0234fca2f8aa129e12abe54886ab0dba1fbc6848a7b952a3bcc6984a438a9e28ea45eca7b148622f4555cfc3190929ee8f8886f0f5a29ec4549085195a2a5245ed411117927964f2945c9487193c45ed33d235a22a2445c3d517e10e6e1cd8c108ba33fe42c0439b80321b049d78be10602195c55585d1111622f4353855b27165afc557839b14862ac613e892324ae3ed42418f46955f51c4521d1f110da444c5ff8bc314862eda555c3010ba207a44454aa9976e0ddc5e14a618cae09f49a78d131eca4d72445c88b17c229445304aa186ca196c7da48bd97fe20fc5f6488b917a1a9c44548bd949a29845f0488b8cae4d822e8c019180915fe2bf93d90fdd0c0600c83010ba21e9eb228d908ba31b7427a85d10c561e9c46b86c1275e56cc94447a78c561b049d7928915fa56cc2a781e9147517460f081ed0dba1a6c54885d10dd21ed444594cd16263144ae68bf28ba32ac43298ceb17be30fc67e84f3243513d6b348b9c860307b400c869b0f4e13d45588ab70dba47c443783010dba2abc5549307154513d600c81ed0f4e13d460e820d0ba24e0c60845d18afe2fa42e88b4289eb00640f684f515421e9c8f8886f108622ec1e892f70dba576c52888bc954300640f687a723e221bc3d68b010dba2a8478b8b36954300640f687a723e221bc3d68b010d561b749969247137e2cf23d3c7a716fe2ada3d3cc1f23e221bc3d687a716b62dda3d3d1f110de1eb435586dd0f4e194c996888ba48e2ff4abb8c5a8f4f2e542a38bd689eb07b400c84f515622adc36e91f115f621bc55087a7157a2b1441f8abe89eb07b400c888b183e2aac5ee8b1b1a06311427a8be496370f5441f88bb18063184953884a95572e6c5bd883f170d222e00c81ed163647c443787ad16ae47c443787ad16362e744458b5a95432aa45508aab0a96565a57dcafb160e152ca444c1f981231a46d48ba097bb4e0c5f84bd7a6fe22a25c4d68714990c0697b830115892ade55b8b2927062b325bfcb1d15f6151ca444b7191524cf45284b5b97be573461f4b57960222a258dcc3d2d0e2f72580c651230e193c9898b36950735044964a77811e024c29a4a3984323ffa4fec0e323fd279608e89bc93bb202c8f449d19fea3b2475d491f8952154c48f49538ab6007409c94bc923f307c9c243af8ca62ea2180c953157900669fc8018815b0fa41f089fc803300645418a3902920f446268c7112f2314a00cc0ad003251f435886c503520ebc18048d7963e151c57e46c38506279200cc0190caa2a0c1d780ad28fa1b04388891f0d8602cc46b46c3a8fa1b0a48fd47d0d822a0c00c80ad0e2219541d786a5123e235a445c6531151006600c947d0d621b1443883af0d364fec4454019a8fa02b454183af0032235e35886c5060321bc3e0830080330d842aa814912b606149e1926b13be00640ba488b963201bc57e46c38d621b14438869b27f62c048e388a886032cbc1808ae486930c741a4460f877a2fec0378be0898f24ac649430191ae0c041a143b1883210742d3417fa2ce15641ae8185278649ac4ee801902fe3a521d7d3f9075e131c05686c10762443ca3e83af015a131c32c85b10292183c0d486b10d8621bc40587c104d60f4444583431aea521c69d488b992a521c64543b18cb216c40a4860f04ee52849b286a50ab23c8c19e911f08424dc491e8a08875f052405684c729424d941b1934511161b04388842107620ebc504488b815a0d8c9a296bf0aaa19643528f23226205244e3859d1a39131e36094a126ca2f5c53b86c1015a371c0a483d111161ac4a3e84c71fa252d45c444c786c21ac42aa86c510de1eb43e0880b2b9a131c58d964713a1131e1e88b7116ea2d5c5bd84c7023a219c0b795ee93a31ac4362886f0f5a573443b883b0f822c6c2a38ba916b6274466f88d70686084c819879c963752cc5bf854b163529de36080ad1b8e05241e894a126ca1954445947d0d4a443c7e88f0f14ed3f4635886c3232a21bc4058b83290e2e4a787c35d0aaa4f0c0c2926b13ba0e641cd84211411371ea5093650caa1a948b38bd7867a51ea27ac4f523292c6e4548b9a9507078c056488b91161b0419e94a126ca05240568a83021a10844698a0895071b0419e94a126ca51ea53bc33d29424d941848b1a9117052444583e517d9290e8118bf4911702b425986550d4a459c5ee814907a2) (ReplayFast.packedGroup 6 0x2ef65de901f211209747784bbd977a3b4c1309000978f2c545dfd311198d2ef612f82631d712e6e06c923c972b096476c4b89942652a415d4b8589aa136434786ef0da92dc64a684d496b73b248014b5380c601a47704b3988ea11cc85a4b3788fa19b259ad03908e24102568c06715a12c5e59282f717392c3e17b82a0923b16d4561891c958f2b1c9d44aeb8cd2139256fc63313e60ff4774936e95bb16d42ad81351e0d2b460fb82d107912b1e46982c48bd321f499743e389a20f8c09745b58cb216d411385e895871a4ca79894c8bd7493c53a45038aae140c2f5894d07c6134255fc65522cd2ade1e8821102912a9e2d8935c952312a4353959d2ba12a1e36e86df1a8d0c1e0ff830694f71a8456349758d3e1a845f648998d3a44fa421c8990e0d19d61b48561108605cc33a4823862e1ad42a486dd02e61294692919f0cb6208c413885b0f8e16a44ba4a45970a048c5224a058ca2281253cc21d167129ae17b8b3e94bb29748e48ab294bb086c1108ac894af156c09c926b19ad294609c83e719ad0f3e22183df079d292e09c93e8949336142a38d0c852f1a742a58296948f1944110938c94873004a678bee9483154c2549384940b1b741108a04947f3d9430c4a058d3a28123bfc5bf0efd28de36f8bda946b195caed88ed20ba0f9c34994631299254e051895293c7529ca4d489593c62252519c283071928c668a8642921f155468e890e940b1df4502938c87fb0ff49e04a2d806a540a515d65f070527a60f0811e93cb106421184d0937f08b418049958ca250aa421c1731de9204686d85fb209d1e0e2d592ee8e3b09f41c64671a576245c4f4439b94f2359c2a48a8e823f16fc08f439384fa129c335838c841b1ac47d58016823f0834315811f15f9083610680170422571400b8211282a26fa1b6caab0afd08365f0811f823e0db4106854f0c9e005c108869b25121e9c36e938686db4eb41064225862e44aa106c11f0a9e193c00b82110afd047e08f820d0c5628fa106ca53002e0844b02411fa096047a0b8c43713d1047e00b82110c9e47c443788430bae0f443d689bf2806047c52e8a50802f006400b8d070243005c00c8171072608941068019002e0484b4c8d7a844b19c41c98019002e05c4548812106da42a4112839b09e635ea1cdd4ed023a414a112ca7b1a5105c600c82250f4e05c2106c6df1ad505c61b68019002e04842a7839b0fee1b7c6b5812106da153c3388171023a26f410646718032005c602422586da153c00c8017044a048434d86dd29a621fc6028d5307360c541b789cc8737006400b8c648727005c00c8d52841b005c00c8392824308943298019073619c41068019002e49943c1871d10221b1c4ca89e5145604843d18d08945731443d18c5a93cb2fcc3d18bfc902321e43ed8c65102232824e6d1130f6e090a4cacc9909e6323a445cc511342316a3c1c019002e499436288790fb6319440890848e3b2a1c53194f514d519c61cd8019044a083400c80171b22006400b86e716a6319455590851aa619c499c96351ad519c64de8f55023a1eacaa843d387ce13621cdc019002e1b9c1c9c6c124fe29fa112c3010032005c6684171802e006403092a516b5048688d8121062a1ac41b3914b28161fe4b3e81711ad207cc12a82250eb90db600b801915290c961ea84c484471a6c3e987d52932215a106caaf26fd06669a4919328e1047e3278a4d1152222c2e74017802e047cb43819917c1047e1068199002e18ac18082230d621b1443788790f5a1f6c989832506da1804a3880ef05e2497c08f839286db18ac59b8b7113290c9600c869b15562ada111cbaf282a4cf210bc5130b3d08360cc80170602309c358862b179250049894199841a153c327801703324cf43158b89264a291c52b91f106de21b443c8f550fb62924afc8aaf1481083632780170c56173c1ea857f11524cf4327862b073608345578bf08333005c18081992d0e153c52541998c9e005c99e81990d62005c327862b060215fc2e787ef04360f543708b3517962abc5de41998c9e005c180933d175905ee135946e802f2bf418080190c9e005c52191a915b219c4597401782f6005c8d68a330a9e15045168a370d62279200bc17b0c9e06644df8217044622a42e78b5b07a20f541e9811d064a0db456e86b10fee1b1436f86e110da1edc4e68017161e14048fd8b1686db28d451685010fee1b7c51b4199860205ec56883011462153c32793830fee2dfc55386e115d62abc56f417b82f6153c515417b8c9e173c1e883d515722afc3fb86df23662b0a08fc3651f69005e35886c510f21f6c43787ad0eea047ca839341072a005c38e836d06d61ea43b0817b0f0606625c3d1b317f519c634d8f1a8b9f1a6c2e786710cde50925bfc54f0c9e465a52ec4ff23f64e4c08e8a5c87371a6c5e394d114ae0e6c3624b778dba1df2555caab18092dc6328864f166d2d6e896866f0cf651a2453c627114d2c6e32a8b1a94f314f453c4b57a2ba458259ec6dd246d2a9634e91ae94ef1ad4552481f8a86207a196c54d065924ee350893a921f29dc4874b1b81b23c62580c6b519a52bee0638e9a851f03941474ac581de31fa55bd41b177d2aae3278be095434e0c5594995843615fa45ecc9309e2322a1cdc54f1ee10c0600c8301073622f40f687a70dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409c94f805f292641142ef864105e6118c81d40dd817e031c03c80c5133a40a40798ec5010a018c2ae80fb207a037470c844f08b2116c22b903b206e0f046a38fd701de411423482cf1e4e1cbc3f9883d0cc619840db962081df01e407d903d089e40ec22b90370782351c7eb9021079a148c05f80c7018a267481480f31d8a190431d902705920a2c077883304e103be70d833f068240d441a92e481db137c0a88fa280f303ec81e80c701860314820846700f2161c81f80f312d603e47628f35205203b481c80ef08220bce07d903d01ba4f1c79040ef80f203b481c80c3018a031c07d903d208225ac79a8587207e115c78740ed8186031406380fb207a41044b58f3501e63b1401d80f92052161c81f80ed207603bc22b84b1206e41147fd82cf05e626dc20e8f3c85e740f422b903720520a1c149828b012e3fcc813805f0402524c48785df198628ea077c0ed2076030c06280c701f640f44b58f35010a03cc762806301f240a423380ef0516409c3209045059e1d1ca46856b255a2012077c0c3018a031c07d903d12d63cd40798ec508ce037475b886a81db03ec81e80c3018a031c4b58f3508ce0eec07d903d089e037421e87dd231d01e607d903d2082119c03c903901da3cd407980f91d8a40a401d80ef2076113c78b89fd05e64b62077c0f31d8a03e481480ef01f640f423380dd0962123c400873d1de621aa258c0f9205203cc76280fb207a119c06384570c8240dc8138ffb096220ce419879889630a2c16483c100d209bc9dc81f1002a3fcc4be84b11de22f7c0dc81bd1fae04447d14ef1a3b21ccc1f88f2109ce4c64769c14f1f4503be82280ef01f240a2419c7331e4d063e2898ffa81df03ec81e90d510061ccc0798ed280f3410403c818f207620cc79a80ef1de120ce8208079031e40ec4198ec501ea3bc681482cf05923bc48224f198402496a419c0fb207a119c06e92f31e4d063e07d903d08ce20cc40188010e661fd439e818f205203bc07a8ed31e69063e07d903d059a0b2481a90271e323cd40c79037080e3c847a3c4091d89063e21d908d0a2614540c9818f1fad3c8679e8f209e3303ac7628f191f22410a78cc0fb207a101c7999036906703ec81e80dd091e113c79a80ef263a40a203cc079013b03b479a407981f640f4820846701ba021403c8fa300ca06f441e87510ffe20cc2478457089e40dc81d859f0a2615c426e8405207d01e604280fb207a410423380dd018e031405f80f328fe3b14814806300763d1c29c80791fae40d404e80750e72201c98e409d82223b1401d902901f640f406e8f3d1e4e1cc439e8f1901393d1e01d80fb207a037439787ff00ea123c79e8f1988ae101c81b4f179d8a00ec0319029010a03ec81e846701ba031422789fd091e4b64143828b0ffe2824813853900f20a147eb834d20693c3e20290369e0f52047eb4ef5a81e3bce1458ef18c82409a769cf271d89027604e809b0516064c9f190269d9349249364de59bca1bfa752c18504fa3a92763cec3241200da75fc6372b8d3af60e8930a9d770844a3e4eb98d7a1b52759d4ef181d3aa6b5587ab22de478499d943b268d3a9eb2a8a749d4b24cca5f4e9b8d3e49422d2c5a514e93a6632b934904fa1a549ae4237866a0d0c2b48236957f1a9455f480d901a53fa14cc55f0a7a0a6274ac6dd2b31373e350941a9b8f0cec44d4987930e3d926d4c2ed049e4d726b6c60905da4fda069c0d31d7901b60368fbe9acf1594aa48fc69a8f14b44c64d3f88f6435a003c4730bf65c54a118015000e53841f94d3181124ba2694c5130af10ebe1d78d0e948b29145a04b9f83ca036a593c22d1c222b2e5658b2721ea56c45a04b27964e43d45cf4d1583a62622468c70b11a1341e35e95dc8a07089c114850299fb54a48f74ceb8352373c0a44c978d6e0cd4a1b886098ff0864aca4b858c525712563c211060128ce1bb8ae2853b4ed414e48bb89b6139c7e6439b8a1228ccb288b5718fe12a48cc863511361bb437786f1170a059c74c83d107ce21f46b1839b11762b1c10085ea9177325c2bc937f19d60d5c34e8863108e08b41c38cfd168a2b3c10d88bb1d7e098c8054cfd845a407491b877e99d70e1c1848579071e2d546699086946728cc2548693233218d437695170b3e4c8a669cb1719a128ce63f85090d2e466431a86f1170a0f9c4a6866b146532b61ad839299332e4c17b8b1898ff594433b96950de24662630c7db2ce530f61148227006d30c69a680768fb31f645a84c1fa0aa13747d24bcfac7a2f3c131825b20552f3e76982591d8d2dae034808b08d61d2a3f1c45707b71cfc3f191d9076e1d8c1ed85ed18612aee2f9825916551dfe3bf8abb179e08645b54c1d85ba525a601c6f10dda0c2490389b905852ba6509861a8c1b18344f4838f95d20e3c6ab4521a06a3b7c84d8f450a424292600c4f32aa52ff69b9869501752fc69658b1b05092b6e10d8ada8bab08842ea4bef8d4251b22ffc6270b5617fa5f4cbd72ca610ea338c86f10da2084889867097bf03848cd4bdd8a12577c34786d897af118c225888e929702244a54b5b8eb61f9c27384711d6651e2574c38f1ad9034e0698ae916b6094476484df1d4d2d6e75d84df1d492ba67fa825d04ae3e5a069cb5b09be3e6c0698ea880db462c03642b185620c22567cacf15d1) (ReplayFast.packedGroup 6 0x144c2be9037021f232cb0992b0821351dc200840d0d1e1862076d49f246a2f5a02ec05d1da501960e48fd680bb03b481c805d206e198481f843d008e01940858fd702ba3b140208109207a1034416872f0eb6149421d410982ba3b1403280ed2072017481b8e1b099611a4308904480cb017481b843d008e01e403290410b3640f4487815d1d8a223c435406580ca3f5c330903f008e161426e85250eca451c40e873509ee12cc4be843d1e4e54ac79a406580ca017481b8661207e042482084dd037a0574762810f207a119c265410f887a4c5c02e86610c2a4e4c0ae8ec5067e144c076903900f211e4766813b058e011c2c2805500b63cd47f980851e4e037c39796370f2a11d49dd82e92089042621e81cd2902199c81d851300ba40dc02385850b36057481e8be91d8903b602e8661207e10f4023858501da12cc2ab84d1021e053c7d184df1f4e20643f3875b16b622ac6df90411e0e40ea076c079087a184c79a80ed207a0fbc023814f1f4604242cd8b34821310f4330903f00ba40dc023858509be4b5c3f69147103636fc27d8fd7002e042ca4d40ed8cc240fc02e9037087a011c2c28465121e038c265848f1d8a200c0a891d911723e8a02ec66101da40f420d8ec5087a3c7479a85772072017481f8f270e5e1cd43ad881b0cc612cc09d810902163e8c7eb84df1b7d198e330903f008e16147d38ed281db15dc81c87f301da198481f848b00ba10f4023858502ba3b143318f351e4e0fb439a84331036177c00b880509f503b623283c1207603b4401897d008e16140738663133a123a076c661207e10f48ec8733115603b47628f2710e51fce21e80790fe60f0481d93331e6a113c447897c8fe712cc81c815d1d8a198481f86630fe63cd22bbcf470aee100c81e45778cc63cd401d83bf008e1614447844f2076024c23f859f1afa01e42338469208241142bb8f650801223e7938739100e037c0238585091e11a423190452076024c77a80dd2051198e03c843d0c2519862868046899710f40238585121e527c91a888e870b409c6de902886e706d43ad8767107a470c9e482c706e60cfc1c29034887b078c023443b8b3641020b1cf2701be4bd2052d2771485011e21d8663029e40ec21d80791f46011c211840d084e40fc81c8ec509be1984188886a808f3e8c81d84cb206e410c052903f008e0154027805b1e6a3b147f98ea30b96473a052c4cb206e10ec0b1840b1d8a40e423589b7062222ac8c88f350fda330c7519147087a02924dbc43b081640e4273904108761d1e23d80790931011e7d1843b008e13749fa9040808f05747d1903b099640dc0238ec500821984416872f0eb636fc3a3482d9d8a01ec7938cc31d46029479a4661899640dc0c988a303563cd2265c43b082e106c201903f1d8a40e40a78fa309be198c81d831111563cd43f68f1d228e10f60d2843c8877053c7d1903d02c240fc4169041087640dc4db903909be28042108ec50996492c8a38dbf1fae14b4330903a940305844db945693fb122406d49b7905a4104242927a933b113c79a41438fce1d6c1f88013028520b681e846702c240fc2c3814f1f462674416897c933b13740de875b105214942b88fd70a261852416c0e708ce161c916443ba07a10ec820846702c240fc2c3814f1f4613744ce81bd1fae1854289857102ba20b47628733293d267621d904102c240fc81e814f1f4614948a38735293e25f60ae8ec48877057421d903c90e73cd403c86128013410c1f78ec523b21ccc793807700fa3cd40048cc31d4621cc9af82e323f9243e03c845710d7184c79a4835862a47cc46f443b8af2144c762949f0e5e1f7421d903b0fcb120493d4747a9ba3f5a265d24b228e36fc30a8fd6808f141c81f8047207a1f94265903727261d1c81c842d01da20d23a3c4151d8a527c39c88070e8e2f5c2cf903a906b141c2659393206e1f9481f8047207a12cc41a9039082a3b14a4f873510361d1c27b48358996141c02383ef1067057421644cb8fca141c81f8047207a12cc03c84cb07be10842038ec520721fcc79a905d0c251fce3f9880589be3b4a3f9cf270e6a206c397875b062213dc81d85872082053c6a3843d1f451f96283804728ae141c02392b7026a141c023903d00f20f7c99984091e6a3b140718f270e72201c3f289f31dd240ec822844f23c91f96762803b207e0ffc93d90410f93119c2c38d7c8e8f161c8aa9040899b527c22583b921161cc2023c4cd206e198c81d83b9096601e4283903f026a184c79a804708a60f643ef87e50fce1ce47938ec5081e054481c91a31f45198e03c8662899b01e4266866388ee1262266c41b1d8a01e42019039099a40fc81d8663208211ec24c466389b6198618891eb1e6912c6a9e84f8887b36fc7eb434189be0c46a7d8f2685e74fac7d142e985d2409a155c3911d8a039c0438e1b055620d41d59035205246f416690272e1a330c50485df1e510aae02c8079245e3fcc9fe8311055640a45048ef7204d09c60718eb7013503be0ac8fa281bb11a423390451402410204ec4570f9101e604e80ef206e037405f80c700f203144ce902901e63b1407d903d1e4e503c397873905161f744039027253e41143208f33207503be06e80bf018e01e4062899d205203cc76280fb207a3c9ca078739050e0a4c14588071fe6)) (q (ReplayFast.packedGroup 6 0x1cc7eb81030326043c81b841b207a161c41584210a26410c60c935f0c36078c6a5402b815241040398fd700863cd481f843700f23b14015809901ca40f4814847700ca4a4c81c80ab0326494c17440ab89b601747b38f1d002e40dc25e84b1119502a6240805d1ece01cc7eb810300863cd481f807901c240dc08480ab01524a440c980211d8a4ac439184490ea602c428992c6821301747b380e1206e01240398fd70206021c0218f3500f20a1c084804d00ae3b147f9806308820b1c13b902703ea09bc3cc87330e32527c03b83b7207a019481c410981c240dc02e8f6700e63f5c08180431e6a40fc03c80a703264ac43a981af01ef195c1b18193079a12047eb809300f2386c4788441038e167413b902725c640d44ae938527cd038624080431e6a01e470d93fd0a464ccc1b188f1038e16742c040cf8b36126205cc1551d8901ce0218f3500f202e4820807303264c7ca40407380e640f481f80b9208212042968ffb206e01747b380cf1f46040495887530fce22e407040cf817241040218f350342227a05cc0431e6a06840218f35086e01cc81e929901333b14073802a80e7010c79a843700f2386c03990410132149c05c819325324444762802b01ca40a432b83ab05661664a6d40b983820264293805d2702386c03c80431e6a01cc8208477207e10dc7b380b92532029c8888f1d2ae23b14015801d206e005c072818b097a2a14814835b0cae54d49f840b98086068479a409980863cd40d0858a80e714b40e68d470b1600cc01085bb034e06440548657269e164c8f34043a07e024c02e8f6700863b1406f8f2700e63f5c0ca872301ee004c04c903680e7010c21b80cf208214b489484370086033c820852d1d8a01cc81c848101be40f40098193113e44e40b18fa280e710dc02180cf20823b141e384fa8087010c207804308fe40fc02e8f67207a004c0ca8fd702aa3e8c0398fd3208101ce071846709ba0e12021d03f0212122c20d8427206e410c0399039076e01747b384bd00d2010c04280791c32387408084df036e41040e381dd25ae527405c935f1ad204ac95c85d30eba1d9418c90270fc220740fa83dd0f1613e20eec4bd00861fa43f687e110360f6427b854708ba45f20dbc8cd2292232a084d039207e01747b3903d0026038c0c981951fae05547d18163291e41042c3810882c7161408490410a5a5204019898c821311945ad922c819f3b1406f802a80cb40fc02e8f670b3e4e04201840d081e40dc8218f1f1d8a12f4072902925263fcc74e85cb160d00ae81f903b00ba3d9c762803d00561f2481e40539d8a40fc81e805d1ece00f43e4402b80f211dc24c84770aba40fc049805d1ece3b1401e8079005601d439787e70eb620a44668fa300a640dc46590390b3e0f1c4f985b7039204240ee8f6480a7161481f8ec50afa144c2ae809300ba3d9c01e80790832410c2019039166a136c9818571208a06fc941903480573b14015841919863a8c201929320723cd4029843b1fad00ae2c2903f00ba3d9c01e903723f212f403b872f0e6a1f9c40d88cb09fa40e420690431e3e4af200ad4fb00ed004e02e8f67002604047d1810300c9004e02e8f670086004c00a8ec51e4e1cc48d8812909662214143802b00be08cc2ed80cf20520a2c9129026819f195403c96a080570a1c04a8079087a4f5c9aa40158026102481e8013099640fc0b1805d1ece010c81c801502521d4c3ac8767103a00ac82084db0b0e13da015c3c100ba3d9c6a390211fae144c7f781b7005640d200ad039099640fc00a84df00e705547d14015a07a038c265816300260f0481c846504e210842bb904300ba3d9c81f84b508b2116c81e903908ca058c04980e300ba3d9c02180791c3238742498803100247643ab91cb07ee033c093935f0bde17d400a84830c8201cc8909027206a0c5c16982728aef40fc03c858709de41042208d47058e3f5c0aa82f284e340f481c846500ba3d9c021827082c7132c81e80e300ba3d9c021903b089e026c39f87570252004c02e8f67008640f481f903b089e058c76280e301361d144038463091e13bc60384092071132e81e805d1ece010c0b48ec5099640ec2278162899705a47628013207a038c02e8095080a40e4618872f0eb6132c820947901dd132e02e80e3012a30c41e080930b2e2634a4784ca802740f481b92f91d8a01747b38013013b05a481f4013a11a1cfc3ab80e3097a4ac4009809c89f7024c793859f1a8e132e28980f71fad10f67628ff3205228249434385810a01747b38079020206f48e682c71d9903de02e8f67032a040c39787310ece1cf407b8178822311dc2d0849881ef01747b3819500f206e40db9041206a12044e0896d070903862cf90388133144c2be405388e211dc2c2809300ba3d9c03c8095008616840e08ecd207e0b1c26d8053016206fc0de90351f460b9c039896d0222409c814828b01c202640c9818b067e05547628c310e5e1e543f392cf24250386813903f00ba1cfc39d91d90f2a232c81b83c10afa4e0427293b92b6e3fca029d03f010a11dc049805d00f210f406f80e11d8a40a407b89b912da411481a87010ae640dc1e0857d27021394029443d89b611c4034874b2c6e476428988cb0afa40da21dc05d1ece16140ca82e90b4240fa174c05d1ece040c23884db1056) (ReplayFast.packedGroup 6 0x1a6c49b85030c1d02d65358ac8816308ec00040abaa7e303a054c0a3058102767758257210102669f78eea80f31a8417e407385ee01761b7943e80a72b0410d8b3a8087014c021805d173a2c9460282192b8a319202ec0530086297402e8b3f00cb57145a7405d8086014c02e806517a601cca6886c480e721e43ed920e80cb010c029938280bb2a8456440538086550c11684f5275e0cf494480530ca255e43158221023e1ed470186e903c6235a029c30919a628e45924043861248041168acb067a3ffa015d6b30f4500567b08f6f04ba3a7a008c48708fa10aa004cecb172a3c02000c07900ba3d9c004903b00020044762803d005640dc20183bf080e40f482180e7004601dc39891b10086113c79a93fd1d5a064c0d780591d263f5c081812909660fb400a95c720823b1c0324015805640dc0008403002200540294065808600ac81b8001080640f4004903b089e3cd475683bf00b20044762805d1ece00f407380770e6246c40c98e931fae040c09484b307da3b3c39c8807080e410c0118463002a40fc03c81c7090a167406d8493229a0b1c27782f280870044762805d1ece00f4000802b206e100c81e80e700ee1ce44038009134640ea015c015207e01747b380111d8a00f4000800920760ee425e84cd207a1034821874f1fe600ac3988f2700f63cd49498cc2805701747b38015207e12f40088ec5001240ec1dc8001007a133481e840d20861d3c7f980790fc246c41ec84531e6a55c40c981a100864ac200ac0111d8a0004004903b0816101481e802b206d0046000840902d240fc008903d001240ec02e8f67206e01241dc844b097a0f643ef87dd1e650046207800180020554762805d1ece00f4032801503260044004903b20720eec034808b1c360c4445580b51e6a1fc48d881a10e723f5c03d94390206039438b81272052084c9828ff300ae4c02032d03d0002019407380b880cb002481d8011207222ac3f88739000201747b394390171005600880012072002481d805d1ece019481e81551d8a00f4073801480cb00440008009207640e41dd805d1ece01e40aa8ec502b200f481f83111e6a22ac05a8f1d0fda1f8481b881b0b1e12f427c95710241004600081c3207201cc81f84db20820274008930b20790046000801102aa3b1402e8f67007a002481d806501ce40dc03b87310e7a07247eb91150131027681c8073207e136c82080110002002481d846b0b0a166c81e80b9001240ec02e8f67007a039c0768077206e1ce4403848f089e02667568f3480e7056400040118002056481c81e30002070c0048115039200442aa8536802340fc26d85792081000681c8fa30022000426f809c8003002481d9039000222ac004903b077611aca0c87e880233e8c81c8009207601747b38ec5007a004403988aa80233b140008fa32072139c26f9041207e01747b3803d001240ec81c846b002240f407393c700ed0196004903b0057527c073802a8023165c3a3400180ba3d9c7d18101001240ec81c846b00f2000481e8065206e0044820847b019d01ce3f687f1228e1ce44508d6880cb3e8c000903d2072019479a807308363b12039c0092076105c1a0903e80cb3e8c000903d001240ec81c846b00ba3d9c70d8f1d03423f5c0da80652052106c762803d01ca01cc20b903e80e7137c03b81430e5d019678e805926024c12000c05d1ece0404004903b20720eec034808b00f2113c2258f35206e016475693fd1d26064c0d78fd7036a019407380e91d8a40a40b482a5055e40fc8138ff309be00040fa92b880cb06d402e8f67020240e4004903b00ca1d743af876916d605e416385152082071c4b58489208a0b3c16a9029054a409a032c1b500ba3d9c0808009207640e42358069011635a4a3c84df208240fc0e381691d8a00f403b82ab06e61cba021c1031fad00ae39c880722d5004e8738578801300ac03c8111001240dc0498079207a004c762806301ce527c3978043207211fc03280db08823b340e290411fae40d4233853905b60b4c320904480cb024c015903d0026010c81c847f13e6104482181591f4617b400490371d8a527c39b88550e66039c03184ed1c3a141c28691d100ca330c317862d0b9233da032c0d500f2037417089b9206a5b448134043805603bc232802b0086002481b80131d8a527c397875b0e66039c031807928f241042cb948f08823f5c1638087036a1d2a021c05d1ece0404077401382d200aa008d47909ce1d943f892d6801300ac02e8f6700123cd42029039008640f400980e3032a3f5c0b48ec518621cbc0ac8fa316b600448204043882e00aa004c3c100560164004850707d90026015841d00b201e405393fd2b8e002c0048ffb0aaa01ca004c0650056107420b903d0086101481c8ec501ce002442c84652086016403c80a70902120c8208d1d208a4d7c30d83790cbd01ce015841d00f24ff4ae3800b00ba3d9c0218ec5007a105c81e80e700ee1cbc02c80a71ff634740c180f680cb00ac20e8417207a010c20290391d8a039c004880308ca490a021c41f005700ac0328043081240da021c043032601941e3847f00e63f5c0549041037201747b38103207e4ac43a98767018205e2021c0431e6a00ac0268079014d01960218f350056013403c80a70152410481f903909b62cd4015805d1ece))) (q (q (ReplayFast.packedGroup 6 0x1eb43e9839506ce2b62169c173163e2b240bd8a3b0a920a6408e82d328262b92169cac902f628ec14c811d02e62c7c57885490eee067404a95bd02de0b4c559835b04fa4dcc300835306260844b3f42d382f628ec04b8afc82f72cbc0bd9411164a1b740b988d715fa0a6408e8ac90d4245d44408681101e0c9417e417b965e1b740b988d705320474564817b27f60b4a0bdc17b03522b920bdc17311ae0a6408e8ac90dc20c5c0f08af123de45d43d5941127f64784597817b02190bf609a8b0a85330a6415283cf05fa58c459642fd85322b645648319118a0c0214ccb15054a0bf41e78299079a0e8c58c43cd86ba156c2549369030a24ccaf743a395e205cc58f83a315b10a665648173163e0bf41e782a50ab61a8426c850119ae13b458c86970dbe2c541e68298879f0f3c5968ac9054a2b6408f8017164a084406e95c4879f28ec1e78ac902e62c7c2a482fd054a1a8458a850912a24e0434786910d1a2cbc1ab8b1909a6129457e83cd0df20bcc48b88e0879f2b640b98b1f054a2bc4284938116322c541d1c55f121a2cba17ec2a507462cb428483a3165a0a945ab9411164a4e0458c817311ae2b9456488f512c229741e78a3b0702593c92688950d260bf21e7c3a3165a0a945ab941102e6235c57286e115921a8458f887f22de467c58a43a395ca0c640b988d70dc22b2456c95cb2aaa0a44a08431982e64a02152cac902e62c2c8e882a5165a0e8c56c910d2aaa21bc1088afd00322c94a0883d506310f36a08871b27f50a960b991d116162b243508b1f165e1b741528ad9062a1adcb078dc70c6e2c545958b25093a13bc2b285ab10ca4e92152c2a5165618d435e8af1165e144436a8ad90dda2c541b786b715920c540b991d116161a8458f849d0aca2644b15913b0422171488f8b24854b2b245788173165e474458586a1163e1acc1528b250c6e2c5424e856515b20c541b7962b22762644108864d26a50a965858ad9165e16fc5648af115fa504415242d5a7422c5214ac8df15b105ce5978ac903da2bc456c82d516322c542b681e31476150c0b98ae506de1a84b15954b052a51020e1c95b038501ce35b807282235a2408840a986c602a21e3c7971d910efe033894a877719442ea43b9a94a2e221d5c3e512390e1625583ce87030d8c4a943258a960c921bcc6a726c10dce29f92fe86db02ac607434f935647421a0c0910d850c6634f89dc85fb195ca3142f38dba1cb215fc54d057d0ba632b8e5885b716ec1fe413f8d7604fa0b9c1e314760b5458c854315b207b4578817306ce2c5425285190ada2cba16acac9165e2b640f18a3b03da2bc416a8b0b0246547a16acb2f15b207b457889bd023a547a169d28f15b10aae36e8b2e852b0bc4108829528e22aca152c5ed062a0dbc35b86dd0d3a0a5c2a585ad10ae445c55d87b906690a46108801884e70c7c86e42718c465712119c17322e24de2109c35b0e3907761f088c8839b036422441c381da33aa0e0d3932b8614020dbd229165d06d62bc81c7123d04260848b50836718c475c41afacaa49d20d3d2c10bc906466258b0917d657345c0418bad16405a0c1c54f0ca61df20bcd19d244a528a0b1c1731d51050e8ce844882574c3476f411ba6be046a094c253252d049e5998ab91546088456a412185222ca45d08219181104461c1838a821f1bfc345834e82132b6c63340f78e42170426040ef9eca129a070c4ef0dba1a7cab040db976e08ec56440ab9822036c07080f7015600645f8843703c6043a055cc1101de2fec070811126de196c0848c1101562fb40778bfb0a7e0f444bc8bf4822310dc60880f7178603bc07086a501b6043cb36810d17a6167c32091190c462ba4af5410f982203dc5e180ef17f602ac5f68a5302e64cec41387c710ce2eda07bc0ef17f603842d880f7017635fc9a7865b18223fec084d3f32cca53c206dc0e10b6219540778bfb01562fb45ff927701b64d8a077c0ab01c21a9432a80ef01ee0d7c387927717fe30445f68be10a96534c5fa86ab0a9625e42b284551a3d03de5fa83bd18221b7405588af17d903be60886dd01562fb45f0854b01de0ef467940ef9822038400c893701da2f0c0778bd301562fb42ae952316bd03be5fa8c1117a624dc070801901da2f0c1b4822704523b0c35580ab17da13c44d086c71f7a2ffc437865b28ee1f04b4284e481db16c405d8227045259d4223803681c70f449f940e181562fb46028bf509e251ac437880b03662f8206dc49f0ce102ae5f080ab17fe151c06d801704220384071836d1809038e1f28b8701c62b2405581f91816449c43786ad01c22f845ff85470d361b7c5fa8f311802113442b40e387ca038c36f8b8681c70ef40708be101562ffc2a3924117e9038606d811f180a03761f293f281b72fd40558bff09e651ac438869b126e23b451a860e815702ac60280cf83c6047a055c0ab01731954b3140ab981602e460586ad17c22fec36f8541015624dc1f2891d27e60ef43f740ab97c2150436f86c118161ab455580ab0fdd02e605c84ed17c24e4c1e889d507ca301205ccc1101722fec06780192b3a07b45db893717a60e041b786550b62196c44686452ce215741358201006e27ac9cf8bc2819f02e45fd8c052d1e047a05ccbe10dbe150460886ab01722aacad740b998224d8c43880190a26) (ReplayFast.packedGroup 6 0x2f6227bc9e9023e3a941b186c910f21f6c43784f72a4257141898c371872414461d44f78dba3ce44f4869b04221714a38819905e20c4c393965710ca4e5c24e8c3689eb195c08f83631e721f043d689e909ea30549ac44f5988a2f9464493292aed13365bd8b75169256e45b944cb82de10dc5fe434194964f0c0c2834113be0d520bac35d09524f0c0c2817514ae277a260c9e90d820a1c2df8042896b46ec00044b18122024c06580cd2c3d127e2408230891748ac1624481806a195c2de827b07f1117601b89df26851126194836c87f3191445b8648831b007402f959d19ae06321f0ca5d173904a609480988767017c028842c871716ac313899486c3377c37f41c7838e27f21acd1791fb2358219dc7e32629005619d8014869b07fc6a44345849a036446c42ab942652a415e4279843208745ce413b80ce3f2206dc0db181504de3278c648217093ca648d412405014e085805317e5042e10e8448802300444274047945a56dc5064015802a1c3489780470c6e3012023c047002a07b45f0801518222ffc36e810b0b561c3436b912f0c461a3434892a10a8e05ec13c8995167d011e0238015176e2f0c1558c0503da304436e8bff2046224444c8be0808f2fd400ac10b068a1c3436b86910d1e4a84023801502f602c4127845d04963504126838b0dfa0d8400f803103b6036447c813b03da49ec9c283571ef900560f68047189a1c346298c71002a0d1436b868f033e4e9c62f4047802a1c3489786d70d1a1a3c950939b09aa13449c994af0dfa0d5c2bc863708ba05740bd81372726011c51682310e9206d61008648802b0d34386912f002a18dc632401582160d1438686d70d1e4a84897842102f608ec000845d0496529412694a90dfa0d841ac803101aa00549bb88f903da4e140da8357202e41f412e8ee6873b4d3c610434d87a2042c1a2817b073a0874ac0420f86be0ecc151838a82e7057426a410b8e1a44bc31b870d0dae1a3c0f6810b033e0fe41a292a1225e05cc143822d041e31b46c68121062a19447019174841f1b741438623140a318c591807908b634120cfc53b09a247420b9c173254231ac0f683f9068a1c3436b86a90d1a1a44950820f043a187ca9b88910f5647840cf8d83172e09e464d8377258a09ac79d858284f335fc9a792b32691067e1fc820f0e1a08741a295370f66203c30f8891021607b436b86910d1e4a8413c93a1033e2e9469b835f2bbe13549c98a9b1aee0f846b893d3209a329a0cfc3f9041e08741a2861f112254dc3d9880f04f24e8408581ed25421c1c7e3902306ca0d341168b81033e062a1a6c70d0dae4a843489349194909e608581ed07f21c3436b86912542356c5c6871504f221846bb93930aaa345c6768b7f151109e61b2837726923242107d2a11b15067e9c985788217042c1e883f9068a1c348978623254218dc5d194611b15042e08582ab033e3f040f090f6833f0aac085870d225e10844eb8ad682171c341af92a103da0d14085819f1139042e38686d70d1a4a8408587150cae154c9b84047808e405c1298ee6833f154c26785791aee3df2085c70d0dae0d7c89792a108ba0f440f683f9068a188c346869101ae0f7c1f3848127022904964810b0c9a450c0cf939904f20d3410782111b16175c42587b52a6e31aa240c5791aee1c542678f7c88b7194c5d143f9a542302a1a2d2a107f2302c0f083f92542546495083f91a6a1c3436b868f023a593c1fc92a115320fe49508d95023a1c3436b868f09aa0fe495088c3270235dc2bc84d30df2593c22d868d1a1636046b78345194a4dc46bf8ba30f0a3d421fcc70d254244bc2408797049e350412594a9003e00c41fc90ec8903116c0008463847605ea22ecd4129520eca22dcbb703c2116c0918a6488b7313438686d70d1e047426986f92702230c26a964f176e31c434686912542317c2bc86a118a629944b48c4106ae31649b8882301b2031c610933314c23d445a74459976a048c531445586d23082226c69d14f5112610c8b8a887b5164771443b85ee2e62202c3152c560dbca208251192d0ff65a689e916a10fde2d88583154e4dec75343e19ae212946ad43dd862a475c46f43cf8b56291a1e6c6bd279d0e8e1b188f0865b141c44a43258d620c668b488712aee3aec36242fd8b564c4c10e862712250b5629e85612c010a9632785470f9d05ee14c82a482e70a54169833b032e2b240b98b1f162a0a6458584ef15b20c540bd8a3b065a297459282ab8c6e44da14cc29505a6065c5598ac902f628ec0b98b1f0a920a6408e95c9165e188c5028b5716490a565968ad900c32b240bd8173163e0a6408e88131616018408f80dd1649065e5648299023a0a5414c811d02e62c7c3d9880f032e0b545854197832e1ed4564817b147605cc58f85490d42005c5968b5728220aac3744197853204740bd8a3b02e62c7c2a487b30ef2065c0b7819d10760b4c1af8afd05fa0c6422d858d0aba10e458c8561165d0c6657e821122d22b240bd8a3b02e62c7c2a486a111ea01bc4b08b1901da2b9217ec29900b608440b98b1f02f628ec2a48ac9282208c44b0915915c90b4e16993fb05fa0b4c0b98b1f02f628ec5788ac90a920a6408e835b06324f4c1898ad90656542c3d982f10ef255ec39243198386504217ecac915e20a6408e8ae523de)) (q (ReplayFast.packedGroup 6 0x5c108959d06520c4c9b9934903123f744a34199852203dc1b588790fb61eb429682110332005c34b83130d2a0cac1748fa08a5b1eb428f887110420ca4abb86810a4626d407b869b0c9e01bc4aa4523810e022c4d8838113d9147e675821106520c4c266c1c30e350dae1b584cd13491476373851c899b0dac266808b010e208499d87c10eea0a441c880851352246ca5d8f4312e63a9445a451b93523a9428cc9732976246a266c50d099a23fc14dc2110f3e0a4407b86c1010a022414d82f705291436507879f0522021404488ff1e12274c46a44cd803203da1b5c0f7099a0dac2868019141d14363d6879f042213dc27fc8fb2aee23f21b5c08b010e208427f933b0f82140c108836a8a070a441c880f70032005c4f68ea509190dae3e087ad0eea140cabb94bb06d6257c0d4893e8a0720843e0829101060224497891102ea4424076891489ff1eb407b89c50032084427dc9212aee252227bc0850112457a266c86d22261fec3e0879f052203dc04280890c9e130408f8949139e4424a9689770cb6132c481829f0436238a265c2910722195c13e8fb51d4a13321c0c5410a390a4607b899f070203dc14889671e72443436293f307ca272427889e0876303dc35886af129d0a464cf82910761130604580850c9e4df2246c92f297625fa1d8c0f7070327a4507429190de1eb4148436b810e02144568f4312910a4649a8967052203da0bac087011605d21a4c7c1010e02241b58911069224521b5c7c129761eb407b893f05230a44abb42d384fa0fda0bac921267624a207bc0f7133e0b4c0ba890a85a70dac07b82d286d70dac10c893486d70bdc042808905361e843eb920e846708640bd419ba97608ba0bac19b02ea233c1c089f7010e022c04284ca83371304501836b143a0ec4043808b010a0224246854309f613fc27b937904661f1424d87790336047446189c889ef287438586a309ee23c42ab89ba89ff1234043808b010a4cec413877b1e8624d227dc0870116147c41288970ada12942a1808904665314b1a8d2506ca196c7da893e89ef0d6c4bd44f58d7a18c428544cda77e4f9a260c3b10702021c0458085098227dc265c81f094a279a260c08701164d043b9916f0a3612364f78381944603dc4cf83810dba021c04483b10a924d043b9877b23c24de44da845f130a070c507445f8d3a30b21d8c175118d0e0632b8a1d0d4605d407b8087010a0e0445989970e1615449ad8971123252ec3e287791e86263c9c8811d1316153c0cd43818cae1b7450e817507020d6c0e183b1135a27ec32788bf0a9e1a74043808b010a218c37487fd0ef6117c0cd83d107aa04742808d2c87631544a9a4381930a021c04493790f8a1de449a8a1d02ea021c04288c714063d0c4e4939112ce04748b2436b81ee267a1a3c4ff112905d607b81e3133e0dac0ba8a0b120e25645ff836f062a30bc474417586d6267c0ba8381120a25544948347062a30bc473438192ce288c1b780870116146c8c194fe868f25541b789f682eb0d1c1b5899f010605d48e8890b1446259c49a89b50d42194c78d4347810e02241c08a23133e26141a386b513c10e065018a230aca27821b5c36b010e022c501899f144627bc28d8561104a225ca62896686d7280c511899f010e0224752898526f20da44f087c710850d061d880d0845f3fc448842238432238a09fc65704fa28aa07bca1d00d7144400a402b8d2612b425484ab09022af41c08036801f27a403580f7001e47441178c2b09825784437813f00562d841118b628057208408f89e90d360d046578c27093a00ac1b58c750f9a171c2e1896117910dae752836b19650d06410811f13d2193c111834118ee3a941b58cbc8683373c5e5413f81ee08bc03589e9196a088c69640f793d201ac65b89e900d6047c26080f716d2266451a40f7823e08bc03589e909820d0409f80f712862d9a07bc0f7023d0dae99f84cb220d0d06327811f045e01ac4f4969911da31e2117c9e900d6047c2608b651962264c51a8cc519762bb441f413f86ba5a541a040f786ba03da035c11f00d604fc4f485bf0d82010a09fc36301ef5a5451a406b80d618ac09f921715ee047c2608b7923a227a4117827d1d4a3394a35886f101624ac2e485cb1e2a28dca35886f101624ac2e4849d10da1abc2608b790d3603dc1899563229e2f6cb248bfe845f51ac437880b0c56474434d822f10ae17244958af4845f1b84642413f8c56474434d864f027e08bc1118d2d0f4621bca2d8856845f2c0c09f864f23a21b041ea822f0dc2324a09fc11f13d2130409f822306d62ab47528a8686d70f5432791d10d8208be538884884471abc11784f126cd04fe32791d1023e27a42608d2d027e533468c413f8a062e0a035d1d1023e27a426084cd0c9e173c2bf822307aa171c69684fb0dbe19bc33d86c510da21dc3db883b09ea13dc2818b4b1202240cb238b7d027e3c440358591072e0dac2b1848d234d140e7528d2689ef047c4f4927114f23a945f344f58c9e173c1ea84f5267a13da27dd1d10fee293a27bc6e115c113d6a6893351781133690b86c910f21f6c436911310de202c8e8811f13d2130426684f51d4a13dc6818c4519d22f946788cfb062a24ac49c8f1289ef474490b86c910de21e43ed84c110da444c26684f5115213dc5ff8baf2b72) (q (ReplayFast.packedGroup 6 0x1bcc0af813d03fe284c86e413d827a006c34386850d161bdc35186f30d12188423e833d03da076c50d858105823dac78191230a863a24b608de2834b0e940af83a5034a055c6ec41a58d460e9421186a702ae37b46f594911bde166c5384153874a1a943518daf1b5a36e41db8423294e18e46da85ed034a36740a98d9b2922136c42f8db6834b1a94a53822d00361bdc35386f309be52441fa8d9b0fda4cc4a4d9147091636fc0d28d9e874b0e9472883ad80be1a943538a2d07d90e9600d86a50d0e1a143518e3b1b4e01041d28e610c7210342f68e53075a00043108257241a24f4397846b238239543f586411c590eb600d8e3b01ca35b48d28e62874b006c71d820f84c605ea0fdc9bf15950506020803f1c09006e0a0801b012200b40469427280d0586351829482b3311c6994141828214e49024141875a123407b81411b4d03de0aa8415085205746f48e531cb6137c07b414183c20e941d686f50d4a1a2c37b86eb0d4e1bcc0a08e012ada08b4a53820f2936373414388f906c222140ca8df2828307b41d6848d0dea1bdc37586f3014a396c20e8411084605840ac8e511ca6395c1b08de9076e1194073810103f64c840a08000814b1a9435186a7014a5b3c586821d188e355228ec61d21c5123634386f32caa12349038b9b144112360f6848d0d0e1bcc2b48577250a1a8c34386f32caa1a2c1828a6119521a8c35293af0d4e4744666851d12c115de24686a30d4a363a2b8c00f1af512362b486a70d4a003c62386870de6595434586a30f4e4ebc24689bf0602298410887a5194115a61d68e608ac7088454b45438d4a1a8c30645398d0e1bccb2a452d8d4a1a8c59345238d46438a28ec6a306da08740cb451b84ee595491f451993865564ade43498ab20d2217cc35b03520b4a09dc35b05a5041611d9595182e13ec2028963027620d417a82f90cba0414171418b8316406a1c0c6a12af245a41c0450d86123ffa281d1d1023e311c28144ff863e49f211cc4ff015502f611c80bc8a071b0453f44ffaaaa50d478a44fb92761b8c17e44f78dbe5842265d0fb220214547f644c190de1eb4045c6c10115123618289be8117022c055436b89b63f3a038c06d1ab20dac03842e3837a0b8a224c5b12cea32721f1cab51f310ec61b79232872757349d9920e87031b7c976436ba08e20421a4c35d2a6903b62d791b90c3100260768008865f21bc3d6832ba3da478a192c56d178d0bfe114801885d308b400b413b880a258c271893a801b003409d42b9801a0ae20fdc00d03f50b8e00691cc853f0034389429b801a1d4205ec00d01790a66006883c8523003438c428d801a0bfa07bc0f71cb503f624480fc85172ffc9618c9a847f5294155422f95860f8c2694223891249ea0e1d0e119b5066e21b83728333278c1624189993233220bad4911bc104e609c828d052638aa09ccdf9051637f207bd4911bbd03b6076825704c64182076d465212d02de06a814c815f330c0bd40978c72177c216408b844a1122044d0d10bee42d2043cab71d35021634f92d481071b74587406f97c6295404b8b4080c34fcc8fb405d8ad21974a78400d801a236c07b8061001b288c07b829100ba21bc4b39127142e16dc00688910fa654b411f865b269e242a006c985126a0224148896722121f0c8b480f72312017443786b10d8a1ee4b5a8259015e003405b806f2ace55e48a8406f811203dc148896722121f0c192805d10de1ac436291890f725ad412c88ea80bb0214108818901061804a38822300de03dc00b80a307621b1c276829107223a9424082f106b609f4265865b05c60e3434a80bb13b6252402e89ce81071f041488087010608bc48a4083810a0844111818900de1f043d680f7010652ec4bb893f0d62443446f86c509da0474a3e848d023e00acb274085811606243d680f705220e441ad80851222251428f832912be0c4cb0283930c4902163d6808509f6062432b806f01ee1ac4abb86c50c4603b408f892f0b62070c2d98abc81db0624410813881171f043d68291010e066c0cc4085844606243fd877505220e440418087010a022c0ba8ea501da0a64260892f1e86230214cc087010a246c7a188b482eb1fec3e08349091a130428c408b8116021c410933b09661eb40ba957712a9088e045808710424cec0c487fb0f820a441c880f7002e140c260851a83131e7c07b8189053213dc286829b003106260c4829f1206088c490429f81ee084400c87fb0a1a130417489088313062414f890b05d324d41108a0e853f06243cf808501120a6414f8651141d06263cf80f7003208440c442998f5a13fa0ccc9152aee24fa0c4c291010a0224485966b053104e61488391010e022c752891b124a24a42a095b480df24d43e094bb130a0dac41087ad0f3e021c045808501120624037813904220cbc194811d0d0214040cc84f7053e14744d44199810e022c47f8381120904e6037818901ee0dac43888210f5a1e7c34d80850112006400b855b2a7204e42918f0911fe2114482413986ba020c2808185278604e409889df24fa00da037c189052203dc1b588710f3e0e4434d8083010a02240cc8019002e156c1ae8a0f1e1223fc327806f120a06149e194b124d6277c7fc92d283331eb43cf82112aee251427b88fc83131eb41b5829101ee0e4404181991d4a) (ReplayFast.packedGroup 6 0x39141f6803f01fa0ed439787e7276e3a0423e815a80df1a9435389d7027a001c0088403008a059400d86f70d461bcc16281bf26ee005c0e98dfd1b963774673806f0ac629120e9c007002e1bcc00d86f7058a1a9435181d31596370a0e9c01104c6001c00b86a3147907163518293174d06fe214801b0326053c7048e451ba6097c987921d24f1053e37a86f7037e49a209ec0070022100c02281650dea1bdc0a78db129fa49a409e81bf924e49aa0b2c6230d0e1a14176861702c9053e0088091080607ec0118623029e03c4a25815b83b212620a7c4031b5e001c6d0801b1b4a004435286a31b3204f40c992790e7e47640a98f9e827b368400d8da51b320a4c37986f7058a1a9435389d70d464ddc00b8a451b350246003801b0dee1bcc2058045012204e650982bc821f36842e58dac8123102c0228a130816011404882ed08fa196c27680070de64b6c08781390b423c0a087c0110dea1a9437b86eb0de604f48829485029e0d94087414f8d4a1a8ca428b4513d20ff41bb8b58827b1a8c5d34139803604e46e58dc305123722048c40b0022188c35286870d0a1a8c30b90e280eb059400840458022188c35286870d0a1a8c28e4011808a108c6dc8007082e050400d8e4d1c2203f439787e704ba03942058e79002201d42ca8fd50af63a4416c8e2705d6259203ac40b084639e420b8e6d076e3a3c23883f109ce37c40ad8e60808b1a1c37981bf000e1a9435180451d16382c206814f0c7101160228011000e006c0e281db012210640a0807503a604f439781f31bfa48346fb41f3803603f470b825300f504f600d87e7238207cc09e825d01ca03f4a728737049238520f9c01b1bfa37dc6fc82570fd504f67218e171c820edc129813c80eb001c0088045038a076c0488419028201d410391c483a703ec4e0407580361bdc37982bd00ea1cbc0f981cf8d4a1a8c5658301008503f612e823480eb006c37b86f3057a0bac20c87e7039e01d47178e3111960edc7cf8e3507e638cc0e984730126125407e8e38839f381c7028f9f119638241478e0e80eb1f9c031801b03ea01d47218e41076e527414f84df01fe073c6f340758d4a1a8c12e80e505920a2403a87370f520bec1c880428123006c7268e1104ba039401f809083b707140228011000e006c20684031c9a38440a0825d01ca024603a872f0eb64704a728e270ad20bac07d80911a7e4bec1d38e8f1be214946fa41c5808a0044003801b0dea1bdc37586f30bda076c206840321fa3934708814104ba039403a87310fc227cc2008e7f00420ed41728de5097a0f642298dd701e249540e2898905790b960198e7f0d4e43dc0c988a32d8a375a0edc2e5086217b40088ec12cf24acc0ed42e58bda0e92022c6a30d4a36e4b0e804483f71a1c37981bf88ee11f432140459b7210346d784191b5a001c6d08db50036369400886a50d0e1a1435180451b46537c17781bf04a2520a0dfd49d1f3e232c5868db11b6e125c0e98c8c808b001c6d0801b0d4a1bdc35186f31b4e284c15e81fb067900460228011084636e2008c045002217b400d86870d0a06fc20584170846187473c95891cda393417683b704ba0394987872f0fce0fcc7cf84711cfe3a3c147c09312c906fe022800708463842022c0110bda001c00d8045037e37f46d08e111c0e10640a08e05076e07cc39787e723823e7c1f98e0908e6384c3048df704ae1fac3208df883e7006c9ee8dfc837f0114008801b029e07cc6d28db91b5636bc20c8dad02f609446d186091b760a3c6db81bf0e0202942c28572851f166c05241f3808a00442f6801b007e07cc7218e791cca097407282cd00ea1cbc8e094e51c42182473d828f08d638c473b809105ca25920f9c011008a053c00d81f31c76057c6ee8b212922166c26d8e4a83e709740bd414f8bda006c7458db51c9239d420c803f04ba03947358075076e1cbc3f391c107e611cc74686091c4a04f60f99308808b001c2068db91c223a2c87e80a51c2200fc00d8e4d01ca097403a873510361cc439e86f50dee1bac3798585008a04f46f284bd09fa005c0c992790e46375c0d08df4827b166c0a78e8f09ba37c2022c6f50dee1bac37994911bca47ac708801b1c9a1a9437b86a70de60b146eb8293008a51d45be40118a46168409e8007074a3a3c73381bf1b72384401f801b1c9a097416680e50a8639e4201848d002215a61478e368a8711c43b54539803603942148e4323d6136ca488ddc8a4704f40038d2b166e0e94246c01b1b7239347088e671d1e3a44072825d007e0b34235c1bf08ea1daa214c01b01ca037c6e5413d88f604f21d6c28700850e9635286a30c7105060a08dad00963682003c3ad000d076e71496c2800f0fd40038623074a1a9434386850d461bcc8718619067a03ec0ed89868823006c12d82591b490596352852282a717b48714007874a1bd437b86eb0de6001c206815302be37920a9c007074a10342058e8b292211e40ab8df109ba3a3c09ec59b24f5001e1d286f50dee1bac3798153027a10c40b28de5000e056c6f843f580361a9437b86f3058307fc50981a5a1ba08b2003ce79034a001ca528e26800f006c72680e528721cbc5ad8e8f0eb6040412b800726363a449688e66834b1a1c342958924de187209ec6a50d46108c31c81a50d4a08b41d2801b0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c63f817a80b303f409e80590e1635ca02cc0fd1ae60f2c003813d0a1e01640a0864d26b6155c0d98c591a4635d45fd8a8f032e35bc091823b106901660878cc901fa35cc0a78bfb1aea04140cb864d1ad6316464a82251ade08741b386b720ae33e42db8058820b35d40cb86e31ad6316410e8104829f04f428781b31aea2fec62c8c95044a065c6b786b706ce04e611d87f881fb03f409c4141821e332209ecd7518b2043c6648bfb02f60d5c202410f80d6043c6b98139823e35aa087c06b1ae603f65fd80170422316454795c501ba348ca338d4281ef10cc21a88ef07f60fb2052c69d0c9e117c8928f5f22821cac33f942c80df01bc08f8cd080df01bc3d3820d015501be03789c30faa21c488687d106de1b0495f89cd062a4eba03ac11f152901be35886c5076221e201fcb550d820db4650822500de2e7432b803e80df1b041d6403f98ca334401f85ed21dd00fe3558d8b0b6e00fc02c87bf2589016613586450cb65494b698ca2807f1aaca1f90572312510423a81f50f39006e509943c800f001c0b386eb0de6006c01f84ed000e1bd435286f70d461a9c02c8e5103c603dc0ae836d1cc20d84a7784bd2579006e00d80070d4a1a8c21084092b12438c0b38e60808b201c14d403f800e059c00381691cb5006e00d8167000d006e003803f008a01642098e61003638ec00386a50d0e1a1435190e302f6187412f91bb1c0101660228e61003638ec00386a30d4e396cb6780a504b212d4700404581ee001a01fc007007e03dc730403f803638ec01f8e5701d2161400380450826107c7298e5108ca1dbc2498001100647643b185ed00b1011600d8e3b007e008c00386f50dd61a8c2d380f3038e0bb40008259052900fe00386a50d0e1a143518427081e398428e8007084e398420d8e51084a396c00d8e3b2376380412f814e80530404171401188b23122003c6a3052a011401f8011000e1a1c379802900de01d46d18da7082236e407e810f1b5e181c322410f87a20fbc0b5842c81fb1a9451686a72b6e36b203ac6f300361bdc352822d21ba07c451682571c463854164828700ea387ca4f80918e5e1e5413740758d4a1a9cadb406f808a1bcc00d86f70d4a0044014822d21ba07c4516803f000e1a9c7238da51c56385c71d95d50822393403795b71c8101be2f6801b008201bc41b8e4280df0b44352822d050e17b400d86a30c0e393c23480770e5e1e548e083bf24263e641ba8e3f07420cf2022c00700361a94022822d0402489c143932700be01bc7238da51b9601d4720406f82c20114100932700be1a941168287244e0044003806f04ae388c6e28e1f00eb115ca07406f800e0114913816104024c9c02f80390d4a08b4143803f00221a8c6d98da31b3236b4208931508ae36e43a283db100e36bca4686071b75011600886a3052a00a602280291b42095c6fb402984ba00a2022c01b1b4a37f41298e16807f004400d86a50d4618e48718db91c9a389c12b82948023006c35286f70d461bcc008863921c6093c6dc8e4d007e011470882bd04ba2aca022c01b0d4a1bdc37981ff034900fe3528287045a006c7268e11051238da008c6a50d46011401f822d002236841b6827902f500460088045007e01bc03a86a30d4a010c11680910c120c0429640918d461a94021822d0d0e1a1430b841d02f6097470586a30d4e07b453840758d4a011401f822d00de17b4003842f0c1201d40878e7280eb050400d80072baa17b403a8e7b1cde384c3b1925901f901d6234817b04ba381c9908e04808b01bc008860b1b7205ec12e83f51c2100fe03780110bda001c00d86870dee1bcc01f8db90c1236ec03a8045058a53f432140759b660b3c6d784651b5a214c3b1403f80de00fc0bd825d07ea381a01fc06f002217b4003801b0dee1bcc04886091d0610bc02282c51c2253f401f80fd00ea39fa048c5ed000e0244216810f08ca006c00395d50bda05ac9908e50821f006caea8e85234a39a2048c01b0dee1bcc022813880eb496491c406f8022001c00d86f70de63934723860b1c8601bc09c801b000e0044726860b1c86391c03781cf1bf901be00d86a50d460114933834d045a390401c8dcb050e0cea008c01b0d4a1bdc37982c1003600446d286a31bfa098414a404580be499a008c06f00361a9437b86f302f6097c1608da0800f006c00380110122011403a8da51b6a3684087825f027901d60488011008a001c00d80751c9237f47208261029f172c09ec6a50d461a9c80c4075802201be131816080b31a1c3798da90ee101160488011000e100c022816500b201d40378e7c80eb006c7248e0b0dee1bcca7e814f058a375400b81c480df024402c8db5003639240038e0b007e100c73a80111e0a17b403a40598022100c02281650046006c09e805902a601bc4b285391c95054e003815b0022188c20180912896016409e81bf007e054c0d5817503c62c320dfc4031c0e054c01e81ab1bb5056e02c813d000e0044201842900de056c7038dc30076054a0adc6f300361bdc16286a50d4e275c351803f01fa1cc439e81531ba20a4c93c819326ee005c5228de082a71a9435181531e0901be003801100361a943518e431bfa098401f81532655016609e80070022100c02281650122008c311801b0d4a1a9c03780f1289653f402c8e711c12) (ReplayFast.packedGroup 6 0x1d240b580011e7e2d4c05e8d7681430144115406583c20042023c017003200440d492450b62195415e802b028621ea00bc24904fa195c0088193005605ec36090e30c7212c40f28d1b10ea1e4400b80a1008e02a424f4047842209f414382f106060abc13282691d320e7c3a19070802f1b0401590e3001e346c43c86390cae00441ae823f02f60cf4164895718c90046032801112b605641d580650cae00ac008813b002e0844055811f2546011a08fc02b2be6019432b80110276005c10880ab0656047c3da8f0d10f213c495486c482b3004405580650056056406e83e51a3621bc3d6851f0156005c108802b1a3621bc3d691ed10ee20ec0ac81c100b2324c64d84f3134d056600b8211002202ac0328657005604ec08f81591a3621bc3d691ed0675056603286570056004409d8017042202ac0a7d16322a62c143d2411f80ca195c01580110276005c10880ab23be346c43789311915011e1978d1a802302ac015817b001e00446a88c510c520832008c00f00ca047c1af802b1a4202ac32b814f02b20a2c00b849f0422014400884ed09e2011c1388c488023005c108800f2aaa0044aa741598a06053e08f80ab00ca195c015817b001e0de400b8211029e13cc62d8b851af1053e007818910de1eb400b8211015655dc632406581560ba401595f300ca053c8b14065805657cc0bd806504325714638814f8dba05ec032821900561a6c0a795c506324a8c0c192cc829f00ac6148a65188250d44c140658056005c108916d00c904f6a1a9033288d04de5d182f719a901d65a7806f85ee30ca01fc62904764844893402b84fe00ac253866b0b6e0d6c13e803f2342003c09e96bd02f628b455e81e5032e5af42db8a2d157a079413e84a7017635fc1ad865700de1c9486e929900ae080c27f8a1503d6149c13c8605198501be1ad8305140e0e0c0c38352807f0c040d7402b807e0d7c32b802b0516003c09e832300de01d4650837718c901d600789a11aa501be09e8570805704f40078d91001e04f493280590cae16dc037802b151a04dc2b6807525c21b14a78886f0cb6208411e4075827a0ddc3c48074826f003c6a9402b827a003c6a9803f03d20164037800f027a499432b85b7094a00ac9708c9b0ce21b12015d6bd0cae0ddc015815880df003c09e8c64807f04f4007869b16aa08e402c803f151a01bc6348c3f18a204dcaa5403f847204f4007848102f22d5401f81dd001e499424080592d7a195c2db85830c8609ac21b859f0c361884311868f0d8a21bc3e08821029e2a0464f83230ada0a9c62841dd801e2d5432b86c10e224e2c0ac41798b6e284c3b6866b0b0505660078cf500b21b04142838f02b205e40c484a503b908e609e800f16aa08e401fc65b064600fc3de42a7998e44246474285801e222c6344239827a003c0cb85b70cae190c2228583047209dcb5e86c1050a0764388427f827a092636089bf008508e61538363002d07ae1ad80bb04fa09220eec86d222621bc410800f00b20e3c28b84372646196ca278d9082ff3cdc12b8f40827b195488f82110b6e598c31981dd11923ce41a381eb027a19540d3821112b6277c266922507f205fc11c8a5f2aaa29320f5c3470b6e195431981a703ba447c4ad827f13be13340f5427f868e195488f85b70c66069c4ad835703d748941158aeb04fe07aa1abc6c106da1954b3188bd068e1954b31911f1e7223241e886330422006c8f683170f56444c8f0923106ae196ca92922119060ddc55f8c4d18a61ca453243578caa4dbc272861b13e209ac8ab859f068651bc1458c32868f1954b31910f12b618cc2db8347193a59d432a966323a2447c79c88c907a20844363886f0f5a202c05591ed098e322a1a3c6552cc6474488f8211221e08e219dca6d1026326a192cac719bd0c8e0078d90857b15540c281b081c747dc071884883630d740d892ae835f195c15e81af05850bee2808058847b08f4add42e5a83e476a171c53100b10b6621c805885a3305457c402b8ab6141c01584811b820cb2164cc63199e0ec46c642c186ca4d245aa4171894a3f1c692889102de20840b88bfc856f1b7429e85611f3a21fc339916f10b90a7e350887e83cb06142aa827d1d4a495c0f28afb07050a765a18acd17762f543c98c0c85371be471e428d86f603941464295aca23562003c00706450a4e00383a2851f001c478428b800e1c3a144c0071da905fe003817e850b001c7bc4279800e0e62137c00722cd0926003852e835b001c0d6420b800e082a11ac0072c350896003935a840f001c79141fb800e0ada0f9c0070789076e003913c83a7001c37f41cf800e1a620e6c38700e244cc60d8b470abe419208fc11f032d071e6118a6f251d07164438058837f306c14541a5ab9a05ea067c325036d003e067800e832f01bc6324189a6c631ea0bccd572762323a0bac25902f504f626086c6803719541e3801a80b304f402c8cc882d318dc32a85e282cb1b74350956e80b331646ba805903c60d5c4864161862a0dbcb3e415b985e05ea0a9c21905ee1a8414e9124829f29441a341418b6219541fc8285039a2fc209ec1e100b1043e2778b00820b16c432a92cb07f20f04221802102f2052202cc05918b103f61b787ae80b335d45fd805902821a841b78a7d1679016602c810f031233246ba8bfb18b2)) (q (ReplayFast.packedGroup 6 0x24c09f84b10ab60d74a0480bf19c206042d880ca817f0fac2d1924c812706a41b6803f02f657343d9880f22d21ed40ec80bf03a606a409f800f0ca21a740c4836705fe1ba43cd86dd0326024c04d41d9817e038a0e9d1d1027e0cbc1a78092819700dc14190ed0c92032624180c0817f04fc1b0409386ba06140088a570ab60d740c282b709fe40b4670402f830a0c140e98093017e032406580cd005e0de41378a6683a70d7418281d305020b54183869706a20d5417381d8860f0c142ce805885ab09bc1ae830501ae0c6402c869727290a061ae830503a60a0416a832506f20cac244942085030d74140835506a61a54b1742d58e22075e0eb8b9e856f0c1c191832a835300ac09fc1e303520c140c2835d04fa2ff4149835301260c9409f87108353037436e81a9001e1a741ae82b704fa4dcc1a9869506ca4d3c07181dd0cb60b5215bc0e306da14f406e816f0dba06a40ee82b71f6a196c1c142b78352077406e816f001e1a741b282b687071c0c14f4379830a0c141964359a2de444c2db80e303120d6421b86430cb63f1c06e417181c6129c0b880dc86eb127426242078602081a1b5c659109e0fda1b3cb7701790d8e0a0807521760622153c5ab054e0f3a1b0c1e900850d660719107031108e611c810486af2b4c3138c508697004418184d2868f31ac19fc17b0c4e319219ec47701810cee0d180a90abe02aa197c53d0a82050a02cc53300b10cb629a8058865714dc02c4325888a01620c3c18700b10c8e2238058863315d402c4185830a0162183c4af00b10c162aa80588607154c02c43018aa2016217cc65505f10aa62d882a885ff1a7442242e98cae146a166c6b922e5063602d818c81df5af407741698b6205a200dc01b28090b2632b84b0857b16ec1c240e18a8a0382154c65515bd0a9e37395a0851b053c2a78140850b0a3415382851f890a9e2f888ba851b0dac7e284dd21e50a2e5948b1d2afe2c4a142cc1f09ba17cc878427fa1063f7c28a908684f30c5c18a806484e755c455741718cb605c2138c95b089109a61ad827284cf1f043d691ed1f2a4b1207bcce301ed09262a38a76801f003c6c741c7801e071a122c00f0695090600783588213003c084423d801e292211cc00f0fb1089e0078eb2841b003c6c941eb801e53ba0f3c00f27c1079600793da83bb003c66641c1801e2b9a0d8c00f240106be007917e835b003c61a41a3801e353a0cbc00f143d064e0078a288323003c27c4189801e35720c1c00f18a905fe0078bf682fb003c66c4179801e310a0bbc00f17c505660078cee829f003c6864143801e34020a0c00f153904f60078bc48277003c5dc411f801e2cc2082c00f1755038e0078d8481bb003c6cb40bd801e3442055c00f1ac102a60078d888143003c639409b801e34f204bc00f190d022e0078b5c80eb003c6544065801e308a030c00f182501760078d38807f003c637402b801e2e9a00ccfe921ca145486f40179a3a0162008c4a900b1003e05580610022003c03a8019044e0bfc4ad832c801f00fc015800f002e01d400c821119be322a015c00f0056477a01fc0750032084400b8cab23da1ed443c800f00ea01840088019044e195c015817b1a36449c26b8d36801f12cc03a80110032084400b802b001e0e4455f80ab029e005c0308075015600acaf9801904220a1c0bd8d1b283a21bc43a87ad0f2247b46528cab1302326c610805d047657ec01f8267059a0a32007c17b001e18a401580750032346c43787ad00c9003e030865700ea16c4015801100320c1c360833d0002043415482a3002e0e1c0bd800f168e04ac8398f4504b2428c2ef8427082a426484e8529213501d603a80170056003c36090e31b223284192836c80eb003c00b802b0d82438c6c88ca122323342030c24900561b0400c801700c2467435f8a91028101860088061157e474403a802b2be6005c0bd808b012e04f41d74097802e22a49ce87ee811700ac6858d9508b622a203ac01100c22afc00b802b02f618a48b692cd01ba2c146528d351b02194c2a386e101c50196108801701150186360802b003208441848017070e50140bd833d000202ac030806520e60964ae2807480cb005c0158b6f2b8a337c610406186120e1c0db9073168e011e11d8c70802f004400b8019008e19541ae855903a606a42d8895b057a467482c81b102fa04141418281244a271c24a805103ce168c1d9874919b9011e0308059008e13b400b80190d8200440d4895b0b621954015810505060a048ce9059244a271c12280510e924dbc43d8b37090e025a030c017003200440d482bc808f00ac008801703523514437880b008e50bc28987ad00320844588802b02f6064431495c1201d011e030802b0022005c0d48d4510de202c0238655003216c4183817b001e0194a43843707a20124965936f163621ec9139225166e118402892730f0e114c225817e80c3026c008835d09fe1b7c00b81a912b600640d890590a76156c4e3944d00c1026e3608011002e19541ae81a30482074a032c5130d82004400b804700320cfc0c9802b02f6521c1e8804927e6346c437882126760dcc0b781b9020605dc3b080650e2206a41ae84ff0142041414087410caa16c4183895b032606b48ce89f901524dbc77d8b3702d63a5c79f809b1e9502a6230847708fe) (q (ReplayFast.packedGroup 6 0xac00583e50b6a2b0c01780dd01360db428388b109aa0c0c08e81a306c500ae021806106da00ac0a0823303510186049836c8087002c007804300c20f9417d4061826a002a021c1e5017e0db40c480430ada0372021c4a50dbe1a8414f911311c2010ca5680dc808710dc123800f80c2002c007802f0086156c388829280c3078c007c02f0086026c14681dd00c20db403a800f0d3a0704374877d22d2318408f4061805e05f2021c043005f07b405d802f010e002c05c800f2a86077404f8061012e326c03283810115025e05d800b010e02e40ee9543005e027c030800f012e02a408283810141025e00580870172550c05d833b03ba0cbc01781c1013e215c44880ab00c209e437487b5012e488c0848328815702ac7fe8182813f002c04380b903ba02ec197802f2a86195c0e0809e8177002c008905d0175018603081768177002c0088303005e0704043828d01760d7c1b681f90d4209e40ee86e90f6a195c16488e50a0e22c41a5827b023a0c9c9d440bb8016021c05c800b03ca00bc1469543012e0184283834b023a071a059c05d088100be059808705920db435084a70cb616dc05d800b005e2abc14680dd0312038c0a7817105e60c8c0ee9675187902ce0f2802f051a02ca05ec5070956253409783d2813f0d6443f4097817a05640a1817914ee025a030c17f00c22ffc09e82490275021e043809f018a032c00583e50b6a256c2d894f31ac5032e0058087013e0f942da895b15860d7c2ad836b057a3aba062c087013e002c1f285b50b62256ca7980c50a0e2dc2062c09f03da002c043836d0b624d3c062833b27f2256c4f880cb026230f415e81d6819704741b140c580160f942da895b0b6253cc1818d62813f002c04383e5013e031432d86550b624fe427282a926de46749128f9305f60cf428383b2818b07b4043800b018a4fe48ce8211013e0aa432a937b07ca03bc1159225252a080c24180c902220bec0e0811d047a079406540ef8016021c9fc919d0b6219541f28f9300a20bec0648b1b166e064a062c00b010e03149fc922709c9031604f800b010e4fe404385d90bba467400583e509ca4dbc9128f93135e0bec19d8d29067a43fc8748f5708ae053a04fc00b010e0f9478f408781ba1b740f690e306da003c071817b054a053a02ec0d52319002e043805d0016037436e809f03d2038c0708188813f0db4005809e8167037436e80b30055021e1b68087018a0a3400581eb2826026c03a408786da010c062814100ba002c043819b0df5021e06281eb00ba0a340058086818b00bc02e817d035a01d41b6800b0d42053c2a586e1246d00fe11d8ca28017002c0f2401782460dd2005c00b00ba06241b6801701ba1ad4005809b00ea05f41b481dd0b620db401f8cfd23de09ac3d596150b0500fe0f18226802f026c03a817d01ba0b5c062400b81ba00fc35b80ef0c9a081c071835f03ba065c0bd80f907d2030c03a831d06ee043488f820d06da08ec5198c9719460f743dc855d0cb6089c133888326de005c005410d86ee0c7435b828704220db419487ab22261edc8f08ffd0e0a0b3411b40f983ba19340a488c90422083417c836d00ea0c5c19491d5146503be1b680ef01f201d40a781dd01ba01740b18abf01c61584086803f06ee29c4406410d87a211440a4837304222f3207cc0ef03ba0d7c326813f04e218cc16940ef813601d406e805d01de038c1b681dd03c6058a077c58502fa19d4062c1af0e220504086828e818716c426682390175030686e81ff25b9027e146803f044e4a3a04dc241013e598409f827d0cae0d6c53a80c1013e4efc1b2813f03ce030c13e800f0d3a0a34562836d0d2a160c0ee865b0282130c04d80a116fe02f2060c09f2cc24b7c392409f827e248c7da863f013e1c9407c872506b60ba4187409f84fa3ed4491848306b60d4c32b84b1013e03140c380a700420302062c27d1f6a248c241835b0cae03bc2d2409f84fa480c190835b06a6027c49140c384fa195c258835b018a1a54190864904260d4c0c68273013f030c04f8feb04730c8c4ef418d8d2a0c7c34b835b0c021c94174830f01860634118421384fa031434a85831afe598495980ef04e6481c39240c584fa195c1ad82132692344c062965b14e9079e11c81e700b908e632c813f06b602e416941e781ba12cc1b6813f03d605f4a8f803e830b061402c41e1862a1adc3fc41098212003c11c8221048a0ddc03041c7851a504c0e081c6832b3d347f281951ef50766018831f22b208040e58fea83a71dfc92381211f0a049a0d8cef90a2a3bf20d4c6a10056053c0cd82a103da06c20cdc6dd01b9024e0bd802b047a0794350803f2b9a1ed4abe80dc805f024c32a802e82c705040b1805c8327141c2164181a4be29d2086c193029e193c00785b103021be4017855b060a0db40f280dd00ba05f403a810d06d20c5c13592c50e121f1432d88250336190a0c9c5590ab60c140c9853b29d6060407186df22f9064e2ac83050dbe14ec2ad94eb10fe45bc0c0814f00ba0dcc2258a712b1906062ac833b0609047ea24811e816700fc0c0817a805f05ec09f81e5005e02cc02e853f0dbe06a401f818180f20db2059c36d016608cc0d440b38352079c0f0802f016602fe2a0814e816702cc388802f0dbe02fc08e80cb97de0db205fc0b3005e) (ReplayFast.packedGroup 6 0x48da033cc0b00d62f4c0bd80ab00c22edc5f086dd0476019c03f8627180901fe14b8c0480cf01ac32a85b1003641241c3966105f20c34535902e80c32edc1b780ba80b701ac660836f1761012e18085a6801f002c03086370096404c0bd800f00b608746c8405b801e3042024c21d1821003e005806b02f6018431a804b2026003c10e805b0092026c864405b801601ac03086370096404c184877f14d641e2024c0610096404c0bd800f0cb6087c10a821b0092023c32b888301aa0004033805b087a41ac322807f0842105452c88f7215642c43cc80ff076e0a4206ac00b00c218d4125400f801601ac0bd80610c6e18d4025901301aa22246028cd1173a220c06e907928e20944007800106d259e484e40dd8016018431b804b202622245ce86570c6a362ca4580b118c90356005806b02f6018431a804b2026026e4ec907904a2272c0004061a18e05ec035804b2026097c130825520f23b8c4fa80008097002c44d80490392002c02590c70c6e529411680490a22430c23782310402081403090c5237e195c5184061a0d600047db8287037a13742c1865714b200143cc82ef0ebe0ccc0a3404b801601ac31193ab00920724a52800102ea41e44ec920717364324b2d85810be60ccc03090c48093002c44d8049218e012ca528001013605d483c409b801601ac44d85110092012ca5280010db21a44863830913b20a8c90390c9229e48542f98b472139012e0058049218e226c809817b04be095404d90788093002c03586370092404c02583090efe41e452e8b168097002c024889b009641ac127800102f6016e035901304a210f460e9078809701ac143804920263f940fa817b00b600040338251087a41e42108415292e037485590b105c2012c1db909d05221e64136405b801601ac02485112186226c32b82ab06b635041258065049a427401a8fb701b244cc20091aa8093002c31b941f145a529c116805b08ba00dc0f8820103fe41ac02480d502f50126035800b0c6e507ca538a2d00b600dc0ff800100ce080483581f1045a11741438fe50842105485590b1076e037402482910f3209b41c3909c809301240ae8f7a81bb041c0818fb702a23dea06ac06b050e3f9477195ad20f2481c15792151e9a427406f803b04da48ec03b405b801614448618fe500fe017c02b805b1dc642ac7a681951ef6037c391407ba36a01ea069c06b06b6277c1c640cf80d606dc28640cb8a12002a062c06b045a04840db83091bfd02fe035822d024206dc1849008817b02f445840b98172304205dc06b17a502e60358bd3176e002c2828b5701722ffc38580bf0aba4a2c05d800b0a0a00540af88d127561a3c4f240bf8d6e0dbc5558c0511ba2f8205dc00b0a0a005426c870b068102e60058505121a15742b082d9069605bc08e8518815734640508d3b00d633046968c7d1899028669d8bed1a323134055817b014201ac0058cc1062a0dbc35a87f90476594469740a180d633041b780a0815731340bd806b198202a607e9312814301ac0058cc107262e0c32c8315072a59f43ea82110f7628641668d34813f3c7c9bf409ba952000204bc3050309024e2b28d8080d701ac005408b849a0002043d4a5045a41640ff89c7119101d60d88eb080cb093412580d514d101866ac8c5d0aca31b202ac4551865013e7558ee10132010e26f8d5880570b6c774402196aa189c567401580161bbc015912f0606155c36a86bd0d521a44347855b002a00845ab83091a521b7c29d81d326fe08b40278043036e37ec80586e906161ed419f9577053a3022021c3090a76010c6638d5906ae2f1c6fd8e9480870c2429d86fd094a15b48058e0d09ee44ec669816f06ca0d44021817a809f0c2480680cf204900ae00586ef00aa1b5c347802b084205ca015c00b0dde015436b802b0d1a00541e683030ab6155c8a29261085a085c030402b80161bbc02a86d70d521a343488557002a156c0158b57045a4dfc18483cd0c4614ec37e83d1099e05b456b81c90062052c7a99145272a092c3368a09009e1134567828a80ab002c2ad801500562d5c37783cd0606155c36780550992101c21089b3041645140ab818f02f6002c1168015061227440698bc700a6401479683111d69015600586cf0dde0f342ad855702ce057c9a5805480c31be443d402b80161bbc1e6855b0aae00ac36780210d2e13240b38055801600548a29261046a10b2015c00b0dde2d5c2ad85570dfa1be400a86d70d1e00ac267842115ae529c2f4404f8a760c0c36f869d10fe45bc2ab86f91ebe4f54321867d0616590a021c627168d0086005802100560c0c2ab86fd0df2005401785e900161bf400a94a70462076c0ff820103b21af43678d2900864ad49038b9b13b2053495581cc80874ccc9469299197d00ae00584d10dfa1be49cd84d5278a00540158665005e2bfc2459331058900be5ab800a8057002c26886fd0dde1be426a93c500420054015802f0dae1af45ab8231145a08044198401018e2e6c53a402f82be1352015c4d523d6002c26886f9278a008437e802b2751008600580150042370437c86ef0dfa0f341f384d5009e016c02a829b05860b7497e8b9b080210b2015c29b05ba0054902400f82f60874650400b8016003c015802f032e0eaa017c00f12b600bc007800b00560f9456e402f801e)))) (q (q (ReplayFast.packedGroup 6 0x159c67840f199fe10dc6958b3721720b3c051812f01361bb43468642814711b438f842708322d4c77090a701ca114c7a480f1008206e47f181a101fd010602082990e5e01da022d07501d2002c0228587216a2504694927b016611840ca90af0146124440087f5087d028e18290af089e112c7a490a727fa028c8f581a106960cac34783c3013603441f6404582f641d40748d871a9a01244ff82f5041a119c2b78045092508365ff80491b0e05ec2028c5e8303136c0f7400b801604f606f813c828759eca5290148017002c865894100ba03e40e5817b0fca4dbc049824f2cf6447402894d88127191c32586ed0d1a019a005c00b1ab2024c6ca400b842a05cc83d821b041a084c86682150f2e00040b9907b08e206040bd967b223a08ec0378427084201445a7800f001608c4074827b040641b40a18ed115a1060610990cd042a1e5c0008181008e05ea0c0c067042a05cc83d821b0426433410f81ef06fe089c0c08224844f040c0b1909e83031bf49bd830503020654427421f8d1e157472e84e709c215942b68fb901a22ffc0e4805905b20c146968d09105e2a4a10dc55d0dda1be432a86570c76019c05f81ef0d1e15b417142158aba0854452821b1a8259ba10dc213219a034405f8657049e086c033868d0c89086e378824f017e0aac9ff80c0842b157410990cd068a08540d1966f042f05ec058c0b118e1085620390ad13e642f420080d1081a1054516800f1dca575c3c042138426085486785f10be642cc46c8000842b188c09786ed139600ac4b742138c4604bc37680d903ae093483d8001157617dc867820d805642ca0e7c04906de317a0e5c05d271d046685c8701213501c60818070822f046408b81ce82871bc408181cb028507e68c2817a80e301c40bf8163050a4192016c031005a007c47b82830c89065e0fc81971889082e5548c10817302e4529406d82b2068c4e0406b8206066c0368d4c80ab01ac02a406f80d601ba010c06b004106060358180840f01ac79241ff80d60b9209bc06b026d07e603582d082d301ac160400b82d2002a0dfc06b037d07d61a4800a83e313d400541c380d6070a0f7c06b178d06de03581b683db142c00541eb80d6596a0f4cebf0015079e0358c0283cb002c035839a83bb234400541db80d6334a0ecc06b0561075e0358b9a83a701ac8e941cd80d62efa0e3c06b159d07060359206837b341c00541b397ba002a0d8c06b195906be03591da835b01ac99b41a980d62bfa0d1c06b277d066e0358c1a832f01ac60a419580d645120c9c06b1ea5064603588d2831f49740054025804a002a0c6c5e70015062603583a8830f23cc00541859aca002a0c1c06b0ced05fe0358b4682fb01aca4b417980d61dfa0bbc06b15dd05ce03589d882e3289c005416380d644ca0acc06b2cc1054694d800a829f5944005414980d648120a3d3890015050e03591dc82834664005413f8db6002a09ed135001504ee035887c826b144400541318a1e002a097d12f0015047e36a800a82231c2c005410f8d7a002a086c06b184d04260358cc0820f01ac65b410580d629ca081c06b070d03fe03581ee81fb01ac66840f980d60c3a077c06b19a9038e318800a81bf18d400540dd80d630ca06ac06b0611034631b800a81371b6400540678dae002a02bc06b16d901260358cca807701ac66d403980d63202001c00302be003a001c00b001e034436986370c6a00ec0018f87007208c44f983b28073003c033803b03fe03547b4400380923dcc01d80df1d42000c0ff809b1ed1000e00580d10c6e00ec06f8ea100923dcc072843701ba0a1c11893bd0072015c7c080032d8e503206fc167001d035606a8049801601ac01d80d10c6a4ffc7b480dd055a0a8c31b89d91f1e28b40248ea1082a525c0288f8305c228542fd8b471efd012601d80dd055e000c9a680df00ee002c068803b0c6a4ffc7b480dd05463db4143872f0f2a296201dcf6301c605ec7b9803b009201ac00580d10c6a27647c7803b01ba18dc6c6865729163da412985fb1d4210547c1403b801601ac0688b9b240e037414386350c6e00ec02d89d9043a3e3c32b948b1ed2094c750841501ea525c7c189b905c217ec7b68f7f199e0dbc1f140e382f63d8c007825d00cd0376035800b01a218dc1848f7319a608b452e8f6281a33e340bd806b01a23dcc007920502ce0b7c750825b1ed1034612c826304be3da475091bb1ec5023614a800a8077002c282834b007603446948f8b011a0dfc6af408d8ada157c6c3403b8016141400a84d909a63e242038f830076137c26d80dc8077002c0358505002a134c34786930d2e13641f386350076000c007808d1ee6108475086d11f1212cc0c8881b0e6a2f1c51781fb1ec5023604693e529524a4c144403b8016141400a84d908423a8406f803b080e3e0c7c484b3001e055c03b8f5b0e6a137c40d819081bb3e2c7ae8f5a81ab3dcc04dc25702f5019e0b38ea080c3002c72f86950d1a08d4a89405b80d6002c030809b00b6019c34f858523a21b74b1480d5175a331c2b28d67093a162432d8839102e3ea427583ef0662216c2d485f917a218d4a8b40d5ac4a026e030858523a22fb40878bf4811f01ac978407f80d6331a033c4ef00d62eca030cbff0016019c287870b036601840f180ab0d3e1b7405d8a4d1556) (ReplayFast.packedGroup 6 0x297480b8fff00ba072c09b824d2539009e0ed8c65288203f200ec00d01aa0d1400e8401233a05ec8c28415141100762438485034627cc006801d01a24b9a00ec00b001a011c116818b024e05e4923836f0b0e4282009c00d045a002c06a8587248e40440c08ffe801b026400680270026035c0eb814d02f6282466180d1294d004e0208027001a0264000813d050e01140278051038205cc0a680330802004c00e81c720d21b34434401d800251cc094817e802704f40138051038205340198401003a00c40a4811502e6011402081c9013207641568231002603440264051809e01140208027001a0264000813d050e01645048051198610040688055294e02dc3364059838e3b7c8399069059603940fb809100f9013e0228041004e003409e8099109e013c019814b0802064402a81c704ee25ac2904055800204ac045817e809f50a40a68ad7038205ec50480511e310116020802703920d6c13e83528083009c0e481a302b2044c08189c1229d009e006813d0132009c0d192b325d605ec000967b00a21004045804f1ab2095c8db4027827a010401381cb0cae00ac0b9865b001a0264000804702da047402a806b008a282409582111552058c30f88911f8d015674c87250356064a022c16d262e071c76f8fb320e63f8484d90a1059603941be4027808204f40b9800d02da05ec08e81710222019c34893490d1e04fc0688623001a0264000813d008e282409594a7155205a40bf949b27da009a020c041027a27cc022819101250116020813d008a1004006809902f601466618a0901a228b2022c041001a033406380d708f20fec02280ff02da04b4099803703d204cc0068051036603da028c13d013200040238623080e0142022c48508f2075c088813f071206142d380d10df215640b691eb0331010604c813d1f6a010a006c13d013200340e081d702e603d40f589b900820554022804324061a4418f80670136079c0689066808b010400680f503ae04f49558415081e04bc02a81e68087000402380451f661b3484d8043213d01060aa8040809b011c097811b0dde35640bf950900b1010600681c103ae05f415982b5002603d44dc81eb027a05cc04c80410842102404d80710d22480a020c00d055e0634020809b0c4603d4026809d008e04f404c800106360146aed80688083003409e81730382075c07a89b90d1a160a009c05d1fb604440ee83012a01003604081110b0a0144213800f08421054009828701463cfc14d82bb1e5e169c07985d3014e00340aa8040801b003c04c8001008e09dc22090eb1d2e123c00687fe814f068c68a400d801a0dc41bd810c814703ac026809d83c6029a040c05101a2188c04c8001027a011c0408069a3a205eca22806881030144210801502ba1362028c013013207e2009c01301361a34028840f08363a1c100808080a304f4009812f00aa102409f8005086e003c005809b0d1a1bb4028821101320004040826b040208c41388103037e161c518808902fe4282040c13f000a10dc04d868d025e1bb4324405581361a3409786ed027a10ac74389f30369004e02880d1082a08c4102820100261bb40888005086e1922009c05101a208c41008421084e1054040801303c6015437c86fd14e9015621384150842003c0fd81550e4a0264000813d050e011c0818041008b05fc0e3823b00a9010684f809d2135004e06882310402081400794a7145a07fc143800b0026036406b81a301a6053402281fb000a010421b8e97032e02767a290990c7a3eca022c0d9027a1be49ae401381a208c410280130df204f4002843710f5004e033868f01a208c41008203145a08440fd8005086e004c74b82e3013a040c0cb804521410276033868f033e011c1ad914f142a05bc1b2963500fe30e40b08bd881330264509809d0146043c0de8067069a4b72051c24b1396220a04ec1c103ae16e204cca130772043c0de80670dda1bc43c680c080d3036c0bd8069043a0262034c6dd01b601a404cc0fd02ca3192034d38d0f9e16ac605404780d204f40bd94a90002011c6ca4069827a365404c80d9013a04bc04d813f0dda1a3403485e32556001421b8b1a80d3027409786f10dda05ec034823f0161027610b809905d6036404e907320f6092c1048035049e03440349203080201948db8162813b026412582ed110606da04cc24d042d022e000809d013217eca194069845a04840674005808a00149fa8d2b0e3e022c85f4005827a010402280a3001e03a423280f100d200144a081cb01664302002d0d3217e18ec31f8641000901a6005813d0146068400082cb00d2017486990bf0c8258b483790a103ee1d347f381c91f764d440dd84df15a601bc1e441a18342017417690d2834304f412640f1827a010402280a302f603c40d08001049a017417590a0834317ec12880ef1b2a302cb158c6a81e304f400580f109be06840778d9506de31aa0d0c5fb000203ee09e824d00ba01947dd40f186ca196c0f78fb502c5028e83b87e520f9011609e80410016136c6ac8045001e161c6a64045827a34ac59b824d0002046c2fd8427013a05ea020d075008a003c695871f008242bc045c0fb1919010609e8d2b166e42e402090b71576022a020d3f5216a04f40788d2b166e42e41678b39084e10640518b531dc2429c07280410ad6)) (q (ReplayFast.packedGroup 6 0x1b9c2d583150d421acc36e878310ca2a943d5881507a2237c08e84bf02120bec26c807f09da13a200dc00d0036196c00e800d062a1acc01487b911220cdc03f802709c645ea013c00d003200a444886b3062a1ee403f85ab0d421b743c18f0b0f56237c194811d004e17343be40278dba2184121856d0d06009c084402d8a5655da014c019001a1acc18a86dd0d4216ac43287ad11be0474015807f094a009e065834a801b00642d583150d421acc36e836f28624dd448683950fa62194271800c8017002c00c85ab062a1a8435986dd004e0cd43dc8865093600a4015c109093a01fa014c0cb002a001c26840278036196c00ec36500ae3ed40e1401b80320c5435086dd2af2194411087b10f5645a442387b70f060eec9d1849b07a217cc8ad877d0a7612dc88581088033006c07e80d10036196c32a801909ca09ac0d287ab23c20d0c01c802d0b620a1cb0c94a080370dbc00c831502b5006632d817b0476002c2f680fd00ae139417c826b038600e496294170599003603f846300170dbc0f0400787be001400a84d300220f9c25683e503fe00dc44183e7002a001426984ad07be0f9400881ff006e1a4c1a580c90cae3caa000c1670001000e06f8002800b057c0004003800205ac087811f0de204440018005027606540c980070e4a09f4aae896a800f0004081810f023e0444002813b00061bc437681ad02ce1bbc2db800b030e571c88f822901da006c003822f042200dc08b8a11044617ac1358fcb037e0034196400b800200640028103021e047c088813b02ce000c005801c80330004087811f0222001409d815f02ce000c37781c70312082c00c800b125a313c09180ab09a6487c0f24019821e047c088819b038e1bc437681ad0dde571c88f822900363d640134005821e047c00180050036002a006c00d04fe006410780751dda161c777400d838e058c006855f09963bfc1319094800b000c087811f0de21bb40d681d503be0012013c00d001100765e7817a801b05dc2778162800b043c2db8a3e80070044087811f02220074000810f023e057c013811102ce001421983ff24f6055c8e886ed001a000a013c1110de21bbcaf18182801b0004087811f022247440b3800508660fbc21a83d100420ffc93d800d0156009c03f83970fa61eb440594d517e90036000810f023e04448e88167000a10cc1f7843507a200841ff927b02be055c00682c713f22a2c055802781aa13bc84a8565004d00860db81ef0d6a159401084ef10110086084800f1705003606a800d004e00846af402782f60354087811f0dda02fc0048087223d00862778d3a801b00342b290951db63ec47bb84ef01ce00f40808754801b01fc00684670b0e3b647d78f7501ce00a2006cedb1f623ddc073803d00ee1cbc3ad890d0289000e21a83d101aa000c010805b0156049400681ef1f5a423c76b9091004e01ec466400d89de0032013d0931dae096c130902f010e401a010c0d502f606dc7d6908f2122137462b807f17f20e4c5c84005821e047c0888d2b0002059c087811f0222498c0878431000a043c08f8cb903e61bb40c3876d003e0fb200ecbff173205ec024839318bd004e0988a0c8023032c0bd801d26ae004436f81e30026037402b8049017614f40e98078802700740f1817b002600845cc8c5f17fe0864aca8d86804300740bd801301964d5c0088021169e2e3c2af94411751008600e817b0026032c9ab80110042009c5fa855f28823042013c01d02f6004c01080cb26ae004429e86df043201e4aca83ae80431614065801d26ae00440bd80d518a62edc2af82191a52402c017822c803b05ec00e80b90d420864010802b0726009a015c0b90d420374082803b2b9a152436e916903a61df2010c0b9003a05ec01080dd0092573408887b1108e050401780ef295603f2010c17b003a02e410c86a10042009e5328c7101063102010c01d001e05ec05c82192b9a56543d88a9f0f422bcc687401d82f600045c78b4f167e015c0658ba9080a15b40af834a8027003c00981e31731004e0659357002207340078b4f016a157c2028ba8801f0bdc0bd400da6d624aa000c1350001002e37886ed1426030416f91f5040d001630d866921f100060068001027e03441168005084e103400e813d02f6003c0a180131412404403284df1e9d000600e8005001a002c00080d1081a109c116817b0026003c80884df09b63d3c75e9016801f22241f04001801604f4002812f01361bc4348802700420fbc26d802b0002003c23d808f2616072c2e881d10085003e00e813d001a0224007907c8057009c005802109b6137c07d402181361a4409786f10dda04f400680470056003c018824d049635041a289cb10620174924811921b2008485b4031805600040188175216d00c600e8005081e02ba015c09b0d1a04bc376801d027a00aa013c09b0d1a04bc376801d027a00346ac81ef20fe009c015d07513e600ac3214027803a04f42fb85f10002272c840401d801a0352007c13702f5001609e800d008e0354002813f0c460344116817b0026003c0138a5d1ffe04dc9bf93a31082444c00e80dd05fa02ea00ec2f7298a2d3a009c00d045a035402981ef1ffd003e088855d0ada012a002c00f003a003406a801301a2001421b92e680270074009817b001a08b406a8047004e) (q (ReplayFast.packedGroup 6 0x3f2002c005001a0424007817b0c4e002c626400f805200360bd8627001a31c436e8026801b001c0bd85ab0c4e087401684fb093a1284251823b043a189c35c83150b560f5c25c953728aa187c3d580630f1e1ee44268265059a266c19c82b9114e17fc072875f037607f42398d30800f001c0bd400b801608ec1b7800e800f30440038b3f0002003407180bb176e007460540078002001c006400faa5a328c449867f0f95001e07182f9000d00366028c11000a2fb436e80010c46000c605829717c100260688000800f30441058c0b176e036c5e1800b063a328a000c007176e002405d836f000200540068bff03da005c0878018801b0034003c005000200540bd8009000e04240548c4c800f001c000801500121b740078c5f03da043c00c802718d5003e000801502f6002436e80a9009207b403f810f093a24ec07740078012000400a817b0dba001c054807f093a13bc9e68106800f000400a800918a650540704001800a05ec00882110012003c00091d1003e001c1de809f03a656544b183d12c5607342738020800f001400091d1001e25d4008821100121b743be91692aee02ec05a8e94800300448ce822d03e2001c2f080010025001e0028011045a07c4a5281ed0d1a003c06a817b12ea084400485e307a2006c00380ab241612740118161016a0ef474a4023800a02ac05d82bf0209001e0bd81f50002040c0038bce803f003c0bd8011042200240e7804917fe10ec881400f800a2edc008821101ba00245a7800f20ae3084626817b0dba50d462086fb010a152c53287b506ba0ca41898152802b00441088009002a2edc06e8c65000631ac359800b2a4a0be461040158006005400f80fd02f6004410895770f561edc00f80ef059a0be4003401f802208440b08008802b002405d8c0506de000c60580db0016328c18e8271178500460088015000600660bd86270b7e00241a38c0b015203ba008c011021e006476e86ed02a10066008810f03da05ec0048c0518ca03f452d8404802305ec0088009294230146328d8b062a002c01f401180220064a5080fc803300140088015003e002436e817b01ba4c4c31387b501de053c8e8845f020d004600c85bf00120dbca218005002a00241b780190b7e0d1c08781ed0022073a00cc00906de006200fc0bb2c4a002200bc1ed021e00243548c0b01b6002c42885fc802b05ec00b8007002e0d9400a81ed0d22043c00f9203021609d400081491259007ea50801503da043c09880d500020014496824b003e00d41f68a0c802f00540bd81ed0d1a043c01181af002e407c012936d209e094484481d7038205ccb7b82dd0b05009650989cb0b05005e0f6810f25d6005a011c1ed021e035400bc00115062ef200ac015002e0066a508c64802f001400a8bb702f6474400486dd282a1f3a00ac005002e05ec8e880090dba1adca50801506de00645f68c0517c20f540524019801205ec202856500310056002817b23a2002436e80bb01fa00543e7401782f600245ff8c5f0092058410e94a11af500360048bb7017631f45fa40099822001463880090dbe1b8c37086790dca003469d8a2519563c7ca5083d100be0afc74d80c3153e04740e2400d802e003401d401780121b8c638817b03da043c6c882fd1b2900360028009018a1b8437186df18e205ec69d8d9119564c4c17e865704fa00343d987ad1b2a1de43e981b10cd6008c34b826901f22a7c4a080968013001400b91d1001231c40bd8d91043a2ac4acd4023800a4744a878123072a06741788007012a1c9200bc0051a7607b4087800918e205ec6af8d951b22127449d4009800a31c409a802b0cb2002408881ed028e1a3410880251cbe02841e895770f66203c6af8a9f0a9a005a004cc711b0e00ec00480291abe180c54f400982f600ac001802f0052008c6c395c7049631c409a8d5f09de00c41788001001100c6ae3824b02f6365411d813522ee40c465581d725d606a40568060805f00140158d872b8e000c12581351a7631c40bd8d5f09de418411d8d9480570014638817b005605ec5d48219075e343c0028c712aee1ed404280a0805747441d78079175100a60028d3a803700a403f40078036001a014cd5f171e023400ec00b00e5006e9e88c24802b041c32780fc800b032c00a8004800f070c06e4005800e001426c401982f602a46a94011989a0384629400d9106195c1ad827d00363ed2005c65b0016003406886230dba05ec6328bb7043a00645a7801101aa08b4037838b054e313425d818e80331b74441801900510036006800b0cb6007427286550b6252841359527034e08445db822b19f20e7200ec17b0056189c00e402b8016319200ec01d00161b74014cc4d004f0a5c620401d8022002c32d8883003325a406580150179003606e800b801a002c05d400d80160034143836f0bda196c007817b01b603543c98c05280a1394036902a801b002c32d800d02f60dbc60284e50b622cfc135934f17862b8ca0b8342801b05ec34e85ab001a006418e83130b7e002c32d8bc3167e0d6c13e93491106195c00dd2eb21b9006635986dd10ca1ee4365400d86de002c359868102721a041b786b3230224342718ac08017006400585f30bf6003400d86e70a760074015849b004e0f44a29884b0f6a237c08e959e804f126c885401d8a76) (ReplayFast.packedGroup 1 0xc002800101de001c004817b1b1602a463540059b2a0006002800d0012003c00280010c4605ec0058c64801f00146c8400d8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7513,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R (R Z4662 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5401 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2642,(R Z6362 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3874,(R Z7696 u28 28),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u117 Z1064 117),Z5015,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R (R Z5518 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6670,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4213,Z7849,(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z5147 u84 84) u102 102) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2280,(R Z5736 u102 102),Z2280,Z2280⟩,⟨Z3231,Z6879,Z3231,Z3231⟩⟩,⟨⟨Z631,(R (R Z4409 u56 56) u120 120),Z631,Z631⟩,⟨Z1581,Z5272,Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5844 u56 56) u120 120),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3495,Z7147,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,Z7549,(R u65 Z23 65)⟩,⟨Z882,(R (R (R Z4726 u56 56) u120 120) u127 127),Z882,Z882⟩,⟨(R u100 Z1860 100),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨Z287,(R (R Z3963 u56 56) u120 120),(R Z7738 u28 28),Z287⟩,⟨(R Z1102 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2091 57),(R (R Z5574 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6743,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z457,(R Z4275 u90 90),Z457,Z457⟩,⟨(R u121 Z1280 121),(R Z5176 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2322,Z5762,Z2322,Z2322⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z680 80),Z4462,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1638 80),(R Z5302 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2498 80),Z5974,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3531,Z7216,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨Z940,(R Z4921 u90 90),Z940,Z940⟩,⟨(R Z1897 u53 53),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),Z6502,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4099,(R Z7758 u28 28),(R u71 Z319 71)⟩,⟨Z1126,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1126,Z1126⟩,⟨Z2157,(R (R Z5614 u56 56) u120 120),Z2157,Z2157⟩,⟨Z3071,Z6804,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),(R Z4318 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5206 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2356 62),(R Z5791 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z6987,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4562,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5330 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,Z6031,Z2563,Z2563⟩,⟨Z3591,Z7262,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7628,Z88⟩,⟨Z986,(R Z4958 u91 91),Z986,Z986⟩,⟨Z1977,(R (R Z5493 u91 91) u127 127),Z1977,Z1977⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6562 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4150 u84 84),Z7791,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5105 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R Z5710 u102 102),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4348 u91 91),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u126 Z1542 126),(R Z5236 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R (R Z5816 u107 107) u127 127),Z2404,Z2404⟩,⟨Z3427,(R Z7085 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u100 Z1741 100),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2605,Z6142,Z2605,Z2605⟩,⟨Z3633,(R Z7353 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z7518,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4670 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1848 100),(R (R Z5407 u90 90) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2646,Z6378,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7703,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5024 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5541 u102 102) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6690,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5152 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2284 76),(R (R Z5742 u102 102) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3235 u64 64),Z6888,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5278 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2475 u64 64),(R Z5852 u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3503,Z7163,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R Z4732 u127 127),Z909,Z909⟩,⟨(R u100 Z1864 100),(R Z5433 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2675,Z6446,Z2675,Z2675⟩⟩,⟨⟨(R Z296 u102 102),(R Z4060 u90 90),(R Z7742 u28 28),(R Z296 u102 102)⟩,⟨Z1108,(R (R Z5062 u84 84) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5584 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R Z4283 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5182 u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨Z3337,Z6921,Z3337,Z3337⟩⟩,⟨⟨Z687,(R Z4523 u102 102),Z687,Z687⟩,⟨(R u80 Z1642 80),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2507,(R Z5991 u28 28),Z2507,Z2507⟩,⟨Z3550,Z7224,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,Z7600,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4938 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5467 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6518,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4112 u56 56) u120 120),(R Z7762 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2167,(R (R Z5629 u56 56) u120 120),Z2167,Z2167⟩,⟨(R (R Z3097 u28 28) u64 64),Z6811,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z519,(R Z4331 u91 91),Z519,Z519⟩,⟨(R Z1472 u30 30),(R (R Z5211 u91 91) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2364 62),(R Z5796 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,(R Z6994 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4579 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5341 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z6054,Z2572,Z2572⟩,⟨Z3609,Z7284,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7643 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z996 u28 28),Z4966,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1987 7),(R (R Z5498 u91 91) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2863 117),Z6610,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u84 84),Z7816,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R (R Z5716 u102 102) u127 127),Z2210,Z2210⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6846 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1557,Z5240,Z1557,Z1557⟩,⟨Z2409,Z5821,Z2409,Z2409⟩,⟨Z3443,Z7102,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4620 u107 107) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1754 100),(R Z5375 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,(R Z6194 u28 28),Z2611,Z2611⟩,⟨Z3644,Z7368,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4684 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1852 100),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2656,Z6394,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7724,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,Z5036,Z1086,Z1086⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5554 u107 107),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2957 121),Z6710,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4255 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5158 u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5752 u102 102) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6892,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z651,(R Z4434 u107 107),Z651,Z651⟩,⟨Z1606,(R (R Z5284 u107 107) u127 127),Z1606,Z1606⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3512,Z7167,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7584,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4908 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1868 100),(R Z5438 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2694,Z6466,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),Z4070,(R Z7749 u28 28),(R u7 Z304 7)⟩,⟨Z1115,(R Z5067 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R (R Z5599 u102 102) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6774,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,(R Z4292 u90 90),Z473,Z473⟩,⟨Z1353,(R (R Z5192 u84 84) u127 127),Z1353,Z1353⟩,⟨(R Z2342 u125 125),(R (R Z5776 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨Z703,(R Z4531 u102 102),Z703,Z703⟩,⟨(R u80 Z1652 80),(R (R Z5317 u90 90) u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6006,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,Z7245,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7604,(R u65 Z64 65)⟩,⟨Z971,(R Z4945 u90 90),Z971,Z971⟩,⟨Z1930,(R (R Z5475 u91 91) u107 107),Z1930,Z1930⟩,⟨(R u62 Z2790 62),(R Z6538 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4120 u127 127),(R Z7766 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R (R Z5640 u56 56) u120 120),Z2183,Z2183⟩,⟨Z3115,(R Z6829 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4336 u91 91) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1496 u125 125),(R Z5220 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z5802 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z6998 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z4590 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5347 u90 90),Z1712,Z1712⟩,⟨Z2582,Z6074,Z2582,Z2582⟩,⟨Z3614,Z7308,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7650 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u53 53),(R Z4978 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6630,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7828,(R u71 Z364 71)⟩,⟨Z1182,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2245,(R (R (R Z5724 u102 102) u107 107) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3203 126),Z6854,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z602,Z4371,Z602,Z602⟩,⟨Z1563,(R Z5258 u102 102),Z1563,Z1563⟩,⟨Z2423,(R Z5831 u127 127),Z2423,Z2423⟩,⟨Z3449,Z7121,Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4640 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1787 u36 36),(R (R Z5381 u90 90) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,Z6226,Z2619,Z2619⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R Z7529 u28 28),(R u65 Z19 65)⟩,⟨Z875,(R Z4706 u127 127),Z875,Z875⟩,⟨(R u100 Z1856 100),(R Z5423 u91 91),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2661,(R Z6409 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z268,Z3886,(R Z7733 u28 28),Z268⟩,⟨Z1095,(R (R Z5048 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R Z2080 u102 102) u120 120),Z5566,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6726,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4263 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2318,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2318,Z2318⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4444,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1633,(R (R Z5295 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2488,Z5954,Z2488,Z2488⟩,⟨Z3521,Z7203,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7590 u28 28),Z35⟩,⟨Z924,(R Z4914 u84 84),Z924,Z924⟩,⟨Z1876,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1876,Z1876⟩,⟨(R (R Z2714 u84 84) u120 120),Z6490,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4086 u107 107),(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1121,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1121,Z1121⟩,⟨Z2145,(R (R Z5607 u102 102) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6797,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z484,(R Z4306 u90 90),Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z5198 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z5786 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4554 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5325 u90 90) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6022,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7253 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,Z7619,(R u65 Z68 65)⟩,⟨Z977,(R Z4952 u91 91),Z977,Z977⟩,⟨Z1939,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1939,Z1939⟩,⟨(R u126 Z2816 126),(R Z6551 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4130 u84 84) u91 91),Z7779,(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R (R Z5650 u56 56) u120 120),Z2188,Z2188⟩,⟨Z3121,Z6835,Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4343 u91 91),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1530 126),Z5229,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,Z7042,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z788 80),(R Z4598 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1734 u36 36),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2590,Z6102,Z2590,Z2590⟩,⟨Z3618,Z7332,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R Z7692 u28 28),(R Z164 u36 36)⟩,⟨Z1054,(R Z5005 u102 102),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z5513,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z6646,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4186 u84 84) u127 127),Z7837,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1199,(R (R Z5141 u84 84) u102 102),Z1199,Z1199⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5730 u102 102),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3207 126),Z6869,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4386 u107 107),Z621,Z621⟩,⟨Z1569,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1569,Z1569⟩,⟨(R (R Z2448 u107 107) u127 127),Z5838,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3456,Z7126,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R Z4648 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1791,Z1791⟩,⟨Z2625,Z6354,Z2625,Z2625⟩,⟨Z3670,Z7499,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,Z7515,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z4663 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1845 100),(R (R Z5402 u90 90) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2643,(R Z6363 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z194,Z3875,Z7699,Z194⟩,⟨(R u117 Z1067 117),(R (R Z5018 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),Z5519,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z6682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4215,Z7852,(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5148 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u76 Z2281 76),(R (R Z5737 u102 102) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3232 u64 64),Z6884,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z632,(R (R Z4410 u56 56) u120 120),Z632,Z632⟩,⟨Z1582,(R (R Z5274 u56 56) u120 120),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5846 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7561,(R u65 Z24 65)⟩,⟨Z884,(R (R (R Z4727 u56 56) u120 120) u127 127),Z884,Z884⟩,⟨(R u100 Z1861 100),(R Z5429 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3967,(R Z7739 u28 28),Z290⟩,⟨Z1103,(R (R Z5058 u84 84) u91 91),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z5576 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6746,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4278 u90 90) u107 107),Z459,Z459⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5178 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2323,(R (R Z5765 u56 56) u120 120),Z2323,Z2323⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z682 80),(R Z4466 u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1639,(R (R Z5304 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u80 Z2499 80),Z5978,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z942,(R (R Z4934 u56 56) u120 120),Z942,Z942⟩,⟨(R u117 Z1909 117),(R (R Z5462 u91 91) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6506,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4100,(R Z7759 u28 28),(R u71 Z320 71)⟩,⟨Z1127,(R (R Z5080 u84 84) u90 90),Z1127,Z1127⟩,⟨Z2159,(R Z5616 u127 127),Z2159,Z2159⟩,⟨(R Z3092 u64 64),Z6807,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4326 u91 91) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5207 u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2358 62),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z6990,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4564,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2566,Z6046,Z2566,Z2566⟩,⟨Z3593,Z7275,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7630,(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z4960 u91 91),Z989,Z989⟩,⟨(R u7 Z1981 7),(R Z5494 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6566 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4151 u84 84),Z7792,(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5108 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,(R Z5711 u102 102),Z2202,Z2202⟩,⟨(R u62 Z3181 62),(R Z6843 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4350 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1546 126),Z5237,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2406,Z5817,Z2406,Z2406⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4614 u107 107),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1746,(R (R Z5371 u90 90) u102 102),Z1746,Z1746⟩,⟨Z2607,Z6158,Z2607,Z2607⟩,⟨Z3635,(R Z7355 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7519,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4671 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2649,Z6386,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,Z7715,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1079,Z1079⟩,⟨Z2030,(R (R Z5548 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6694,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4243 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3302 126),Z6889,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z646,(R Z4427 u102 102),Z646,Z646⟩,⟨(R Z1603 u127 127),(R Z5279 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5854 u56 56) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3505,Z7164,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,Z7579,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),(R (R Z5434 u91 91) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2681,Z6450,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u102 102),(R Z4062 u91 91),(R Z7743 u28 28),(R Z297 u102 102)⟩,⟨Z1112,(R Z5063 u84 84),Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6754 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4286 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨Z3339,(R Z6922 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z689 80),(R Z4524 u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1646 80),(R Z5312 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),Z5994,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7238 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7601,(R u1 Z45 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4939 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R Z5468 u91 91),Z1925,Z1925⟩,⟨(R (R u117 Z2771 117) u125 125),Z6522,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R Z7763 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R (R Z5635 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3102,Z6814,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z520 76),(R Z4332 u91 91),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1484,(R Z5212 u91 91),Z1484,Z1484⟩,⟨(R u62 Z2365 62),(R Z5797 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,(R Z6995 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5342 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6058,Z2576,Z2576⟩,⟨Z3610,Z7287,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7647 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),Z6614,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4167 u84 84),Z7822,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5117 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z5719 u102 102) u107 107),Z2212,Z2212⟩,⟨(R u126 Z3200 126),(R Z6847 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4362 u91 91),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1558,Z5241,Z1558,Z1558⟩,⟨Z2411,(R (R Z5825 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4624,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1758,(R Z5377 u90 90),Z1758,Z1758⟩,⟨Z2612,Z6206,Z2612,Z2612⟩,⟨Z3645,Z7392,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨Z866,Z4686,Z866,Z866⟩,⟨(R u100 Z1853 100),(R (R Z5417 u90 90) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2658,Z6398,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7725,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4256 u90 90) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5159 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2295,(R Z5754 u107 107),Z2295,Z2295⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4436 u107 107),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5289 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R (R Z5866 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3515,Z7176,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7586,(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R (R Z4910 u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1869 100),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2695 100),Z6470,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R Z7750 u28 28),(R u7 Z305 7)⟩,⟨Z1116,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1116,Z1116⟩,⟨Z2136,(R Z5600 u102 102),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6793,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5193 u90 90) u91 91),Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z5777,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z6959,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4532 u102 102),Z705,Z705⟩,⟨Z1654,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z6010,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R Z7248 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,Z7609,(R u65 Z65 65)⟩,⟨Z973,(R (R (R Z4949 u56 56) u90 90) u120 120),Z973,Z973⟩,⟨Z1931,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R Z6542 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4126 u84 84) u90 90),(R Z7767 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z5642 u127 127),Z2185,Z2185⟩,⟨Z3117,Z6830,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z575 76),(R Z4338 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1497 u125 125),(R (R Z5221 u91 91) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2380 126),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z6999 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R Z4592 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1718,Z1718⟩,⟨Z2584,Z6078,Z2584,Z2584⟩,⟨Z3615,Z7309,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7688 u28 28),Z141⟩,⟨(R Z1049 u53 53),(R (R Z4988 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),(R (R Z5508 u91 91) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6634,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7829,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1183,(R (R Z5126 u84 84) u127 127),Z1183,Z1183⟩,⟨Z2248,(R Z5725 u102 102),Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z6857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,(R Z4379 u102 102),Z609,Z609⟩,⟨Z1564,(R (R Z5259 u102 102) u107 107),Z1564,Z1564⟩,⟨Z2426,(R (R Z5835 u56 56) u120 120),Z2426,Z2426⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R (R Z5384 u90 90) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,(R Z6254 u28 28),Z2620,Z2620⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7530 u28 28),(R u65 Z20 65)⟩,⟨Z877,(R (R Z4722 u56 56) u120 120),Z877,Z877⟩,⟨(R u100 Z1857 100),(R Z5424 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2662,(R Z6410 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z269,(R Z3903 u84 84),(R Z7734 u28 28),Z269⟩,⟨(R Z1097 u30 30),(R Z5050 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,(R (R Z5569 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6735,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4271 u90 90) u102 102),Z436,Z436⟩,⟨(R u57 Z1245 57),(R (R Z5171 u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2319,(R Z5759 u107 107),Z2319,Z2319⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩,⟨⟨(R Z677 u30 30),Z4446,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,(R Z5297 u127 127),Z1634,Z1634⟩,⟨(R u80 Z2489 80),Z5958,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3524,Z7204,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z4918 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨Z1893,(R (R Z5456 u91 91) u102 102),Z1893,Z1893⟩,⟨(R u117 Z2748 117),(R Z6494 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4088 u107 107),(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨Z1123,(R (R Z5075 u84 84) u90 90),Z1123,Z1123⟩,⟨Z2149,(R Z5608 u107 107),Z2149,Z2149⟩,⟨(R u57 Z3034 57),Z6799,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4310 u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),(R (R Z5199 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2348,Z2348⟩,⟨Z3372,Z6973,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4555 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6026,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z7254 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7623,(R u65 Z69 65)⟩,⟨Z980,(R Z4953 u91 91),Z980,Z980⟩,⟨Z1940,(R Z5488 u91 91),Z1940,Z1940⟩,⟨Z2825,(R Z6554 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4131 u84 84) u91 91),Z7780,(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2194,Z2194⟩,⟨Z3123,Z6836,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z582 76),(R Z4344 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),(R (R Z5232 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),(R (R Z5810 u107 107) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4600 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1735 u36 36),(R (R Z5365 u90 90) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2596,Z6114,Z2596,Z2596⟩,⟨Z3619,(R Z7333 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3866,(R Z7693 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨(R u117 Z1056 117),(R Z5006 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z5514,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z6650,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4191 u90 90),Z7838,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1203,(R (R Z5142 u84 84) u102 102),Z1203,Z1203⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5731 u102 102) u127 127),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3208 126),Z6870,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R Z4387 u107 107),Z625,Z625⟩,⟨Z1572,(R (R Z5267 u102 102) u127 127),Z1572,Z1572⟩,⟨(R Z2449 u107 107),(R (R Z5840 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z7132 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),Z4651,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1792 100),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2632,Z6357,Z2632,Z2632⟩,⟨Z3672,Z7503,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,Z7516,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z4664 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1846 100),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2644,Z6370,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,Z7701,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z5019,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6686,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4223,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5150 u84 84),Z1222,Z1222⟩,⟨(R u100 Z2282 100),(R Z5738 u102 102),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3233 u64 64),Z6885,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z635,(R (R Z4411 u56 56) u120 120),Z635,Z635⟩,⟨(R Z1600 u91 91),Z5275,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,(R (R Z5850 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3500,Z7155,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7564,(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z4728 u56 56) u120 120) u127 127),Z887,Z887⟩,⟨(R u100 Z1862 100),(R (R Z5430 u91 91) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2668,Z6434,Z2668,Z2668⟩⟩,⟨⟨Z294,(R Z4050 u84 84),(R Z7740 u28 28),Z294⟩,⟨Z1105,(R Z5059 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R (R Z5578 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6750,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4279 u90 90) u107 107),Z460,Z460⟩,⟨Z1296,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1296,Z1296⟩,⟨Z2326,Z5766,Z2326,Z2326⟩,⟨Z3328,(R Z6907 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4515 u102 102),Z683,Z683⟩,⟨(R u80 Z1640 80),(R Z5306 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2500 80),Z5986,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨Z943,Z4935,Z943,Z943⟩,⟨(R u117 Z1911 117),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6510,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4110 u56 56) u120 120),(R Z7760 u28 28),(R u71 Z321 71)⟩,⟨Z1128,(R (R Z5081 u84 84) u90 90),Z1128,Z1128⟩,⟨Z2161,(R Z5618 u107 107),Z2161,Z2161⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6808 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4327 u91 91) u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5208 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2360 62),(R Z5794 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z6992 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4567,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1695 65),(R Z5338 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2567,Z6050,Z2567,Z2567⟩,⟨Z3595,Z7276,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7631,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z992 u28 28),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),Z6574,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4154 u84 84) u107 107),Z7794,(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2204,Z2204⟩,⟨(R u62 Z3182 62),(R Z6844 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R Z5238 u107 107),Z1553,Z1553⟩,⟨Z2407,Z5818,Z2407,Z2407⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4618 u107 107) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1752 100),(R (R (R Z5372 u90 90) u102 102) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2608,Z6162,Z2608,Z2608⟩,⟨Z3641,(R Z7357 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7520,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4672 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1850 100),(R (R Z5411 u90 90) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2651,Z6389,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7719,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5030,Z1082,Z1082⟩,⟨Z2045,(R Z5550 u127 127),Z2045,Z2045⟩,⟨(R u121 Z2955 121),Z6698,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4244 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R Z5155 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3303 126),Z6890,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,Z4430,Z647,Z647⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5280 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5856 u127 127),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7581,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4906 u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1866 100),(R Z5436 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6454 u28 28),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4063 u91 91),(R Z7744 u28 28),(R Z298 u102 102)⟩,⟨Z1113,(R (R Z5064 u84 84) u107 107),Z1113,Z1113⟩,⟨(R u121 Z2119 121),(R Z5586 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4288 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1312 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,(R (R Z5771 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3341,Z6948,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z692 80),(R Z4527 u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1649 80),(R (R Z5314 u90 90) u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2516 57),Z5998,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,Z7243,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z7602,(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4941 u90 90) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1927,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1927,Z1927⟩,⟨Z2772,Z6526,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R Z4118 u127 127),(R Z7764 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5637 u127 127),Z2177,Z2177⟩,⟨Z3105,Z6815,Z3105,Z3105⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4334 u91 91) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1487,(R Z5216 u91 91),Z1487,Z1487⟩,⟨(R u62 Z2367 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,(R Z6996 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4586 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z6062 u28 28),Z2579,Z2579⟩,⟨Z3611,Z7288,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R Z7648 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z4976 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5502 u91 91) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6622,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4168 u84 84),Z7824,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1174 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R (R Z5720 u102 102) u107 107),Z2242,Z2242⟩,⟨(R u126 Z3201 126),Z6852,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4366 u91 91) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1559,(R (R Z5244 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2413,(R Z5827 u127 127),Z2413,Z2413⟩,⟨Z3446,Z7113,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4627,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1763 u102 102),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2613,Z6218,Z2613,Z2613⟩,⟨Z3647,Z7393,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R Z7527 u28 28),(R u1 Z17 1)⟩,⟨Z868,(R (R Z4698 u56 56) u120 120),Z868,Z868⟩,⟨(R u100 Z1854 100),(R (R Z5420 u91 91) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2659,Z6402,Z2659,Z2659⟩⟩,⟨⟨Z247,Z3884,Z7727,Z247⟩,⟨Z1089,(R (R Z5044 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u100 Z2061 100),(R (R Z5563 u56 56) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z5755 u107 107),Z2310,Z2310⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z657,Z4438,Z657,Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5292,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2485,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2485,Z2485⟩,⟨Z3517,(R Z7178 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4911 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1870 100),(R Z5441 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2700 100),Z6482,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4079 u102 102),(R Z7751 u28 28),(R u7 Z306 7)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨Z2140,(R Z5601 u102 102),Z2140,Z2140⟩,⟨(R u57 Z3030 57),Z6795,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1363 u28 28),(R Z5195 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z5780 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R Z5321 u90 90) u91 91),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6014,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7250 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7614,(R u65 Z66 65)⟩,⟨Z974,(R Z4950 u90 90),Z974,Z974⟩,⟨Z1936,(R (R Z5479 u91 91) u107 107),Z1936,Z1936⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6546 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4127 u84 84) u90 90),(R Z7768 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R (R Z5644 u56 56) u120 120),Z2186,Z2186⟩,⟨Z3118,Z6832,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4339 u91 91),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1498 u125 125),Z5222,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),(R Z5805 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7031,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4594 u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1729,(R (R Z5351 u90 90) u127 127),Z1729,Z1729⟩,⟨Z2585,Z6086,Z2585,Z2585⟩,⟨Z3616,Z7320,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R Z7690 u28 28),(R Z162 u12 12)⟩,⟨Z1051,(R Z4990 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5510 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6638,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7830,(R u71 Z366 71)⟩,⟨Z1187,(R (R Z5138 u84 84) u102 102),Z1187,Z1187⟩,⟨Z2254,(R Z5726 u102 102),Z2254,Z2254⟩,⟨(R u126 Z3205 126),Z6858,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,Z4382,Z615,Z615⟩,⟨Z1565,(R Z5261 u102 102),Z1565,Z1565⟩,⟨Z2429,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2429,Z2429⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R Z4646 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2621,Z6286,Z2621,Z2621⟩,⟨Z3663,Z7494,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,Z7536,(R u65 Z21 65)⟩,⟨Z879,(R (R Z4723 u56 56) u120 120),Z879,Z879⟩,⟨(R u100 Z1858 100),(R Z5425 u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2663,(R Z6411 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z270,(R Z3915 u91 91),(R Z7736 u28 28),Z270⟩,⟨(R Z1098 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6737,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4272 u90 90) u102 102),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,(R (R Z5760 u107 107) u127 127),Z2320,Z2320⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4458 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R (R Z5300 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2490 80),Z5962,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3525,(R Z7205 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨Z935,(R Z4919 u84 84),Z935,Z935⟩,⟨(R Z1894 u53 53),(R (R Z5457 u91 91) u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2751 117),(R Z6495 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4092,(R Z7755 u28 28),(R u7 Z317 7)⟩,⟨Z1124,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1124,Z1124⟩,⟨Z2151,Z5609,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6802,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R Z4314 u91 91),Z493,Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5201 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),(R Z5788 u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z6980,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4556 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R Z5327 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6029,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,Z7258,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7624,(R u65 Z70 65)⟩,⟨Z982,(R (R Z4955 u91 91) u102 102),Z982,Z982⟩,⟨Z1943,(R Z5489 u91 91),Z1943,Z1943⟩,⟨Z2842,(R Z6555 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z334,(R (R Z4132 u84 84) u91 91),Z7781,Z334⟩,⟨(R u71 Z1158 71),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z5652 u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6837,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4346 u91 91),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u126 Z1536 126),Z5233,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2401,Z2401⟩,⟨Z3424,Z7050,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4602 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1736 u36 36),(R (R Z5366 u90 90) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2599,Z6126,Z2599,Z2599⟩,⟨Z3620,Z7334,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3868,(R Z7694 u28 28),(R (R Z166 u12 12) u36 36)⟩,⟨(R u117 Z1058 117),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z5515,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6658,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4195 u91 91),Z7843,(R u71 Z370 71)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5732 u102 102),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 Z3209 126),Z6875,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,Z4394,Z628,Z628⟩,⟨Z1574,(R Z5268 u107 107),Z1574,Z1574⟩,⟨(R (R Z2450 u107 107) u127 127),Z5841,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3477,(R Z7134 u28 28),Z3477,Z3477⟩⟩,⟨⟨Z833,Z4652,Z833,Z833⟩,⟨(R u100 Z1794 100),(R Z5397 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩,⟨Z3675,Z7510,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7517,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1847 100),(R Z5406 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2645,Z6374,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,Z7702,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5023 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5540 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6689,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5151 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3234 u64 64),Z6887,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z641,(R (R Z4412 u56 56) u120 120),Z641,Z641⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5276 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2459,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2459,Z2459⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R Z4730 u127 127),Z897,Z897⟩,⟨(R u100 Z1863 100),(R (R Z5432 u91 91) u102 102),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2670,Z6442,Z2670,Z2670⟩⟩,⟨⟨(R Z295 u102 102),(R Z4052 u84 84),(R Z7741 u28 28),(R Z295 u102 102)⟩,⟨Z1107,(R Z5060 u84 84),Z1107,Z1107⟩,⟨(R u57 Z2099 57),(R Z5580 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6751,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4282 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5181 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2330,(R Z5767 u127 127),Z2330,Z2330⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨Z686,(R (R Z4518 u102 102) u107 107),Z686,Z686⟩,⟨Z1641,(R (R Z5310 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2501,(R Z5990 u28 28),Z2501,Z2501⟩,⟨Z3547,Z7223,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7598,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4937 u90 90) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R Z5466 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6514,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4111 u56 56) u120 120),(R Z7761 u28 28),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5082 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2162,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z6809,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4330 u91 91),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5209 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2362 62),(R (R Z5795 u107 107) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4578 u56 56) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5339 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6051,Z2570,Z2570⟩,⟨Z3596,Z7277,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7641,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z4965 u91 91) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1986 7),(R Z5497 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u53 53),Z6594,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4159 u84 84),Z7796,(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5113 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z5715 u102 102),Z2207,Z2207⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1554,Z5239,Z1554,Z1554⟩,⟨Z2408,(R (R Z5820 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4619 u107 107) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1753 100),(R Z5374 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2610,Z6190,Z2610,Z2610⟩,⟨Z3642,(R Z7359 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7522 u28 28),(R u1 Z14 1)⟩,⟨Z859,(R (R Z4683 u56 56) u120 120),Z859,Z859⟩,⟨(R u100 Z1851 100),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2655,Z6390,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7723,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R Z5033 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2052 u36 36),(R Z5553 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2956 121),Z6702,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4254 u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5156 u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3306 126),(R Z6891 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z649,Z4431,Z649,Z649⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5860 u56 56) u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3509,Z7166,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7583,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z4907 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1867 100),(R Z5437 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6462,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4064 u91 91),(R Z7748 u28 28),(R u7 Z302 7)⟩,⟨Z1114,(R Z5066 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5598 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6767,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4291 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,Z5774,Z2339,Z2339⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z693 80),(R Z4528 u102 102),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7244,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7603,(R u65 Z63 65)⟩,⟨(R Z969 u91 91),(R Z4942 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R (R Z5472 u91 91) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z6530,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4119 u127 127),(R Z7765 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z5638,Z2180,Z2180⟩,⟨Z3106,Z6816,Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4335 u91 91) u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1495 u125 125),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2368 62),(R Z5800 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4587 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5346 u90 90),Z1706,Z1706⟩,⟨Z2581,(R Z6063 u28 28),Z2581,Z2581⟩,⟨Z3613,Z7289,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7649 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z4977,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6626,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),Z7827,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5121 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,(R (R Z5723 u102 102) u107 107),Z2243,Z2243⟩,⟨(R u126 Z3202 126),Z6853,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4370,Z599,Z599⟩,⟨Z1560,(R Z5246 u127 127),Z1560,Z1560⟩,⟨Z2420,(R (R Z5829 u56 56) u120 120),Z2420,Z2420⟩,⟨Z3447,(R Z7118 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4639 u56 56) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1765,(R Z5380 u90 90),Z1765,Z1765⟩,⟨Z2616,Z6222,Z2616,Z2616⟩,⟨Z3649,Z7489,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7528 u28 28),(R u1 Z18 1)⟩,⟨Z873,(R (R Z4699 u56 56) u120 120),Z873,Z873⟩,⟨(R u100 Z1855 100),(R Z5421 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩⟩,⟨⟨Z267,Z3885,Z7728,Z267⟩,⟨Z1092,Z5045,Z1092,Z1092⟩,⟨(R u100 Z2074 100),(R Z5565 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4262 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5165 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,(R Z5756 u107 107),Z2316,Z2316⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4443,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5293,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2487 80),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3519,Z7202,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7589 u28 28),(R u65 Z34 65)⟩,⟨Z919,(R Z4913 u84 84),Z919,Z919⟩,⟨Z1871,(R (R Z5454 u91 91) u102 102),Z1871,Z1871⟩,⟨(R u100 Z2706 100),Z6486,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z309 7),Z4084,(R Z7752 u28 28),(R u7 Z309 7)⟩,⟨Z1119,(R (R Z5072 u84 84) u127 127),Z1119,Z1119⟩,⟨Z2141,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2141,Z2141⟩,⟨(R u57 Z3031 57),(R Z6796 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),(R (R Z5197 u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5782 u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z6966,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4546 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6018,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3572,(R Z7252 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7615,(R u65 Z67 65)⟩,⟨Z976,(R (R Z4951 u90 90) u127 127),Z976,Z976⟩,⟨Z1937,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6550 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),Z7778,(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5646 u127 127),Z2187,Z2187⟩,⟨Z3120,Z6834,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4340 u91 91),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1499 u125 125),(R Z5224 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),(R (R Z5806 u107 107) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7035,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z787 80),(R Z4596 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1732,(R (R Z5363 u90 90) u102 102),Z1732,Z1732⟩,⟨Z2586,Z6094,Z2586,Z2586⟩,⟨Z3617,(R Z7322 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3863,(R Z7691 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u117 Z1053 117),(R Z5002 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z5511,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6642,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4182 u84 84),Z7831,(R u71 Z367 71)⟩,⟨Z1193,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1193,Z1193⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z5729 u56 56) u102 102) u120 120),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3206 126),Z6866,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,Z4383,Z620,Z620⟩,⟨Z1566,(R Z5262 u102 102),Z1566,Z1566⟩,⟨Z2431,(R Z5837 u127 127),Z2431,Z2431⟩,⟨Z3454,Z7125,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4647 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),(R (R Z5388 u90 90) u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2623,Z6350,Z2623,Z2623⟩,⟨Z3665,Z7497,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7537,(R u65 Z22 65)⟩,⟨Z880,(R (R Z4724 u56 56) u120 120),Z880,Z880⟩,⟨(R u100 Z1859 100),(R Z5426 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2664,Z6418,Z2664,Z2664⟩⟩,⟨⟨Z285,(R Z3939 u107 107),(R Z7737 u28 28),Z285⟩,⟨(R Z1101 u30 30),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5571 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z446,(R Z4274 u90 90),Z446,Z446⟩,⟨(R u121 Z1279 121),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z5761,Z2321,Z2321⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4459 u56 56) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1637,Z5301,Z1637,Z1637⟩,⟨(R u80 Z2495 80),Z5966,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3528,Z7212,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨Z938,(R (R Z4920 u84 84) u127 127),Z938,Z938⟩,⟨(R Z1895 u53 53),(R (R Z5458 u91 91) u102 102),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2757 117),Z6498,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4095,(R Z7756 u28 28),(R u71 Z318 71)⟩,⟨Z1125,(R (R Z5078 u84 84) u90 90),Z1125,Z1125⟩,⟨Z2154,Z5610,Z2154,Z2154⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6803,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z512,(R Z4315 u91 91),Z512,Z512⟩,⟨Z1447,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨(R u62 Z2354 62),(R Z5790 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4558,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z5329 u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3589,Z7261,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,Z7627,(R u65 Z71 65)⟩,⟨Z983,(R Z4956 u91 91),Z983,Z983⟩,⟨Z1949,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1949,Z1949⟩,⟨(R (R Z2846 u53 53) u56 56),(R Z6559 u28 28),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4148 u84 84) u102 102),Z7785,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5102 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z5709 u102 102),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4347 u91 91),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u126 Z1541 126),(R Z5234 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2402,Z2402⟩,⟨Z3425,Z7082,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u100 Z1740 100),(R (R Z5367 u90 90) u102 102),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2602,(R Z6130 u28 28),Z2602,Z2602⟩,⟨Z3632,Z7344,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3873,(R Z7695 u28 28),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u117 Z1062 117),Z5014,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),Z5516,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6666,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4211 u102 102),Z7847,Z387⟩,⟨(R Z1206 u56 56),(R (R Z5146 u84 84) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 Z2279 100),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6878,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z629,Z4399,Z629,Z629⟩,⟨Z1579,Z5270,Z1579,Z1579⟩,⟨(R Z2451 u127 127),(R Z5842 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,Z7140,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4661 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2637,Z6359,Z2637,Z2637⟩,⟨Z3689,(R Z7512 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
