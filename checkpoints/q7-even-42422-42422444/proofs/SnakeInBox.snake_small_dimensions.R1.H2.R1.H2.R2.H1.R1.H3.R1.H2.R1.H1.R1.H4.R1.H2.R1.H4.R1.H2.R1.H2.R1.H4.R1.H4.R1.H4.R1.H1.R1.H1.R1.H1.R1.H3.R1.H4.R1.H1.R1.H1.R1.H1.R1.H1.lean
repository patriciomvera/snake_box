import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s34045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94560953008139) (lf 8191327221019652587528) (lf 90117)) (node (lf 15235063971) (lf 117653515960360) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 100064014712886) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 1130514566540247052) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152083120300038) (lf 105557411708939) (lf 5903651740395191353366) (lf 9740205152083120300038)) (node (lf 3020201997) (lf 864785690750517292) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 8486466149786613104704) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 1130500273828397082) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 918828887084204060) (lf 7305703376888051138596) (lf 1204243)) (node (lf 30239992635415) (lf 1008906378532012084) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 8855401042256591503444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 1103490771497566246) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 954875276826345500) (lf 108864805060676) (lf 50031738740763)) (node (lf 106115691389105) (lf 119855223881780) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556769312) (lf 1035951068054077536) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277145) (lf 1130525565414785092) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597573) (lf 9329000476) (lf 6125039685380314759180) (lf 1597573)) (node (lf 94569074278532) (lf 125351036928040) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061188648968) (lf 1117002666804314170) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131957436235982) (lf 1103475377126588436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 105561572507659) (lf 891813891356016662) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8855256905078282829868) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8855473088855513284672) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 1103473178908606496) (lf 2056413) (lf 2056413))) (node (node (lf 10182981046450943836164) (lf 119852807651356) (lf 828759099599880230) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 131948912001076) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 1080980466318524500) (lf 14564368585) (lf 14564368585)) (node (lf 3522857) (lf 1130514568553513002) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 1117009263874179100) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1117024657037197364) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1103464381204840456) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391845) (lf 16846094424) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 136348770959400) (lf 7305793435686459179020) (lf 1409392645)) (node (lf 127005875298467) (lf 1117002666804314152) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1008926169741606970) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 1130525562193559572) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 1008923973335646294) (lf 7305631313796454940698) (lf 647199)) (node (lf 1450033) (lf 900814491930394668) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 8855401035659521736776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 1130525562998865952) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 1035927976698888220) (lf 7969786166841337839658) (lf 118209782145171)) (node (lf 532539) (lf 1008916274136809524) (lf 532539) (lf 532539)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244351) (lf 16845766704) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 1035951066443415580) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 8043645207327418089526) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007367) (lf 1103489669972656136) (lf 15504007367) (lf 15504007367)) (node (lf 3309935) (lf 7305586267904576503816) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 136348502523956) (lf 7010483405318030360596) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 119853881704488) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 8456585274) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 1103490770423824406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 105557411561500) (lf 972878685319921696) (lf 1695919)) (node (lf 132504104607917) (lf 1008900882987483180) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653084887) (lf 9150539935839179931724) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211535) (lf 1130514568150859812) (lf 3211535) (lf 3211535))) (node (node (lf 14563844233) (lf 918839882200645660) (lf 972881985465417790) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 981901273039798324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 9150593986731289870426) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293515) (lf 138003608961118) (lf 3293515) (lf 3293515))) (node (node (lf 87046201075363972919820304) (lf 94561892663336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 9150548930943806783542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081637) (lf 1130488178260787212) (lf 16712081637) (lf 16712081637)) (node (lf 3506553) (lf 7969741112153366380552) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286727) (lf 3489890315) (lf 7010429357724455305228) (lf 286727)) (node (lf 12013887651) (lf 126450682724392) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1008911876090232890) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929839) (lf 1130525561656688652) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 106507) (lf 119856096297018) (lf 7010483406417541988374) (lf 106507)) (node (lf 97318390243469) (lf 963864884029063212) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 963875881829974080) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 1103489671180615706) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1026915279751708700) (lf 891813892295540772) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1080963973643681844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 981901275455766612) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 16845684774) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 1035940071326973980) (lf 130855037943876) (lf 85232590957989897477251082)) (node (lf 869299194036617376) (lf 1117015860944044084) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764448) (lf 1080987064327864416) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473755) (lf 16845946950) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 87970325725196) (lf 1204363)) (node (lf 1026915284114751620) (lf 8456192040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 963886874261880890) (lf 14564270277) (lf 14564270277)) (node (lf 131407076245678) (lf 134702523645972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 107762206408726) (lf 112711552868493)) (node (lf 7449600047) (lf 981879282807029804) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1080969472141819968) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 1130500274231050272) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 7113965596) (lf 12349390886) (lf 1237015)) (node (lf 9076653869361651925142) (lf 954868679756480564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1080980467258097748) (lf 16711885001) (lf 16711885001)) (node (lf 3260715) (lf 1130522265135022122) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 1026938369496236060) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 918834384642457654) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 1130491476527284232) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 16846274670) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 100064886702132) (lf 118756651761676) (lf 4630683653)) (node (lf 1035927981531652230) (lf 963886874261880872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 1117012562409111610) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1130491477466808342) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 107762474844186) (lf 1187975)) (node (lf 62126769446957) (lf 9150539918246993887276) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 8412697192288196706376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 1103475378200330276) (lf 3383707) (lf 3383707))) (node (node (lf 12416376981) (lf 109955995090972) (lf 118758665027626) (lf 12416376981)) (node (lf 532533) (lf 1117002666804314164) (lf 532533) (lf 532533)) (node (lf 15101305045) (lf 9150611998930776129622) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1130534360165761072) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 123153758814236) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 864791192469504054) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1130514566271811592) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 6051252706886319079432) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 100059450884103) (lf 7969732111551181389844) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1117015860944044072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960038027460) (lf 8265042170506912530496) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023543) (lf 16845553686) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 117653515862044) (lf 107762877497376) (lf 2214731789)) (node (lf 1080969475564880044) (lf 1035922480751755308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326223) (lf 1103503965503078436) (lf 3326223) (lf 3326223))) (node (node (lf 14564139169) (lf 105560230330396) (lf 999907981276201030) (lf 14564139169)) (node (lf 106115691372719) (lf 1080980466318344244) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 8855473103149164445786) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457357) (lf 1130511271360757822) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454623) (lf 1008900880973791272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 981884781439172662) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 1130493675819008012) (lf 136355549855972) (lf 136355549855972)) (node (lf 3416479) (lf 96766150443016) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3892543499) (lf 6051225687487578062860) (lf 286739)) (node (lf 29140078370853) (lf 8456142888) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 1080969471201902650) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438324327) (lf 1103466581033435156) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 7114014727) (lf 7305649325995941199894) (lf 1155211)) (node (lf 95119165653132) (lf 1035922479140732972) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 16442933274) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 94566456066076) (lf 999900283352629284) (lf 10403111059)) (node (lf 101717107957927) (lf 112155286782004) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 9150593983432754987092) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 1130534359494672422) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 112158642372636) (lf 118760544075846) (lf 119857170497674)) (node (lf 106115221553312) (lf 1117018059967332404) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 9150666050922397696102) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 1130525565549002822) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 112159246352424) (lf 91268860657676) (lf 1597587)) (node (lf 30239724216359) (lf 105560230330408) (lf 30239724216359) (lf 30239724216359)) (node (lf 972888033719779464) (lf 116556688949306) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 24696987696) (lf 1103489670777962516) (lf 24696987696) (lf 24696987696))) (node (node (lf 7527046280383705464964) (lf 963886874261880839) (lf 122055857782806) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1080958476085575724) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 7896161336625625464904) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 1130511269347491872) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 100059450884124) (lf 7305793449980110340134) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1035933474257109044) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 8486484176279750525014) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 1103486374122078256) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 117656200593436) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1008906378532044854) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130494775062216712) (lf 15369543845) (lf 15369543845)) (node (lf 3539303) (lf 5682227753418909384712) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074084997) (lf 109960491499572) (lf 6493947549655459119124) (lf 11074084997)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 981896882577490058) (lf 123153758814266) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 1130494776001740822) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 119856096591962) (lf 6125057710773940551712) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 9150548925446248644652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 981894678385999944) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 134702523777060) (lf 3260681) (lf 3260681))) (node (node (lf 14563942551) (lf 119852807700508) (lf 882806693846089776) (lf 14563942551)) (node (lf 434205) (lf 981896874993221684) (lf 434205) (lf 434205)) (node (lf 1826911) (lf 117656200757334) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 134703463465030) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 1080990361923141660) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 8486421108292781178934) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 1130522262853320712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424627) (lf 87970057289736) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 918834388870463542) (lf 12349243412) (lf 1368199)) (node (lf 94569476931722) (lf 1080990361923141672) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 7896161332227578953792) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1130525562327777302) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 7113867292) (lf 828753601907441700) (lf 3288604689)) (node (lf 3691421747) (lf 1080958477025542188) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 9150593979034708475980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 1103478676869480486) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429716) (lf 954873077803057180) (lf 15973417070) (lf 972878685320429716)) (node (lf 105565935550622) (lf 1008923970718318644) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973726) (lf 1117012562409242714) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424597) (lf 16845881406) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880453079184) (lf 1116987273641295912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98530627489893313900199942) (lf 8412724203990356328502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549839560) (lf 1130496974353940492) (lf 136355549839560) (lf 136355549839560)) (node (lf 3441023) (lf 104462731952136) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 117656804573212) (lf 7010456379322219577356) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 105557411708968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 981894675969933370) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 1103472078591655956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 9329164346) (lf 93468555034646) (lf 1155085)) (node (lf 3288719399) (lf 94566456131628) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150593972437638709312) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 1130525562596212762) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801122323) (lf 109955995041820) (lf 111061680865316) (lf 46732801122323)) (node (lf 135802102669479) (lf 123151745237044) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1035944469642133588) (lf 14564384969) (lf 14564384969)) (node (lf 3309863) (lf 138001058709546) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 1026937269984591900) (lf 122060286967896) (lf 2214830107)) (node (lf 5033746499) (lf 126452293746740) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1117024657439916144) (lf 15369789635) (lf 15369789635)) (node (lf 3473761) (lf 1130522267282505802) (lf 3473761) (lf 3473761)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 7969759128750899150860) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 1035945568885194810) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 16442884116) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 1035944471588290644) (lf 6051252716781923729434) (lf 253969)) (node (lf 12819226791) (lf 7822320301741961707564) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 8043744296414825070664) (lf 121510330785989) (lf 121510330785989)) (node (lf 3252619) (lf 16442982432) (lf 3252619) (lf 3252619))) (node (node (lf 14429642899) (lf 954863182198259740) (lf 111061815083046) (lf 14429642899)) (node (lf 4228341803) (lf 918844280247222324) (lf 4228341803) (lf 4228341803)) (node (lf 122610245001371) (lf 981902374967394390) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 1103490772168654896) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1080983764853276700) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1080963973643714614) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 134702523547656) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506539) (lf 5903624711100845686792) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221601413) (lf 117657073008692) (lf 84672327663636) (lf 13221601413)) (node (lf 1333088032240467976) (lf 117654858416168) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 182524098199620) (lf 1117019159478976570) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056371) (lf 138001058545686) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 94560953106460) (lf 91270202834976) (lf 1433735)) (node (lf 106114751783085) (lf 981879283881033772) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 1008916276150272072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 1103489671851704356) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 7114014748) (lf 107763951239216) (lf 10805747849)) (node (lf 69823350956091) (lf 1080976068271767604) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 8412724223781565628506) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408201) (lf 2056376) (lf 3408201) (lf 3408201))) (node (node (lf 53328528777233) (lf 8456585244) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 9150539923744552026166) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023753) (lf 1130534357481406472) (lf 15504023753) (lf 15504023753)) (node (lf 3408249) (lf 828753600028393480) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926016521) (lf 1008906381149601846) (lf 111060607123476) (lf 40134926016521)) (node (lf 26941055131661) (lf 8456585256) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 954868682575216704) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 1103472078994309146) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 819749693805658140) (lf 7969741127546529169444) (lf 10805715081)) (node (lf 100067571941522) (lf 918834384642424884) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348821) (lf 1117004865827848268) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 1103486373450989606) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 109958276907036) (lf 118760007204926) (lf 1269787)) (node (lf 1581121) (lf 1117010363385823284) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 16443277380) (lf 3408215) (lf 3408215))) (node (node (lf 2886000675) (lf 105557411659816) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1026920779055136822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 138001058463756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060024331) (lf 111059801817096) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 155653) (lf 94567328481308) (lf 6051198665889813790732) (lf 155653)) (node (lf 11476983971) (lf 119852807651368) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1116992771602710582) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929895) (lf 16442818572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13490004101) (lf 112159514787898) (lf 7010456384819777716246) (lf 13490004101)) (node (lf 97318390292645) (lf 900814488306352172) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 963875880487796800) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 134702523695130) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 954857684640038940) (lf 96768029491236) (lf 1543675923)) (node (lf 34638307581975) (lf 1026920777309929524) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 9150548947436481200212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 1130512369261789222) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 963882476215304220) (lf 111063828348996) (lf 50031738707987)) (node (lf 106115691389089) (lf 1026943867054456884) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212121) (lf 1117015860944126048) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359067) (lf 1130534361507938372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 136348502523932) (lf 828750301761896460) (lf 1204359)) (node (lf 125355869642914) (lf 126450682773544) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 109959619084346) (lf 13490512069) (lf 13490512069)) (node (lf 131957436235950) (lf 1130496974890811412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 918844284475113544) (lf 12349259798) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 819749698637578284) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1080969471202246720) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 1130494776672829472) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 123151745187868) (lf 7305703377987562766374) (lf 14295408787)) (node (lf 135801968320663) (lf 136347495383092) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1117009263874359380) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 16443064362) (lf 3162411) (lf 3162411))) (node (node (lf 2214830101) (lf 116556688949276) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 131949851967540) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 16443490398) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 94567328546860) (lf 107761535320076) (lf 2483134469)) (node (lf 819750800901554310) (lf 954875276826345512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1035947767908483130) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 1130534358286712852) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 1035945571099918422) (lf 87971265249306) (lf 647215)) (node (lf 62125695688745) (lf 8265096202707324796972) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834406084) (lf 9150548940839411433544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3482023) (lf 1130534359092019232) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 100062672109596) (lf 12349423658) (lf 7896026205551422750854)) (node (lf 483381) (lf 1026930672914726964) (lf 483381) (lf 483381)) (node (lf 15101305051) (lf 9150593984532266614870) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 1103500667773452336) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 123152416636956) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 8412580088802280210486) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 1130511267736879112) (lf 15504007335) (lf 15504007335)) (node (lf 3375473) (lf 82472499068936) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 136348770959412) (lf 7305631310497920057364) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1117012562409111592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 131949851967546) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 1130512368188047382) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 109955994943516) (lf 7305766425083811184672) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 9150611975841031946284) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 954875279644983372) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 16443015204) (lf 3244303) (lf 3244303))) (node (node (lf 14564139157) (lf 954868679756480540) (lf 13154844740) (lf 14564139157)) (node (lf 96114251527134608856825886) (lf 1008922871206674484) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195735) (lf 1008926171754922074) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375437) (lf 134706147819630) (lf 3375437) (lf 3375437))) (node (node (lf 10625756967207516225552) (lf 864785690750451752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 963870384271835190) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112393) (lf 1103469879031496716) (lf 16175112393) (lf 16175112393)) (node (lf 3539321) (lf 93467615510536) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 9328558108) (lf 7305577262904345001996) (lf 155659)) (node (lf 15235113123) (lf 7113965608) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 1026926274868150330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 1130534357749841932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221195) (lf 123154362794042) (lf 7305631311597431685142) (lf 221195)) (node (lf 792728653582860428) (lf 981879282806980652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978770998051014) (lf 8486484164185122619456) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117028512710705334) (lf 1130511268944838682) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 1035922479140667420) (lf 909828290805055524) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 100064014286900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 8412724220483030745172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 1103500667102363686) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897410068490) (lf 112157300195356) (lf 8191327254005001420868) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 123153758814260) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095008) (lf 1117015861346893920) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490139) (lf 1103500669249847366) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 7453223273088327909388) (lf 1335435)) (node (lf 125355869642884) (lf 954868679756480552) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502109321) (lf 1008922871206674490) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 138001058529300) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 109960491941960) (lf 108861718052886) (lf 112711552835717)) (node (lf 11879702699) (lf 1008900880973905964) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 1116998269160849472) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640382) (lf 134702523744288) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632915856606773254) (lf 131948911951900) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 963875879145439284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 1117009264277127252) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309867) (lf 1130525563669954602) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 117654858416156) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 954863182198292534) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 1103472077786349576) (lf 15369789637) (lf 15369789637)) (node (lf 3408231) (lf 1130525566756962392) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630814725) (lf 9060171828) (lf 82473304375316) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1008922871206674472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 119855223881786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 1103472078725873686) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 1035947770391609434) (lf 108861986488346) (lf 1302673)) (node (lf 62126769446953) (lf 8043744281021662281772) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834291348) (lf 981894677043822664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 1130496975964553252) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 112155286781980) (lf 122057199960106) (lf 14563860629)) (node (lf 532525) (lf 109959619084340) (lf 532525) (lf 532525)) (node (lf 15101305037) (lf 1026938371241181270) (lf 15101305037) (lf 15101305037)) (node (lf 3195205) (lf 134702926594110) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 1117018059967332380) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 7822320307239519846454) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 16442785800) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 6125039683181291503624) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 100064886734902) (lf 91269397528596) (lf 581639)) (node (lf 783720904639398026) (lf 1117018059967332392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027404) (lf 9150485886046581620800) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523817079) (lf 1103500666028621846) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 119852807553052) (lf 108862389141536) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1080958476085968940) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 963882478899740748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 1130525563267301412) (lf 3178773) (lf 3178773))) (node (node (lf 14564139145) (lf 1116998268757737500) (lf 13557497930) (lf 14564139145)) (node (lf 106115691372703) (lf 1117009263874179124) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 9150621008329054142554) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490125) (lf 1130512370872401982) (lf 3490125) (lf 3490125))) (node (node (lf 12953329809) (lf 1026915279751708712) (lf 12953329809) (lf 12953329809)) (node (lf 47833655337027) (lf 8855419040162426601526) (lf 47833655337027) (lf 47833655337027)) (node (lf 131956832239816) (lf 1103473177566429196) (lf 131956832239816) (lf 131956832239816)) (node (lf 3359103) (lf 7969786148149640167432) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 9328607260) (lf 6125012663782550487052) (lf 548883)) (node (lf 55528357437477) (lf 100059450884136) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 1116998268757737530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833871) (lf 1130488178797658132) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269899) (lf 9060565050) (lf 7453223278585886048278) (lf 1269899)) (node (lf 96768634421388) (lf 94565113954348) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 981890280339488832) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 16845586458) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 100059182432284) (lf 7305766427282834440228) (lf 12013756563)) (node (lf 105015777091751) (lf 116553870164020) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 1008922873220038740) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 1103478677137915946) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 963886874261880860) (lf 122059079008326) (lf 981871590588432522)) (node (lf 1597507) (lf 125352782102580) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1117019159881777254) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 1130534361642156102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 7969741114352389636108) (lf 1597603)) (node (lf 56628540153895) (lf 1080969471201902632) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 1103490770289606676) (lf 16175194289) (lf 16175194289))) (node (node (lf 918828891648401546) (lf 963886877550231636) (lf 130851950936086) (lf 918828891648401546)) (node (lf 11745452199) (lf 1116987273641410604) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 8265096218100487585864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1103490771094913056) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 864791188308672540) (lf 107763280150566) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 105560230330420) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 981902373625217110) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260721) (lf 1130507971886301232) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 1008926169741606940) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1026920777309962294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 1130496974085505032) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 5903588682303826657288) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 112155286732811) (lf 828747003763834900) (lf 13221568645)) (node (lf 26940786647049) (lf 116556688949288) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 125352782102586) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 1130496975025029142) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 6493992592248802672672) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 963864886713696300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 8412724213885960978504) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 138001058660388) (lf 3293449) (lf 3293449))) (node (node (lf 12416376969) (lf 123151745237020) (lf 12349472816) (lf 12416376969)) (node (lf 368669) (lf 1008918473160097844) (lf 368669) (lf 368669)) (node (lf 53332690034775) (lf 9150666042126304673878) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 138001998348358) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 126452293746716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 9150503894947532996662) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 1103503963624030216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473779) (lf 828752500516749320) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 8781505944386189901844) (lf 1630343)) (node (lf 95668988559498) (lf 126452293746728) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 8043735284817523802176) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 1130534358420930582) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 136347495235612) (lf 7305658340891777351716) (lf 9731940489)) (node (lf 3959873587) (lf 1116987274044571692) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1008918475173527628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 1130500274633703462) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 981894675969933340) (lf 999917876880851032) (lf 972878684649324680)) (node (lf 105565935485086) (lf 1026938369496236084) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 119855224012890) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 1103500668712976446) (lf 3473749) (lf 3473749))) (node (node (lf 1335331) (lf 94566456066088) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8855446061760190873654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 1103478675124649996) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473791) (lf 107761266884616) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 119856096296988) (lf 7305604284502109274124) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 116553870164008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1008916274136809530) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 1130493676355878932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740152582149) (lf 954868683179196480) (lf 828759098526138390) (lf 24740152582149)) (node (lf 4228259887) (lf 819749694074175532) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1008911878103760960) (lf 14295916691) (lf 14295916691)) (node (lf 16711884985) (lf 1130534358689366042) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801187861) (lf 112155286732828) (lf 118758262374436) (lf 46732801187861)) (node (lf 105015642841239) (lf 125351036928052) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 8855473099850629562452) (lf 16711885015) (lf 16711885015)) (node (lf 3375401) (lf 1130507971483648042) (lf 3375401) (lf 3375401))) (node (node (lf 15944730714125) (lf 1035944469373550620) (lf 130856380121176) (lf 15944730714125)) (node (lf 5570617411) (lf 131948912394292) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 1130525565817438282) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 126452897726504) (lf 96766418878476) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 963880277192015912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 117654858416186) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 16845537300) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 1117009264881107028) (lf 6125039693076896153626) (lf 647185)) (node (lf 16040452263) (lf 7896107278036934131756) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 8265105225299742343240) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 16845635616) (lf 3260675) (lf 3260675))) (node (node (lf 12282224791) (lf 963870381587218460) (lf 118758396592166) (lf 12282224791)) (node (lf 4228341787) (lf 954873077803057204) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029675210) (lf 8412724221582542372950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359031) (lf 1130512369932877872) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 1117012562409111580) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 1116992771199549494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219142) (lf 138001058430984) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211631) (lf 828743704423596040) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 123154362794036) (lf 6051252713483388846100) (lf 11074183301)) (node (lf 1333091880732491784) (lf 1117010363385823272) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 182524098199564) (lf 126452293746746) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859795) (lf 1130507970141470742) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 3489988636) (lf 7305703374689027883040) (lf 1695879)) (node (lf 132503030849709) (lf 981879285223211052) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 9150611991234194735176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 1130511269615927332) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 131948912001052) (lf 108863462883376) (lf 12416458901)) (node (lf 69823350956087) (lf 1117004865827602484) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 8486511200076538052698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457353) (lf 134704671424600) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 131949851967516) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 954863185017077814) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081639) (lf 1130484879725854732) (lf 16712081639) (lf 16712081639)) (node (lf 3424633) (lf 7305658325498614562824) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740061023700435124228) (lf 100064887128118) (lf 118757188632596) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 131949851967528) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8043744292016778559552) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 94561892663324) (lf 7305676355290286866468) (lf 11879456905)) (node (lf 3557072917) (lf 954863182198259764) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603593) (lf 1117004866230616140) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 1130507971215212582) (lf 3162395) (lf 3162395))) (node (node (lf 32437539397651) (lf 1080973869248479260) (lf 122058542137406) (lf 32437539397651)) (node (lf 4362592305) (lf 117656200593460) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018337) (lf 1026943868799320160) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 16845930564) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 109955995041832) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 1035927976967716918) (lf 113812943986883) (lf 113812943986883)) (node (lf 1630363545429098538) (lf 1130507969470382092) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 105562176487435) (lf 118756383326216) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 286725) (lf 3489890311) (lf 6124985642184786214924) (lf 286725)) (node (lf 12013854883) (lf 123151745187880) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 963875879145439290) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574827) (lf 16845471756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13490069641) (lf 117657073008698) (lf 84672461881366) (lf 13490069641)) (node (lf 97318390292621) (lf 918828887084269612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8855401031261475225664) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 138001058578458) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 981879282806915100) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 65424633159703) (lf 1035927976698888244) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 963886876946251860) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 1130514568285077542) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 981896874993221660) (lf 118760409858116) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 1035951066443415604) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 123153758896224) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391835) (lf 1130514570432561222) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 136348770959388) (lf 7010483400919983849484) (lf 1335431)) (node (lf 1026915284114751620) (lf 7114014760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 981896874993221690) (lf 14564270279) (lf 14564270279)) (node (lf 131957436039342) (lf 1103478675661520916) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017453136398098442) (lf 963880280480464968) (lf 999900282413105174) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 864785690750566444) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1116998268758081600) (lf 14698569875) (lf 14698569875)) (node (lf 16779215068) (lf 1130496975696117792) (lf 16779215068) (lf 16779215068))) (node (node (lf 14295408773) (lf 125351036878876) (lf 7453277330577507614758) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 8456192052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 116556689129556) (lf 15101272265) (lf 15101272265)) (node (lf 3195179) (lf 16845717546) (lf 3195179) (lf 3195179))) (node (node (lf 2214830093) (lf 981902372551442460) (lf 2214830093) (lf 2214830093)) (node (lf 15235326147) (lf 136347898544180) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 1130488177992351752) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 16846143582) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 108861046964236) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 119853881704506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 1130488178931875862) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 1080981567373705302) (lf 8191075029336124031002) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8412670155297269645356) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 963880279876485192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 1103473179177041956) (lf 3514795) (lf 3514795))) (node (node (lf 10805764245) (lf 100064014286876) (lf 108863060230186) (lf 10805764245)) (node (lf 483373) (lf 1035937872303685684) (lf 483373) (lf 483373)) (node (lf 14832853205) (lf 1008923972731666518) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 1130522265537675312) (lf 3309887) (lf 3309887))) (node (node (lf 14966595743) (lf 1080987063388209180) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 864791191127326774) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911047) (lf 1103490769484300296) (lf 16040911047) (lf 16040911047)) (node (lf 3408241) (lf 5903651732698609958920) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 8456142855) (lf 87970862596116) (lf 73735)) (node (lf 90068884478223274941366282) (lf 119855223881768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 136347898544186) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 1130514567211335702) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 112155286634524) (lf 104464342564896) (lf 1187857)) (node (lf 132504104607889) (lf 1026915281496997932) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415303) (lf 8043744298613848326220) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 16845668388) (lf 3260687) (lf 3260687))) (node (node (lf 12416458889) (lf 981890277923356700) (lf 999906881764573252) (lf 12416458889)) (node (lf 96114251527134608588390430) (lf 1026937269984591924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195727) (lf 1026940570264436826) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391821) (lf 138004682702958) (lf 3391821) (lf 3391821))) (node (node (lf 12953329823) (lf 954857684640038952) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 8265123229802647207990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 1130491476795719692) (lf 16711983305) (lf 16711983305)) (node (lf 3187075) (lf 828759097586614280) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 3892543495) (lf 81373255860236) (lf 286731)) (node (lf 8338730055520019054755) (lf 131948911951912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1035933474257109050) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 1103464382010146836) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 352267) (lf 126450682773515) (lf 87970996813846) (lf 352267)) (node (lf 96768634470564) (lf 1008900880973856812) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 981890278997311552) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130512368456482842) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1080958476085461020) (lf 12349374500) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 105557411708980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987498056) (lf 8486511196778003169364) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178789) (lf 1130522264866586662) (lf 3178789) (lf 3178789))) (node (node (lf 86871821664394) (lf 1080976068271767580) (lf 111063962566726) (lf 86871821664394)) (node (lf 106115624272032) (lf 1035953265466703924) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709958062240) (lf 1117018059967381604) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277151) (lf 1130522267014070342) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 3489988615) (lf 90169349013516) (lf 1597579)) (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 116555346772026) (lf 13490495625) (lf 13490495625)) (node (lf 24696987758) (lf 1103486372243030036) (lf 24696987758) (lf 24696987758))) (node (node (lf 774698310208405636) (lf 1008918476045942860) (lf 111060741341206) (lf 774698310208405636)) (node (lf 11879702695) (lf 1035922479140782124) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 8265060189303468556360) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 138001058627616) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777031044682629126) (lf 136347495333916) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 981890277923356724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 1103512761998884906) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 1080981565829988380) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 963870381587251254) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 1130493675550572552) (lf 15369789605) (lf 15369789605)) (node (lf 3424615) (lf 1130534363252768862) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 3892740107) (lf 6051225691885624573972) (lf 9463472261)) (node (lf 26940786663461) (lf 1026937269984591912) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 123152416636986) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 111061009776666) (lf 1433745)) (node (lf 62125695639569) (lf 8265105209906579554348) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 8855419050058031251528) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1103478676735262756) (lf 3211529) (lf 3211529))) (node (node (lf 10805764233) (lf 116553870163996) (lf 8191327239711350259754) (lf 10805764233)) (node (lf 532509) (lf 954875276826345524) (lf 532509) (lf 532509)) (node (lf 14832804045) (lf 1035945570495938646) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 138001461477438) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 125352782102556) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 8265042165009354391606) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 16845438984) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 6493974564656153624584) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 864791188308672523) (lf 882806691967041556) (lf 1122439)) (node (lf 783720904639398026) (lf 125352782102568) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 7896125303430559924288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 1130522263792844822) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 123151745089564) (lf 111061412429856) (lf 2214731785)) (node (lf 1080969475564880016) (lf 1116987273641803820) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8191327264458147414166) (lf 8265123241897275113548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 1130534359360454692) (lf 3195157) (lf 3195157))) (node (node (lf 828750302433935496) (lf 105561572507676) (lf 14497022040) (lf 828750302433935496)) (node (lf 864796144030826654) (lf 116556688949300) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 1035947769519194202) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375445) (lf 1130514569895690302) (lf 3375445) (lf 3375445))) (node (node (lf 15100813457) (lf 1035922479140667432) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354878750920) (lf 1130494775330652172) (lf 136354878750920) (lf 136354878750920)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 105557411463175) (lf 6272586616372495335436) (lf 548899)) (node (lf 55528894308389) (lf 1026920777309929512) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 105561572507706) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 1103469879568367636) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 9329000506) (lf 90170020102166) (lf 1400971)) (node (lf 1433647) (lf 1080958476085526572) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8486511185782886891584) (lf 14430150867) (lf 14430150867)) (node (lf 25233924184) (lf 1103500666297057306) (lf 25233924184) (lf 25233924184))) (node (node (lf 7748434236364146507923) (lf 3892740124) (lf 108862657576996) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 117653516009524) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 9150611997831264501844) (lf 14564384981) (lf 14564384981)) (node (lf 3227943) (lf 1130500274902138922) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 981901273039798300) (lf 130855172161606) (lf 18143888236565)) (node (lf 4765294659) (lf 1080990361923141684) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1117024657037197418) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 16443326538) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573224) (lf 7305676342096147333132) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 105561572507688) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 1008923970718318650) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175186096) (lf 1130512368053829652) (lf 16175186096) (lf 16175186096))) (node (node (lf 918828891447050372) (lf 963886874261880843) (lf 8191327228716233981974) (lf 918828891447050372)) (node (lf 12819226795) (lf 94566456180780) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 9150539933640156676168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3219847) (lf 1130512368859136032) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 900819985864507420) (lf 108862791794726) (lf 10671546515)) (node (lf 16711688377) (lf 1116998268757737524) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 8855419057754612645974) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 1103489672657010736) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 1035947767908483100) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1035927976698921014) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1103478674856214536) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 76974940848136) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 116557561364532) (lf 7010456383720266088468) (lf 10000375941)) (node (lf 1333091880732508196) (lf 1008923970718318632) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 126450951569466) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 1130500273559961622) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 1117015861950873696) (lf 90170691190816) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 8265123224305089069100) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 1008916274808094792) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 1103486373316771876) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 125351036928028) (lf 972878686393663536) (lf 14563860617)) (node (lf 1564735) (lf 1026932871938015284) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1080981566769725526) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293511) (lf 138002266783818) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 131948912394268) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 918834387998048310) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 1130525561388253192) (lf 16175128805) (lf 16175128805)) (node (lf 3252619) (lf 7305649318299359805448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 107762072190996) (lf 1122313)) (node (lf 1417261) (lf 131948912394280) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8265096213702441074752) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 1103469879971020826) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 8456044572) (lf 7453232293481722200100) (lf 10805715085)) (node (lf 12282388643) (lf 100059450884148) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 9150611993433217990732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 134702523793446) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320429704) (lf 1008916274136809500) (lf 107764890763326) (lf 972878685320429704)) (node (lf 864796144030826654) (lf 1035945568885194804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 1080983765792981082) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 1130525565012131902) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 100059182432296) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 9150593966940080570422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1130500272888872972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 108860778528776) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 123154362794012) (lf 8781343810401557757964) (lf 1204357)) (node (lf 125905692565667) (lf 117653516009512) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1035937872303685690) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332567638062) (lf 1103473178103300116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 42334217805837) (lf 963875882433953856) (lf 96767089967126) (lf 42334217805837)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1026926276613275712) (lf 14698602707) (lf 14698602707)) (node (lf 1121531563521802424) (lf 1103472079396962336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801122309) (lf 116553870114844) (lf 122056797306916) (lf 46732801122309)) (node (lf 100617327796375) (lf 126450682773556) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493385) (lf 9150621005030519259220) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408169) (lf 1130511270018580522) (lf 3408169) (lf 3408169))) (node (node (lf 1946378261) (lf 116555346771996) (lf 130856782774366) (lf 1946378261)) (node (lf 6644359235) (lf 136347495776308) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1103463281693196296) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 9060565032) (lf 7969786150348663422988) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 981894675969933352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 1117010363385823290) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 1103500665894404116) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 1117009265149542484) (lf 828750302701420570) (lf 253963)) (node (lf 16040583343) (lf 8265042159511796252716) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 8412679177889687191624) (lf 121510599237781) (lf 121510599237781)) (node (lf 3285391) (lf 1103500666699710496) (lf 3285391) (lf 3285391))) (node (node (lf 14429708439) (lf 981884780365135900) (lf 122056931524646) (lf 14429708439)) (node (lf 3959775259) (lf 963880277192015924) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029675162) (lf 8486511197877514797142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 1130514568956166192) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 119855223881756) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 100064014319670) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012121219110) (lf 1103486371437723656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244399) (lf 7305577260705321746440) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 126450682724363) (lf 6125039689778361270292) (lf 13221666949)) (node (lf 1400875) (lf 117656200593448) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 131948912394298) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 1103489670912180246) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 100059182333980) (lf 96767761055776) (lf 1433759)) (node (lf 132504104607919) (lf 8412724198492798189612) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110882003) (lf 1117002666804592712) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293453) (lf 1103490771363348516) (lf 3293453) (lf 3293453))) (node (node (lf 14563942549) (lf 136347495383068) (lf 118759067680816) (lf 14563942549)) (node (lf 34638576148527) (lf 112158642372660) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451359) (lf 1008926170412744794) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490121) (lf 138003206307928) (lf 3490121) (lf 3490121))) (node (node (lf 10625612834976808796176) (lf 94561490010152) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 8043744286519220420662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128777) (lf 1130485979237498892) (lf 16175128777) (lf 16175128777)) (node (lf 3449251) (lf 7453232278088559411208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 122055723565076) (lf 9740205138888510980100)) (node (lf 3288703013) (lf 819749693805723692) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 8265105220901695832128) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1130494776270176282) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 864785690750451740) (lf 7969759141945038684196) (lf 11879587985)) (node (lf 1387137825643986964) (lf 963870381587218484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 8265105231896812109908) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 1103489671985922086) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 1117002666804314140) (lf 8191327250706466537534) (lf 50029725442067)) (node (lf 4362592289) (lf 1008926169741606964) (lf 4362592289) (lf 4362592289)) (node (lf 193520556818520) (lf 8855473106447699329120) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490135) (lf 1103500669115629636) (lf 3490135) (lf 3490135))) (node (node (lf 11476967587) (lf 112155286732840) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 8855473083357955145782) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630363545428901930) (lf 1130511268005314572) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 2684583947) (lf 122054918258696) (lf 2684583947) (lf 2684583947)))))) (node (node (node (node (node (lf 548869) (lf 9060122652) (lf 828743704692031500) (lf 548869)) (node (lf 15235080355) (lf 125351036878888) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 981890277923356730) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929871) (lf 1103500665357533196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 900799099506311300) (lf 119855827861562) (lf 828750302432985110) (lf 900799099506311300)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 1130507970409906202) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1008900880973791260) (lf 882806693040783396) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 100062672109620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 9150566961834990714964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 16443031590) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1008918473160097820) (lf 122058944790596) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1080987063388209204) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958095064) (lf 9150666047623862812768) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440987) (lf 16443293766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 94560953106439) (lf 7305631306099873546252) (lf 1597575)) (node (lf 125355399856260) (lf 131948912001064) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512009) (lf 1117004865827602490) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317645164718) (lf 1130500273425743892) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112709673787525) (lf 1008916276754251848) (lf 104463671476246) (lf 112709673787525)) (node (lf 7449468967) (lf 900814488306401324) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 105561572851776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 1103478676466827296) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 126450682724380) (lf 7969786164642314584102) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 918839882200645684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 9150666041026793046100) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 1103500667370799146) (lf 3244331) (lf 3244331))) (node (node (lf 1946329101) (lf 1008923970718318620) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 1103469878763061256) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 16443621486) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 111060070252556) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 1080983764853276730) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 1103469879702585366) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 1117010364392734806) (lf 12349292570) (lf 1187979)) (node (lf 62125695672361) (lf 8486457131592242069548) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 8265123239698251857992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 1130494776941264932) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 105557411708956) (lf 8781541985277836836906) (lf 10134659209)) (node (lf 483357) (lf 1080973869248479284) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 8486529212276024311894) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1130525564072607792) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1117015860944044060) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9150449851752004452406) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 1130512367248523272) (lf 16040911015) (lf 16040911015)) (node (lf 3441009) (lf 84671522357256) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 9329164340) (lf 90169885884436) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1026943867054456872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 7822320312737077985344) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 16442900502) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 116553870016540) (lf 7305793446681575456800) (lf 1140957193)) (node (lf 864788446912544912) (lf 8855473077860397006892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 8265105227498765598796) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 1103500666968145956) (lf 3293455) (lf 3293455))) (node (node (lf 14563942537) (lf 1026926274868150300) (lf 13289062470) (lf 14563942537)) (node (lf 96114251522628260181950494) (lf 1035944469373550644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025162959) (lf 1035947768177016922) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440973) (lf 1103489673596534846) (lf 3440973) (lf 3440973))) (node (node (lf 15100813471) (lf 963864884028997672) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 8486484158687564480566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081609) (lf 1103472078054785036) (lf 16712081609) (lf 16712081609)) (node (lf 3219847) (lf 7305703361494888349704) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 9060171804) (lf 82472767504396) (lf 548875)) (node (lf 1351717) (lf 136347495333928) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 105560230330426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574799) (lf 1130485979774369812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 614411) (lf 126453166161978) (lf 8191075027137100775446) (lf 614411)) (node (lf 96768634470540) (lf 1026915279751774252) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 8855419045659984740416) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 1130514567479771162) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 1116987273641295900) (lf 972878685588357156) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 109955995090996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509781) (lf 8855446078252865290324) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 1130525563401519142) (lf 3195173) (lf 3195173))) (node (node (lf 119857371897994) (lf 1117004865827602460) (lf 8781560015069509140550) (lf 119857371897994)) (node (lf 106115624206496) (lf 1080989262411497524) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709823844512) (lf 1117019159479009382) (lf 123709823844512) (lf 123709823844512)) (node (lf 3318163) (lf 1103503967784779846) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3489988619) (lf 7969732107153134878732) (lf 1335443)) (node (lf 30239321546787) (lf 1035933474257109032) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270217) (lf 1117009263874179130) (lf 14564270217) (lf 14564270217)) (node (lf 202317723713584) (lf 1130507970007253012) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 918813498284261508) (lf 1117004867103031372) (lf 118757322850326) (lf 918813498284261508)) (node (lf 12819243183) (lf 94565114003500) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 9150503904843137646664) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 1130507970812559392) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238822162438) (lf 8456142876) (lf 7305766428382346068006) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 1026926274868150324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 8412697199984778100822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 1130534359763107882) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 1117010363385823260) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 981884780365168694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1103473177297993736) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 5460866824533992112136) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 9328607284) (lf 6125012668180596998164) (lf 10000343173)) (node (lf 22542605918217) (lf 1035944469373550632) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 1117015860944044090) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 1103473178237517846) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 119855828156506) (lf 118757591285786) (lf 1695889)) (node (lf 62126769446929) (lf 8412679162496524402732) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721031) (lf 9150566955237920948296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 1130500274499485732) (lf 3227913) (lf 3227913))) (node (node (lf 12416458903) (lf 117653516009500) (lf 8781650071668893925418) (lf 12416458903)) (node (lf 434221) (lf 963882476215304244) (lf 434221) (lf 434221)) (node (lf 1008927827197329612) (lf 1117010363385987158) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211591) (lf 134703329247300) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 126450951569436) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 9150485880549023481910) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1103500665089097736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 7305631303900850290696) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 891813891221798932) (lf 1237127)) (node (lf 95669055742090) (lf 126450951569448) (lf 95669055742090) (lf 95669055742090)) (node (lf 120960037978252) (lf 9150503900445091135552) (lf 120960037978252) (lf 120960037978252)) (node (lf 8121147479) (lf 1103503964563554326) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 125351036780572) (lf 118757993938976) (lf 3288473609)) (node (lf 1466419) (lf 94566456573996) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 9150566957436944203852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 1130496976098770982) (lf 3162391) (lf 3162391))) (node (node (lf 972865490509791368) (lf 918844280247222300) (lf 14899675230) (lf 972865490509791368)) (node (lf 105565935550638) (lf 981902372551442484) (lf 105565935550638) (lf 105565935550638)) (node (lf 8265145767599913156766) (lf 1080983764853407834) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391829) (lf 16443228222) (lf 3391829) (lf 3391829))) (node (node (lf 15101075617) (lf 94565113888808) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 981884782781349942) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549855944) (lf 1103475376589717516) (lf 136355549855944) (lf 136355549855944)) (node (lf 3408255) (lf 12349145096) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929052) (lf 828747003226963980) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 100064014286888) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 963880277192015930) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324271) (lf 1130491477332590612) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1663115) (lf 136348770959418) (lf 91269531746326) (lf 1663115)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8855446067257749012544) (lf 14698586323) (lf 14698586323)) (node (lf 16712130777) (lf 1130522264061280282) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220629) (lf 105557411659804) (lf 8191246171619522560036) (lf 1220629)) (node (lf 101717107859607) (lf 119852807700532) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1026937271729553492) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 134702523826218) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1008922871206674460) (lf 122059347443786) (lf 18143888236557)) (node (lf 5033730115) (lf 1117019159478976564) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 136347898544234) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 16845979722) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 119855827861544) (lf 7453250294686092181516) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829040083011) (lf 1026938369496236090) (lf 58829040083011) (lf 58829040083011)) (node (lf 974947) (lf 1130514567077117972) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 1008922873824018516) (lf 8781650060673777647638) (lf 139275)) (node (lf 16040452267) (lf 8412580083304722071596) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237843) (lf 954873080621727816) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 918834384642424860) (lf 8191246172719034187814) (lf 12282159251)) (node (lf 136352328261814) (lf 105561572507700) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 9150566962934502342742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 1130511270421233712) (lf 3326257) (lf 3326257))) (node (node (lf 6375596059) (lf 119853881704476) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 100062672142390) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130500272620437512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 5682263782215928414216) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 117656804573236) (lf 7305604288900155785236) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 1026938369496236072) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 42336231399437) (lf 1080990361923141690) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 134702523662358) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 136348770959466) (lf 6494001599448057430048) (lf 1302663)) (node (lf 91882494649641645491159056) (lf 8486484153190006341676) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426780905495) (lf 9150593976835685220424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1130507971080994852) (lf 3195149) (lf 3195149))) (node (node (lf 14564139159) (lf 126450682773532) (lf 7305793455477668479024) (lf 14564139159)) (node (lf 35738356244535) (lf 1035940071326974004) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 1117010363788755030) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342663) (lf 2007224) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793629) (lf 136347495776284) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 1103512759717183496) (lf 16711999717) (lf 16711999717)) (node (lf 3375481) (lf 90169080578056) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134925950981) (lf 981884783653765174) (lf 108861583835156) (lf 40134925950981)) (node (lf 26941055131685) (lf 136347495776296) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9150539929242110165056) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1130491477735243802) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 94561490010140) (lf 91270471270436) (lf 11879456909)) (node (lf 12282388627) (lf 900819985864507444) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 9150621000632472748108) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 138001058676774) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320413320) (lf 1035937872303685660) (lf 108864402407486) (lf 972878685320413320)) (node (lf 105015575691422) (lf 1080981565829988404) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 1117012562812010586) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359063) (lf 1130534361105285182) (lf 3359063) (lf 3359063))) (node (node (lf 2885984291) (lf 3892740136) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1008906380545622070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 134702523580428) (lf 58830516477995) (lf 58830516477995)) (node (lf 9059926027) (lf 7969885227341442498568) (lf 9059926027) (lf 9059926027))))) (node (node (node (node (lf 1335429) (lf 7113768971) (lf 6051252709085342334988) (lf 1335429)) (node (lf 125905692565637) (lf 119852807700520) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 109958276907066) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 110621361578709332299202606) (lf 1130494775867523092) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 105560230330375) (lf 855785094336987158) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1035933474525855808) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 1130493677161185312) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 117653515960348) (lf 7305676356389798494246) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 7114014772) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1035944470984310868) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 1130512369530224682) (lf 3457321) (lf 3457321))) (node (node (lf 1946378253) (lf 1080980466318344220) (lf 8781650096957661364312) (lf 1946378253)) (node (lf 13356277955) (lf 8456585268) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 16443441240) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 12349177868) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1026930672914726952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 117656200593466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 1130522263658627092) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 981902375571374166) (lf 7010483408616565243930) (lf 385055)) (node (lf 8781505959783715651750) (lf 9150485875051465343020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 963880278534307912) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 1103503965234642976) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 1008906378532012060) (lf 8191327237512327004198) (lf 14429905047)) (node (lf 34638576050203) (lf 981894675969933364) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1008923971389489238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211583) (lf 16443113520) (lf 3211583) (lf 3211583))) (node (node (lf 10805829787) (lf 1026943867054456860) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 7527136373262611120182) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400238163494748198) (lf 1130507969201946632) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3285391) (lf 81372987424776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 131950724382772) (lf 828750302298767380) (lf 13221798021)) (node (lf 58827831877675) (lf 1035947767908483112) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098150412) (lf 136347495776314) (lf 182524098150412) (lf 182524098150412)) (node (lf 1728691) (lf 1130511268676403222) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 3892641820) (lf 12349341728) (lf 1695903)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881991) (lf 1117002667207360584) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 1130512369127571492) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 8456192028) (lf 8191327243009885143088) (lf 12416360585)) (node (lf 69823216705591) (lf 963886874261880884) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 8855446081551400173658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 134705074077790) (lf 3195211) (lf 3195211))) (node (node (lf 10625756950164884652048) (lf 819749693805658152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 8265105215404137693238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 1103466580496564236) (lf 16711999689) (lf 16711999689)) (node (lf 3473785) (lf 91268592222216) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 100064014286855) (lf 130851816718356) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 94561892728876) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8412679173491640680512) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791))) (node (node (lf 792721505079361672) (lf 900814488306286620) (lf 828759099465662500) (lf 792721505079361672)) (node (lf 1499191) (lf 981884780365135924) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8412679184486756958292) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 1130511269750145062) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 109959619084316) (lf 7453376426261984362564) (lf 50031738724379)) (node (lf 35738356162593) (lf 1117012562409111604) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 9150621011627589025888) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178841) (lf 1130522266879852612) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 116553870114856) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1035927978309894198) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630361895557480490) (lf 1130512367516958732) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94560953008135) (lf 130851011411976) (lf 94560953008135) (lf 94560953008135)))))))
set_option maxRecDepth 524288 in
private def p34045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39da97dc03b00f54be632c864d038649741958376a5ef3c142db8f848daf1f9c36b5233a4660b4a97ac69f1cfa3a3c2db91e11d194bce7c492cb1f49492e6ff92cb1c111e7e320924b0f3d4bc630586031ae54bbe02b80aca5db1f9c39252b9a5721c52975c06925a14b2e24292caa5d318146b652e79e0a372496880ef23bd4b960d58197018a028436f87e50da94b8e048804d01594b8630289d2a5bf316c3028c5493a31a7c6b48c5702fe274296ec47708f63e1296dc6b925b31b8c06252b5818a1b7c37186b10d721b2c3a892b500fd4b5e3ea87508eab1c643c78754a5ab01a40358f02a5a707cc13952d183f208e2967c5b707320fe2966c39909aa0fe2965c69f09ce15da964c69f08ee11ec79e91e11e754b1e2fa83990a5e111291bc093246d4b168f08f90a587040408392571cfd4b0674691e11d1d4a7e08392b68d6b3ea494f86b51eb14a8653a825f144d4a7603d800302551cd639a80c4904f27bc4f988270c2a48d235ad27d247e0ae4038869f062649741bb824301a2037c0d481d1039200cc0f981fb08a64a7435a8ea91d0237d47678f151e8e3cf40cb852f04f6241235ac06725624a8496086b504ee09e46f452c1853a3adc7008e8f1f3603c40cb847d24b54a8634f8df11d9639fc7528f211e5609fc0cb852f12094a760e680d1247e4a74729529f857201c494f81fb25414afe95d80c4a56f4adc06252bd8faa1bca650cca9194618446504a33946228d43028a32a5771bcc95cc7d50dc54ade35e86e48e6b1b9c16a86bf8d7e1cd295ac00707e5002614e869f05a248d4396800900ce01ac3588e531cc61c8c8f08265256717d473252b18116023473f52af81de3732956ce7f0366394a955c09124554aa63f286eea4b7019c92d52a780f60314917d22f0d954a7e15c929f00e24a869508f58a54b03c475d52a3857201c4950c31304854a7e15c809125320a3400f929f019602b235ac2a3011a1a7c23b85f515b2099439286b50dc203140788e770a5e3b0294fc2b901224a64146837706264864056529d805e495c019869f01be07440e684531caa39347228e651ce209dc2fa852f15b1486606580f524313b6e76d8dad08323b7a94dc25f1452184451149ed93de27cc30889eca533080c13952978b6a0fe294ac38106260dba949c7170d7b1af437a812aa5230a6403480c5246a1b8c1bc86b906de1c5417f8236a51f0de417f836ea51b493c388528b836604aa944c2b906554a1e2ec8226a50b0b448ee8236a5071f9438852818fce1bf293fc1070a5e061a93ec28f0526025415a9278a4f70a4c93cc1fd04e51d363f2874ca4ef1f9c370527583860abc939c38506e549c638181dea4db03c493648219042097c409526f86e6038c1bc847124db0774935c0c524d348bc38152678d3e4996049818ea45b48b40cb80911c15498e1b78377055e0e42930c6590c9a01bc038832b2449497e06582e6a4bb070c1c18372a4b7041c06286df0dc21b8c35886b50d721c0c37e86f303be061c2a9812ca4b3015c04880f30159495e0e49210a4ab1bd43df8716a4a704ac03d92518dde493e3f286caa49b1f9c376524b8fda1f3291fc095247d492635f8718a48f478427a52458fde490e3f487b2a4831c6406286bf0dcd48de34f9236a47f0ad413742238446007c115523d862a0e0c1b7523b812648da91cc1f9046d48de0888192a46b0b44919c0c524631cb4917c7e50dbd48b60ca81971c86382c915c055015948a634f847908ea489e7c991e11f39489606b80d906ed488e90e8eeca443032c0668376a43f0ae490ec1fb04851f2603882b903f60912361c6c30f91486e06680fb24330e441b946c18fb61b043e3862ca42f19ac36486aaa42b00840198220a4271a8432b8645079e130a908c69f241f024c0c951ab8cd646aa906c6570c9a1034207848509dd0dc6335869086df0dc406e836ea4171a24198813f05ea0ca239ec50b23d90f2633383c90a9a130a363c6c70e79482610282070cc1481e25887750d261b1636287e08d931b243f55205827e0caa901c66d0d1d480633586ac8e731fa439c46c98d921f5c34951ff8cd61a4a8fec201006947ee33b86ac8e771fb439d51f9892212c28fbc5470d491f463e886408ee31f743b847838fda1e0a8fac0fd05cd1dde3f6877685cb0b9416e80e284d70ad413551f3856609b28f8c54d07aa11a28f7c6a90c5a1fac3f687c2a3db1a3c8f5c57d23d31f6c3ee8796a3cf13ec8f2c48f095d478e00e803107bd46e61d391b8a3c3025c23f83a708a5477e16991dd8e221f9439651db8ea647663df86f48b9301cc23f840d0b8317042e48660a3af035406d8034840307fc1008660a3ab01cc23f840aa3a7025c6ea848108a54746340856ca39f122407151cd8a9611aa8e5c64f0cb613ba8e4c1c50add471e2a5846ea38b03740f851c380da03ec04351c180da46fe2168086a37b03f41c382eca3770ac431351b9812e11fc22544f38c9a13bc61d44ed89e6194427645719b9214bc6ea456d8ae2037c2b651b7856e09ba2fec4390bf946d634885a723671f643d0c7e90f4146c632b8649235f152c35251ad887214da8d5c6910d561f5c687c7ed0fd534066808d0f09fa3502680c5010a0e34028d4c50b0d29469e33886928937126424d8034a34b080c159824aa347154c8d0c4930a61) (ReplayFast.packedGroup 6 0x163a449cb1f06a22562362c6c50ee91fae156921c89e7094c73d40bda66602f49958e870d3e22540c781290d3e31146308657039613cc7ba40bda4c64ccc58f836f1416225444980bd189a48dc34f8c4518c2195c19a87eb18bd313634f8c4518c21a8432286571c26256408d8c2d098a147c28a92ab189902f64138e85266e3a0490f8e7b0422093405e8e7d051a0ae494c521f904e4cdc740921f1cfa09440af8da4a66f0e041b747eb86e21f5c3f687eb24021544279c55b0aaa30ec279851718992c1e1a18b06a4c7498c74281c324cd498e93181c91d094cd62e582488f0b1fa43c2533386864cc61a38928973f0d0c5cf532f8afe47a434947db8fba1f6a996c6e701894cae74392371cb54aae2b692aa8edf1fa43b753298a2e1622505ca250686282a993c4531ed94c861398f1a978b0de45e2932118c14c965e28c0ea64701a491c823725a639fa5e2cbc506ae0d7c6534bc598020d645e2532186b62eda98bc62b0c454c3633a85590d594c0e9828f6ca5ff3db423b8f76a587024c96152fd83920dda961c27104de00bc06e9210a55b06fc93352ab8aaa3a6291bc1c7246d4a46049869f24b149de049869f007638bc92cc10b0321495e07a92aaa47b1fb43f592008ddb1bb43f386cca45739fc2fa8e8ea437032c07c921a8ae315c46d251df817a3d6271fc4890ae5386e23c84752619376e0e6831506ed370e07992e2904f042c92b40bd858202f498582bd24ba08ac06f81c9104e18a2573c5c70c512b660fd8220904f209c47b8ab3868623ea413c0df01960344413882915662b640cb85c71d452b662e38e7c9567171c6f648298196034491548278d421a7c35e8723815a02cc010805908a611a235ec6bd0e46376c0ca8de08e4706840cb8e128d7b385c73b819b1bc902f61aa80bd0c021af4391860106aa209c1a38ab2904f46ac1a38ab48e4724448d5890e8d7b0cd4199836e8abb0af414c806903f24a4423886290c4a16d431591df25a108ae1bb833106e502f605e8165058208ac05e86bd03521a7c91b855d1f5208b491f86550c9a209c2fa93210c0a184439191e10ba618d457347239d6e06b473246bd82ca054c4f6455d955e0d0c54940bd845602f40d4829900d248fc34f86bd15b227bc5578aef04a24c540c0855d1b6636940fc921104ca00bc00e80310202042c393822523a6367c3ea85b11b921adc6e183970092005a35ec22b03523ea414c822d00d248fc34f86550c9a1af441385f5105227b4908802f003a088498a872293db4bf472281ab1c9120a67d4923f04561af441385f5035208b434f86550c9a0c5491b837701c227b40db81ab1d8236a42bb84e704a220a24f6c22d0d3e19543268da51d1e09448f088298ba627b2413c1a91d4a06ac0d68e7f246e394a35ec22b1f5248fc91e925d01a6038435e92ff25591af614c822d00d21a7c32a864d0bea1af4128872393da27cc2da85d30c0a478497346bd83521a7c6d18dc90366114c6d28031242108ae7d4829900d248fc71f93210e46209c128822b02ca056c6d18db31b3e02340fc810302561bd43df92af0c3108ae41382511b9a209c12692a50e464c847d48e3f053201a491f815f04563b2c7268e1b011a07e408186bd0c3108ae91f822b011a022492c8df084574a943918fa91c7e0a64034923f0456394c961812b0dea1efc37280c508ee11ec35c422b80a205ac32286a10cae057c2628829254a1c8c9908fa91c7e0a64034869f03f249641158221005600bc0c886190f7e1bd49278e6d1c1e16c472f84ad1bba0684481524f8256041c0818e128c3301a43728717018a186411f4829904e093495282510e460b047d48e3f00d248fc34f8e491d4a36a49278e9f011a057c70b810302561bbc92c82210fca3794015802f0daa01040c8809f033639da413d3211f520a6411680690d3e195432689ed13de20a42e986050c2a47849199317260603c40b292768e474c847d48299045a1a7c32a864d05fe0dbc1bc83830e4627b44f78829104e174c98180f123c249de2fa8eb68e470bfc1b7838306f248fc126822f26463c9414c8069011a1c8c302860f04ca031493b87248e47023414c80690e6a0b5430a872d04ca1f94391532381d632840788de524b23a7a990cab5263f0d0c54c529b88f611dc9828f968d731a7c79091e11e3d1ac6034829d018a1b8c35c87150dbe1ac439681f925a248e494885b505fe4a6c1b78a7906f2182c16b531d812a0ad4137827304ea07cc948531b83f216dc11f53198faa1c5298bc0ef260617d46e45315849a09446d6524f803a0134028804f24ae49f46f28e9f1c2e39dc0cd827f049a236271fc1cd062a48f41b7837706f2038415a8e3f02a6328271fd2372562493c75292371cfe054c0a481571b66388c71f92fb26271c1c988c7d50d9d493e91b931302a605246d293111c26493c97d531382a605240ab93110d621b2c3818e3f1b524bec70b4e3f8d3e07740f181950af238fc2b9857b1c814c46034829d0dbe1c44062847708f64c4412892d10c26186453c53118d3e37248f08dc6a5f701a412892faa61f17d4782530d9e0a4784781530b8d6a3c22984c067018a4aec0995307874211ba982c69f23c23e22650c0f101de36a264fcc9f1942182c6535303a47e03c40778ea5260305946d952ff8392499a97ec1ad0366)) (q (ReplayFast.packedGroup 6 0x21b62da86291f51003606e80d10d3e072c006886d270a3c3a436d37f27924f2c9d9886ca7970234792486d90da4b0e9bf8f2490db4f2c9e492c310da07240d480df01ba035c06880650d3e064401780310202114c09586f50f7e1b943a980c505420a8c1228f6d1eee16d42e792cd1ed54f3615082971e654f2e0df93bca793072c7d253c381be037423984771f223eb49ddc5cf0c514b0e96181cb05fe0034787937f1e5605e441380df01ba035c068869f048600cc21b84531f5a4ee62fa8f9aa587003406e80d10d3e4b0c9c2d3851dde4a7694e8272a76b094c91a5385801a386c43681c91df64e140bc88270352037c06e8065011a0a8406286e30faa1d449da8f050bea3c4431485b5259a171478153b5801a386c43680df01a2019434f91e108a63c0c1c983a109aa0fc420c8efe9c371a7c70d53b388fa10dc91453b185523cba969c37f05ad3b6e06f80d100ca01d434f8ee123c2114c76f83930742135476d83f0a52f4dfc90e8eca8497037c06e80d701a21a7c7b691e108a63dac019839309aa4a5c12552c385fe037406b80d10d3e090c94ec02f0321487606e80d72439488e17f80dd01ae488a93bc41907e522062da824490db48dc0068e5126fe394c0bc882701be034434f84371ce617d473284530062064221bc0df01ba2b9a006c179104e06fc0e581c9246e06a406e80d100ca1a7c440800d1c92396c73880ed054a4ec443693b3276a03146ee86df0dc21b8c01c87e50fce1f5436a86b30e2a49dc1278e4d26f6394c0fc8436a4ef03740689239046e4b4c729486da46e07240068e5b054a06fc72480ed11021964326822d065e05e44138065071e3954128837f10da4b0a006c1bf00ea003493b80ed19423aa293bc00d110205e441381cb0352037c06e806524ee094412793bb1d9d49de44081a924ee0a9470b525381ba034491c823725a63a9270bc06525261e3c38c823700220014929400d9102072c0d480dd01a201949e19277054a385c00692930f1e1c6491c823725a63caa949c0650da61bdc94e4e17a78649dc1528881037e06a406e806501da039c6f29291271e385c7528103252648e2006d3c324ee0a9444081a901be037403293b90f7e1b9438b8237047a00342da80c50c524e0e23e9228a5734ae411e5277910207240df81a901a2019434f92771d5e03b403d86cb0fca1bbc9c153c78d3e2fbc1ac8baea78701940df824f277a05e441380dd01be06a40e5888127764f0a9dcc88127714f1675b91e11d694f0e772937b1e494f0606283650dca1efc3a153bf9d4a4dec74f53bd81da3aea9ddd3a90f7e4ee637a81a901a2019434f9383a70604aa440c1c911024cce1818f70a4d3031493481e2a60f113c9838452910305e441381bf039248dc0328e491cb603b415293b9071e4eac128837f258622041af88a0a58748dc0df8e490392396c1bf81cb1ce24ec40d480dd018a48d436f82750fca4b0c3968e5305ae097c315933318294ee691b93b51bba00e40e58e712762072472d82a5037e392407681a900ca03749d980c50dc21f9c35986df0fca1b2c36a8179104e034434f807b045e10de21b8190a76f0de413a82e6886f48dc0df8e4901be034434f80310202042c22980171c1e399421b81a101414ed691b81cb1ce24ec40e48e5b054a06fc72480ed0352019406e93b3018a1b7c3f286cb2522383c01d807b049e4cec72653b3811a0224729938f1bb94ec634f847508f239948f08e62a75f11d406253ad88ea11e498153ab9e660c0c72a53a9853e07e404686e50e2e031411f85b50c2618a49148faca74f0abc97e53a5820e06cc046833f060606149b793a3a57a1bfa9d0cbc5181d4e7e31986229d9f3b3c78a9279812a49e29cec315266d4e669cc8e9aa6f707f49bd539b88a63b829ccc33f1e5d4e5e2298f3ca72b07f414753938e8e1d5a9c8c63305d94e3e048828504dd4e36158938b8c6618929c4c34312914e1e02b828703fa0882376c6e10189047e01d806501da065403e86ed023d4e1607692ad1d45493e34f924f0256024c9c1c10103214e0678a833f1e654dfe04a9338a6fb03dc173537b812a0a0c1385379a6260772951c1fb25454dde02d8ad8a6eb0cfc0c2537380ca039c04f807d26e34c4436c536f820e04aa9b6c33f04c54dae5a5834318454da65bd8343187d4d9e625936586862e029b1c4930aa614ca9b0c1c9055e0dca9afc491095d4d7693587de97372e6c9abc34318b9224e44980c48e3f1f7c3e5871f04a9063e049869f055a0b9c065818e973f024c34f8b9e904f3a4c05e807526ba4d5c413833116672ccc58f535da55a3a4a9adc343155d4d66155827296670d045994ca5994a0d0462f5357817a3a4c03a882706624d561a18349181d209e91b86590c9a05b44138328a6a7019407681ad03ba04ac9a8d2bd0e0d4d1e350869f268d4d3e1708220a69b1cac36ec78f0db94d2e73d934981ee0a2417353478b1e15b29a2c1531b494d0e4b4834112b14d06494933f8686256299ec66b0aaa1cf299dc09101ee0a24977533984060acc1395333a46e037c0e58625255739c43538e72a5330ab4121526b8f961c7a931c64d0cae13d40a884eaa45f0314917807c973f00740c84b07a4d60782449c7bf0dc902f64498b07112602f41af8b9ea43f05240a2838c989b1e142994a0b83de) (ReplayFast.packedGroup 6 0x4efc17381f9067e384e13a826297fb1f54379936e97d73a640e28e7697830c0c5fe8355025200342a881d3278e2ec41ac817f12892ec65de855503ce2ec21aec0010252003406f80dd01a21a7c32c864d0cae39f475192f9038a0cbc77d8f0f06ba18342978f0523c2114c78184f5006613541398eef067e2eb41ad8c3e8c1b1a7c9e3835706b6312a1aec0011d4607147878e1b01ba04a497c8efb0cb21934197800d1cfa022c0d480df01a2019434f835d1e221894315860d1dde09cc137803304ea114c782852f0c260b8477980ef05361cd2309c69f1782324c1af8c068c1b000475181c51e1e037409492f91df6003473e869f0c9a195c19f860d182a301c297855b1e0a491c602460d81ba04a40008ea325f23bec15080df06ba3c44312862b038a3c3c70d860d1de60e1c77b460d801a39f404581a90196034403280ef0e6a09d413c82771bda4bbc763435d80023a8c0e28f0f01ba04a497c8efb001a39f4353835d1dde0cfc0f28c1486bb000475181c51e1e037409492f91df61a9c1548e1b001a39f404581a901be0344032869f04e609bc01981fd04ea114c7638f050a5e324c77b83871de603bc9da400186ba4c1c78481d101da00340d480df01a2019434f861317d64e1470987070e121f543df86b70d9e1bcc38a86e50e66000403d8251046208bc7408f470116041c062801708ea0e4c9cb400181da06a40328001000604b4306825104623d1c06284d508ea4c1479e460d899a03b406f80dd01ae019404084150c1a3b3c7a3829f25a213542da84111e751836002800101da06a406f80dd00ca0a6416b80c5047218ac30686251f51384e5f580ed00ca384c37786f50fca1efc365872d0dca1c5c70f807b006e000400280391e8206a406f80cb01ba034414c82d105ae031411c82750c56183405686251c15387e1288f409c2706a407681dd03c6184c17f836f03aa2fac1c881d1001a384c1288e811e8e06542bd8e2702c63d12709c1a901da078c30982ff06de07545f5839103a200340328e13020e04b470f8fa49c273a642bd8e1f1d2e04b408181631c254e165f580ed001a06a406e80d100ca093c6fc86cb0d9e1f943ea86ef0e0e1cc40f181dd270a3a0414c82d104ea09dc1378e7ea70b07440d48107032a065c0968e1f1e8e3824720829905a209d44144e1f8d3e154c2ac8a6497d7184c17f93371eb1184e00681a9270a2fac7408e850702184a5f5c1a9270a03b4032808b020e4dbc9a986ef0dea065c3f287bf0c261b2c37287171bf24ecc1c08bea9bf30194127803d00f52fae6fc933b1da50d767b881a906ba387c98380ed03aa03740688065054a385c1278beb04de2ff4083936f26a61bcc0cb87d50c261d041c78361067e3b2e6f8933b1d952ff60068e9297d7387c0d4835d01da0a9470b824f270a04a432c864d065e4c1c00680df01ba1a7c32a8beb104e3a0473d937b1cfe184c17086251d3648ac2fa91e125ea174c5ff860517f92fae0d480ed054a385c12781d501be0374032869f0116041c9b793530dea1bcc3df87d50c261b943a0838f05c203141b08625067e05fc9d48be90c0e2faa70fc35d03aa04a400681d3260e03b40d480dd00ca39f477d810726de4f449a986f31bda06543ea8e1f0e8220a49ea8eef05424cce19f836086bb0754094800d03a64ccc73e8efb03320d729eac27500ca4e3c1438ef31d8e0a6c129803d05a201ec9e9d3110e610d769e88ded001a39f498380ed03520374068806503ba4d2c384835d067e1efc777873304e609bc9c781fd04ea3bcc763825305a14f460068e7d01164c1c07681a901ba0344032819703ba4d2c384833f0f7e3bbc36d826f04ea00e404f534b820e022c9e78184a60f0de498382ff06de4ccc9a5532181ba03440f981f926414f3e34f86ff0dfa1f543f386f30e0a04b49e4c1df099a15e42b6534b86f24c1c17f836f1df60d5c1ad8ef7001a39f40ea86a112be06540ed8e1f18a2058c2c7530786f2184c784529380724f22309c00d0352037c06580dd01a21a8434f934b270a184c7408827252639ec9bd82ed0c663a6c983922aa52703b400681a901be0374032824f03ea385c94982a70f1e3a6c38c93ce8c2706a49c2934b01da0194045936f0dde1bd43f287bf0d961b9438b86131bea4ecc01c824f00f54e1607682510532385a309c06503524dbc37a87bf0e2e1bbc3f286cb0daa4d2c07680df01ba4e143098e1700f60a9c002803d27524f3e11d93cb8b6a18a2309c0ed01960374032824f05ce0bb413a93cb0c260a9c31993a8a797022c06e80d103e600141398df12793065c04f46138dca022c0d480c50e2e037c06e869f047e16d431493a90c2618646b98c6102fe27629d4cf2f26f63bb29c2c06503524dbc37a87bf0e521c5c372808b01da037c06580dd03f20a7c062823f0b6a0b9c314827504ca098c9d48613067e07447bb534b81da06a406580dd00ca4d2c045936f0dde1bd43f287bf0d961b9438b8729270a094412793b3271e0b9c176934904ea3b2c0fc829f0c660994062823f0c263bb29d9c1a901be037476781f9053e031411f92c90b6a18a47a4538581da06a406f80dd00ca385c03d8299053e0a9c002803d1d9e08ec9c785b50c523cba9a5c0ed001a06a406e934b1c2e0a6414f8e81271e39fa9a5c00d01ba0944127934b1d01))) (q (q (ReplayFast.packedGroup 6 0x236ecf4d062e487230cd3cd05363c6a1aec0c524661b7c3f2872d25a63c6c13b8ed680033c2406e86190dba07041ae80d100ca00045098ec101da39ec97c8f4706fe4bbc0f981f904e63caa509ca1301be037430c86290b6a1b740e0800d03520344032869f1cf6378473b80ed1f0248c4139803303e6114c38b808f1d1d48c69588e7f03f21c5a7c0c69f08ea11e49604de18dba070475d80ed011639ec0008a1301be037430c86250c5606a403292f91f023784062837f24620b5a7c0c0df01ba18a4068847508f23b3c1bf92ef03e607e413986b89d9f171479d4e7b84a2378630c92f91e81000650980df01ba186431485b50dba07040e6835d000206a4032932b1d5e4c847ba808b01da4eb438b82511bc1284e30c86dd039a284c15282991bc34be47994a138c321b740e68efb05364be477946198dba073430c88a191420a9c1548efa91433c441528f768c333ea450986dd039a0d74006869f0c323c3c7ba8e9911423cac19f8de108ee11ec70fd2c51f3537864508f2b03f2003474c808b0352037c06880650d3e031437086e30fce1f54392875104d217d47cd91e108a63e441c983a10b6e327e93b8f809143003474c808b0352037c06e80d701a2019434f8273006607cc0fe84531dd63e6c127803d08ee1c5c06285b50b6e1b7c7c887e51d8d186650986dd038207340d480650d3e11f46f0838f0c32228404580c50dc61f543a88e1f193e3a8c77d8f051de61a9c73d4c9f81ba490464f8251049e3b3a920c1cd03820e3c06e80d10d3e07cc0fa932104e63b3c3538ea51e4239ee1bf852f1925327e23e81a900ca022c06286e50f7e1e3437187d50e2a1b7c3f2872d039a07041c78717046e16dc17f92410d4e39ec64f8eb70a5e1832920c5b508fa06a406f80dd01ae03447b68f6b1e363ccc297827304de00cc13a841305a6133430585609cf71a9c64f837f1cf6183264fc08b08fa1a7c6498c9f1cf714bc79e48a18dba07340e0838f08fa00340d480dd01a239f47438e771d0239fc353825106fe09cc45081f3193d186636e81cd038237841c7847d001a06a404686191cfa3a1c73b8e8103f209441bf8c9e9bc311f4509800d0352037c06880650d3e49044138e7d1bc24ac473f922b018a17d48f084530dc64bd4746839307421f54745875124ed378600681a901be037406b80d100ca09cc9c7937b006607cc6f08e7b011200e412780c50e2e1b7c2da85b70fca3a34763c6cb1d8d490623e8a130dba07040d480650116031436f87e50d9618649208ea31bf24efa920c47d142606a4032808b018a1b8c3ea87510c32387c36f87e50d961b5436e81cd01ba034492093230d4e494c2978f2104de4e3c13a92931c014c8e04580dd01a23c6c137938f04ea4a4c6fd525394263c9406e869f271e4dec4de81971bf237a2920c69f1df63c1477786a70a5e4e3c6f681971379387e06f80dd01a2019434f843308a600cc1c983a104e63c747778ecb0d71186623e8a130352019404580c50dca1efc3a186dd0382073434f86550c9a18648f085d31c3d3b2e2db92769c3f1b740e081cd08fa06a4032808b018a1b943df87430c323dc4353833f18b64c145e0c5b71e1118660d4869f12662f0430c8f6c97831a9c19f837d06c524ce34f89331d5d2ec62fa8c4494271b740e093bc92673adc19f85f50a5e311238bd24104711b760008e688c3314bc2fa833d18890d7600081cf1cd100060d480dd00ca1964326812900020d745e08e1f06aa0a94181832f0c3224cc509932301ce1b740e2871724a6379438a938f0faa3a943a093328dbb0c0c1aa8129001a074c36e810706060a9406e80d100ca2ec419f81e9046e07cc0fa82731d963b3a0f4c1a90d3e1c6438a878f0faa1bdc3a0813306ca15642ad861303d22f92991c1a906060a9430c8e16a48f1a7c23b847b27891b761aa800d03a63d847a383870c261b745d34a1380020d745e08e1f060604a432c864d06aa0cbc30c8933054a019416080ef248e4c8c38b8a131f591c5e181861912660d540e2838f0e2d284e04582a5270a3cac19f8a12a70b06a406f80dd01a21a7c139826f006609d4229923508ee3e6a991c065054a0c0c30c80ef248e24cc04581a91f521a9c23e93c0a60f09d4137524781be037431486250b6a18ac11ed247047924ce152800d0352037c06e80d117d64c8c38887150fca1f54396874106ca1a9c74d86250c564be474080ef05ad18660068e93049e094418182a50352037c06e8065011624cc75493bd277e07e419f8bbd06c21d043a187d50f7e1c5430c823f27963b0a499c24f04a20c0c0e28fa501ba2ec419f8ecf260e0e1c309817f12654c1e78c937b1da52ec634f8bb1175d4be606f80dd2715327e153806501de031436f86e30fca1f54396871505ae08e431586030b6a327a977c29901be037431486250b6a18ac11c9247a3ba0b5a7a2c1c503a23aba5e0cbc11c3f387c7b84ec7881a105403f4e97869a061a3e7c7e90f9e190270fc0010252037497c8eba9c373dd497c8ec097830de41ae80010252003432c864d06aa0cbc5e08beb0e2e3e9236ec08b054a03740688065067e05fc795827304de4e3c0f982751c1208dc0738039013e1b7438c4a17942e0d64509471781160c0c15281a90196037403281c526de1bd43df87170e52494c128824f1d52) (ReplayFast.packedGroup 6 0x3772758d37f194e4cec3f58e811c160bfc35383669c87195c32683e909ea02640cd8e811c860cf47074dfd81ae037406581a9000200349bf92b10012328c5098ca700ca031474592230382071494b8eb10dc61f543a886e10fce1c941aa80df01a21a8434f9277245e48ac92992311db609d44148dfd245211aa76dc00d00024dfc958826304ce07dc7768eeb0bea3b6a917c001142600349bf92b1194606a40328ca7018a3a2c9118039245e106c0ae8fa0a45f0034000937f2562328c0d480651426329c91752978cae19341f484f51e5e394c19e8f2aa4ef196432687eb02b60ca2745cca31426000400680df01ba035c068869f104e114c44083a11d15488e000937f1e4a49dc006800126fe4ac465181a900ca284c65380c50dc21f9c39286fd067e06140098011020e098c13a922308363e84734814b020a38ea711cea5032a388a949d2c3000149de0cc8ebaa4a7394c6ee8e4d1052384e0fb8e12a4830194096523181be032c068869f089e02bc700852f1c1148ae000937f1426329c6518009001a4ac40d480cb01ba035c02e80551be23ac46fe52298742114a911c00d00024dfc9588ca3035201945098ca7018a1b943df87430dc61f543a880090196037406b83f30b6a487612482e705fe0de41b04eb180ca031437287bf0e861b8c3ea87510dc21f9c3928419072a0fcc2da8245049207cc17f8263276e0d8274bc37905cd3a067388e411c12041c0cd8184904f00049bf800d104e48ac74d4e278bea111270fc00d00024dfc73f81a900ca073c729936f26960d5c0ee4ca98d3e1a9c29789bc994f0a849d848818dc61f543a883930066019420c888107e5328e5098c9f88f63ea2647c4cd191b041c0964a199e8a3dd40e18ec0886f4a5472c40098002002450c8f33086e1ad250cc0010012286496484371e912866000937f00123c54150800d1d020cfc95881a901be0374032869f018a1b843f386fd0e4a286479d91e11e7a4eec7a48bfd8bea09a4133801106a6061200ac2a1067e004c00a818b087a09a250cc00d00024dfc95880091e2a0a840d48065018a1b943df87430dc61f54379800d00123a04000937f1e2a0cfc0d480df01ba035c0688065086e3d2450c8ea917fa3d1c0e78e55020e04ac9a582ff032a065c7138df5243a0a344144bfda6fe3c54150833f0d3e1a9c62583670a5e0bfc79e845317d700cc1214a1987d2193432b81c1038a395427a8f47067b13543538c3e8013000421b80088593019495a400985920034000937f256206a403286b50c3200247a28eaf1d0e3ddc78d8f75038213cc72d80c5020e1b8412587e70a5e1bf419e818a80132864000937f0d6a1864164800d256206a40328c9f09e6031400486e31cee3a941c787d5067e305460787510bea3232279c47717f900260e282c900021ad49bf86191432327c00692b10352019406286df0dca1f943df872d0e8600243538beb1e560cfc1b082ff243a323c7754009801a00049bf92b10d6a18640d48065018a1b943df874314320d9417f83630dbe1f9436581c10592327c0049297007a094c03d4009801a00049bf92b103520cfc413825f243a13cc0044c9f801a00049bf92b1035201947618f2f273207147d69229018a1b7c37287e50f7e1cb43a183612446323e129827705a12866032800d00020b2435a937f0c320dec50c4c8d97fa037c06880650d3e1a9c3088c8d038a3adc8f084531d6a0e4c1d083f308323ac2646c0df01a2019434f8f9b23c2114c7c883930742327a5fec69f248e11f423d81c51c3d28ce8f08f9a94334dfc95881a91e8a3abc7438f7503824eb472d80c5020e1b843f386fd049614bc74b424b83524eb406286e30faa1d4434f8f6d0496478417f8f6b0dbb1354984460f80024dfc78d800d2562037c06880650d3e00f40fb801704ca0e4c2fa9326859300049bf80df01ba034434f81d52462189435a838f0c32323c164860f06fe0b2c7bb8f1b1e9a1b7401981fb08a60a347b685f513dd1b76000800d1d0e4dfc95881a901ba035c03282450486172c17f83171ed6396c23d929e8c1f48c400080df01ba189435a81d5071e323c164937f0c32003436e860f1d363cbc552828d03f600049bf800d27323a6c0d480dd01ae01941218f6505fe0c5c1b08e7317fa1d02307c00d00024dfc95881a901be037406b80d100ca1a7c307923504a628641219297264a00cc0fd85f527352866006800126fe4ac40d480650c1e031437287bf0e861b7c3f287030d3e0bfc1b283610c0a3a4c646817f03b91b76006800126fe4ac40d480651d0e3ddc30780c50dba48d2307c6070c1e329a164c0df01ba189416482c7143228cc7bb4a19858e0b2450c82c70592037c06e8625001a00049bf8a332731323e0ea800101be037491886250d6a0e3c9bf800d0d3e49049298ca9191e3044651825f1e5e39fc78d86a7030605fc1af8f2b039e4d4c7295253a6fe0dfc16292a11e354906000937f01be037491886250d6a18640ea838f001a06a4032924125621cd46548c11194618549cc8f76a4830dfc7bb924108ee11ec981524186fe0034743800126fe4ac40d480652466031436ec2530dc63b5c36e87d5243a396c37982ff26dd48c650986349f034b747c984731f3939ee7ba81cf1cb5378636f80c4954b0dfc19f8aa48dbb1b7476b4a13886e)) (q (ReplayFast.packedGroup 6 0x41c9e74e1fa6fe3c7c9dd8e34994f329c15082a31ed64eec7bb4ca7a6fe3c6c78f93bb194d384e367814b039e07440bd800d00024dfc95881a901be0374032869f018a1b843f386fd0e4a1c9c8f093bb1052384c0c28011020e09a49598e729c27052c36788290dc61f5437986df0fca1c0c0e8855103521a7c0c1833f1d623aba414c6e30faa1bcc36f87e50e060744000937f1e36387c75247279cc63c7c7b5810726e91b3e0a581cf1c26284c36784f389e63b0a367c00126fe05ec71a80c302fa05fc004800d256206a406f80d700ca06540cb8fa908ee4c147328e371c023e1499d88291dc209d401e81f704c61c9c3ea86b70d9e1bcc00b807d24820e4c20a84cd081538d635c84771e5d384e0a581d100024dfc5098e131c57329c9144e138296073c509817f02f60024006800126fe4ac40d480cb01a2019434f80c50dc21f9c37e87250ebe1c8c70791e103323b0c7a28eb7002a17d4220826708aa027413a80b31bc9383e75a8195032e38d46ff933b1052384c76f4723801a00049bf92b10352019406286e30faa1bcc0bd80dd01ae3c7c729936f05fe4cd20a5c17b001a00049bf92b1035201941258ca30296074c7078fa90546031436f86e30fca1f5438186f30e4638ac7388e5f1d8138ae391800126fe05ec125800d0296383c7d482a319464ac40d4869f0a5e38ac8f08eb724b63992715c17b001a00049bf92b103523ad492d8e628e470034000937f256205ec65181a900ca092c0a58e0f1f520a8c06286e10fce1c9434f817f1c561c8c7c84e2b82fe0034000937f256200240bd8ca303520194125814b1c1e3ea415180c50dc61f5437987510dc21f9c392869f0a5e38ac8f08eb71cca06540cb8e371c024cec41482751db538ae0be817f03521a8473192410aa6156c2c58c509c1f0024000800d03a64a540bd80df01ba4eec7a9414b800205ec651937f0496003495881a900ca1a7c0e68437067e0a84062814b0dc21f9c37e872514260614008826304d209d47078f911f5a47849dc4e0f801a00049bf92b10352019406286e50f7e1d0c0bd800901960374297860f0d4e3a5c1b14ca381be037434f893327063e449e18a3292674eec7c4414b80024dfc0bd824b039a10dc150833f001a4ac40d480650d3e031437086e50fce1efc39287431426052c7c88fad0e473b048f08195032e3e6c7208e090bea20a413a8266829710dc150833f0d3e14bc30786a706c6052c75a91e11265052e350819503b631442c48157029638aa307c69f244d10de34f8f6b1eea47842978f6c84971ae42978f2a82f70034000937f256206a40328a13194605ec74d8e7f1d160a8c062417b8e46284c000937f0d3e488c0bd860f188a10dc0e88f1b1eee092c440c5f51ed910de911860f1d02328c509800d00024dfc95881a900ca383c06284371c86041c734460fa44605ec740872303520194307888103a23d149a58e5a91033a046518a13001a00049bf92b1035201947d48881018a0a8c78e8dfd820e394a440c60f24462202307d2231d02328c509817d0c1e074478e8dfca4473a043918a1307d200049bf869f0c9a195c0ea81c3038a286478d8f770496396c27a84d51eda17d42978d3282f705ec74087231946284c006800126fe4ac40d48065244610dc062922b1c1f0fa434f864d0cae13d47078fa8886f3a043918009001a00049bf92b103521b843f386fd030e041c21b8e5aa44705ec74087231946284c006800126fe4ac40d480650306488c0628f1d24570744914cf1b05463dda78ec00126fe06a406f80d100ca1a7c7d482a31ca63cac26a852f24823c8437a84530f7e0e4c1d0875307e2106478e52238e4606a434f86df0dc61f943ea87030de622042a881d11e8a3ac673d93c92481220637187d50de61b7c3f287031d020024000800d035201940e992951d5a220472fc1dd251e4dba440ce811946000406f80dd01ae034434f8e710a5e399422988810742397a740c7231946284c006800126fe4ac40d480650252073473d8f1b1eee0a8c06286e10fce1d7c12592c71ed9092e006800126fe4ac465181a900ca1c8c5098f771e360a8c06280df01ba035c068869f08a622041d08f6882f71c8c50983e9001a00049bf92b100ca1a7c326865702fe05ec72181d50382070c0e28a191cb613d478d8f7709aa0a8c69985f50495390e30781d11426183c7d481cd07d200049bf869f0c9a195c27a8dfd1c1f0a8c7298f2b09aa34cc30b8d389bfb183c0e6800900024a54651800d26fe4ac40d48065018a1b8c3ea86f31cb2490426a8f608c1f1c8c6518a1300120034000937f256206a40328f1b1eee3abc1518195032e03147178dfb0dc24cec41487e71dae09d435987250c1d1c8e6518a1300120034000937f256206a406b806506aa329c06286e10dca1f9c3df86fd0e4a1e347459223038207146fe87231c86061494b8011020a041c1318e0f04ea49dc92b8e4d04f63772721c00126fe0cfc7924dfda5621a7c6fe8c4b0316041c9554dfda7320cfc7298f2b0d4e13542b04723801a00049bf92b1194606a40328a13194e03147459223038a070437287bf0e861b8c3ea87510dc21f9c39286fd0012035c0bf92971bfa390c7588e810e4609d41318edb03ee3932391c0df01960344350869f0e453a0632b864d07d213d47408e0b067a) (q (ReplayFast.packedGroup 6 0x4e0c0db808b00ca031436f87e50daa306c702938f0c6a2a946fe89d11c4f3c2470fc5b71f1137f6302860b25be2fae0bf89ce91034b0c5f580e1052a22041558dfd1c1f03bc7a04dfd800e193434f818323c219542e9809708a60e849c181b70116019406286df0fca1b2c65386a7154b18d4552817f18c2316c3018c62994f01947888f931e923e0c128803f083201fa440c00711023cba5f5cca325862faa651c0ef01ce3c947a0938f1c092fae00383551142193434f818323c219542e98097270606dc0458065018a1b7c3f286d51f521a9c440826f04e609d4019845108aa2fac0bf8c6118b6180c6318635271e381460dc03901452fae22a827500ca031436f87e50daa193432a85d3014a38149c78635154b276c4ec860313a5220635380070c9a1a7c0c191e10caa174c1258eef0b6e0cec62d47239f3a195432687229053094435847238ba64bdc62d435d80ca025499c82731e0a009401981f303fa0a9c77080c5049e00f436f87170fca16d476392f6800f001c7d242c984a20b5c8ee92388013019423c92db00ca1d4438a83f308323bfc79b81f904a208e2003c00905760ac414a80e101a614bc0db808b00ca1a7c7cb91e108a60e847848f411f123dec12880ef08f200fc20c80070189089620c82c88297094438b400986ba052c00086a10d3e002441486250c52060c04b91e1089e114c019802700420e84071846f01ea02a407b858b0baa177411287231102284e20c8f7a9103308c2aa8c1a905314bc2418f9686bb0d5400086a10d3e002412e82a10306025c8f08483089e114c31286290066009c01083a10c56038c23780e506b9209e700828f0e4f09e4552435d81ea02a407b85c70baa08947c481b70116019423c8ee51e123aec7a0824f06b9060e2978f9682973e940a586e90306025c34f8483089e1a8422983a108de0084013803302f6052c00086250c52038c05480f70baa08947928ee51ee20cf47a04723886e3b7c79d833d84ee477a0c1c14b0a5e0cf40c1817f00021b3c7b682bd06ee0dcc17f837926a63adc92e8f54867b3e940a5833d0dd30af47b8433d8a5e0cf404b869f0906113c3508453074211bc037800101c603dc7b88ddb24310cf67b682bd1bb63d520bdc095056e09cc019869f0906114a0a5c33f0011003615b8f24801314bc34f8f97012e120c22980331e4a0adc13940078dc64c4403f4001801a3a4c00080df01ba1a7c00381c3038a0024982814b12664a4c0bd8f751f363eb419f8bb082f74a4c0a58009260a001c0e1869f02f63114625833d0d4e220219ec0dd01be000400489331f5105ee00381c31c1e4a4a0a5c009260a3e5c003852f038a3e92004ca130cae001c0e2864d03820fa427a81c300024dfc7928e691ee20cfc7d4833d1f49001e9de8001001a037c06e869f02f6001c74691e12776209a003c17b001a00049bf92b10352037c06e80650296001c0e081c3038a329c65180c50dc21f9c37e87250ebe110c9dd8009030e1ba46fe40098d3e110c8f0882900121c9c39140099ce600247bb48299ca61c9e08383470315110e7318f1f1ed60026083833f0315001e0a5817b001a00049bf92b10352037c06e80650d3e001c0e881cf194e284c004872723c2110c37486fd0fce1b840628e4325fe0cfc6258c451c82185476146e9830e0624083833f1cb5110e06e80df000205ec0e88ca7001a4dfc95881a900ca38d441480c48013284c00381d1029605ec34f844300121ba48f092ff067e312c62286151f511ba69828f808013110c50980dd01be00040bd800703a2329c0e7814b001200349bf92b10352032c032869f018a1b843f386fd0e4a1d7c5f586e923c21c8c083818b1c1f0cfc7b847239cb6399400a8e268dd33dac19f8e0e8887284c06e80df000205ec00381d1194e073c9bf8e350e45001e000937f000e284c06e80df02f6329c7d482a300124a5478c400794260004004817b1946052c006937f256206a403280c508864a540e68fa9001a00049bf92b10352019406286e10fce1d7c0a5869f0dd2387c8f080070026041c7138e64800f387c374869f23c20034000937f256206a403280c50dc61f5437986e10fce1d7c36f87e50d96052c72c9241099a001c7138f54800f037c06b80650726001c205841500f9387e0bd8f528dd300049bf8f1888871b943df878d0dc21f9c3af87250dfa4ac40d4869f03a6110c0c4818700263c9419f8f6b1eee47847138f6c888706a406580d10d3e1ba45f58e1f1ed63abc8f08195032e3db47178dfb0bea01542218455015d387e34f833f1c1e312c62291e11c271a9c9dc4beb9d863ddc916833f04ea062c00882628dd31a7c78d8ea51c463cac79786a70abe076c90f8c9289e71ba4062414b82f60034000937f256206a406f80dd01ae0344032869f029607040e181c5086e329c1258ca3067e031437086e50fce1efc37e87250e86284c27991e10c1e1b3c5f5810703092fae19f8beb1f361a9c1a6836297d70cfc2fa835304cd1b3e738852f1cc9183e7d6852f0c1d13ce9bf824b067e1a7c7c98f910a5e1a9c7c2836708a60bfc5f5414b82f600040d480df01ba1a7c0a581d1039e1b3c6538e131c3e1c9c8f093bb25fe0cfc7218e4109e5390e73984771cc93906032934a8e4f073c0e8817b001a00049bf92b10352019475a8e630e4e) (ReplayFast.packedGroup 6 0x1bf439286f3001a21b400a8f852596121410c8e6490db003400282a1011606d403280c50dc61f5437980070b7228a470b886c94531a7c00085b90aee13340328c8d0e1921b634f8007000216e42bb84cd000a0a8404581b500ca031437187d50de615441bd87b38c2e1d069798e688e1b3e4c9658e728c2f06d404587408b7312142448f9284d30d4c131400d801a0014150808b036a019406286e10fce1c9437e8f97002b0cfc15081b501162ff2006c007001a00547ce817d8912385a00ac61705763ea2006c17d000a0a8404581b500ca031437187d50e2a1b843f38725067e001c2a8800d1e0a3cf40fc825104d24b442ca85f90b721ecc3f487ef0d5228a2006c0050542022c0da8065018a1b8c3ea87510dc21f9c39286fd0dbe1f94396825d06aa001c000869f002a002400685770ae60afc26683f107f2106c2da86210c563c247a08fa104a216149698eba8c2f0014150808b036a019406286e30faa1d4437087e70e4a1bf40038015001905f6003817d18463e720bec0050542022c0da8065018a1b8c3ea87510dc21f9c39286fd000e005400682b11f51003600080650d3e00242bb84cd10da0fe2004c4891f5100160da8007011600140048f2502f6327c98240098d3e00042408577099a025c22983a1072600cc8f0835500ca3c9499c817b04e6228415580c50dbe1b8c3f287d50d961d446538f8900ca0fc41fc84190b6e3bfa002c00d000a11dc7cb4005a586003415481b5000e3c940048005000e06d4154808b00ca031437187d50de605f41bdc00100ca1a7c78192cb090a394410ccc8f0aed05f604a82a900ca031437187d50de61b7c3f2872d06aa000434f817d01b203842bb84cd1f124b2c26f821904a2185c138827506f60b4230bc6e30faa1c5436f87e50d96019401981f303fa08e411b85b50606483472684150c2d086603293ab026239520bec09500021a8434f826f04e609d401281f303fa0a4c0be84850aee15cc07184df01ea163a0bec6df0fca1cb438682a91e763b7c128803d029708641a482d0800b0aa404581b500ca031437187d50e2a1b7c3f286cb07d2052c78292f71e7a094411c800500f5052e0458f090732025403280c50dc61f543a880010d3e16dc1fc84cd0aee03841398f4103e6052a004c09501160194062800700020aac9bd818304de09cc13a802503e600246f4817d1f0937a6350869f090a15dc2b980e309be03f42c7417d8dc21f9c35986df0fca1b5404580651dbe37fc01e817c8013022c03280c50dc21f9c35986df0fca1b546f4803d1cbe3c146f683990011397e03285b7049e1c5a6f4c6e10fce1acc36f87e50daa022c0328ee11bd20e6401c80098012027a006c007001a3ea2720c6df0fca1b2c797809526723c446fc93a8801b12240068e1785762b9a006c001091206d46118c3f001a38d49658e0f1dde3c5472982510606385a71acf891c5f11cc7cb4c3f85360a94779400d8002308c24481b50116019406286e30faa1d4438a800d1c5e3c7c61f82b7279538be34f84890aee13340da808b2596383c77787411ca5383e15b8ca38b8a18a261fc0651e063c7c79d8095056e09cc12881f30471003634f8001091215dc26680651f2e0e641fc85b5001a18a2611c48927191d060838303261110d67878fad0caa19347c882e98ba608962db8c5483070aac9c74007800e3e920becc1b013e10d4004c17d002d001e112800703060024174874110531ad47b84741800e08940c1800905d20fde7b88367a52a3d62174c1b701160cfc17482ad1c1e0ba415682a1270601940628fa90dca1a9c3df8743187d0ba6150825d0d3e47849c1882901da03bc7d486a71e823e2475d8c2307ee1d443ea87410f7a0d9c1b182ff06f20ba2611c0e7012e01c470280ed1d761a7c8f080750b6a0914514803300f211446118463086205a47ac43f781ca4e0c0328c5b145201e461183f70bba154c17681ef18a120a6150825d2706019406286e50f7e1d0c4148fa90d4e30fe1b186351e82318c1658a2890534e0c03280c50dce1e3c3e086e50f7e1d0c0388fa90d4e0d9c1b182ff06f220a4174c0710c3e18ac17680f70fd60a4417448298b6a092230bc03d00fd10de06782ec801308940c180070c2e30fc00480ef1ee20abc7a04009800e060c1128617187e3ea404b869f01c2114c1d08393052a47849c181b70116019406286e30faa1d4421b82af105200242db930a886f001c7d48065086e3bec7658f68987f1a7c32691e10caa174c19f93051f521a9c5e08c5a910308cc78446178c2e2204552c0ed01de3dc47a089d1a4ea3aea414cfa91ed63c0c4148f3a9103001c9c1808b036e089430b8fa90546019406286e30faa1c5434f818323c23e24151800100ca3c247b881f90b6e0ddc17f823e8c2f001c326869f0306478432a85d3044a0cfc7d486a71c4e316a112c69f030647840039383036e022c000864d0cae22047d4822526fe092c78d82b906ee0dcc35a8ca305fe0c7c1bc92751ca613d4752810709aa4d4c984817f1876185c61f4225800e22047d48183012e4e0c0db808b0d3e3c944e880e1052a0ad41558453086e3bec79983a10b6e03bc12882251ed1274679280071f52060c0008ca313a2228414e82a706e63bcc1c08ef693a31a7c04b82730066114422a826f04ea19348f086550ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x478419f8bb11f3523266b988299aba156469942698d3e312c62085591865062619f82a1018a1b843f386fd0e4a06240c5801104d11ece0da81b71ee9001e00382af0002315a39bc001055e0dcc1c092751d591ae695c80c486f706dc0d58ec086bb0a7c91c4007800e3dc211ecfa91df61a7c32a864d07d216dc2e988c91196359c6218d6d01c618141558d691e360b6c12f8ad6800f0014000869f0cb219340038471047a4e3464f8f8923c24b2c1978e431f523c241818bef0c2a2fa211ec4710d3e08f49c18fad08f611dc5198736847b11c49c64007836a022c0328007047a4e3445080c50dc61f543a886f31f5229d41bd8007047a06d4045806500024e3445080c50dc61f543a88fa914ea1a7c2bb84cd0aa21eca11ec0050d3e195432680d501c212142448481001228947848f970ba616dc6b38c431ada17d41ac86051e4a322c6b482e104dd001e78481b501160194003938d11420314002869f047a47847d4835d067e31147098c4a86bb1a7c8f083e9036a022c7d288290d720aac1ae482980e60014000869f0d4e234441480e305563c92414c0fd14263aec374c197195108f6450800500021a7c32a864d0ba61cdc11e85b71192359c6218d6d067e1a9c3028f2b0dd235a211ec6e10fce1c9437e81b5000a022c11e4007836a001404580650d3e001c45080c50dbe1f943658fa51e123ea43538c4b067e3c949bd8df91dc908f6720833f03f209a40c4400781c206d4002808b0002019424184871f2e3e947848f8907320a9406286e10dc61f9c3ea86fd0ea208f496683f307f239a420d84cd000e3e823afc74f0fce1d7a3abc0950556038a227c097089d1cde34f86550c9a3e447c985d30d4e35b46258d73119e180c19f8d751e3e1ba615586b1812a09bc229c2e301c5001e0a88006872737ec0c18f1a847b16d49cf400781b6196432680070286055c1934007836a038406a808b005e040408482730316061c19f8e22800b00145528a6f047a001c37482b915ce1ad2003c3930d3e001c0008a6f0ae615dc0028ca70d423e241fbc4df0b1d08f61c980070aa208f41fb84530116000434f8f091e823e243a0825123c206cc7cb84770d624c74792445387ee1a7c003800114de114a1fbc23d0c020e4c002869f1ed60fdc8f092fe847b0e4c5378fa9271a1ba47848f41053208f2374c0051ee10fde45083f688a715cc2bb86a10cb21934157927506e60ddc2c7838109c60caa1fbc393000e1a7c0008a6f0aee1334002808b00ca3dac9658e5b020e06cc1fac0c5257604b211ec00100ca0af41b983770c4a18a41bc82ff0c5616d42e28ecf1e06094411e439394de00141fb83931c2e20a21c9c3f714de001c045806507263ea423d8a7505d21d443ea86e3018a060432683e90caa174c78486350b6e30721c9c3f70d3e29bc4e8875708e60e4c20c8f97012e114c1d08f7a872729bc1fb80070d3e00042bb84cd000a1ba44e8800100ca1894314862b0b6a3dc47848f4107260dcc12883f506f21cda4e8cf0905323d023abc3f7000e1a7c0008a6f0aee133400280651ee20af41b986250c520de431585b507263c247a083f904a21cde3ab82d70e8e1cda1fbc00507ee27426f4c179035627b47578a7b863e0dda4e8ca6f000a001c0458065271a3ea423d8a7b14ea1d443ea86e3018a06ac65389d11d5d329e93a8f7094eb29d41c9c39307323e5c647c69f1783025c2294a7b854e3c2253ac47b0d3e00042bb84cd00ca2f041fc4a738c5631843058c1c94df001c5378a2494e329c453a861114f529be002800709123ea424286550c9a3dc46478f410c6a1ad478485d30b6e09445378a710c0a29ca647c00101c200147b88c5786e60e047ac4c1da5be315a174c29d054e3bca002c0070002001407280ef01ce3d04509833f1c0a02441748a25183e4c1460e4c8d860630b62fa8bb6983b28941aa85510cb219347cb92f30e823c241978303271a2edc2fa8fa8944b12147c442e9800e001407680e71c0a02440778f4114260cfc072800100ea1a7c32a864d07d20ba42b98c1f271a28947d485d3089e3aec78484630b0a16dc64684311839307e03882ad01c50ba6003848105d128969c6800d9f2e3ea42fa800c942738140c18f2485d3001407380ef01da02ec00380650d42191434f865700123e5c7a08ebb1c0a0e640c18f25067e17d463080150fce1d3c17483f307e2307c30584cd18ba15b42f3858518be3e8426984fd1cd230b40a284c485d301e451240158dfa1c9400a400d87d2195432682e91e11001600693051426001c0068481000a11ec7d48e1717fb025c34f848108a60e841c9938d17f9323620d84191efd2ff604580651e123d047bd81f904a200fc20c807f0d961f943578017020a041c71d8e6902923d62509c69f000e000400684810aee133404b845307420e4c00282a1036a022c03280c50dc61f543a88a13260928a604b869f08a60e84013844f055a038c07b91c69427019450983f0801b00347cb421985764eea006c007000a00347178471067e11dc21d8a291f520aec10c4a298d3e0004238857306aa19643268a29271a3e043868f1125960c0c1978bb694530d5400086590c9a3e24965832f178a303c0f7838e90db0dfc60742198c5217147c4400d800a0a840da800701160004032869f018a1b8437187e70faa) (ReplayFast.packedGroup 6 0x432b84351b7e3db47d485f5018214bc7ba8f4d02d605942789346886b193439186550ba63c947498659047a0cbc19f84351e0a39947ce92f706062ed221acf250e463a4c32c864d047a0cbc21a88870d3e193432b855c844b0c0c7318e7305d20892443c33f0d3e221c6228baf0bea223c7884887867e21ec44388cf9e12223e1818e68910f033c06d86a1176e10e45d4846b08d201348df487b800236c46d18c8d1bb1092e34f8f2b049621de3538bee859319543268f1f0ba60b24438c33b17691c8e74982b1047a1c8c4388487194521c632c864d065e308c3a08f710cae193461184f5271a0cfc43888770d9e21ec7828f851f360c0c26a8bac90ef184c0f7887690f7195c32684f50d9e14bc7878f9106062eb426981671f5521c632b864d09ea1a842c5887710e23e5a43bc69f175e09a478783031ce121c629788ce8e831964326832f00021a7c6d88da31b7e15c45d8472385621964326832f00021a8434f8db31e363c847778e5300da03ec1818723090e038c048887b10ee11ac21c88708e47394c34f864d0cae308c78f84f51e5613542978bdc847b3c944438e9314be08f47b88e931f523e5c19f83e902521a7c2fa8c450a5e1d0211eca33029a193432a85d3146603ec3918f6d1df63dac7d4823d0b6e17d453247238c9a19542e9806f0d3e0cfc56b8f051f0a3e7439185b70d4e30744478f9b05ca15dc606835b027e2ed256bc6a10d3e10d42b9857709c6163a21ac33f1f5217d463086a7086929ce5398c5c94bf3c944438a3314be054c7aa4a5f8c9a221c32a8f2511a24b2c2e9855114be3bec7b58fa90b6e17d453ac0c114cb2fac62a4a5f82520cfc006874091a3122c1f48f971f4a14bc4684a3380021a7c32a864d1b6236fc6e48dd9067e17d462285712596174c1128dc6910f221c0a68a12910f221c9c64a2582aa13aa509c0011b99001600282a1053e3bea002c0051e35221e79288871425287e2978f609427033c1589390910f1a84244858b090e00041c693450002221c0a98dd4910f000444380010c9a195c19f815702a613ac2b88268910f054c6df4737a6c24e9c1c0832a8e2f11dc7d442e985d239ca388cf3d1e2a17d47a446fd860604ca2aec5770aba15ca373c5c7048918669e686191e29157628b84f086cf17d479242e98bea394a164cf2f0b6e3bba002c2a51ddd0006002800124ce3a4a0c4c74d0d95001e0dc81bd1ce248dc74c4005800e03bc7a08005000e03b439b40c19df63ea434f86550c9a174c7b585b71acd00160008005000e03bc07380c10d3e19543268f411ee23ea4509833f13a231146258fa50bea18447cb8c4323c2120451285d28183001c07380ef01ca0014000869f1e823dc47028a1305620cfc048888701c6122424388cf143e001c0768ebb000a1a8434f80791832498c13485250b0d001e0038366802301941644007800e0044174818908e20304002808b0d3e3d0470b8f0904a2157450f825f14c106260c48f4085d30ba41b346dd86fe301a174c2e9002211c400280010d3e19643268f711c2e0cfc78486dd1f1247847cb84750e824bcc181832f175d1b7600884711c2e11cc23c8f9717fa3e92309c60d0c250ba617483668d6b0dfc309436780221a7c7d4847b08ee3e248f08f9685d30044792817b88e205ec7078e348023001c0028c3300220d9c7d486b505d21b74573806500ea1a7c32a864d143e2994530861104be17d43028a5f25ce47842e946dd802230cc0c4cf25056a06221b3c0111866000415e83770dfa0a5c37382ff01163c2418f8e171cd20d9c467810703661b72373cc330dfa0a5c0008011057a0ddc17f837306f2022c032825124721c64388878f0fca1b9c39680c505ae06dc31588cf0c491bf600882bd18660626000837705fe0dcc1bc80651e4a025499c923f04e63c2413a81f304a20a6494240119ee206240088007000a0cfc34f8c4b188a18d45198fa883134b0c0c4401195ae022c0328c33000e06249bf8619018a1b843f387250dfa4b0c7b8800501161a7c19f888903160044082826304ea09e413b8e3b1c0a3b9470b805b019e02b20c4cad71866022c03281891142031436f86e10fca1f9c36586fd14ea1c5c7b880050d3e0cfc622930518ae4c3c7884c5795ae022c002833f0316000c032825100f51c5e7b88f0915ae022c0328189114230cc003800504a21a7c79286351f521ae42da92f114511ae604a80c50dbe1f9439686b90e2e0bfc0f9860d04e209d41684a758312001c002864d0caa0fa42e9869f1e1218d47d485b714ea35a256bc1b51ee1062656b8c33000a1a7c78481891ee12b5e6198f091e4a3dc41528095056e09cc13781b503e609d456b4c33800e3d025d8c33f06062eba0c4c25103112b9e128930a95af022c03280c50dc61f5438a800504a248d411b82ff0c192a963e787aa94eb4ba46b34a6f8d4e16dc6b64a338c0a311a514c69f1aea35bc3088d6885d30ba47d449338b6a4c5a0c4c33f143d001e0008007055a06242388a2912664e0c7d48477144928a6238847308f2289634f8fa51f2e28a42b94189800e0ab40008189036a329c6f448d1944a0d9c79288d11ee2232c4e8c69f067e1a9c62548d19f520d9e2438f888313001c1b38188919f12247d24189800e4dfc002806501163dc40c48f2491971a7c7c88f2b1f5a)) (q (ReplayFast.packedGroup 6 0x22c0da8c3f047a1b8c3ea8715071e196432682c9065e184c297843d1dd6093411b42c9811606d461f823d0dc61f5438a86df0fca1cb416485b50c4618ac3a0852f02a61c8a3a0cec11dd603c412692d2859308e412681531da506060008db11b52328498a806906fe48d2003c1b5000a1964326800701ba037c31485b503023c147908741038207141978e6505923e6a3a0c0011b92037c06e86250c52032c06b838f1d6e232c4134181800e037c06e86250c52032c06b8181038207143a7887b11961d0243dc0cb01ae00044658db28e9f001443d874f0e81060600380df01ba189431480cb01ae001432c864d071e233c0e7832f03023c9419f88cb000236c46db8da91b460dfc1818ba683031964326800701ae032c06f80dd0c52189446781cf0301233e002838f0dba1c9c465c04d0e3317740434007800a00040038dc90e32224e0b28f548e333c8419f8f3d0d421a7c1c78eb706fe1c64447c69f180e30543508f9b0ab6155460293291811209e79088271e79221e0b2838a8e5300046db87291e8d21ee795852f0e4600049804877851a02c20f0c1e112d22594384843b112521c637280c490d719643268f4710d314bc39188690c251ad635a872310d3054c1974727851e21a419f886b10e214bc76087271c1121c634f8c0715520dfc13c8de490d71a7c7548df51e8e065c297895090d31a7c78a8df11d4a3cac0cb837f0a5e259236ec0010d3e36cc6db8da90ae20cfc36e40079426001c43481651ded21a60038eef067e001477986a10d3e0e3c751837f180e14bc38c8f0e800f284c00381651eb11ece3948fa48e9f1a7c1478f25067e1d3c7a08fa504f214bc554474f9c121ca629781650e47196432683270716184a003c005142630fc350869f000e098c38cc4890c1f15cc2bb83938a2e163a131c0f300d206d40458f25067e07e411e86e10fce1c94131827525c508f67a08ebb1f4a03c49d74007800a0e3c350869f0cb2193423580070912074e2b985770b1e138c0c0c32f0301001e14786a10d3e162c792833f1f4a14bc4a88c251882301c554809d03b63792002ce931ee23e5c1c988a1000e001406e80d10cb2193438c832f03a6071411e937b030609cc358808b00021a7c6d88da31bb236a46d68d9b00d20c0c23b8043032e03a44a192e5087224f211ec0050cb2193438c832f072608f4003455d8bea4e82125c069274908f611e80cb01ae0604026843483a719643268719065e0e4c00383e9000a037406881d3049609cc35880010d3e36c46d18dd90ae2375418188768497092c19f855d0c1d092e7978eef1ca60c0c125460f8d3e2edc5d785f50c1d1ba63748d9a8e3300140e78393000e03740688a130d9e1ac413946cf9e4a3e942dcc52f13a23ea21c9d2f900090b261818107054a01a434f833f03f22ebc5de823f0ab616e438c42258a4a163a0c0c6a108d63c9419f88cf01831a7c5db8baf08722ea2003c08b000a06a406f92d5271a3e0445080071eda3bec7d48f6b26420e642db80c11cb6041c0c085f51e360e4c9bd8ed70086005c35987e70dc21d3c06292cd01d228620c0c64d1df6037c9c68fa91ed616dc32a85d314e9030677d80df271a3ea47b585b70c9a19542e9869f0252070473d8eaf0a5e03042fa8393032e26d2003cf97000a037c9c6864d0caa174c32c8007065e06040c18fa905923c241818225067e394a164c2c907ef0cfc616423d800236cc19f887a8303193432a85d31f523c24350846b111e387c1fb4007800a037c9c686590c9a07040e7818102a60c9c1c686130a5e3e92002c001000a02541558273047a36943588005047a001c74d8e7d1d1e3a1c0c186a10cb2195432685d31d1a16dc367832f1c8a0c0c23583f68d9f08f40008da502a63a1211ecf71000a02541558273047a284c358c0fb004a007c21ac427010d08f600380050cb2195432685d3047a0cbc21a8f051cca3e7497b830310e110d6350818308d6193432a85d31f52233c71383f78d3e2f9c5fd843917a108f650981531eb1060632686550ba6000434f8db11bb2371c2b88a6f1ba9001e74980050302121c0038f70830302541558273004a1ac43124007800a025415582731846284c0038f970cae308c32684f50cb20cbc9c680cf012a0aac1398025003e39a47d2852f010e06041818f0883031a7c5f78bdd09aa13442ac8f8d0a4a2f92003c02f004a1964326865702a60c9c5128142800b19543268005000e3a4c0da81b30f663db477d8f1b1f52396c96585f50ba63dac06085b703023152003c23d1d0e308c003423d98461eca002d2b1047a1c8c7498f25086a00147b8409b87ee15da002c6590c9a0cbc002869f067e026c7828e651f3a01a40fc810706062ef45db86a70c223e6c11f84850aee1c6426685b98f1e1bdc099409b867e0fa432c864d065e001434f887b01f6026c2dc86cf188a0ba42fa83031e211b3e1f4833f10f603ec04d869f087a15cc2bb84cd09be1b3c7888e51002a019c08387e70de204b2367c33f0d420c0c1748e59178a303c1c3858e8b731214468455d887a232c30989d1070e3d9221ec52f0d9e0c0c787409b867e1a7c434886b175e2edc21d852f05d217d421e81071e223eb42dc81f90aee133430b81330dea1efc35d8729002e098c01b809b04ea02b470544359e4a1c8c749864d047a) (q (ReplayFast.packedGroup 6 0x303c447817d1f3a18143088c110e3230320f0c1fb044d02ee0028015071e02ec9bf81e91e4a0cfc13381e100e20cec043842704d10cee350869f0196033c3074269a6fe0e3c79281e100e21a8434f864d0cae021c134858f0ada13c40a9813f03a63d92134c69f0a4a14642b641e19e4a16e419f8f471d820dfc0f042678d421a7c027804d00a61af4236895112b210e44a541e9800a0aec00a838f01764dfc03886a11c2e035406784890e4e01342e38087048a10b40fd846910ed02ee9bf80011b6e1b740be81e8802b3dc47cb855d04d200145098267258602ec07d937f1c560ab403886a10d3e193432b833b0c563ea42fa80150fce1cfc3dd86150c36074c2da8245003e021c217858f0ada04fc35884f084cf00149bf92b104d2157450980fb036a38ac03892c3067e0cec1338617090a10d421385cb0042103230bcf81018a01ac44885f51f25099e19f80fb055a01c437086e50fce1efc39287430c2a0b9c13a826726da07cc0fb82450e3201442fa8eec8c2b0cfc07d81b5055a01c41bc82e12666487417f8719003e4a6219dc0fb055a4dfc03886a10d3e193432b82ed05d60e3419d8291009a021c198815302d609242c7856d0c1b1014278455d84d20014156848927150fde75d80e91c0909a67b88f97000a09a49bf86ce84d300141568a1301f64e4410c838d0d42162c9bf864d0cae3e94792833f0a5e09a40b584ea8433121c10c433b80e20cc43f542c9812a46da002c0051d2509be00081651b7d00160028f7084c70adc314423d80da014404340059eb2002400240c181820d645ea41d3867e15720bdc38b0013059450940078c0635b2002c007000a30fc0da808b0cb219341c7800901a203740bd8f051e7a3e7475b806906fe03c40e98f9b039e0cbc732932506062e9c5e4833f0c2a181479093070e6905ee00480dd01a200141c780070cb219340bd81cf065e08f41378181050e0b247518ea91c923a7c181824d142e098a164c2750cb219341978613187e06d404582c906fe03c4992843b07ee183472880670e6a181419d8c148c1b4c940348735246a18141268bc9060639321fbcf111dda01a4126923485931964326832f1de64eac1be8262847b1964326832f071e30fc11e82c91d463a947618e4906060fda164c613036a022c1bf80f1264a10ec1748067018a1b943df8743059217d4777830304c50b260da8f111e5e0c0c999423d8e224e049d0417b800a0e3c000817b10d636da0f0c69f180e303c297800d8bea3eb2004c005071e001c61f81b501161a7c0048f051e7a3e7475b806906fe03c400681d31f360b2411e857303c21c243df86e52536031211ec47104790b2679e8eb701e2022c34f8e010302065c070896d12d215cc30a8579160d074e75b8f9d036a022c34f93830d4e03146498c150dbe05fc3f2870303b9003679e8eb706fe3e741c78f21067e303c60a86050c6a3042004c005071e001c0068f4102f6074c0048eba84c70cec5d34009987e3c24078837f036a022c34f8069001211dc06286df0fca1c0c11e81e10ae508f6034809501c209bc13a8287246a0934772400980d203c41bf81b501161a7c00485730aee13340f087070e121f543df86f30dca0314239870d020e1bf20f0c57903c5074e2a88c3f036a022c34f818101c215cc2bb8579099a074c7518ec3248e379403480eb018a185c3718e490faa4b2c3a892cf1d69074e0da808b06fe03c40f08ded032e20540e941e1836a022c03481d3032e382c23b8617018a3774371924b0faa0e642db875107f1074e34f81e082f700141c7800703a608f4164826302f63c3a164c38f0cb219344348ec084c703cc026838f04c60e3c0bd837f059210f603684348593195432685d31f2216dc19d8c0c84c719643268fad0a5e1ad211ec0010d3e37646d485711baa0dfc3538c9283a70e3c0e9823d03a63b0c760852f19521c8c0af86bc847b0dfc0bd8e09032e0cec4a341d3800237646d486e91ba9060604a927b04dd05ee32c864d10d10036002838f000e0afc0bd818103d201b40e9809101e6038c2428f25067e00320e9c005000e0e3c0bd86a1047a060434f86590c9a074c19f8485001b00347c4423d851e3a946f8837f032e23f41a2894683d300046ec8db31b5217d419f886c83030014003838f1e4a1c9c36e8c3f04c616e4787417b987e196432687111de63c549c08f491122318460786a706b600545e28f470fce0cbc38992cb26363cea003c0010302001c0bd88931b91001e0028007012a0adc137827303fa0a4c0c080f503e6009461f86590c9a037c0e086290c4a0cbc2da823d119607140e080011b6215c46ea93151b4601a43068239020e0c0c0f4417b800a001c04a82b704de09cc0fe8293030203d40128c3f036a022c0bd80e30912121c96a87290f660adc04a827303fa09bc13a80011b6215c495793150d7224cc9194181800e0adc04a827303fa09bc13a8005187e06d404581811e0a3cf47708eb700d209341bf80f102f648d20c0c005000e025415b827303fa07cc012801f0302032c06f86290c4a08f438c80011b6236a4650931500d20dfc977423d804a007c00087191b6d060604a82b704de09cc0fe829303e6009413a8c3f036a022c000817b047a122407180f3030236da11ecc3f036a022c7a0818101e6038c24392d51e12) (ReplayFast.packedGroup 6 0x1493a80bb055e193432c8009065607341b9869f018a003400a8ec0801b1a7c00680158a5e206c0a386bc801b0354795800d002a3822062c00524ea3aec002927506f602ec326865900120cac0e69261018a05f2003ca290c0a001a0bec0050c9a1964004832b039a0abc93080bb01f6038c93a808f0d3e3c642fa8fa9090e0fdc96a81470d7a2544130926e818b0abc07d927506f6023c2978f0f1e563824034829f032e03a493740bb80120cea00ac625032e0b84410880280130bfc0029275055e023c1c0939d06e627b40e88009002a03149bd8183247e09d405d80bc818b0bfc00a8005055e0e041b980cb01ae03449ce86a10cb2195432b8a13018a01349a4808702be083408a8035015e0ef423440c5800a0e0493a80bb82be1af49a140a5800236a4749869f1b36065c4db401580120014157838106e607440689275273a27b405d808f06aa00549bd8183247e4d6413a801f017a05f40af924f0d7a1bbc37987e50faa1b5437f80a51cee49fc50c40a584ea3a4c0478107030e48c421c80e9014902f60008da51b5215c46d68d9b020e010c0cb80e9013e061c36a87e50df5005600282af07020dcc93a8a1303a2037c00a85f5271a3ea200ac6a10d3e39fc7528f2b0a5e05ac0af85891e52388c2bd89b2801300149ce8e68800b00247aa8005255a00247a68005002a002419d80c502f219643269237065202f41c580930d3e07a40c88b9f00da48dc017810b048605c4066842f010d03160028b9f00da002491b86a104d2032c0439291018a05c20bec6a108d503162158468801300247b88015071e001491b80010d42193432b80c51b923cf475b8e6506fe05ac7cc926703963e6c2c484ef09a215ec63e40c5802a05f49bf8619071e0014062816b031e09a406e81cb05d206e40c942e988ea4f0a0c9c0930d3e06440338071005e040412182ff032604aa134d2670009064e37a87bf0dca064a0c7c08f002a4dfc30c838f000a48dc7248e5506fe09a40c784731c8608647314269a6fe01ac44f8e6304320ba2062c08f246e00046db8ca11b4636a403381b906fe4a446cf810324ce072c6ea8475018a1b7c37187e50faa1c0c37981e3025604b417f85530c2505f67b88f97000a005491b86590c9a0cbc1c7861302f202f421d817d02be05ac91b80bb187e023c0c781b903261b8c3ea86f324ce072c0dc92370176024c34f8191249e0404181812d1e1a13447874193811e03149528f40831f48dc7248e55035e03c41bf80c50dbe1f9438181e31cda15ec73881cb24cd05f63098179017a10ec0478c3f246e02ec04980010d3e36c46db8ca11b460c0c0dc80c50dc61f5437980c124b2367a060c1030255005606082ad00e2001491b809300021a7c32c864d002a06fc07e8193005e007494c824506520e1c17687191b9900567b88f59000a03040388015253200bc90881cb0c9a48dc32b8179017a063c0b584ef0d42162c0be8eb71cca3e647cd857b09a22f7c61a835f1a8905f69bf817d06cd063e060937f000237246d9817d0bea376200acf97011e03041568a1301f600145cf807106620bb4315818f04ea057c0b582ff26fe48dc350869f0c9a195c2c780151c561c5c38c8435048a13c473481f30ada019c0dc82690f1e1cac3e0836704ca3cbc79586a70c3900360068f2a86cf0d9c7d4443f80620f92060c005255a030219dc0011b7503060608f7083d307a4309426f9e3217d47b240c1800a024c34f80c105564a72060c005246e1964326832f14260054450826f071a030432a8659041a01b407d8b9f010e48dc04986550cae10d4217842d02e20ebc08580348183284c07d8179017a48dc3508051238211a40608f5484df284c0af80fb00da48dc0bc80bd0d420cec137804d010e10fc21684691f2e030630982e908723ea406085f506063bba21fc0fb00da013404380930d420cd421f82e1085a11a4058426f84de499a21fc04d01f601b404386450caa193421a842d0ba616cc2f4433b942601448e1815f01f6499c06e826f05120bac2f1822284df072c0d48179017a48dc049869f07ee0644080826f1e0a3adc7ce8e651c6e3e6c70083030d4e06844a2426f8176023c1748717018a1b8c3ea86f302560c0c77785f51e2109a637b924e83d310e472c80c106063bda060c0c1177d074e10a91b4802b005400240bb80ce01a47284015a5f2499a002ce93000a3d34002826f0029001605d8015000a19643268a1303d205940a6832904d2074c7b24269857601c432c864d0652171c12441e9802a284c0f4888684cf07ec15d80710dcd07a600a86590c9a0cec05d8a13029a05941948f6503d2074e0e98f5483d3005450981651eaa0014038801526fe02ec50986590c9a099c0f48291009a053407e816506524a640f982ad0492021c04881e5015e307c22a8471080609a20f4c0fd055a01c432c864d05d60b9c21f8387003e07a494c426782ca099a21fc38701fa0ab403886590c9a0534194871904910cee0be800484d3193432b801502ce13c40b282a1036a00149bf92b10d3e07bc2b692e304ea4db4395878f0e021d8450f8443073210fa133c0710cb219343f581e9829a0ca20bec2ad0b8e4e7a05dc005002a00049bf8db302ca3c6200acf71002a0e3c002937f00e2000405d8dc91e7a3adc790882706fe0cfc02680f3182a)))) (q (q (ReplayFast.packedGroup 6 0x22862a284970989227e3b787a10b4a18f42574893891e1dbc2574891892e10d2447c13f0d1213d2446c6890651221e1e78881892a110a43dc495098921de1ea84c690db1a2409f832890d71e542be48698d1204fc28a84ee90bb1f8434948298fb21a4a413c6650d4920862cd85990069206e24b84c888a70b6c229481585c20e3a401c85d068622323f6c6b90f111fae17086348fd31f6c3da47e7892214da3f2c2b525f91f7604880f501c51f5600e82208fa7151c26547d1954a16f2382c1dd0e0a027a3e6c059015d1f2e02d82268f83039c077903a8f7f010403380e90f6e03043ddd2a90da91ede0d0809e86c30a6c1bf83608f671994113404581d6115c02280a28f5f00fc20c83f3031201f23d6c04d015d1ea6292858c8f4b03ec3d1c0532381060e1bf81af03051e760dc830302551e6e0df818c84cb0a7c0fc82648f2301443c7c42f010d1e3601e807e8f17465c23c918c8b43168433047818a9a1df633386a48757093c1ae43a987560ea4330477b829e424a3bac2af01fa0e14173476b83ea37e411bd28d046d1da6211840c8ea307443a847658a2212541e4475d872a0fc23adc10902851d560ef80a10e0b1b5c382431b86420c6c3304751857a473a394d1830e5246323a7d31303bd1d2e2a684c48e9300e403d47478066089a3a2c5c501791d0e92a823e8e83476400b473f80660f8239bc6630d491cae3749270830f04b49d1818686db0bfc1b64729873e1032393c39f08460f8a392c5b107c51b6e08381ab0db21b6c95e86190256077417f837906d91c8e1cf83e284cb027c9a68264874b152c0f843a3874a0e8c3304721819a1c66213823c865b12441d984ae864b0c94329832c8e2f1d541f94011853200422e4c3a70b911c56046936c8e230a6c969411f820a047a387c08926e503060d680c08e1b01b44654709835a4902380c08918351bfe34f91d280ff019403f407b80ca01ea03ec06500f902060328080830b022c0c2423780d208da051c089014509960468264830f022c0c3418b8116062a1f9c06b07e5027e044809e8883023c22043f180d60fc21fcc06b07f108ee034823a847f01a411f423980d208e2099c067026504b6033812c825f019c097413180ce04c2095c0670255028604480a0888b023c22246fd8fba1f4237dc7dd0f591bd63ee877a8de71f743d146ef8fd21d922dcc7d50b711ba63f28de08ae31f942b846e78e921c82372c79d0f351b8e3ce878a8dc31e743be46df8f3a1dd236ec79d0ed51b3e3ce875c8d7b1f2c3db46bb8f961eba35cc7cb0ed11ade3e5875a8d6b1f2c3d2460f8fda183a359c7ed0f511ac63a387908d5f1e3c3e0469d8f7e1e32320c7bf0f0118663df87088b671f9c2d946178fce1d2a30ac7e70e1d184e3e986408c1f1f3432040178d76005a2dcc6b7002d16ce35980168ae31abc00b418381da01940c1455d856a09ca1aec06906b915060838067251514fe03892988a7b02548f9426b812a09aa225c097089502d604880b481630244058424380e2090a226c0970899114604b8450848f01c4123424580e20912124c071049109ce04a827284db02541364271812a09c2262c667098914ee34f853c89971a7c29f44c98d3e14ea206c0730819050e0378142815f024405740ad812202b2059c0910165131e33285b28987199c26544438cce131a21dc667098510d633384c8810f01b4043442b8cc61a720c6c09303190646049819088271a7c2a0440f80e6103a208c0730821102e039840a800f10cc00343fb874e47521fbc05123850ef603891a486f700046ea436780023742174c0011b9109be0008dc684d300046db4261800236ca106c0011b5907a60008da2832700046cf418f8002366a0c1d37900f505f607792fa818b06d4062935103b903160da806906064dba05ec073082502ee0e28576814b15cc2ba849d0a7d00263c78744800f001432c864d000e48dc39b4007800a49d4157808f00120ddc910922506de034406f81a9039a0744052937b030648fc9ac827505c2007c3128fa9017a02ec003800d818a3a4a003c0050012488491282af06ee037c1b780a5247e0b8431280d126b2007c0479275035207340e8937b030609d405e80bb1f521a7c0068006817b000405e8da2814b00240c780a5001a001499b869f17d20cec0269225244229840be80bb1102359a05dc6550c9a10d42e9400d9d2600141578009001902960c78e93000a0abc004837703a2073499b927506aa1a8434f864d0cae02940c98d73136e1af405d816109de16244144193800a0ddc0e88a1e814b00042b880a4831f0014004933704de05f600282af25f20dda05dce1b032e382200ac559159500361bb81d1266e287a004c00524ea0abc1aa86450cb21934004832b039a0dcc05d800d030648fc17081470d7a055409f869d268e4d0400a8a1f1d09005634f89bd137226ec30291aa801b02ec002864d0cb200241959275002a00340be40c58d3e0314539817f13b237f44ea417d828e1af49a040c59ae628a43058d66802b03ec002864d0cb20cac93092e3000a073415780fb0122038c02686590caa195c1448087041a04dc01a80af07f60ef41d7400d800a193432c80090656073493a86a10d3e195400692cb1846174c7d48e930bea3bbc7528df11e3e065c2db89b5087211ac4c4400d9d26) (ReplayFast.packedGroup 6 0x15d241dc5b7049a20ea33fc51b233201bc85880730cfe134c8c9467f8cfe0cd4037851b00e613b442bc89d0692215a341c5e5044d19fe28d8bd100de01cc276807122e645a4852912b09a610ac33f868310eb230c43a8233106936ee24e84f097a3036c06b8bd10ae9146e34d80db01ae146c50bc57522dd222e50b879290b7222c1a1885a9153094412790fe90df21bc11988a89b6f006401282269b6715f43bb879286c306bc1b04db18d120ea26d6c395082e0fc26d4c1f51b4b0a9c11c4da38042009c01680330936110a6cfd1d7081929ee243840c8ec30ae453d461b8742112a220c4410c361abc3b04d9b8a5a05fc9328fc69adf0bfc18183771fe1061e0d98107032a061a6b4c0f3010d1e2635e87889acf01bc03681ef02dd34ce3ec87a10b4932a624a86890cc118fe31f82fc994f0edc651c5930b4932861da85a48dc71554371863d0c72327e2fc92450d51322e7d482bd0c451b8e2aa86e31915323636e87a687cf164c1f385f89917155429843d38c0616542fc43c187820f4c01a443f803a10fa427c05901691bce37987c6908b045c17e48439086213c42248899812222262bc1ef0719210e1a28842982b152c60a4c5583de0e42619c6df095d2f1628c84ee9093417c8298197200d204e19a8bc518662124409485fa0a2093482648499092210e1a1884290932124621885f058219c450fc691143e1f7a42fcc3f0686217a621c091012a0a3a28ec51d087530fe048809505c20a3a619c345109f0d3c4274c2d8ce21a42612c6850c19308e04e8439205530762a4850f10f5306e82d8197200530661af91aa982b025c048846a9823164c2d34c0f81a6034404b83770009303621c85309813025c049854518112f165e288969813125c2654c05812202541484bfd803600ac1104bfb8f660a425f5c29117cf006c0158226977f2f9c3484bbd977e2ef4830819b20492efe5df90be94530e645144be78d8e1f8a5f2c3f70721202e40983470686202a5eac03900fa4dc43804849868621225e2c34310c5204e5e2881297a31a0421546fd8dfa1fc25e4c6810a3610aa5e2c351109d2efe82a81a120312ef60ca819720112ede15982030489290e156875e9473293452183b514712ed631b863d09b1082e104820b0cc11d7e0fd8244888b11cc1cc83f90ebe11125d8c06903ea15c23b4c39f0ed12ea604784750dd12e9e2bd8ffc816303dc14280b0973f07240c646ab8ce61aaa583c0fd15cf070c0714ad781fa07140714acb890e1042552d23d0fad29d62d48a73a3661a42187c06f061d29be3178a658d861f7a31dc7710f690c3e03984ec860f0c1c31d830e94c30abc1734a5fa6e2027a519c6590d4928a62d986cc87eb019c1fa41858206066c0d98185274604b250cc05f006927562ce89658d0e1982499c2df01520a3a467c0e1019e091400f80868fe7071c08881428fdf121420847c3835a4afc09846e38dc61fd43c486bd0c0a17e431b86a88d2f03dc05843c98d061fbc1e4834706861a5c50c87c312451a5e34187ef07920d041a383430d0219fc3288917068a0d0c1a388f7066a0d1c1a1892f124e247c489855906be4c343f987f50d861b9434b8391071607540f281eb13aa15fc1bb891d09ee13fc15a8443098a24642a68a5e8d2f0b041708a2912550f2646783510d2e0f244af48cf8d061fbc46787c3164a0f2458c47c3866a149c0f78171071a0e440e682af06ed1a5e46783510d2e254a1e4c3c906a20d3c47d83c906a2233c19a867f12661a0c340894f0ab21f0c1c8838b03aa0d5498687f50dca15fc27f896512911f0e49882e105b2256c46f82490c1608cc895912d091246ea1e4c8cf066a19fc3f789330d061a043348651162a156448a835314fe0f241c582e114662c843e1860b142d0f2648a835314fe15641aa930d0fe61fd436186e514660e440ea81e503d615fc4ea837709ee13fc58982b5161e110c1e48a5f851e0f440574a3385820b845908a298c1618ba467c8cf069a0d2448a48cf919e2c3250bcd0f0d51233e1a889468fdf1fbc4678a17161a0d3448a4a178fde233c1a88349128d2566592834f1569233e19a87ef12b2045c34086430c9a233c1a8894f12be1a5c4a98559142e25342918965129213fc352854523a245ca4b2c681129e257c2ac86690bce25944ad4697866a1a0c34b48cf866a1fbc08b86830d022c9458a88cf1626285c58c869783de0e341c882af06ee07440f786970b19233e3f789590c8619342918a250d4a1a0458a8b251632156433485450a9a13048e88b11119e2c6c4b28b210bce2c3c27f83b52315259630591ee919f2c642f28b0f09fe46623f7c6830d020d1c1a18a1912ca148c497891f12260d7c5128923261a1fbc3c288cf0a8a1534490891b234610e449448cf8c86233a512c1ef0a92163a4b2ca19066a0d0c1a381170d061a04497891f122624741af89651246149c0f7838d07220abc1bb81d10b19287e361863094330d0c1a38341122d285e4b284f90ab226dc1aa876f071a1e540ea857e93db16442d349b7891e13e42584965891e25924acc67f136e25624eac4f913a31564986857f13731b943fa49b7868625a61a3892692cb13e498684b10ee21fc24acc67f12672c741a8895691a3152421d48cf8c9a1a92465c49708750f9e2d286f30f690f761ee802107cd)) (q (ReplayFast.packedGroup 6 0x42ac038913501da036406b80c91bf24454173828926f609d48229145013e092c36d91768aaf008c06b818c83bf06b408180ed0076018c36586cd0da24aa4374924d0c321c2409081df099a12a42bc85570a3614aa713c19301ae01cc0118195031a432a711c4bb07bd217626c86e110b90db61b69176845f4af408180c1045e16e270fc2a7053e451a70dc24f220137f60d08dfc9c2f032400c82870159384e04681f90b6537f607480a09bf71a241974df189ee01cc03788a1116613b42a885630a3622de45b850b11753796020819b024121f601380190a9237ea3aac1a10ea920ce32d84348e9f134427f85030a3623521bdc06d1fa1064e0c9806d1fde0dec0c9816310f9183e037806d1f8508c63a7807a832708c40c98de500e641da182c27f0145064e0c988c4846310640c9837b00e6183c83a419386f6105400c8027046201b41ef84bf032612ec5d3423190660dec0b1806d03260c146f88479106610546f6837b00de21f482581bb046236fc806423180da064c20a8ded0d4a01c4835806f2096115406b80630046151c0b4920f20ca08c482c4df180e637c483b4df5870218cc6ea4df1906637960b1837a846303b411846cf8d9e107a419c37b106612fc8384833882a20cc036833b1be92e9e6f686a4906700641bd84bb0046049c83847cb8cde1a4a362c6c5095d08c6083823086f72e9c1828551061e01cc6b78dfd1bca056c3e5837b23221054039806f106610748c090ab0982134445947cb8aa23794187841500da1f2c419841b099e105c45984c11fe51f2e2a8830f00e201bc012885b0832461489d90af0f96135488d824f106937960ad858c974f0c145d38d6f1bfa379442d8e090aa20c3c03684cf0b0e23040ad8df09c1301cc0368ff49bcb1544187807300de384c1cd8de52156456c2688e089c271544187807100de106c89d90af1c264572001c0ef04a20a6437483f50d96000c03d4e1389aa382612888349c0301cc036826f0d4937fe53283709bfb01cc43e9077083641ea6f8c57b1fa135be0398d6f22ce106c8b64ba7882a01cc5d38ded1be23e1c20c841b23092e9e17486a490b701b47fd437b8aa20c3c039806f00da3f3c7fb8ba71f8213444604305882a0c141bd885b1c12380420c841b1bfe37f48c24dff9c123804182837b10b637fa707cded1ef937fe20d8dff22d93806182837b10b6382420a80731bca10748c08e0122cd382e14f92ea8ed7093c3b54e0990b60dec182807300da3fd40368ffb1ade01b420a84171c023fca702caa506e138066fe8dff82b6163a6fec027003213046fdc54b07bd37c6039806d1b9e371420b8dc09bdb009c00c86670cca0f8a6eac0d901920bb219ec33d04c10ba606d807100da009c6478007800e0ba242dcdd5060a37b41d8885a9bdb00041bd8305082a009c00c8ded0b06058c28f8df122c537d601380191be3209c1f14ded82c645ba6eacdf1060935be0368fee90b701cc307c16309c10e7603887251bda20e21bdc37b10b50e6e039807122690c16039907710fa0dec182841920ea0e6c6e49066873701c4835824f10710c1620a887d0832375420d806d032641f483d85830d4908c60cb8230860316dc15392d925ae0fe4009839d07364c2418283010d1e183c3eb487d80da3efa1bdc06d0af20dec43e8fbe80171d4c96b91d925b2002c096487d8af221f2461c65b0c9e13c243ec37b10f91b3e36787e090fb146c06c80d700e201bc0368fdf1f8637c47fd850b0a0a13fc45d88c711861a246b7887c9be301b40b18fee9bd317c42f78db78b2e131a1bdc37b1b6e058c6f4841b1bb237a420d84191b6e146c0388025230a37c43e5c5b10f9537c641f8deda236093c89d4de98a363794285886106a2208a6f2c073232136de0398db720ed37862a6887a9b6f106420d90751bc237946db90669bcb01c4835824f0a3637726f0c07120d6146c2d89067049e377641f8dd9a3d61a526eac0270032199c33283e31c61374601c92a686f741c41bd815d22da01cc20d916686f701bc036817506f6105428d852b097e231603984e1a2ce137620c916286f710541bd807100de009c0118019004a133428a8dd108323d5c8b791292146437c8b184e109ba03b40d683e30e4a16ac88688c50cc11c9601380190e4937460399166918b37e436592a9118a04c26e6c4cd0a5537262d88db68463022401c80a10db21b5498892bd0dd201ec118812a9b8f371c860819b204d371e0d08195203536fe23386a4918b0bfc17c48b98cd61aa23e1c303054a1f0a453c0d70046483a452c5450d490dee06d80d700da1a7c2b9837a90f321e47dc8faf032e3eda43cc8791f66066c7e24879834206547d8487585c20e42439c8c50bb621d23d7c3950f5d21be8798253224520ce41984f90a0a2292419c8a709f62302340c4ff0a0a20d446188328cff1a04437867f10f213fc2828875118622e233fc5db0bae19fa437c5b5046621e427f850510ea230c43946818d0219fc2ed85e710dd19fe00c8025044e036406482ed0cfe093c12891028d03175c2f2886e8cff032406c82ed00da006401282271fae01b41268fe88a3719fc28d86809b77446c126824f1fd52f469e982d28d031a0406d80d700e601bc2ba8dbb0ae5234e1aa832e918701cc037849509e121e643c823311a51a0606d80d70d02) (q (ReplayFast.packedGroup 6 0x2240208ff91fbe3f442398399035a068407480c308aa0f7c254851f0a46048413586eb255215c411a80c0818701040448103035a03a40618dfc804b009420a8ded00da086c7da40c98032105400b80270192036c0c283df0976323c06c40c9802e009c06d8c8f08c20362061c6d90dae4af4064812d01860fac11840d9882a2e9c00b40d78442131a012c0d901ae08ac0024017813e061c137806d002e3fa414c8185014205a41bd80f1035a064c08180631fe60e5402482e9004a08bc06481dd1c2616cc0d08fe303ea3ed470b8fd6804b01b4012808d0ff63f8c175c55d071d0ba6137829901e20364036802506fe3fc4174808d04e63f8a174c06d1fe601241ca81ad04de040c03180c90dae493470985b31fc607d41748fd702420ecc6fe93871f69032637880c90dd90ba60368023032a2e7c7e3426b82060fd437484cd0dd609aa117c7070e064af437480c987da04b200bc187030a02840b48193082a01b41bd81ad0d36005c0648dd51bd209d41bc82891f6a01040d080b181d21c1200bc06d030e3fcc04f806d030e064c05081850c663ffc23d826f0b6e18ac34d816906f60ba41608103072a372c35280b1002e135405191db07f1005e0c3818509ee01b47fe8583002e377441c40b180da00640468089011e3f8c7da8ff908ca02c200bc1930092027c1ca847b054e06b40c38063002e08bc46a92d903b2208a00bc2a70b6e11ec0818395009208bc3de861f06e21f7c935825b03ea005c8ec80a30f3a3812137c07100da3f7a064c0d901920baa135c26f0241061e04f818704d509be254852a830f064c04f80a1030a09bc20c803b02d2040c20a807100c6009c00c818721d2436425d80c50e4a0f7c81490d508c202240738df903ea28a48764187813e06140c98103082a061c25d80c50602028c384851b1b990c06013801907be1154076803b00e21bc48ec86d70da237f403d9031049e1c948164187813e10640c284f70142064c20a80d700461a6c18085470a9a483c29590c9099a061c0ca8823102e1a5424886c486030614050809f08321a6c0389133035a03b427b81930192018c00c80af208602240d0881d10461a543f086e50afa11e426a87c300060c048ba91591bea4622137c41902d2105406d80d7004e008c13585430a9621f42c1920f089643a48c390c923061354297818684d7105420c826f1bda3de20c2c09f082a061420d84191c1e09ac8c2887d04df0004352426b813e0284135826f0aa2135418788c7066a215a137c09f04d6061420d81930142045c037806d0a3605bc137807122760e1c8ae8251107d09be06b80c903e109ae0c98185013e106420d8117082a01cc037918504d613b42a8826f1bb20e72137c06f00e613b406d80d704dd09ae04f8185083610648c280712276064c08b841501b6035c13584d509ae4664347856f0fc2228437287252236093c2be883884d7064c0c2809f0836045c037806d11821a540b787e103aa092e3728580830b027c0c9811700e201b442d841709a63f7c7f9818504962304285826a8497105406d80d700e601bc013801909da092c1ef826f914215ca135c0a11182231c19a83330d3219fc3404185813e216c20b806d1fe601c47ef819309a6028408b841501b221f40c2826b0b1e09bc6b38333113a21cc41a862b059646f47f4426f80e201b47ef80db01b2009c00c8c1d0e4a0f8c7eb85e10bae46f43138fe910763ffa135c117118e307441188bb023621820c2c415013e216c20b806d1fe621f40c984d3022e14246f88185183a359c44d834d102d061608b80d7019201b40118019116622fc2628819241e366c7e381851f6a46c4057424b80e601bc2768de10aa2146c45b85050a122352050c06d01423fba118c0410112040c0d68dfd01d21b6436a92bd0b721ba411a812a81430284073806d067610540398d6f09c23d5c81f821b8d4a0316013801908ce388a050c07300e2028427091291bf2372488640a18d9a2314062819300de428c0818415249a1b5c01d80d7004e008c00c80a107be086c254903f1bca08c2050c0d700461154231903f0142066c118c18d218d03160c9809f00de428c0818071225235bc36686cb007610540318027003245ac04783991762384c88691430e4a16c425d83e11c2e11aa051c1bb09aa04b204fc07322ce027c704819300e603148ad8415046237b40c98e0900e601b413780a31b7e086e0648019015d028e077803b082a01cc1cd825102fa1b2c36692a90dae18546e49115208a07d40138019014609fc22a821b0b460f82051c073004a028c182827504f2092c13590fa849701cc03790912226040c3ce4231813e38240398169046103160398f87022e031406c91bd02d2105406d8073004e00641cd823107620f7c1f088a10b6217542259115049e20f4418883708721ca2118d191083a4602062c3871c02035c06483a4813f027c06241df869a0b42062c07321d5027e039806f1c4e027c06281ad21550316704819301da00ec20a807300e201bc89a90ab22b6040c0be825105321b2c11892a90af21c243a791910ff2077a04fce271c12064c0768117082a01cc038806f00da1fdc0b6816f0aae44d485590cb013e0de41c080c522ed027e0378073215601c489a803b01b2035c031809f0d96077c95482a506da030204fc06f00e6) (ReplayFast.packedGroup 6 0x2cea709cb410a122d8a633c50b18cd20665eb850917991c3e70b870f1032384a70bce231c36385a711ccfd1a22140c6594e1b89fa142465d4e1799ae13ec6a14e139a0613fc65a4bff8cd619c43368bfe9c1f140459e486ba6c6154c43546f38de61e5a704c439232d38067008b810aa62dea700c5590aaa2dba6fed17b0af643926fac2a50ed537c621c8de497bf19bc3388bde9bdb181445c46c988721b226f2c55310d6468a360c6c123fd3786302862c8f8f156463d45578aae1f1a537ca6f06e13776305862c9bb3121c2054dd58ab214040644dcd8ab61aa26e4c201044132a61d084508f0f136437a8786980319ac3388c009253461c8c984191ff91b7665486dd125136fe1da9186914f15544534da586b64c326cdc217042a27a22cfc6870b3e19826bec217042a27c26b7c55b0aaa350a6b4c353125d359e1098a109a7b46cc3474d338d0a1982533c21114cd1bee3da86fb0b7934862a2849700be016c21a4d1b889e114424187eb01ad346610b8a4c996319ac2b88918986747ac8ff4a7394e6328a4f1c3b7194e1e9e61987a691fb123c69b434b91fa0d2a22ec217042a278a1a5c45d069523f61a4835111f924261a8890899530d3c9ad4c8d80be0f8a5d3c6110ce61aa2599c3b9113d2bce1a78af2945328a43b984ae96630d2464d4b278a96161a526c21114992c86543835312392c7e10a89f28a7f007c29f4b1b86a6244a583c353124d2b661a989248d671acc3eb4aa58b2219b48da4a938dca15642be4a7b8692249251bc685080a13aa47ec34f11f90d2e47b834b122d28a635a8ca293db323465149638cda1a424a9c903123925363008634816b015c05a494789fa141c69d40d78066008406b49198b2a18442fc445d869a1172481c34f120524261a789088dbb0d4c549445d86a62a021d6c6dd08b9035e1d683a101ad23be26385e307bd238602b80ae91b3246c1a68b2691ab0cc41c548c7842a2382462cd7909f23522460c3b923c922fe1d3847f089922ee27e89a6909b2134408c35106862042426c809068e213245bc6850ba522ce22083512711216e3388be290af216c42b48a78ab234ba155c2ab04e521ae3c2886a913b0d0c617489b893e00d243ec13f09c121ce31b868e90df1b7c3d345378f1214da3f8c927069a2cc23a7c74f0fe121861d884c690b70d441a4896a90af24b41a68b3490631f6434847258e4a0f4a3b0c8310ec120fe1a889d2907b19cc30586a890770d444e648398b2614f241ac8351a4120de9aa8b32906b182c68c483186a20d244b648238c0a18446be481d8c0a184468d48198a02142c6584817894219823fdc55b1a791fe61aa8e048f271e0c3c947f78042089a3f4c4830c690db61b681748fcb114c14947c38c06347a3decaa50d251ede30280c88de71bd426c46d58de61b523d6c3cd08dd1e762c987ce8ec324bc1a68b368eb70f643aac21f098d1d3e3ed83708d57182c355472986a2254a392c7e924051c76282850712f90d0637683408e2b1c541a8834912c51c5648e834d16511c46590834712551c3e282850709f2330a386c1bf03e11c26382870786a20d0c4a9470596320d1c49146ff8dfe1c061a1835112991bfe48e834716251bce1a8933e8ddb0d241a88343128d11de23b91870af643a2366cb1b068e24921a0c3410d991bae28384f916f10d061a6834112291b8e19b8f5a8db714142838b488dab4cc458f46cd922e0d1c5864477895a41f42bd9064888324641a38b0e87db11dc220402581d20092008c0ef002103f607e83ec8d93181437146c58cce32a234dc2af160d1a6602087b68d030a8438a467f81e21c42313c0390e1d14762a4851c86230814188409f81ee027a311c0411bf907360e687608c4303cc38640c180ce030221ec0fb0879187e07387008c1f000437f45c38d3e0644018926501be2f040e480048187170c06145ff809a35a22dcc335179116ce2ca85fe8ae31ed42abc7db0d2114f610a85a68a37144421d44e18a3213b226bc21313d91196156824888971e8438e43f9805e007411343118622091a1f6c38703e10fae0fd8246874b18c45328694873b197c195439ba4a201f21bdc05115b10db63ad8176861f1224182c1d10ae50c0602d812685d31524262426f8cf219bc33a8d9284d703ec176423587720edc51b42318b521bcc317422f81e61eb210dc59f0069032633580c883d3171453d4193840614f20c3c3150fc9061643782511c350416082818511ee085448441858422084c492410591b223bc10b88da818b188407086228187193c32386550cb64824050c2ad0489027e142806380b202b2013c66d0b2234cc34840198b6e369200bc06f013e005c00c860f083642ba00cc01701420064037816921190066037806d002e07a404f8193082a086c01d8419030e006401386a50a8e229c2a68455082a01c40378185212e403c84284610e4a02246fe8105215a030c84a4027882a009c0628184804f105420c818700de01b40f486a48033105420c818700de01b40f480270032061403183de843701b400b806f1f85061e0378ded1cb90616037860f083242a206dc54d08690366324864309e9032636486a8804b01043aa4017830a064c050809f030e005c064802481871b541cc8bb080c712ec352402582d2040c20a807100da018c0138019004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378e15b82729bbf378c73a81a11bbd378e0cd81951bc53e267c4900a9f0b3e148024f89a0c6065c82b4f85a09e065c82e4f83a046065480b4f81833642f27bfca6b141e085c4f84b038422084c5c84a9d9efe2c0c1088a9c9eff08541098a7c9ed700f47b54f7b807a01f27bbc6190e653dd601683e090270cc4409477d8a921df27b8c29b24d13db60d790829ed7094c03d43f3873211cc1f94f69807201f27b0c01d1ec12ac61a18ab08713072c0c6431f863e0c5c1c44f658a3e163a7b0c03107c137f66fe91789eb324fc476823313810ace10182b30485030e0618a43098d3d561d08e409ea711f42be4f4d80ce01a41864d7b9a2e147c6bd42bb857609222b2c5650b0d3d2616086309e8f04fc0ba4bd181de2f4403f457f8aa615fa37ec6fd0d5930663058c189e8b181445c86a917e93d060f2836b07113bfe367868e9ce312842784ddd86e21f7c3618ddc8d7b164c35a86bd1ce2169a537c6051dfe0e3c1608a6e912713f444944b38f421dbc2d482fb09653cf60e192729e774824123482b812a0244145882a8ed3172c3b44dad88f236b23ddc47307320fc2096c1b30259188e31187bb01813cde3b787589e5f06bc797480f81de01fa1cdc0ed018200ec1cd401988f607d400c430986860d4440742f385e60c22799c48f09b13cbe07681dd262601f22abc5570c5d39c6738820f04ba0a32449d1ff11261f62795c833098d3ca62e78ea288eb154423a469981d21a62465c54511951c5e03392b68017019c00540198b6e1c5c00c4f25835a3b7a790c2df05b2038a626c17f18990ba628f82e89e3f0a4c14882d904e53c7606680cf0c49064e0c985d288db024404b846c9e37024c04b84ca9e3305042788ebb09dd3c560a0832a902f2afc40b4f119aa236142a98d729e1f0d645874f0da4ea001274fc65d0c9e0ca2634c4910965206640c8c689adf35bc74f8d609d6f3adc6554e8b82d2053c2764e4d8b3623ba137c6891c9909a61378e8a84c327ec2858a04831f09a4130818e9e1327fc4fd83b313f93c161e3849908693bbe04b8eee867b0cf48a0903d04f6441219ec33d04ee09fc81c433da05e09e487e420d84d2001419e820c9e07031c06982e681af035c2264ef781c23bda77fc35523553bee06e925e94c33a945304ef7819e0b9a130d23f23be09e41304ef38392483a3eac02f0fa939fe69b8e7f1a9d3bbe1d080349ddb11442cc83a1098d3bae1a2931e91df007c01988ee9dcb2dfc1a18c489dc3292c1198d0c9dbf040c0964edb85c20a4a3c5c2bd06ed11d623a878a85d70b84175828c867b48fc19e4bcb991e001240cc8190a162f2a76bc3b308bd39f60658e7c9d9f0c9c0ab832e9d9704fc747888d1d8f0ae41224ec3857a18a2760c69f104d3aee242840c9d6f31941ab8c029d6b03dc5ce4eb189ee13b43874eaf889211a2008d001229a457c008913e9d273fa48ac841922b539de15b863491fb39dc47e8d06979b1fa42274bcb97962f342838bce99bf1a1c55f8660978f3a4c5e343ed8bea0fb2454ccdf1fa622a48784ead98ee0d646174ea996c60d0c6154ea5819a032c1b94b9d95b618d256fcb2304be2e7240bc689102d2ae655e850715712afe17a8ea48a0b2afc56f850515912aae1a18aaa9d2f0cdc09b816e95b70334067862895a72b8456d855315a5337e66f8e969d4b0bdc01a4c4196fa0d0c6204ea385760912001c0690005304e613834316b52cc65988b8a978f304c1af8bc69d3f156469b4c938aa6324a74dcc5f0c223162628cc5106862e2a66fc253049a3f625a4cc2106862d2265bccdf1d3632da633cc6706921b6a747c6892409384e7478c30974b31941a18ba498d704fc192488f911e14aa5d6c35906b62eb2634ce1317b1319e6338c6b18ee141464c4c6798ce14242838c6899bf337c69585051b153a6e284850719b13a668b0915506fe438274bd12111523f92749c35b06b22eea747c34316d93246648855519312f863358be09d1b07142ba4e8b8cda35325d0cb3517420b2c507474f8e9e22e2743c34918e13a162c98ca09d030e7c20745f98b2617e2469c67511a539fe21c8ce886eb0abc1ba4e7b877239ea4f6c3b513d92f8633a867717c139f606785769cf70edc6574e778922124c68147898a0233fa29ac5f90f1214d22cec6850cc2086e2ce821a9ce713f46a248d38eee343c249855b09b61ab409488d2959b156c56647bd8cd61ef2579caf31749390e1098d678d1e46cc60848239046390c6c44b1f963e0d3c6b34b1f963e2a62445c88b0afd34d62aa85591a6900562aa80148f8f15543e34e718b2617ea225c6031731096e225825a9cdb12445144e698b2a19ec3018e65846616f23f3c7e71cc71e242fc49ed93da116272fc3a90179396e1dc935f10de16a22b8c4ef09e212142b943d38cda15c41e94e5985960e9272ac60b1c35394e240844e9ca30ec46f44e4d893e1982724c2c70749391621983b108d1390e3018d808d53181433b86a89c8312042264e3b8766479a71bcddd14ca480a71ac33110d938be178830a9c5706c40584e27895e116435c87728fdb1fb422c4dfb827e37ea711c01f00660f7a4b2c6650b2e259265bcd130a1632da70dc2c714dd385e1a78ac29c272fd42828bce98eb0bc4338830898cf319c63a46db8db62d245c4850516d51b6e70986db0a16) (ReplayFast.packedGroup 6 0x1fca09ccd15042a2942013c027008e07bc3764121939a085447a402780de13dc02381ef0c86192409084ef0ac6190c27b864909de15443318667004e2ca459a8b37122e2cb425583710fb2313458640278cc6215c32184f70c9213bc2a88667004e12b409c40278c8613dc32484ef0aa2199c013813996da38141ac8b12804f190c27b864909de154427886650a1204e4202834d0fe2009c492413996963c3c7024121808e07bc595834d123d01be023814f1ead011e27b86a30b1e050c09084f7022e011c0b7866300de04fc08fc6eb16e101be0908143030e1d1c18384f7022e011c0b7880b0cc605dc19b81210286061c3a384ab00de190c324811f0a0e2dc4580813d09d616fc5be8551185a1f643c28533033a248a08fc4f70cc6050c33386db008e045c0b7880b02ee04840c38747082a01bc5bc8a0f1b9604e409e82530cc60cdc75c8f3f023e0c3474847478cca198c3a385071722283c1098a968e8f1994363ca051706084c54641878286048408b84f7008e05bc33286c7030e267a363c4f70d46198c09f86eb0b1e2dc20c3c4f70d46163c0c344e780be1d1c1f14187808e198c0a18121095a199418384e7030e2e245c18b010ce229d22dfc5510cc62e242b58f2117161fe41c7418789ee045c0b7880b0cc605dc19b84ad00de190c32485070dd604f427585bf1bbe48ec2b58f21071e061c14745bf8cc6283c3328dcb0b7e3b6499d8057044e3cd40fd88308b7f198c507866500b2068c74e933b044e3a9c0fd82511d41139e33189230a0e24b2183c14309ee045c023816f0242198c33386db09ce2c045c486710cca2e0c1f4880b02ee0cdc03781291f1e3f4c09e8401080a3c845c2838f046616441aa85bf0d8e0c1a273c6631396139c375483184a23bf2186c6a30c861924790920f0ad6132423f84ea8617366c5338adc828722740a184f7008e0484474830b1fb2046c1868999042a3f4a186c6630af2141c4cc821511e50c2e331811b0616141c1a1895c8617046c27b830d06163f64476430d8cc63f644e3430b89ee045c0b7813d05e2198c0bb833706f2202c08e811b00de04a433286470c8619242848671177e0c2c1868355045a08cc1c78fd91062270438e8223080a22dc7e38f2091d322740a18121023612b44748fe51fae19c410a8a74913b045c27b804702ee0cc40b7813f0242198c44e8bab8a0e0d24643489d822e13dc0238177066205bc09f86a309ee163c63e414382860482418cdab1d3a3cbc76a41438cc6050c28383431775050e27b86a30b1e12ac25686650cc62fc45fa883117ed048627b8117008e05bc0bb8121028622743338ac786862eaa44ec667027e32ca0a1c66716be04fc57d412189ee048432186630cce19240a18b5f16d613ac33885510d221f5c6878b6d24020d7c58941438286198c333889c933f088c771414385e213dc08b804702de048409486710d221f7c3eb86c30e760c34185835502851fce3f986650cce40144f247f38cca199c68c414386a20d3c331817705fe0cdc1c7822d02861ec4333881513ca08cc56347b18cca198c2f441438582191c32186670ba61804319862f133d048680384f7022e011c0b7806f025205dc33286630cce0fa40908143027a04fc19b880b139634446858b6317ae19c417887b108122efc1858355071e3c8470b47b19a1a3b842c885bf061a1b1e36387b08287199c4e58cfc824313dc08b804702de05dc3328667039e139c0908f250fe6050c1fc89931d3a065473c4f258cce2d7c659c3311d0d1d061a18c28808f011c2568741085a3de23a0c4f70d46163c38ec6630cce1b6c08d871d138e142465940479d721d04458812109ee190c32484f1084e011a090c6650cce292467f821516bd011e73385ff008e040c79286f1249a04840d08e028e833ae477188b50cca014411381fd03e6088c8048740916b1994028822703fa088c2ff83f7051d1d0621687411163054c7ab474189ee190c333864909e222c445a8f791f0e399c024839502061d047c65009884e10f42ff828ea00f13dc7ec5005842a2b12801c6650cce342c525821516c540060bf8b12906319ac25988308f3f1e7c2d24fff883a3de27fbc1f504730a6411c4cb39966046c4ba49cb9d7215ec7d1446388c60f924ccc6650cc626644e54edf83723b7a7f5cb7118fb0d2463e4fe58cc63f927ebc6651fae2dca7f2cb790cc6199c681811b135d3f8e33286670e4507063218649038a07042774fd98d46163a4ccc6650cce266428389be9faf046c4d44fd3940a046c4764fc7891213aa7e2c6a303da163a7c7c667134e2dc408d8cfc8bfb134c2688f8e8a6f1a1c19745358a6a10e42fe863d0a6d14d621c85349ccb19ec7324fb98c0618b27dbc2c10d793ece44f88289f6310e422891828e7f007c39f4faf8a9a0f5421d4817902e00d2179c23305e53eb60d981ab036e423a7d2c0ef1f493eae146820c9f4b03c47e84f9d81da43727cdc4951f331a2409f84f0914b199c34f88a49f2f155445c4f938cde154c8f644c38a3e130a7c1c543241d3e065e583a1000921a624a886894e719ac5394ca7994e142469e4c0d983a1524287805d08751cc62498c0c8e2704fc0b946159f263e047c1414b8e264c6430a87310295146e24a851a9f2706847c14f91834206548094f8d89a63c9273ac0e700fd)) (q (ReplayFast.packedGroup 6 0x3a445cf81bf241e1c347ab86a30c86192c331833702d2053c1978565183d01c609a820f0522008c35186650cc6199c20a86330bda16d47018fa708c63c1c03885cb04060acc7c382ff0832106c7bc8f9f07ba11542358eef00ba38e47ab831702d2399c3118eb888c7039c1278df9251a36a21ccc05f07c904d61cc8ee30506202c332866704ea04d440c805f082a0f9422a8e03072f039c5ea413588c63b8c14183990d461994331862b082a17b431985b5072e380c791846f1f4e106415181351f0d118e1cc8e0304ea039c5ea83991c0611541cc8ee30506202c011843d887a3e5422b8f78887b1a8c324844d1c82114406f818d0a750fb602a812684870164332866704850e661448ee2872f10543f88f7885f7017409342438742118a09ac8bf1f2a0e5c22b83ec825f28241a18a22817f199417184530eae02445f540238cca0fe477180231eae056c21e82430cce199409a801d00620f8c35180230cc60b847ab816302b6163c20a833705fe042421e8101017e3dec09c86cb255204ba09ac43d05c2198c7ab833705fe008c0ad810b0212090c05f81351d1239742a091d90da23ffc7bd424381da3ae209ac2e10cc63d5c19b82ff0046058c0ad8109087a040435180bf083a3dec36592a90b1e04e4097c12f1ccd02fe7ab802302c63e7a011c2db005e008c3258649026a04540e4864305c2198c21e8075037e05b419b832f048a072c05f86a30cce162c2e5888f05b600bc011864b0c9204d408a81c90c860b84331843d00ea06fc0b68337065e17741224023817e10f433283f9005e0b6c011813702a2055c08882431d563a0c7688e291dea065412782fb11b5008e33283f91dc610f401e8101017e0b6c011802908a616dc018801d005e399c4cf86cb255227e42128f8701463e8c24085dd1f2a0914047839917623c1a4fcc47100ca1994331866707c63de431985ed1f4e16d43d78f8708fe12142e58f951f463c1c0dd82a71751267e21e8031003a199433186671ef637e420a8f0707c617b42e589719ef2249620c8f868b6f03b475c81691ead02fe2db8f9e81730bfc05f80b903721dac7b983131e151b8e33186e28b6f10f417182db05c213dc01180290d4616dc2c7858715ae12147ab814f1c72245e00b8f8709a6399a2dbc0750b6e19941fc864b0c921c3408a814f1da238a4474c139002d16de27b866507f2198c2db81391d2e3b4221ec01d05c6372c043843d085e3d5c33283f90d46057c0b28153044a22de7cf88318b6e04e472584d31db904e63318667027220c427c850116d520c609c86631062400a09cc6650cc604e480184fd1af2085453441398cca198c33384f90a0204e22dbc0171c710066321864909e219947688f4f1ec63d6c72b8f511dea0e5426985b700322dd410a8d46913b134c2678e6e8bfb39847c58e330bfa005a419c663066e36e2418c4fd17112066332866705223234405c03300422fea3f9c0591fc51fc635186650cce0f7402f846b07420f8a3f2cbe30aa62fba1fac3f50016004e00983f08fa7079c2c64113822606323aac9f908ba28b23a3c49309b11d0e02980868e830d5463a472781a6031c048809505da0a3a258c48f09fa12c212fc25f012e024404a8093013a40dc80a843902fe225238ec54d07aa11b228dc3cf0a3514c621c8e630a611bb615087168c3f310c11045bf983641322b1d01f2172066c82d453383364082275cdc71f1112ae2a184ca880312fc1f143938c0a386a17cc03300620be21c4c54d07aa20cc43b430d8cde070215dc03109461f4c1c484c8838334f465141878d3e31120bec3db0ea9050e14880f7015d04f62cd821d10ed047e351839282334dc430f406f8cca198c2f84047812a02441478842804f0e2c7618634802f3d5c013804709ee005c03781c101f901be0238017070e009c333806f1d0e009c0378047002e0e1c3318bab004e011c00b83871fd501be331866700dd005e01386630cce005c0be806f823e2d7a00bc14300de13dc3218649002e0464096c40109e1046601381191f1e141c7f241198cce1d0200bc17d008e05940a1801700de199c6e5803b060e01f436592a9025a108c08c8740825b005c01d830700fa1b2c954874d002e01bc01380471f0e399c3dd8103014604b47ca8fa31d2214e48e44119808e198c25681191cba04bc76f82ff027a3d9a0bec04702ca372c3318665028613dc03786490c8613c420285e90c5618d400b803b060e01f436592a902fa0bfc11d8e6682fb011c331833705760de41c1818702f90c1e0778f3e830f1b2c9548edf1ccd05f67988ef901de09440be829927a60b5a0a1c017004e199c33186db0e3a0d444b8413d87060cda00bc06f082a198c013866709ee1c3c321864909e219942f685cb1e0e01bc20a8047002e198c01386670db613dc38781c10c86192427784f1090a04f40c38143060e0cc41c1838710321c74186825114a2142c525430d9e620c0c7334307882a198c013866718cd08ee081812e833b07d4127823a828713dc32486430cce009c331870f09e219942f685c50b9616d402381651b4236bc6eb8dc102060a9c0a18727066e017c17f8dab025e07d43a1418782ca10746e5414382ca198c3338331070620641818dbc827b13dc08b86650cc605cc07c85ff116a021c2f88ed10036014c7a784ad0fca) (ReplayFast.packedGroup 6 0x226e34284f08b7b165430885bc911706c40d787bc90f731e408d896c9093153421d440180ba1002419c3b119d20f546518d489063165c69942f985f20ea2231c32906560ae423148199a9e1454691433386662f22405c223272a089a3f8c343144d1fb61a18a208f272e8c1a18c628ddb123c3379206890312043764191831a06440e584c8846b08d43c98a448f7f2d0c3cdcb3907722cea3c9ca39046a0ecc51f4235846a28e20c1c25303051e3e032825105324a9a087c10f11351d5e87690cd032e411a35cc0f50a270154057419f833e1ae428985151aad144e35c87570a260d445bd46b9833e153435c852319f51dae1d4840e8d731ae40cf85450a9213dc3b185231be235da3b1c5231b151ae60cf85231b2d067e0cf85451ae615246c284f70a2a3e4c6a8419f8eae067c35c84390ec5067e3ab819f0d7315341a88b5c833f1ae40cf87638a8a0d445c046b98a920d445c5419f89ee1ae422d819f0c721a3c3f081a50495067e0d2819f0b021e4c8d646b98ece1d8c35c87db0f061e643478581033218e48d6475793b215242a689910a8a26f421c89c909ee379428a89b08c1b146430647258aaa222a38fcd6f1b1518fe31f871f1f9a093c86b471f84a609347e5463fa1a63f2412890d08b4f1e8439c863f0b4d1c3634882cb0e3d1bee348935d04b11bde1eb80da8ddb0e845e046d98aa6355234ccd310ab2356a340cd511a9a35543928d568c4f357c69a8d748c47194432f83288c4324642ca86fa8c2b0b841c545d188721fb439845cf8a2a21ea2e6cc3506862dc22dbc345163115960e885748a7f19743278326889b0af4573435d81e21132169c5010a0e31c214bc29705a506760ce803d06b9118e904824485a709dc16940c1810e233c060444d853a4b62150c39f054110f65e0844d0a8e14ea1f8c5cd0ba21982099c13323b61eea1f6c251101d002e00583f087cb082c13943ab81de3daa1d1c2bd03d2121c01680e286bb4a3403f4357884e172c467840c853706bc14d86e8862f0e8c50c43138a7e021a171c5d91bd10a8621181e8850b461420c8ffa84cb1854424425b949628ac6fe8a5306b2286a103cbf9193a0d5c629420383ee2f0c1af8c0a83ef0d6c1ac8bb283c32f1c75b41bf98ee25ac08d8b34826b2afc44640fd8d1213ba074c4930a6102fe83c84572019008e019820711de0f9200cc023003203a46d380fd02b605a40a78d9d1b9e368400b84d309a237146e98073017d03f60118db901d3006433182e101d20cdc75580fd02ce1b8a07ec2e10cc603a419b80191d56053472b80fd1c5201b400b84d309a23d447af80bf838a02fa074c0fd00da0064321864b026a05940b581531c2a3af472380e9002e134c268832f1d663afc0e880be826b0064755813502ce3d6a09ac0fd1c520064755806d002e053400c8eab0c86192c72b832909a613440e18f511ebe02fe24280be82573b9c7258edd0406386207ec01902be0564755401985c2198c00c82ff009b0cdc7ab40198046372c00c812b01fa0b8c3c7804d26fe0a42095c05100e103f67ab80231b96057c71c801903aa3e7c074c15f05c2198c19b8317002e133435186630cce163c387808300e2109c4184041890e0102038c66503c1010679485cf006602f200cc02304ea00646d780411e163bd40af81531c3a393c00b87bf09a637ac78084270bfd01060b58ef4803301c400c814702a638a40ea801905c205547ec815300460b6c7ad82c104ea23a47689349050637dc78b80e903421a64020826513321b6498c835d04b63042038c0231b9500660118dcb00323d5c0af807081830084206407184ea380c71c87bf1ccd0066038863305120a1401186430c960b8419588330bfe188421787a50182105400c4071850a18cc14480231b961e9403880c1809a4022038c1d50d46199432386430cc6174c2f6822500e2372c21788b68173040c38b407182be058c21840238cc60b8409a8071050a3d5c19b82ff00460c4c05c80ed0c663c1c3b5829f054e3cb205cc0b91d71008e05c8eb91eae008c0ab8e671eae008c0b18e39035a03b409a80fd0c96190c17086631eae0cdc0118157065e0bfc01e8665020603048ec86d100fa10542f686330b963dbc7d38f8708f604aa07ec071050a3c8a011c07100ea198c1708f57017204d4142833701fa06fc0b7866700460fb20f3c58f027106fe17f8149062e38547108e2d1c3a03b4150876a81fb02e417086631eae0cdc17f8071050a04d403a86a3022e05bc18b80fd0b1e23a207ecebd1e4e3c2c076829f0ed502e617086631eae0cdc0388285012204d401186a30c86192c17182db04ea056c0b4814f0172079c07e8f3d065e307c2c38485122e3e7a095c08d0dd903f67108e0d01fa1e6c70840fd83ee0bfc2a086f10dee4bb49248681025502e67ab866305c2053c0b4815b066e0bfc0388285026a0b8c13a80b91c7a3884706813903ee03f2095ce2d06260eac70e40fd81fa1c340d481c31c2204c471686f125da1a0205ccf570cc60b840a78169066e0bfc0388285026a0b8c13a88e91e4e39ac0fb8103017204ac37892ed01fa1c340e18e950d023dca038c0710046199c13a81bf024e008402e8e0301ce2f5422a843c837f38e40388135041e0a4401182e305c209d40df420389a6005a0dfc0951c06189c0d0819b1d72))) (q (q (ReplayFast.packedGroup 6 0xc3417784a906fa0f842e885f319d22f4c2fac67d0bed17ce7048fb10aa60ed46a445d1903233e46c685531b7d0df628a852107f6102c067848500e60bd4102881b003e07fc06d83e909ee148c186865f08aa153434284350762107c3ac86b70f421e642be85531066353a186c52310363b920fbc81b23e2021c7728c13061a154c73f81f714b50c36704911d1ffa44f41278a7681b7148c28a85210a3e35846c18d4317ea124c33e80db1af247c46788a69010e10e40fbd1392232093c7fc40db8a3e14842918cd705de197c2c986130d6a169465083b119e21a1406d41c18ce219ac5f14073861a01cc28a852108160354573848501c237641fd85230a3e13dc17783e903ee174434981c10cde124c1be86ad19b221cc2ad91f109b2334c3ce877886fb0c3428f85210a2a148c039840b01aa2b9c0fb85d1038219bc27b8693090a03846ec82ef07d20df4186851f0a42145429180730816035457381f70ba20704249866f09ee1a4c20782ef0cbe12a41f485f3033e10d41d885f51af6164c3cf45f58cbe0fa42ea8b291b1117ce249866f0ab613643bc86e10f0a1f3c3fa88b90be646820e0c4f70d26103c32f83e90bea351465d866b038234ec2ea8b291a8107060e083b1076a036c67345f58816035427b865f07d201cc36786710cd62f8c0cf8cc5157e10d437b83db076233ac2fa8d4a8d9f103c6ec84f70cbe0fa43798555033e1b3c66246f38de61cf466246f38e7a1bcc3db8cc08de717543f58cbd1576390c51d46938d2634fc65f933d1aa11a4e1f4866f0926217451e8d848ba313dc25483e90ba220646c18d970926154c37945d187f6102c242881b09ee0bbc1f483590926174438f87630cea1e1c26c8cf10ef247c43ce8d788ba301cc20580d5090a0d640708dd909ee1ab432f86750d26067c55f84350dee0ec42e88cfa8d5b0bbc1f4837d84e617da1accc3d06862de20fbc3fb0816121440d80e101aa3764177865f09520fa4039837d23e2036c37b83b1157e09cc0fb8ca506b2321c1a48b7886b313dc24986930bee313c38f8763193235e41ac85930df91a4e5f0867d180507de27b81f718021a4c3eb8d0f0eee1ab424984d90aa6156c6c246ad9a7e35446418555175a1ab20fbc4f70ece1f2c0fb81c117c2216a0fbcc7f1a9615540fb87bc8f9734ec5ef81c08ecf13dc33784930bee1f2c3ec87d70f9e1ddc2c98bb50ab635ea2fbc4930aa613643bc87850f9e468c2f985f7229d0df61fd840b090a206c06a84f707d201cc4538a931626217440d84f70cbe0df40cf8cc519d610d421c83b1232e11644f687671a961f6c1ed91a7157e1f921bec66b0aaa2cac63687bd06fa4cba595c5551c112c4e1f4885d1aa22c362aa8c3290bb19bc249855310b92a4e58684930aa62a4c6cb86f38afa19d43794b0d9cfe355c6b791969527154c5498df119f52a4e24986750f0e136463786e10fea1ab41ac8c26914f0fec2058485103613dc1f488a71b06350c38f876319e219d43c348a789ee0fa44538d851a7e156c335849310b9229e7f584f707d219bc24988a719e628f62ad885c914f19bc27b83e90f0e156c598478789261e1a439ccd71976336466a8cad0cd6124c2ad87878f0e1cc22fac41f0eb21adc3d087df10e517462a985d0861b229c28a852108160fec242881b081e148c27b830d19a232e4667866f0bea332c2ea8cc91ace28f410a8b3e8beb206c66687b719950c3645380730a2a148420580d515ce0fec242881b081e148c28f84f7152617d46968d611036197c6ae830d0baa1edc6af430d9ab20c341d880db161917d628a852107f6102c242881b0a3e148c6ec88a7152617d427b8c328beb206c0708d71233a465c2fa827322952a4e69c8d771ac619bc39e48a780e61454290840b01aa2b9c1fd84851036103c291851f07d22a4c5898a230cbe23245958b290c4e13dc59691ff0fbe1adc20f85d5114d2cb627b819f0d9f10d434783b10d9d2cae337866b1a712ca627b868f1dfe1f7c1d886c3086a18b4302819e962735bc6bb48a7961a229c2ac83b519c92c366ac83b519d92b9e091812500692a4e40d85230a2a147c27b865f23e21a1406d86f707622afc4648a9315ce34e45ee8d371a5e19dc0e04ae78ab235941868d769527356438f8d2d061a3572342c54d097e11a22dec6730b79183627d8a9288931a1430642bb88920aea1e8c52107a11dae323876a862703ec189418fa4fa063a56ec0ef1f3929d60738f6894cf0b841464039807239d2522c5151f3528fe2928fc49473133c6d64a2d86623d02443c511110d09a634682689037151440d4a2b892a30320e3c1c72475289e2a38eae84d319ac13447ad8a9608922cfc2f50b3d029e05387ac944732e46688559198d28861fd846a943703d43e64a1980b647f238bc247048a0bfc14a87168ca3152c2c7439d8ca20e72142ca19050a106c20b8ff2943346448c0841d1fe91dae327865d0caa1daa507c3b90a0e3eca439c87319410bce33d82f293f307ac40a499fa6c606642bf43d1824a0f4422143bf877e10ea4ccc59710ed25b67a483909183145c276486f8772230443785a492d7152c2c54917823612d2477c3dd07c601648e648cf919e36443088d94919f18143058d8e916f364c6cc86031b2d052e044806501ce3742021c24d03ea09fc07580430295) (ReplayFast.packedGroup 6 0x14b429c81ab22a6022c86790cb2192430c269847b072a03c4005408b80ce022c08385410de21be495e92812726062c081847b02020d748774103a28a0cfc8bb410180ce11ec269875d06ba43a2036c15f02523a7c0ac82ff082a01b41d780350202042c0d587cb0aea095c8c98133232d02360b0804983f61fd412280cd0f22012408187f500a207ec11380750bca178c107822d025d012604681fb0fea3a8c1f58051044e168c17f8ec7036610b420a80c1232a134c0dc8049231106e611d8131037241ca024c3950de2185c024907e820707ec3fa83eb00a2091406680d3036604a4038806d0e321a24167408d83f61fd412280d307d606cc094805100e201b4046868902060b3e27888c30cae197c13741038fea07ec3908244811b0c440fd87f51d460fac028822705fe3b1c05081b3082a083c1168075018217942f182d30aa2040c3a4808d04d20c649ae868e82073a8c8cd408d9d8e2edc3a482690d1e1f5c687919122f211ec0dc907b22ba4524081808d0e2e0b3c16683e485a70b4c83d919122f2466408181b909aa04ca18cc25914e10c460fd87f507d63b1c05088d485a7466c8c8917923321a9c26a8680838319bc0e04089811a022404790368597126c21a426f84de205a12bc25709a613448c94257a32213548cc412f8e9209a409782570f2618445cd42578df6182c3018a78825f1bec09741b38fea0fac0d9831904ae428a12dcae7088506ce12b81b30af207ec3fa824501c203740698ec7176e0fac05080850f220304216805100e201b411082270b5a096c1658311094615ca165c57901c20374069806d0bee0ca42b78abf144e08bc147425b83f601443fa8ec704ae089c2f18683036615e412280dd014202143c880c1085a138412d837903e215ec84e8dfd06fe423a12dc1fb1d463b1c12280d307d60284028806d11aa42bc2f4825b0e92321c6558559216d096e16985011196126c7d78c89190a31ec64186c918d9095e0d981fb0fea091407080dd01a63a8c76383eb014202143c8842d00a201c4107822d00da05340a3815306460c7418f8137027e089c41080350bca178c2518da30aee095c12d826905a61a3c3eb8d0f0eee0d84165848f092631ca1b0cc89190a320463d860b1f2d0b2e26d87c71925096e2bc874918ee321c37084f9233d095e6fe85791d3211dc0da825b06ca3ab469541b383f61fd412280e101ba034c76383eb014202143c8842d00a201c4107822d00ea01b440c82270bca16b42f181b3029a054c191831d063e04dc09f84a3006a368c2bb87a906c23a640da825704b6295427e8a6884af0b2c12b871b1a1e0d9438f837c86cb09a43864361992e325464c8ddd193506ce3fa83eb00a207ec40c82270bc61794122829505fe3b1c05080850f22083c1168075077607540b88331044209d484e8833214e03c40d781b303c6096438586e700121f8c1b0836506860dc45d0483386fe429a1ddd0a302ca4232024c4ad00920eea40cc1fb0fea3a8c7638bb7014203040ac814702be4284843806b103242cc84e9099214e11ec078808d035e3dc240cd09f06fe426a3fac0510fc915ee857857b211912969bf828e89471a7c33084a5094600d23f2c1fb250d1f6e09481ad1f5a06ec86247cf89fa141c52a47cb8f5212ac2bb47bd80a2089a3dbc58f038a161a3d7c30105f6131a3cfc4670f9917ce02b8226840f23641a4820686af0d1c1a1892c836b34046c38d5309f2349a0d9c37f0be506ae0d581b3035a06e485f41ab86ae06ac0da908886af3db4840403980fe00e401d900c8183109c1ab85cb006603040668244889b0e2c1c881eb08991e765c5855b16e11e662aa85531989056e0ad91ca8f0f14242838abc8ecf0d441a78ab28ec711ec3d74749919e22da388c08d011240d237ec0ed01ce409a30dc46b00c611a2241c4830c351bde2c88ca08de7072c93246e1992232aa309c4950a2a10ec52286e110d1043628c813f02e2184c01784a1021a112476546e1873e3aea367c4950b9e14545228ae7073e10ea356c50723f103e607c823c8d27006c7ba4685866e05c2145c091051519f64d1850912fd194e0188021024d17de34485f68c2704fc0b88f47009e049a0adcebb118504d6069813f0a2e28ac60e84d9148a056c1cf81348bef13c415cc62305720e7209acabf026917d6592895f023630c22f9c1af01e20b447bb81e28ba3478c17d41358d124a2409a45cd81ce1d2226cc49511a112a632e846287cb28bc51a8ba714610df66bf8d83174e362a103c35112c1080e10182068413194c32586590cbe0f920c8c71106860d444ad40db8322132a039c51f0a2a148403982f501b6082462884f70a3e145429083fb0816121440d807305ea036c10485cd17be0fa48ff87d70eee3104186c4930ab61362104c4f707f6102c242881b1bb20fa40fb866f10ba1a3c3eb8d0f04120c345d7834315fd0c36687830d18962c5c2ac8da5069e1edc6038aa90fd6311a186cd0f26ca0d7c9864209919235cc5f48c4506be47ea102cb73068630da0fbc1f7162a0d1c48f41f786a20d0c4a740db8a2a14841fd840b090a206c6ec80730412081417a81ff003e033c29184f705de0fa406d830d03ee337466185f5179d07de28a852107f6376420580cf090a01cc10482f5040a206c00f81ff01b60fa427b852303ee)) (q (ReplayFast.packedGroup 6 0x23264648d1507660edc67a48c9876a0edc670435d89be0d7234dc69f0d351a6634c8d6d0aa63532463c6991b01230e5ff8690809f013c8e148a3875213c233bc0970122115c45146218cee08cc31047998d421a7c0028f810f31230606583769097212c89d48b9a2ba3fa420e915885cb15a42b382e490e721cc43c467b8cf608cc45c46d98db229da45dd1751fe210648bb48b98872188245bd075083241da05fc0bf20e9229e2ae8faa914300c41f141c5838a38fa449c15b098d22462cd84c690e701b4127853290bb070c1bb483ba15220ec7e147c999d233ec2ad8cee8d4f1f24353485b89ba22ca425cfdf083a44ca268c9f113d2279c6ea89f2802313448be90b5227e0c0c00841b39b76449c0d990f880bb01741f1407b853203bc12882d727a601ea424c3091fbd1e66237844e89a31344511879919b10c26184913483c703b40f1483b883242aa26ed16709ba3fba2fcc6050c0635321c4c3890bf11b66523843914c5189e30192e08bf335046c4855b0c4d0e2669a86d90c4d0ae60d2845e827b0e2438e83d50a9a3c142378057057204f405680cf178247c21f2c7a12486328c72285f885770aec1e1421b93aa086c1f248338a1616048f491a889db121c2764807900e3caa414c5ff0525208629083cf1033131c32d8442902f18b42c0857d0c623d4c14e81b124d90c8e27e8322900f087c15c47fb8a2a125442447f58b2a184473247f18bb22d2a097c9630b2a184409787de8fcb151428d47e38fc614242818b5e8fc72cf427e8b3a8fbb2d7c59d83ef16cd1f3e2ff87a505251e4e3c98b5f0a022d8a3c7c3d504750aae14882ab0525131612884c488bb0d44463432988ba1d541098a8082b7165c0ad430d8a0e0ca20fdc6750619008e0fd80228393072493242bb8a8e0aea021c29900851e1e03292a68dc303bc3c746218c221882171c5d505c5060e01e8182853703c414d4023803e008a0cec24f033914162828ab90f0e142c56146978dc2141c2808992887b10f4234431d86e20c743ef428985121a5a3e5c1ef0f591c8639088f7068a24523e3c35111cd1efe1a889028f4f0d4c548479d83de05da3c9c50709fa2dc238cc3510e3223e20c4c18907e51e260bb810902e915062a08a7b12cd131614c8bd0877f0d9429084c50a420efc1fa46e78dce141c73946c98d92299a299cf851f2214cc85d45ad928e16b234cc6990aaa1fea3afcd1f0a0e36023aeceeb12b11d463a88345068629f23a8ca9b069e2bd2390c3530e370d1c53f4719869e2c6a38bc6c90519173e38c871a81eb03d4147410b82162282185c515092a153418583f50b9d0e3655083451771062e0c5871706a624aa0aec15d02c60e3238fc13f11811b3e25086ce8b7f0f1c2df471b960e2a4238cc34f06862ab238bc34f15611c360f7834a8df71fc450646f9819a1f322d2c7cf0b4916fe2cb83db0b7d0c968ff87d90ede224c9af8d3085d30d941fa82e8825b1464096413b86620dac09d83248de330a42808c2a8dcf344c2808d048dc322ec4cb46cf8d123c62364c8e1051d1b1e34484950bed1a9e521838a82b716640ad41f1819e037c0f8469b8a861a92341c33118ad1a060f782248c732ba41a28c5a8c6f147c512410b892e151406d810b0995185e30b8343069e278230bc9f7068a2772305c0cb019e15ca2fbc6670cc21a8426245f38cce1a7c24b8660831f001c0c745bf8cce0d941f245ad8f12342a2d2ca490a02292a2cec5750396132a2bdc28d0be60a3a2b7c0191df51366515850f07c213622b1c83b172515061a68351165d13861b580e289b7143c26c44d383de1942268ca230aaa156c65d431d8c0a0c72252c0cd2389115e81f916b08ae458a251c0f705d9126e1a8893489270d444ba447d86a225ba165c0f701650ae615c82ca88f70ae4251426f857209ba12dc2b904b5113615c844c88a70ae43674135857204d2209c2b914310fd615c8ae6821f0ae4087421b8572086a1f8c2b90b390e8e15c83a2862f0ae418b43e58572337a1e1c2b9157d0f0615c83c087770ae456b43af85721a6a1cac2b908a50df615c87dc86f70ae43a842e585720b92071c2b901c500d615c803486cb0ae424d4361968a0d444bb435d917e104a19fc35112910ca61dc8a0f0c6e18e43d385a486472ccc414431f863e0d141a18a82863f2a9c1a78b0e863b1b0c7db862e8633145c2c64311996a39ec66d430b87862122184c41922650b4e2808f92859f09346d742b985720c2440342b9868e0d444254295a1ea44941298fdc84af1064875423b8a8a22420dcc5490b0d06ce1298fe08357242456c8a8e831724341a88a948267181c316412f8d763992083c23318e9040e21c8cb08203013c04340b786161b1a036c06d0b7d02364d989a70ab62722045c7bf16ca0ecc5aa406d8ac606840ca9010809338043ce8b7c801f131435083f080170dec00583f70bfe1292005c05103f6002c14a92870ebd002e02881fb250e03040d9806d0092057c0468159085a10540fd80a107d63a8c17f917122a6459c23e81bb09aa002c09880b701e21be495e90ef27260402005c3f5001e002a036c04902be07ec028806d0fca3a8c8b8406d80a207ec943808d0092057c1f581b3025203040fd82450bee0ae407080dd01a60bfc7638bb701420564216841500a201b450b858d0aee) (q (ReplayFast.packedGroup 6 0x1bbc25a81a3034e117c2c08b5283af1b543f086e50fbe1b0c416882f11b6041c1a985070c5a18c42c086070c1207640eb923485731b5433886910fbe1b0c15c8465118a1ae41a3845b0d1a37a215cc4290daa19c434887df0d86119446282b90d73378449742b987620d1c15c845b8bb22c7215cc69100ee1f643b7866508b62ce4284869b0571116e34883530fb20d1c377845b14fd18fe34887d90dde2d5c22d8a90885301dc36a86710d221f6437789ff169a1efc4628b670bb2116a0bbc42d085205dc3c482fa8b6f141c40b43d18f7e0d441a7869b07a116ce1a88343126111f6489834715e9119646d834713ed0f469af890486c31a4423287d885732d349af8b5084bb0c7c28487be83331a6c48b407780ee0f3c0cc8077079e131c41085990b36210c1fa4199898e196c2cc859b07a224540cc425586a223c20d2cb1b14f90666290825a820f09545024077820e0d044e481a5033201dc2ea8edb05c2097427b82b3071e0d5423e86710d221f5c39d8c7504660d441b0850b1eb10ace50d86b9103109761a0810700ee299c1598edb0bfe069417088a9114a066413a89c9036614540b4838f04ba0ae41a8893b05a624f212ec3550d2a1f5c39d85d518ea08cc12e83511311097634a87d70e760d5463a8233056a17541a0837904ba0d8405883b1112209ca12ec3511eb101de0cc89c900ee097423ec2b90a16126a15cc351127d097603b819913920ae412e850b08f90ae633886910fb21bbc03b81070332272415c850b06a2116c4bd42b98ce21a443ec86ef08b60ae203bc0770d2a1f7c35b81070d1a37a41ed814305660ec40cc81a50b6e16cc23e45b786a226322d9c421074a094c12890f684bb0d444c340778d2a1f64377810706821a346f483b1033206944e483790b66097424d86950fc21b943ef86b70fb21bbc13a807684bb1a3412e8bf28b671a543ec86ef0d1a041c6f483b1033206941a0827506f216cc058835104ba25ea058c6950fc21b943ef86b70fb21bbc03bc8330afa108422f81b100ee0d4405845b39392041c0cc86950fb20ae433884658dde116e22d82c1143d116e34682ca85730d444e24199834a0d0408389c903322be45808af72352142c3ec86ef04c23b6c53382e1114a17fc1598aff03660b4c28a8afc84c31a34584825d84c20e920ccc9c90682041c33886910fb21bbc921819913260ae42ea8a67114a269c12e89970daa10e42d942b993261a344d98a1f04c30b041654199834a0d04083826105723b6c53382e1114a17fc15981b3115214540b181690c7e20540e4819912420b4c48f41998332068c42f904e8573098433886910fc21b943ef86c306820de415c892b1012201440b42b9820e1a346f483db02860acc1d882610ce21a443f086e50fbe1adc0d282b916b2214c59c873d1dfe160421081b108f201dc1d286e104a643da15cc68d1bd20ec413086710d221f8437287d90dde0ae42c042cb85260264728845e84c3272438241a5834a0984140c34311bd09861a881a484ab0d4447641a59392098450288a514062c3450841079392248c0d2810710360d444528905161a24420d2c34f020f041c16589c90c2e09545418a8d11ee29f4419845b0baa2a442328233034a40c212acb1b1392041c30b85b70d2a1f7c93582cb0582116c2ea846506a6249c4528233124209541698281123e1454819445b88b6267a083c9c912460c7c3ff88010682185c38d881b0d2a1f5c39d85d5106607541a8838f11f2242c1aa81068e371c6c47b4801869e1c823ffc61713920d041bc880113ba248c1a7818b0d2a1f8437287df0d861ffc55549dd9246267e34a87df0fc2062c36186e513ba18c488d8e490b02094c47b81a51ff6370c82448019392185c1a0845b069e206c0c584f70d2a0d3c3f086e50fbe1b0c1bc87ff86a21ffc400881690372724555445b89ee1a543f086e50fb21e14377818b13ba16042be8e490aa223dc54281a508b610cc28a881b1512267c54549dd970e392454649d58422308a4e4c63706811d9e3b38720938f1a342f747bf8f7e2c824d9cb870a162d1a4c9cb530a162ce2491c31f0a16264c483834f1245264e1a98992934f2d142858b84932f2df42858b3e93270d445464975a6be26f22e6c9750a16383a08cc1190b9925d65b885031681245e9af8917140523ae475935f11cd25b6214852a92cf1a2433084f1062a0012289c1430a26033413946f99e3e1be41394961918a2a8a4acc7a5173a1d0a464c0b315b623224a3cbb7115124e6284935e905702440d9833d1055245604a814286fb47341be8650921b1454440490391e6291c04e89f091b306147ed824d1fcd168610085a089f3313c61784f918790a2602b82888a6b05fc29a48d191ce266c734893885b70b6c31a48cf83aa25b2462cc2d0d6639a23c7c8c51a2904f63c7813c91930b2c31a45a58b4a29a452d84f914a1231e4e389a109f226ba163c2c70aad225e6818d1d07de32d2188c8c90621097e46b8825112e211c457825f1199043e35c858e821300d4087810909dd02b675a80ac906b10b421d46f18de213f42838c3484af095c874481d99ba32bc21c8cce8aef12242bb46ab89f626821d4c3a923ae397a34cce9b18c90e261c486990c061aac78847c38f86207441a47c39a521f0c69246998d32231a0a1c1430519) (ReplayFast.packedGroup 6 0x97401340079bd20b7c3a180070bdd009e01380770332165c3b382df098e1f343a18175000f0a4404a8597098e1a1c332817d078e0f0c78f937f0be63bb40038261041505d63b381990b2e131c01382df0f9a0a4416c8e2304e501b60368bbd10f237d4299404f83de04fc14a8517009e05d20ccc0270d1a1d9c17085ee82cf030c29f412f89563d5429d402780ee009c2ea85970ece0a3414984c718861f3402c8a1b025e0f1c0a2c3c326fe1a1c2f980cf1e3a051430585d310d2102a0a2c5490b16163c2878e7c825f388c37c402780ee1a340138113866217bc1468615033222442ae4027804e044a06bc6130a8a06ca013c02701ae01dc097814482a315d42448634828b0e2c1c8814503d607340a8816712b2056440c4167841a209c0b384c71122196c2cc8ec71056096a0b3c665097216ac260831b02e50546332815102ce083441384b70976118c32e84c6839b19343278321104e131c26087a3097605ca0d9c4950a2a1a2409f8570828b0b2431a40d78fd2035a030ceed0009009e03b868d004e0a3419885ef1c9a157430a40278d1a17bc3468077025e393413882cb004e14ac46481b30cca131c32d86550cba193c2cc8463026e0e2c1c881cd029a05144158061006906ce3468077025e393413882cb004e14ac427833d0b5617441d8866504d2256434781730fb21dbc1c58367039a0c6c0d9848d095e2792013c2cb00ee1a342f78331004d044e0c8875d1c6e173a013ce4d0cca28b4765865f0cba0bdc08984c70f5e009c2a78a331d95009e09f895902e60d74447856b004d0b2e03b82b98662315214ac1ef0a2e04fc0b8426189721a92123c4f70e1e1744198871283af1a5c1a386f0834b17443ce41998526286c1c8412f866201da08ecdff1bc1041e1a186f0816329946f0407780ee02c4130811d033202c403b87c70682041c0978edb0bc608bc170811d033202c42ea80771c9a091c34681a506e21f7c1a886bb133a1fd44cd41a599c617543328d1f1a4a32dc119869b1a12346c21c8294833302c408385d500ee19943468b67169a178c36d869b16c21b5421c8cb116d904760838077016239341a0812f1db608bc08e85d506820664473411d86a204720ccc2e103ad04be03b80b10f7d04760838077016239341a089ff023a1efa058c107016204bc0cc85090bc6126a0ccc12f00ee02c408385d51c9a091c1a0819905c23b6c1178351057223720ccc12f01621c62097c0b1020e04bc28485e315ed04be058810713ea01dc7268341034a047676d822f059502c60cc8671068201dc0838e4d01620474097868f0fb21bbc3908edb013208bc16589fd1dae27ea165c2e10baa075e12382b88333178c083412f8d1a178c36d411d8162041c09788db0baa249c11986710daa047434787df0d7616f4497412f816219c40838665023a1a3c3ec876f0bc604bc4fe89fb07660662097c341020e02c403b8e4d023a178c2ea8247025e0b8476d822f057104be338868f0fbe1aec3ec876f0daa232409787f50f4d04be5ae8a9916962e6471d809d04662dec28b9032823b1b542ea85090bc627ec5a2823316960dc435985bc816301dc0978671020e1754726824706820de40eb868f0fb21f84377876f0dca0d442f180b111ca23b447183b3096a16042be845f069e047471540b19c9a0de4165834f06a223fc4838901076602c20ebc1d7020d0b2e1708edb0bfe0ae645481b302d20baa0ebc5090a0e178c249412f820e175403b8341025e075c1a08077020e178c338868f0fb20d443eb873b0ede175472682470cca1a6c15c82e11db617fc16581b30a2e0c940f782330e822052192c98912ee0ecc19242cb91ca238c1d988ea85730d3c47f83d1076624020ebc6710d1e0d443eb873b11ea274c119834f18ea24440f78355102904be2ea850906a2178c4bb88e312f204bc33e4107832201dc08381d704c20b2c1a88af90daa0d44332869b15fe124421c82b907a62c1215cc5970bb2131c15c8af68597250c49b86650d3624f4248843905960f4c4a042cb8b2e1764263893505730ec42848e2683af041c03b81d704c32b1c57d41d783ae041c1a88b010daa1d4457c85070d2a1f7c36187d90dde09847dc85d91609075e083868d128624dc49f85070d2a1d441d287d90fbe0b0437786c305963ee42ec8940820f075c1a88077020e19c415c410783ae19c434887d906a2041c3ef86bb0ede19941b088e5131639a44c485970bb21a6c263896f130a0ec449c436183ae0d4414086d503ae19c434883510fbe1aec734834312ae17641b0442983de29ba1b0c1d70ce20d0c1a7835106c223ea083c67103ae041c1a8807705731a443ef86bb133a26044a988d10bb20d82083c1d70ce21a441a887df0d86041c4c5862d0c0a2642083c1d70ce21a441a882f10fae1cec7a687e10dca1f7c361834106f20ae43fe85b7020d0ae60eb86710d220d4403b82f10fae1cec7a687e10dca1f7c36186bb06820de4346834f05720ec422d8e69085217641b089070a0a02c61a780b1063d116e4e1881f0b6d10a64e088030b6d0ae6338869106a21f7c35d8db70572270c4e785071c6e276215cce6903b30d0c4ab41d78ce21a443ef86c30daa1ae436a834106f219c434884290572075c462834708b61a4403b83530d1a1b6c31f859710c21f8437287d90ede))))) (q (q (q (ReplayFast.packedGroup 6 0x17941df8c8b0e921ebc3e1800d17fe1a4441187d70fc211dc68786e5071215f20bdc341038605ea117c5b10d4211ba113c549098507b662c8343172d06fe33a86051b9906e6076872a824f341c67783b3199d004e0dc8013164e049c2c68a1b044e0b7c31985e30526179c260911c837316342c38b27024e286c0f782270a8606e431982df0bc60a4c21f85e705f6130426b902f20d2441448181bf058a1112009cb270b0e150c09384830b1a286c11382df002607b416f85e30bce0a84260911483db163459381271436089c1174013882a15e4267850d0efe1d3400987bb03da08be319829283db178c2f384c10ef6442a093c58d03da1f4c593822705be15e42f181270bce10c411781650c660a4c26091092222441c88784cf082d049e0f684870e1a30141ca80e3056e03d205fc01b005220944578863117a049c08d80be844f18cc0dc8b270b1a178c18d82230bba0e6407a81fd044e0144218848704c5105e20b8a390ea61904286450f8a5a15b2282c445152d13062608f7e89af2d6c5b58b7f1cb62e42260c4c1160635f454b44c194d62c0c57144b78042284c2ff8087019e48843cc435f896e1852179c35f05e512ee59e8343182d0cfe2f184bb067e0d0c25dc5e3088112e628f81b8896f27e419b44b3843e087401a44af8d2e231a126c0f51029010e0fa8043049a08e2194c3290eaa2cbc1088ab689572b145268b648557017c02c82aa895335ac5f6823314c511e633291ae85070a0c11140a38b8a2b2a009d2a90e9a135423c80130145126e06e80cb05d910de070843686cb0074450424586ca110a0ccc42f10690336327819881872edc12280c3019a1c5a175c55505d502ae00f821f01563c7a0a3c6890786051c01a44938b360874263448d8cb605f41b240f581ea1c5a1f1ca4507fa0fd21e3c68907c50ba62a4851f05d20d941e3843a88fb15247b240238186008c122447b96fe24b454b8b5b16461b5456f853488a7152422944658b2a14c2231c4970d3e199c6908dc888b3155422c445b8ab211662be89b910790f664e6845917250f161e283d90785116608d8d16804f18dc01344459592046c4874413815203fa201c7c5119e16021f1c2f71e290f4e45b8fbe85770aec23d43d1876e2d321e0c48f09f6278a1abc35716460d444ae43b997121bac5b543a982fe30821b3cce907de33da0cac19526c50ca62d1832882e317fc043805308dd040609f8f47020205c21b0c01b005a0f8c236435d81ba037c314428b812a0a2a1a7c4250ba50cf62f885e9080610c2192c413063700cc3fb4271844606120e9c1d3068104861a8812084bb069413941d38daa097418d83510ce2164c1a181d311bd097612e827104ba24ba191c35112890c861a38b16863716cc23e42eb8ab2269202ac05505550b8e337832285bf06141a042d994022a2426b8b74809f07940d94027804e013c62a422f845e1f3421842cb80621b3a04dc69f23c23c340028485060a1a840e8809a801b170c006400f8cce003a15cc2e10d910ace15986cc850311940e6c351050106160c281cd034b0d441a1895e830b0dc43f086e50fbe1b0c3ec87a1039a0de403b82cb034a0614159835106861c240c8881111be08542d485a70762045c40688170a0224344a741a58596073415c83710fc21b943ef86b70fb21bbc3d0835106861c2446f894b034a08544a48aa50bba255a15cc2b903990b2e0e680770c6e0616159818506860b261a8894a830b0dc43ec87a106a20d0c38088df0a7a0ee40c242b980ee0ace1a1835112a90a563388bda839b0734139c92f04e30d1c5924261819a23041c741cd839a09763b383710fbe1b0c36a825d041b083436a425d86e21f7c12dc2e1129a1af2123c969163908366f0819083d7246c1a38b1083af0b8415c41cd80ee1b320d2c6f70a1615f41da8e850aaa156422c8445083d061631e84b282ef137433b41678cca1a7c60484971196167c2df41478282118a02ac0550a2505161fa823a8227125428a825a80ef01dc1a0410d90f62cda085c18511b23f5203bc0070bb2001c086807702ce0dac08983310a42042c2909213079e199441084c7024a048c32e864f0b3606641d481470861043603b8167000e05dc1c28381021a09a416085e3028a07320ccc65b0caa12a20bbc1670ece0a342ae859b098e01dc19880070ece0a4c50d817682cf001c0cc83cf0bb201dc198838b02ce131a0ccc0070bb2044c03b81a50332075c1988c6b241602820d2c0070bb201dc00385e303320b040d28269039b1a3c3ef86c30c6206420d2c33118d604fc9058e351d3e091417b84c701a60f020ccc8d500ed044e31b80070bb20b2c1608077000e044c2f18027028b09a40c885570daa1f0c27e85f882271d9c00385d905960b841608113070a0514335866d107e2e620a2c68f0fbe1b540c886c314de18bc3018627068e316a089c68300ed009e19881ef0219001e089802700ee1a340a282e105be37a43e687430332001c123419980ee009c27b8113028a0b843468de905be1d0c1988637034905d67408ca90915051601389230c6e05d2089c199004e13dc03b868d039a0a341498113012a0acc2cb85d505c605f41e381450f99073603b80270572248a085ca45036622fc085419982ea009c03b868d052608bc27b82b90e1e091c09f889282eb) (ReplayFast.packedGroup 6 0x7b400383e907de1c7c1ac409d887231a431d8918811f02fc02b85e119c233bc24885d503da022467c86110b2a291c3398b5b011e2f4c11982f10fa1023e2f08057004617540168caf06ce0fa4003871e811317845d24079a6be13dc2c640238baa00b40118391000e02242c68517081e01e402b841102ea00cc0108444811318d403cc02d000e0e4418c80a28047001c02b802308e2113c06940238bc2175404481ed017e0274016800700ae0e440118633019a163403c808f103a1b6404f8e93019624a426e8849016a055c0b18251053208cc7e080b91f79032e2ea82671c9a3a8a04fc5b11c463a8c0854079804618cc02b8bcd2319008e05f85d5000e015c1c8858b0c6a008c03c80cb226a027c05a9192813f037c04f90ea81bf0a9c70f918f26f63bb204fc0ed00ca15e48c68eed08a2113c9bd82890062037c82287111f061cac0cb90ca80f302747fa80570bc2022436c802d103a02fc2ea8635004602740038079125244dc2d8824f222d01e61c88057017e175401685e101124654003858d0a2e07b404e8579016a178436c881d00f202a42ea8635004603a415382a905462124897911f0b6216ac8f1809f03921ebc43940e980ca39fc047862b265a21c4357869d01d2156c30e84390f9103a66b886110abd03360668fcf01e23f9a066c0ef01da436a05ac391036206dc0de81bb2182438c84581111de5022606680cb00ca015c03b85b1000e0e443159193011211d431a8add04ce03a48bf91572262439c0478251053206c40a59233208209d405a40e995ba11d401f913522b6463487582510532023c0d887868113015c03b85d50c664dec52180891c3e44d2044c39121d6001c8c981b1072243ac06580650af2033402b807705124dec044800701a606e41c886fd0dd21c0c1a681e281a711d48c940cd8196019402b80770b6202fc2ea809d000e0e442bc8bcd08a2113c2c5937b0512290c01980310042038406f84710e224d3c7c1865309d60dcc19f88bb04ae0c2415281af0371032e04e8ff4817f001c25c40b386a22dfa054c9d7137610e44c7409d805a001c1c8809d07ee16340b58c55068102762ea85e100ae01dc0f6802d0bfe001c1c8858b08fa16340b0851702d602743d187cf23c63a040658f8304ca23cc496829b121e0844884409d800e0e442c5858d02d6055402b86a10baa178403b81ed1dda00b42ff8665098e196c32780cd1e7608bc894402d800e0e443d4400780ae394c01681d1000a001c2c18826800f00b42ea835d0c6a178401685d506ba001c2f187ef0732015c2a8841703da1edc1b5854911fa02741f79194805b001c2bb802d0fd610fc04a409d83da33746578465199d02562bb8634805b178401685d503da0e6402b8007119202742a886f308f602542ca8343187a31240748c26813b001c2bb85d506b900b61a085e30baa015c03b80071cfa02cc11e83cb063e18d41ae8576800f001c2ea802d05ca0e441c781c30c69025667c8d7118be275c576809d02fe4072016c0070696159c2b48395005a17545ce402d8ace15a41ca805701c639dc38b40078732015c72985510cca00ac04a801b005200b404880c70bc2178c0438007052202a4352877d0b060f7c2ea80bf1b3e1d3c14288aa800f015c72985e10bc6001c78185d501a618d2003c0c7012a0ae4048801b0056088400388cd115e235c4208863104a27544234445a69e0d021ccc399129a10fe20b85e110ad008e1568022873317844a684170baa07b417083990d31105e2f180571ca601dc20b828907ee02a220bc41705c20d0220bc5d5063f015c03b92151d760fdc2d888270b060a1418f439995e618441a389d686d70e646a74057872225ac2a5866500ae175434d86a50caa0034263848106d5015e2a586650d4a003402b43cb8d3e346c05443bf850a05a426e43b9801a209a0baceed091605d43b584c6873316541cc8d571cfe184464f43998ce619e46ab439183de0d02069c0d301aa18a21c4c355169246ac9b540ad8cca20c202bc5b10baa11bc02b80ac842f2a744fa89df042e28521b7cb1f14da2b941088b9283b713047684105820a02dc0ed832886d711ac75a861a864b386400b8ee6858b36746d588e91b9d009e1988026857f1814360429b935e0fbc4be4231823626fa109ca0104262a22117c457148e08cc5e941c389123b0a0ccc67f05361cb20c7c59d0ad905ee3c983b8823309fc08c415997ce0c920a6c4df014504561d88230818b003423c40a9800a063c951833a801b1a8400680a90b620a1c23740a98caa131c1e587cf1425003632a800d098e0a343d28a12801b1a842d8846f018a070c99d817b0c0218d411786010d3e1a842d8846923c202a499d86550cb2193432b85d3001a045450981650bfe05343c88199065617943e1836f0e92315441185071eb9045635084690c0202a499d846d0b86196432b82bf01c6111c2598a13029a056408a41c38152070c062ca130bfe17642f180c51f51070e0e1822f8016284a0e1c69f0d4216c423491e12676195432686570c0218d42e9800d142617fc3c881990bca1eb43e187491046141c7d0417b8d4216c434f80df02f600c45e0846882f7037435085b108da087432a875b0d3e193432b84b3045e4cec0bd846906820e9c1c8838f1bb60d541b581d109ea12dc2c585d90bc6)) (q (ReplayFast.packedGroup 6 0x61c23c4173800e06445008a89068a0e4c61d40c19ad22a62013c5d90fc6152c00787d90f0a1dbc0138b7b16da4d9c8f28e452341009e0038191001e1f5c6878ded0da9003e0608027001e0dc43ae41278a163aa2041c21f0eb601da013c1b3027e0cc401381270d2a13dc348866d0cd20dc43468cb70ebe101461285d910fa39c424e849f0c460e74182824123ae020c0b982fb0679049e06081b3024e1a540eb819c83670dc43b041278366049c34a41b38366003c34a86910cda0dc40dd850b0386177431c41c3815a2b020ddc0ad15c106ce34a86910cda0dc43468cb70bba1d7a0cec4f7000e07bc19884d31e8e0b7c00580511d1e07fc1144199909a06620bec84d102d000e426800282df2134279415b909a1ba20acc84d0e69051e24485648287458c2d8910c8283058c26e413b97ea300c3928bec826b17a406185ea80c3003403041258f360ed41e8410f8a4605d2084c109068606ea084c32112410406080827b04fe3c4a080cec904f23b3207ec2ff033903d601a87bc81af4f4c04040d3868613e2063c351095d030e29481748183052c34a40bf8a4e05d2056c2750ecd026e1b484e080b3101c2f74035a72a0a4a014c2e1049900760e982b2801f003c0028029148a14544348485003a00d420380590d3e2f2c1828c8f03a213641be81350ca1016652284070d121254333820117ce0fe418b8112806b21a452284850cce184c20686a11b6100764348a45090a145409f800f000a00a434484950cce1d9422483fd0b42195434f86a101362f2c06385f6801f291400e8423001d007600e8515027e00a434484950cce220421d81250d4230140a180bf04160fd2007c01d10d229142428515027e001401484950e7e3d84349839f07ea00d475d800f00b2014c6fd8293075e05ba00ec515148a04fc0148689092a1d943fd874b07ae00740af80c10655015617085f0803b301400280290d12125425f84f101fa0e7c2a884851d760f8400e869f01362f2c307828d056a0c140e8837c803b1254333801d0435001601480050d8a015409f851502b5015602a8029000a1b142cd84950d12221c1e785110a3a1f940a4857101a20f8a02ac029000a1b142cd84950159001628a86a10a3619540be800d0d3e00a424a86670d8e10ec654800500aa030c4b38315081203f404d80c7860a043c93e40c38676486c04340558d42184a014c3330051013e36a82bf032100a607a865d005201540be80d309b6013c17a8a450a2a031c2ea80c301ae04ec1a040c78bde101c1e180c70e4e0cc408040f580aa00a426d82f5110e03d41f140d380520bd4069405580520bdc17a86590d12125433387fb121a056402a40d38a9a11b418540298cb21df406982f505ee03d4014803481eb034460481b281a70bd4155404f85ea034c229804f01a619643c084a503e221a410483bb01e9013e452804e81a7034460481b30cb21df2014c39f14890076018801d005200bc34483f5028e05048f183650386078c0af816301a604220f1c4a105ee00bc76980ac83870074014802f038600343ea414182821a2428c84231ce1051e017802900620fd40a0801d0d12083c0a3815f02c639c4084842301a705043448e71090a128417b8031003a00bc1b282cb1fc6034c4b24147828e078a056c0ad1d95078e0a083c70062007401780290d1239c408484850ed1051e17b802f005200c4250801d0a3210040b08665067602b40a341c38cca0f142d7826e837b14647cc4119899a02342ac811883770d444a841b9868628720bac33502e9034e069809b114e2f2a0dbc343187104be097821316e504be10a812e835f07a43f5419ba30e10747fe419586a207620bac3c9085505561bd838e8297049c4e481f709fa1bfa083c10702f504be1088ace824f1c2428081f6802b049c00a808d06a62b3456a412795a60d4c04689b10233154c4de401585d60d4c00a411184a60462085d0ef1fa210748744103a086412420e8fb481e31f040758fb481d306542bf40e78ce238ba06fc66f194d034e1d3847f191e1722066c2bd05b5032e27e86ec817f127c45140b98a8604ba05ac34908b902ce249880681530b8476d8a670bfe251a051c5b10f3e3b6a04fc3eb077a299a04ecde10da902263948b1880f315341dc403981ce297c01c40578a863b02016c87700ed008e22a82de800f199434d86d500ae022405f85d5005a001c1c88023068e0d4403c8b1d0fb2258a047c02b0036187a03cc76f0dfe11040f58b17076601e2011c089017e175402b80231302266c4ca81031345008e02b8089004602fc2ea802d000e0e4404786df0fc20dc44e9867d2405023e047809d076625fc4b9810312ed02761f4899112de23944c4850907de480c4c187df0d761fd438f8936811f0274047867d12e902764bb89391369023e2ca861100f225cc2849203242e1f6492185fb06722542044c0bf0baa1784016800700ae0e440f68089011e275c4c7897d134226ec05483b312321ed43b88078811f00b42f0808900ae175405f81ed011e027c36a809d1a0e294433d8bd8813b027409383b3087229043108bce813b02cc3088595087224643f3809d0f72066c1d6409f8bc2175401183e9017e00b4003809f0e3e225a04fc02d0bc217540f6808900ae1b543088595013e333c40e83a90fcd027e2f085d50046) (q (ReplayFast.packedGroup 6 0x63421e40a18c86192c193836c80fb0d041c38f5680eb1994331866702f6169409c82150b5a352202ac66310ad013e332866301c63d2a015c0a1027e00aa026cebd1e163dcc77380ed054a013a015c0550142013401586430c960cac1c0853680ab028409f802b0b9602840268649113601d403e8055066236e202ac6a30cca198c3d2842f00aa17fc260846f04e101f601585cb014201343248331037a3b441fb8db880eb192c02680a1020e00ac2e586650cc6192403a807d066206f40b68ed100aa4dda03ec64b009a0284083807d0209041e1c3838511190416050804d06623aaa03ec0a1009a01f41988e5680fb03b401e802b0b9603642a880a1009a0bfc26686650c96198c0d6813123b21b4403e841500aa13041b787f91c6902de33286630446076a050c6650216088c08380a1009a00ac33186670c92049c08284c104e2074c255806f146e1f2c2a880b70a0e30ca082c1051da1049e33286630a3217c2085c10b023f198c1ab41198d4605c2085c04d0cca198c02a802b0142041c3248519146e15443a786d50c0a0642083c10703a619942b141078cc62e92082c4cd0cca198c32485f1089214640a4832481431994331801904463b8c05084c081c707840e98202809b038c331804c820703ac33183370cca088c7688329042e0dd41b7835b1e9503ae2b7849a81c7192c07182af055a37ea071c0e3003247d475c866504463b8c8fa811f0cca0412071c02b0c9201bc20281bc80571994331802b0bd1033e3328282809f07d412782370f1900ae3328019044600ac331804f003202860e98665035500ae01580190c963a3c6fd833114c1013e2608ee280570064015804f0a32026e33286630bd900ae15686430c92028407d801f0056021c12482e7027e482c096809a809f0ab400c8249009e192c7a3877510d9033620a806e815f03ac13f82d08157142409340a38e12150438a830d040d0236292843080f313dc346815f0886041a034c119011a0bac4d84061801e230a022c341002301141708635002230fc198844c808b0b8431a86010022178c2f08665019e121c022800d01561a9404380a30662185426e8388808b1c5c6f1801f015e00d2014c323161500463f585d5002200a415b80cd008a16c4034882706ba08ac0304069808a1784051922106bd01162f182e100220adc02285ff030101162f185e1019a0cfc17080110baa00c415b8bb7000e00a41bc862b0cca09d40348acb03d201e425b859903920e0c263828706ee0be40d484e51096042c45c8fa505320b5439787330dae186408181dd0eae065c02290c880d30b841bc862b04ea21241428e93077e01a40ab8fa50532205441d81c9061e1f6c494847502b1033600882b70c2a217443a409f8bfe3b6a03ccc3f102a0d7c0e281e502d2038a018c2b70fd218a2008c2e114ce0a3c00888e124420932008ca670bc616c42f085d5013e0b8414785ff000e1c240148c3f0cca003403c89330c6a18041ae8e3f006212cc0088acb074620540ea82f90cd213a430a81691166212c0669179215e0c0c09d868f04961f82066c50b196e066c2aa84a8802300a417085e3051e18d42ea835d000e38fc03c8a670b62178404f85ff002100c617085e3051e18d400380290baa0d7471f807914ce16c42f0809f0bfe00c40d780118f160b841bc862b0c2a20540b4814f077e3a2c75880108053178c332869f23ee0b84014828f0572175475a40298cca1a7c4528029019a47dc0a240e3829e13b407140298c2a0cc430a83350d3e1994352835f01461fac249869f0cca47dc6f18028828b157493c8e23112105060db8b74813b30240a2408382820a1202bc349151e2a1c54482e31509009e946823e800300042ec8027001e1f643b7808306860b2437f88b30766015a041c0010bb2009c00787d90ede1f841a18767001a1bfc45981f708f212c4384860d0be9015e37f88b323ce07da000c767004e0d0c02b80010a921514384835103ee0b4c4a84057801e1f643c2871d110a225444488830e62156c44c40018b2e00b410e820f004e1a1c00787d90e72123402b86590d3e0004007834302961f7c935808304b208b400783430fae0d444a7895111a6257a041c35111bd015e2cb86650d0e16fc330865f05de211421a404f86620d2a013c5d90baa0644013804f16f62d2c59b8a110a063962027c6d50baa0644058800e804f027401386370b2e009c0168687001e1f8437287090b9a015c38485cd001e1f84372857d0b2e009c016821d0c56173438485511c021a7c60481670a8a125c26485bf086a0fec1988161009e13745a5405788c638042be402f8b021c22013c0270bb21a34387852b22da0cc402b8665010600bc01981870b3e47dc2534187801a0d2a041c5d9001e1f8401387090106216442a88670c1a2142041c0570bb2009c346870f0b2e1a1c1a587090cca003c3f086e5010605cc15d8e0082e715f43844057801e1f643b7817300ae02762ea819080af1f7c361809c804f009c0038191001e1f5c68787d90ede015c0b9819d169e061c5a8419d801e1f643b7802700ae05cc00381910fae343c0ce8b5f16de17643f1832d097506760c38b611c76176459f4187837e1b520b9cb7b16da2d7471d87f0804f009c060c69f08f1009e0038191004e031406081730ab62a2c50183450726) (ReplayFast.packedGroup 6 0x1afc1bd82bd052e104c1368f22807b3ae400c8f3f0026199433383a1048601746468e0301fe38e4771837b0342060c7b740038cce19947cf845500260064331852b09c63cfc73380031f2a0e841218c8d1c060444771400380323cfc0158635099a19943338365086611cc04d85c7007a3c1c0d48002807b004c24486a30c92036c2b9403980323be41288f308027004c733803902ae3d5a01cc0391f3d004e094802b003218d433286430cc619240098bc501b217142f64013807200ac00c86350026099c01e80410cc60d62020c665040a04a43008041242e4da2020c6430c960d5419781d2807b006401586350cca004c18d803d1f4613547c3403d890e1d12009c0390056006431a86010cca198c01e8013009a171c5db8041051a015c260836f0192135479c82531b89015e77484d51db9004e09480190c6a180435186630cce015c02f801314a207b433c859110de291c53b83e50f5616ec26a8fa28027006431a86010252015c02f866704d21a3c3ef86bb0026293c5298591019213542dd40138032199409480570c6a198c2f682df00260064134868f0fb21dbc31a86010d46198c05684d123ca0a341d8803108d1004e292801280bf199402f4057803218d430086650bba171c459805700bf1fb450340578cc6199c02b8a51078229da02bc6430c96199c0e9832f06aa485c52980df14f100f601580190c6a19943318667007a17742e388b3009a295c52d8a4914b229741db8a72807b00f40dc8a00807b00640268bb7051a3b8c332812e807313dc3218649007204a427786670d46161c33180c702f500e635184f70b0e00ac00c86350cca198c3338e671f4600e471c8017099a133c3878f870bba121c05e88e906363b8a01cc1491ead00de27e8016805700ac00c86650cc61ec42da8037007200f46da8f131de20c1c02b8e0a807b198c01c80370f6216d401580190cca00f4111857b03e6372c1838f070472015e94186cb00c6020201cc02b0072015201bc0191e7e00dc01580399b960944783403780ae4e1c0fe87b300be016c01b8665044609d4015801900aa03c46e586a308de19943338f071c063de414c8235082a01fc01c86d30d7e077a02bc0191e7e00f66e5802b1e0e1ec4015804d1dc600f42da8ff725061b2c06683ec809b013402b8dab04a23b1202bc253059d013600c8db51d9a093c778402b8cca198c2f48dcb0b96033402680550056015a031c4150be100ae2e3866506960de411185b51f4e3e1c771829d04a600f401586cb0da61d3435f83f3015e3e541218e0280af172c2da85c700ae3e1a026cdcb1f0e171c02a85b50cca198c2f88415009a015e00c83071f4e1d8c7bc404d8032013414982431dc63e5401e81890055015600c8f3e809b017c038404b803204046f98de704ee37ba015c253101d009600c828b0d46192478d8663182a0b7c12f402380da37040258daa8033006401186650cc618cc2f840198046199433185ed004a008c33286470c86198c2f88019009a174c6e586650446008c015866301f6021c08c802108163b8c77b82710981013601186650cc617c400c82ad009a03ec08c831305ce09c419880b6809b372c012c02b0046009402686a30cca198c33385f10032088c02a8a211dc613040c28057065100967c38023116600ac35186650cc6199c20d84191f3e3de42f8852b07ba00642bc8455044601540318ee308d613041d08f5700ba05a41b78e391d72222c012404d8cca09d4111804c80db00fc01e8ed8809b0134011806d0bfe380a036c275009a372c031ce0300ab008c33286630bda00ac35186671dc601541fd85cb0fe611a47838f79049e08d202ac0f7004622cc7c3841900c63de2026c275009a026401186630cce199402a83dd05be13041888ed880ab008c33286630be218cc2f6802b0d46191c3218a2103250136791827b1dc5008e026802306623d5a026c11f00aa013412485dd03220b0401581c1143d015602a80230cca04d400c876680ab3d5c01186a30d02008c198802b0cca198c333806d084a3e7c0bd80550686074c27c406d80460e0403e802b0c8e190c2e9860100da01e40508415086205740ab8eb91b963c1c7b78e391cce0c0c1cd40a18cc6199c4b68f9e80f3177401582c10cca198c33384f700ea06d402a8115086101b63d2842f1f3e00ac33186670c9205ec03c80d280ab16b43c7404d804601f401586a30cca191c32186630cce037407082dd055a0ac409a834f14163e7c2ba817b13961c1a013c6a30449008e03e86a3044a009c15684150d461994333804d05da008c7718071014e028c02a402386960ab4251826b005601d40158275041e198c42b86a30cc6199c01182df08de25b470383971b9d013600c834a804f028420a86650cc6013400c826b0bd2128c2da806d019e372c3318f571e0e3c8c701833703f20a7c53a82ff004d01b677180a1009a00641768a3f01ca198c33285e90b6a10dc13584150056191c321807500da18941a7406d8dc6373c07e8f0a809b0284075807d082a00ac332822302060b9c9be80fb147e039417f86430c96198c3338ea5064e3b3c197813702920b140c6804d00da12ba050c34b0c960abc15886430c8e0384075807d00561a8c33286630cce192400c85e90ba60d3c2c7842708460ffc2ba80a1066e0cbc09b80550146)))) (q (q (ReplayFast.packedGroup 6 0x74c00787d90f421bec10a8c1126ad006e05a801583a6003c3ef87670daa0d0412d86d50ece064418e827280170ecc45940038046000c02883f701f2021c00a800b068100563468261066d002e07c8be480070074001813d07aa1fec45991f107f6020a001c023003a16c4011801d0006002c3b340038682007445980150036070434887e10dca12dc413854500060a1425e80268007000c2a28109096e1a3400b85ef03821a443f086e50fae1ddc68787d90e721264011820f07d217040a582ef003e0bf408b83511b4601a40cf81fb127626ac35489ac803f01240b9401b802a005c34688b30a2a01641424015802e006c011801d0d1a22cc00a8495121a1454091843b0d42007c0018bfd044217bc0ff83f0803f232c14291b909660244409916d08ae142c456401580061a3400e801b004622cc0e086910fc21b9400f8015043a0084013840f08160354059848d048a1a8403985c0804f15b414283d3125213dc01780688043048c1fa91d70816204c0bb401f800622cc34f8497119608ec04e820102c607fc34585c109b9005600b80148037008c00b801d003e006c01083db043e348402d8113044e00560e0875d0d221f5c687868d0212052c00a818b0dba2c347a2402586e20a543484023803a01dc01289990045009600e88b3004a142400b868d1bd20ec436a86950fb21dbc9af81090fc21b9401384b5032200ac017c1a3005d00ae34a87df0d8618b430281a5125d009e0608076804b22cc00e8077004a02ac06287be804b005c0c886d5057e384a011c017138d00662a38108802f1d9c022801c80270edc459400b843e08743be8c0f05d1000e0128017004613dc009800300321a8c33286470c86198c3248f5702ca057c31a858f084e17a427885d300ea002c09540259162000a00bc0130032005a011c0231f3d005e31a806e8027000c7ab816b1f3e3d5c001816b02be054c00b8025084e17f43248643178a059435185890026198c4e5889d1a85005e0018f57002e199411180510f66057c00c803502a603cc5f3816500160094321864b06f60cbc01c40179eae000c0b580250006109c0138f9f002e045c7ab80030d4605940a981e70255009e7ab8027000605ac0154027804a3d5c00186430c9213dc213816502a6057c01384f100ea3862012c003003200c44148024806322d40014025800617fc0018f5702be054c0b580251166004c3318667006200cc01b8e9d1bce3b9c0d086ab002d00de00986650cc61302019c0191c32389413f900c806322cc00186650c86198c333864915c62b2428283b71c7a38c427d80530e4613c456840259eae059400140139eae000c0b2801309120064018808f004a0152018c0130062045c01980391eae0cc4001808502d618042a8874f0cce0dec086803d006e384a01ec0191ee63d0c1bf8ebc8073000c0428f5702a605ac00c86630d0a011c0aa4033806222cc0198f5700060064332866302d63d0c2f685ff116a16d42e38e071dce010c78540338a06005a018cf5700061a8c3338031116605ac0af8e3d0b1e02aa018cf570006054c0118f57007238f400985510cce180400186a30c8619243a784270b1e13c4373402380463d5a015c15f1c79004e7ab800302d63d5c01c802b002600c40198f9f0cce12b44e58ea8806700e471e89cb0e1100c6333803113963aa401980371c6100e60af8002806710b40014031800610b47be402b8026199c7ab88b301563e7c011c16b0005004e7ab80030d4605ac2c440038056006431a80130066074415e83770c9200c401181bd000500ce01f80310066192c33180391bf600f201cc019007e3cc40198ef9053236f4077803900061054015862b06f2035c16b403f806200cc3258dfb0062008c00c86430c9200fc1c7838b02d2053c278403180821a8c3248031002600ac00c86350912000c112818e80831a8c32480410062132c009802b003218d424480ba8063025c01580190c6a000c0098031028e28fc1bd40318056006431a8003004600cc2ee8031086618040098665009e015c02e858508620ec412183cd051e202c026804b13d60f9c4f7405d804e000a027c0130056006431a84890066190c32586631d1a05441c781cf065e0cdc027405780ae000c01180410c9202e40464057802600ac00c86350912000c351856d01760892020c013005600640e580570a72025400980570a72190c01186490082071c278405780ae00ac00185dd0026006431a848904c5015e00981cb00ae00cc0268019051a185a02bc6a30cca19241fc80db241d015635186450126025c06880a480831464001403f8cca198c07140338006004c2a8802b003218d42ee82670c022edc1468ee30cca198c01984c08047008c6e5403d866e3d2a019c74f06dd008e00184230046006401582190c69008e001802b082a18ac3328023044609d4019803f1ef100ce02a84c51e0d008e0118003082a00ac31580551e0e3b8c13e84c4800700ac45980031b9600cc00188b31b96106c7c34033803218d41508ffe8007372c00180130056006431a814d1f3d000e4598003124a199433383dd1ef1000e45989711f0e199433386a306c2004c01580191f3e000c2c28635007a23bc7ca803308e6015c0208ee280af199418d40419d72006479f830700ca004c015862b04a60eac0cc86d31ede) (ReplayFast.packedGroup 5 0xbc019801302ea13dc00d87370daa39b4003401b800202fc3848335005e00cc00980290032143c00d802122c9006e000803302ea13dc017801300324d7c3b687830ee61ad40158029017e143c38483350bb6168c01384e708c2119c76d82d926c605e400d4033800200ac0198035817e1c22019c001004e2db40148b5f066a1efc018c00102ea13dc43a861503aa0d544e8402f81860002015c0010186000419a80bf0e1200ac01680270dfd00b6000817509ee004c44f8795080500ae0008027005205d427b8b7716d2123c0098a290da900a62dc8000804f043c0004025881e216a011c5d7000100862a9855516f5007e0078746802f479479b800f002d0046008906c80130024435401b803645aa008cfbb002241ba00ec0bf0001006e8b7852f218d005e20f88b2802b10844594011883222ca007c3ef1165002627f88b2800f1a7c08440058022001404f400180020d5a002c5ff07ee03d2001c9a9023633fa000c0070012005400b8597005a000c00080050d0e118c38481090eba176499e88b280070d0400a8281001e000c008801f00c21f7c3618351041a27644e9802113b5000e00780150012000c2f1801c801f005400485d9000500260038023068602240118281002a001c1a0800f002e006c36a800906e21f7c3618de1002a0d0400d8011032100261a186d500220de463183510686176434688b3196e0e948d482cd05861f7c3eb87e10d861cec37281330afa16040d881dd0e161c0c004815b06c6019c073887e80470a0400a80070682003c00b801b0daa00441bc81910e12008c28386950fb21f7c3f0876f0d861b946f08865161619c42ec88b30e7a18b41d281330b02182416681b102de056c358870303ba00bc06586ad0ac1008e00a801b068200440c8800f0daa2db4058802480371b543ae811d002a005c2ea818a802f005c0ca8246802f003c1a080150502005c008819100421b5200bcbff002e01843ef87d70d761cec01180290036009c55082f315e100a65758aef153e3064557402380460d1462e8e5518c1008e03087df0d762ffc00d838d068a008a013cab50fea2a6a011c7f518c5007e03087df0d86007a010cddd118a00a200dc01b1bba258200ec75d0b9e37740c5400f84ba007400787df0d86083200fc1910daa18b46f0844a803b0d0400a80110ecd001e003825c8037180c1634007802a001c0c886d508520d0200ac2b3002a006c00a801d03a6003c3ec87a1003d006e00d801d83a6003c3ef876704b61b5200ac1d3002a003c3ec87a1003a008441c86d4804300540e9800f0fb21e843b385a304aa304418e8120803f304441b401d802a)) (q (ReplayFast.packedGroup 4 0x1c0ba84f7002617842eb8009001a003c0058b5916ae116c5ae400f800200240068013017e178438485d7004e05d427b8b6716d2116c5b6400d800e00a40138b5f00162d3a004c001066a004c00480070bc20034014817509ee050c0078b4f16ee0054377845f034e247a00ac7590f8a00541298630801f000419a80130bae02fc2f087090052458c7409167002e01ac006817509ee0de48f2800f0ee61dbc5ca86c30f2a16040d1817c802f00a401387dc80130004004802713fe00a4500817509ee175c00b8a088027000419a8007004e004a006c001066a001c013800d00270f748b18007004e0494045400d80020cd42eb9071000205d40b08335000e00a401386530ba20092004c007004e3c22003c0010186002400380230d990026000802902ea13dc3b38013003e008400680c50e6e1c2400c800916f611640a04009800205d427b801b0012249c0bf8b1c8043000400f8007005205d427b8b73171a2e4c22d8034803f00043b380070052007c5b98b8f172602fc0008709066a00c200fc00100261d9c014817509ee178400680c516ee24ac5ca8ba30e6e1c2433c85590032007c3bc86f50ede1e143cb80e9136d006e2a98679001e36cc799401380021d9c0038029004e24745af8b65001a031439b87090032400400440078002) (q (ReplayFast.packedGroup 3 0x42dc81f700020014003817509ee0d0c4ad845b12bd001600481d9000d000e000800b0186002409a8003001e242400340038002002409a80270186088c1fc84e70636001418081af0022000c006803107b1002e00080c30012001c0138379042a04d4005862b0026088c1fc84e7000a0b84180906d1fda1a9c8a8803b00f644a2009c007042a4432005c3b100164432007c0090151002e0008009026a030c111831b000a06bc42d4009801600042eb80090565003600e8007004e08c475440098002009c00e85df00121c22001c001000e009c2dc8002801700042ed8190801300b437f40078002030c00080bf0e12) (ReplayFast.packedGroup 0 0x682000419a8007039a000400185e1000e0d4400080bf0e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34045 : (runProg 6 (evenMask 217) (s34045,get4 s34045 0) p34045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s34045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4055 u78 78),Z6878,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z5079 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1796,(R (R Z5505 u117 117) u127 127),Z1796,Z1796⟩,⟨Z2825,Z6080,Z2825,Z2825⟩⟩,⟨⟨(R Z166 u12 12),(R Z4371 u93 93),Z7173,(R Z166 u12 12)⟩,⟨(R u30 Z1093 30),(R Z5195 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2018 71),Z5620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z6252,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4926 u78 78),Z7515,Z387⟩,⟨Z1355,(R Z5320 u90 90),Z1355,Z1355⟩,⟨Z2248,Z5758,Z2248,Z2248⟩,⟨Z3447,Z6422,Z3447,Z3447⟩⟩,⟨⟨Z615,(R Z5002 u78 78),(R (R Z7798 u40 40) u104 104),Z615⟩,⟨Z1637,(R (R Z5396 u90 90) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5846 u127 127),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3729,Z6620,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4108 u78 78) u117 117),Z6933,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5109 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5530 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6122,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4467 u127 127),(R Z7250 u28 28),Z269⟩,⟨(R u7 Z1143 7),Z5219,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6298,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4944 u78 78) u90 90),(R Z7578 u28 28),(R Z462 u12 12)⟩,⟨Z1386,(R (R Z5337 u90 90) u93 93),Z1386,Z1386⟩,⟨(R u76 Z2283 76),(R Z5783 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3515,Z6472,Z3515,Z3515⟩⟩,⟨⟨Z663,(R Z5019 u78 78),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5415 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z5962,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3776,(R (R Z6676 u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u84 84),Z7009,(R u1 Z40 1)⟩,⟨Z958,(R Z5136 u84 84),Z958,Z958⟩,⟨Z1894,(R Z5559 u93 93),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6160,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4594,Z7300,(R u7 Z315 7)⟩,⟨Z1182,(R Z5257 u127 127),Z1182,Z1182⟩,⟨Z2180,Z5677,Z2180,Z2180⟩,⟨Z3333,Z6340,Z3333,Z3333⟩⟩,⟨⟨Z535,(R Z4961 u78 78),Z7639,Z535⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5356 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2347,Z5799,Z2347,Z2347⟩,⟨Z3609,(R (R Z6516 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R Z5037 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5435,Z1741,Z1741⟩,⟨(R u116 Z2642 116),Z5998,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3824,Z6757,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,(R Z4306 u90 90),Z7073,Z87⟩,⟨Z1038,(R (R Z5168 u84 84) u117 117),Z1038,Z1038⟩,⟨Z1955,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1955,Z1955⟩,⟨(R u121 Z2964 121),Z6206,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4908 u78 78) u84 84),(R Z7449 u28 28),(R u71 Z332 71)⟩,⟨Z1223,(R Z5297 u127 127),Z1223,Z1223⟩,⟨Z2221,Z5715,Z2221,Z2221⟩,⟨Z3384,Z6380,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z587 76),(R Z4980 u78 78),(R Z7737 u28 28),(R u76 Z587 76)⟩,⟨Z1574,(R Z5374 u90 90),Z1574,Z1574⟩,⟨Z2427,Z5821,Z2427,Z2427⟩,⟨Z3668,(R Z6560 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z782,(R (R Z5059 u84 84) u93 93),Z782,Z782⟩,⟨Z1761,Z5479,Z1761,Z1761⟩,⟨(R u116 Z2703 116),Z6040,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3863,Z6814,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4059 u78 78) u90 90),Z6892,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R (R Z5083 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z5514 u93 93),Z1808,Z1808⟩,⟨Z2829,Z6092,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4392 u93 93),Z7193,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5199 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5624 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z6262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4931 u78 78),(R Z7524 u28 28),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5324 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z5767 u127 127),Z2256,Z2256⟩,⟨Z3472,(R (R Z6432 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z623,(R Z5007 u78 78),(R (R Z7811 u40 40) u104 104),Z623⟩,⟨(R Z1653 u94 94),(R Z5401 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2503 u128 128),(R Z5851 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3738,(R (R Z6636 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R (R Z6941 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1858 116),(R Z5542 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6130 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4494,(R (R Z7267 u40 40) u104 104),Z289⟩,⟨(R u7 Z1149 7),(R Z5227 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z5651 u127 127),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6308,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4948 u78 78) u90 90) u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),Z493⟩,⟨Z1390,(R Z5342 u90 90),Z1390,Z1390⟩,⟨(R u76 Z2288 76),(R Z5787 u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3522,Z6480,Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z5023 u78 78),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5420 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5972,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R (R Z6688 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u90 90),(R (R Z7027 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5148 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R Z5564 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z6176,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4630,(R (R Z7372 u40 40) u104 104),(R u71 Z319 71)⟩,⟨Z1197,Z5275,Z1197,Z1197⟩,⟨Z2187,Z5681,Z2187,Z2187⟩,⟨Z3341,Z6354,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4967 u78 78) u93 93),(R (R Z7678 u40 40) u104 104),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5361 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2386 126),Z5805,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z6532,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5041 u78 78) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,(R Z5442 u127 127),Z1749,Z1749⟩,⟨(R u116 Z2647 116),Z6008,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3829,Z6779,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4313 u93 93),Z7091,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5176 u84 84),Z1049,Z1049⟩,⟨(R (R Z1971 u104 104) u118 118),Z5591,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3018,(R (R Z6216 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4912 u78 78) u84 84),(R (R Z7463 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R Z5306 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3390,Z6390,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4987 u78 78) u117 117),(R Z7751 u28 28),(R u76 Z591 76)⟩,⟨Z1584,(R Z5379 u90 90),Z1584,Z1584⟩,⟨Z2434,Z5829,Z2434,Z2434⟩,⟨Z3675,Z6572,Z3675,Z3675⟩⟩,⟨⟨Z794,(R Z5066 u84 84),Z794,Z794⟩,⟨Z1765,(R Z5484 u117 117),Z1765,Z1765⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6048,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3875,(R (R Z6834 u40 40) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4067 u78 78) u93 93),Z6918,(R u1 Z15 1)⟩,⟨Z875,(R (R (R Z5087 u84 84) u90 90) u127 127),Z875,Z875⟩,⟨Z1816,(R Z5518 u93 93),Z1816,Z1816⟩,⟨Z2836,Z6106,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4405 u93 93) u117 117),Z7208,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5203 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6274 u40 40) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4936 u78 78) u127 127),(R Z7528 u28 28),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5329 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2270,Z5772,Z2270,Z2270⟩,⟨Z3498,Z6448,Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5011 u78 78) u127 127),(R (R Z7823 u40 40) u104 104),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5406 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z5866,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,Z6644,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u84 84),(R (R Z6966 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5123 u84 84) u117 117),Z922,Z922⟩,⟨(R Z1866 u104 104),(R (R Z5550 u93 93) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6138,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,Z4553,(R (R Z7284 u40 40) u104 104),Z296⟩,⟨(R u71 Z1165 71),(R Z5232 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5663,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z6320,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4952 u78 78) u93 93),Z7605,(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5347 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5791,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,Z6498,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5028 u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5424 u93 93),Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z5980,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3792,Z6715,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4268 u90 90),Z7057,(R u65 Z64 65)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨(R Z1922 u117 117),(R (R Z5571 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z6184,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4648 u127 127),Z7398,(R u71 Z324 71)⟩,⟨Z1203,Z5283,Z1203,Z1203⟩,⟨Z2196,(R Z5686 u127 127),Z2196,Z2196⟩,⟨Z3355,(R Z6362 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4971 u78 78) u93 93),(R Z7689 u28 28),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5365 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2401,(R (R Z5813 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3645,(R Z6542 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R Z5048 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨Z2659,Z6016,Z2659,Z2659⟩,⟨Z3837,(R (R Z6788 u40 40) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4328,(R (R (R Z7132 u28 28) u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5184 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z5608,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4917 u78 78) u84 84) u117 117),(R Z7491 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5311 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z5736,Z2239,Z2239⟩,⟨Z3424,Z6406,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z595 76),(R Z4992 u78 78),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u76 Z595 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5383 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),(R Z5833 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3710,(R (R Z6584 u40 40) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z808 u78 78),(R Z5071 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1787,Z5488,Z1787,Z1787⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6056,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3883,(R (R Z6851 u40 40) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u78 78),Z6923,(R u65 Z19 65)⟩,⟨Z885,(R (R Z5102 u84 84) u93 93),Z885,Z885⟩,⟨Z1822,(R Z5524 u93 93),Z1822,Z1822⟩,⟨Z2842,Z6114,Z2842,Z2842⟩⟩,⟨⟨Z247,(R (R Z4420 u93 93) u127 127),(R (R Z7233 u40 40) u104 104),Z247⟩,⟨(R u7 Z1135 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),Z6284,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z450,(R (R Z4940 u78 78) u90 90),(R (R Z7552 u40 40) u104 104),Z450⟩,⟨Z1376,(R (R Z5333 u90 90) u93 93),Z1376,Z1376⟩,⟨(R u76 Z2277 76),(R Z5779 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3505,(R Z6456 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u30 Z655 30),(R Z5015 u78 78),(R (R Z7843 u40 40) u104 104),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z5872 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3761,Z6660,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),Z6978,(R u1 Z36 1)⟩,⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨Z1879,(R Z5554 u93 93),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z6150 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4570,Z7293,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,Z5672,Z2167,Z2167⟩,⟨Z3322,(R (R Z6330 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z523 76),(R Z4956 u78 78),(R (R Z7618 u40 40) u104 104),(R u76 Z523 76)⟩,⟨(R u30 Z1449 30),(R Z5352 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2336,(R Z5795 u127 127),Z2336,Z2336⟩,⟨Z3564,Z6506,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z5033 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5428 u93 93),Z1729,Z1729⟩,⟨Z2633,(R Z5990 u28 28),Z2633,Z2633⟩,⟨Z3808,Z6733,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4280 u90 90),(R (R Z7063 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5161 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5579 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6196 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4904 u78 78) u84 84),(R (R Z7418 u40 40) u104 104),(R u71 Z328 71)⟩,⟨Z1210,(R Z5288 u117 117),Z1210,Z1210⟩,⟨Z2210,(R Z5692 u127 127),Z2210,Z2210⟩,⟨Z3375,Z6370,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4975 u78 78) u93 93) u117 117),(R (R Z7707 u40 40) u104 104),(R u76 Z583 76)⟩,⟨Z1557,(R Z5370 u90 90),Z1557,Z1557⟩,⟨Z2407,Z5817,Z2407,Z2407⟩,⟨Z3653,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3653,Z3653⟩⟩,⟨⟨Z773,(R (R (R Z5053 u78 78) u117 117) u127 127),Z773,Z773⟩,⟨Z1757,Z5471,Z1757,Z1757⟩,⟨(R u116 Z2695 116),Z6028,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3859,(R Z6808 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z160,Z4342,(R (R Z7158 u40 40) u104 104),Z160⟩,⟨Z1079,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5616 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6238,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4922 u78 78),Z7497,(R u71 Z365 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5316 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2243,(R Z5748 u117 117),Z2243,Z2243⟩,⟨Z3430,Z6414,Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4998 u78 78) u117 117),(R (R Z7787 u40 40) u104 104),Z599⟩,⟨Z1606,(R Z5388 u90 90),Z1606,Z1606⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨Z3718,(R (R Z6610 u40 40) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5075 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5498 u127 127),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6064 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3903 u84 84),(R (R Z6869 u40 40) u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4056 u78 78),Z6887,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5080 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5508 u127 127),Z1797,Z1797⟩,⟨Z2826,(R (R Z6082 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z182 76),(R Z4380 u93 93),Z7179,(R u76 Z182 76)⟩,⟨Z1103,(R Z5196 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5621 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6254 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4927 u78 78),(R (R Z7517 u40 40) u104 104),(R u1 Z389 1)⟩,⟨Z1358,(R Z5321 u90 90),Z1358,Z1358⟩,⟨Z2250,Z5759,Z2250,Z2250⟩,⟨Z3469,Z6424,Z3469,Z3469⟩⟩,⟨⟨Z618,(R Z5003 u78 78),(R (R Z7803 u40 40) u104 104),Z618⟩,⟨Z1638,(R Z5397 u90 90),Z1638,Z1638⟩,⟨Z2481,(R Z5848 u117 117),Z2481,Z2481⟩,⟨Z3733,Z6628,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u78 78),(R Z6936 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5110 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R (R Z5531 u93 93) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6124,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4472,(R (R (R Z7252 u28 28) u40 40) u104 104),Z270⟩,⟨(R u7 Z1145 7),(R Z5221 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z5647 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6300,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4945 u78 78) u90 90),Z7581,(R u76 Z470 76)⟩,⟨Z1387,(R (R Z5338 u90 90) u93 93),Z1387,Z1387⟩,⟨(R u76 Z2284 76),(R Z5784 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3517,(R (R Z6474 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5020 u78 78) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),(R (R Z5416 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z5964,Z2560,Z2560⟩,⟨Z3778,(R (R Z6678 u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4192 u90 90),(R (R Z7011 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5138 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R Z5561 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2949 121),Z6168,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4602,(R (R Z7302 u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1189,Z5270,Z1189,Z1189⟩,⟨Z2183,Z5678,Z2183,Z2183⟩,⟨Z3335,Z6348,Z3335,Z3335⟩⟩,⟨⟨Z545,(R (R Z4962 u78 78) u117 117),(R (R (R Z7647 u28 28) u40 40) u104 104),Z545⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5357 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2377 126),Z5800,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z6518,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5038 u78 78) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z5437,Z1743,Z1743⟩,⟨(R u116 Z2643 116),Z6000,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3826,(R (R Z6759 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u90 90),Z7075,Z88⟩,⟨Z1044,(R Z5170 u84 84),Z1044,Z1044⟩,⟨Z1957,(R (R Z5585 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6208,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4909 u78 78) u84 84),Z7454,(R u71 Z333 71)⟩,⟨Z1224,Z5301,Z1224,Z1224⟩,⟨Z2222,(R Z5716 u127 127),Z2222,Z2222⟩,⟨Z3385,(R (R Z6382 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z588 76),(R Z4981 u78 78),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u76 Z588 76)⟩,⟨Z1577,(R Z5375 u90 90),Z1577,Z1577⟩,⟨Z2428,(R Z5822 u127 127),Z2428,Z2428⟩,⟨Z3671,(R Z6566 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z783 u12 12),(R Z5060 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,(R Z5480 u127 127),Z1762,Z1762⟩,⟨(R u116 Z2704 116),Z6042,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3864,(R (R Z6824 u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4060 u78 78) u90 90),Z6894,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,(R Z5515 u93 93),Z1813,Z1813⟩,⟨Z2830,Z6100,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4394 u93 93),Z7195,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5200 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2024 u104 104),Z5627,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3069 u127 127),Z6264,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4932 u78 78),(R Z7525 u28 28),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5326 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z5768,Z2259,Z2259⟩,⟨Z3473,Z6434,Z3473,Z3473⟩⟩,⟨⟨Z625,(R (R Z5008 u78 78) u117 117),Z7812,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5402 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5852 u127 127),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3739,Z6638,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),Z6953,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5117 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1859,(R Z5544 u93 93),Z1859,Z1859⟩,⟨Z2878,(R Z6132 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4512 u127 127),(R (R Z7273 u40 40) u104 104),Z292⟩,⟨(R u71 Z1158 71),(R Z5228 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z5652 u127 127),Z2140,Z2140⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6310 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4949 u78 78) u90 90),(R Z7594 u28 28),(R Z514 u12 12)⟩,⟨Z1391,(R Z5343 u90 90),Z1391,Z1391⟩,⟨Z2289,(R Z5788 u127 127),Z2289,Z2289⟩,⟨Z3524,Z6484,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5025 u78 78) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5421 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z5974,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3786,Z6692,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4258 u90 90) u93 93),(R (R Z7048 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z969,(R Z5150 u84 84),Z969,Z969⟩,⟨Z1919,(R (R Z5565 u93 93) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6178,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4632,(R (R Z7378 u40 40) u104 104),(R u71 Z320 71)⟩,⟨Z1200,Z5277,Z1200,Z1200⟩,⟨Z2188,(R Z5683 u117 117),Z2188,Z2188⟩,⟨Z3351,Z6356,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4968 u78 78) u93 93),(R (R Z7679 u40 40) u104 104),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5362 u90 90) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5806 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3633,(R Z6534 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z5045 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z5444,Z1750,Z1750⟩,⟨(R u116 Z2649 116),(R (R Z6010 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3830,Z6780,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u93 93),(R (R Z7102 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5181 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5596,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3019 57),Z6218,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4913 u78 78) u84 84),(R (R Z7469 u40 40) u104 104),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R Z5307 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2236,(R Z5724 u127 127),Z2236,Z2236⟩,⟨Z3412,Z6392,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z592 76),(R Z4989 u78 78),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u76 Z592 76)⟩,⟨Z1585,(R Z5380 u90 90),Z1585,Z1585⟩,⟨Z2438,Z5830,Z2438,Z2438⟩,⟨Z3677,Z6576,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z801 76),(R Z5067 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1767,Z5485,Z1767,Z1767⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6050,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3880,Z6835,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4068 u78 78) u93 93),Z6919,(R u1 Z16 1)⟩,⟨Z877,(R (R Z5088 u84 84) u93 93),Z877,Z877⟩,⟨Z1817,(R Z5519 u93 93),Z1817,Z1817⟩,⟨Z2837,Z6108,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4406 u93 93) u117 117),Z7209,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5204 u90 90) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5631 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6276 u40 40) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4937 u78 78) u90 90),Z7532,(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5330 u90 90) u93 93),Z1372,Z1372⟩,⟨Z2271,(R Z5773 u127 127),Z2271,Z2271⟩,⟨Z3500,Z6450,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u93 93),(R Z5012 u78 78),(R (R Z7824 u40 40) u104 104),(R Z651 u93 93)⟩,⟨Z1659,(R (R Z5407 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z5868 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,Z6652,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),Z6967,(R u65 Z33 65)⟩,⟨Z926,(R Z5124 u84 84),Z926,Z926⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2911 116),Z6142,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z297 u78 78),Z4554,(R (R Z7286 u40 40) u104 104),(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5233 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5665,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z6322,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4953 u78 78),(R (R Z7607 u40 40) u104 104),Z519⟩,⟨(R u76 Z1430 76),(R (R Z5348 u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5792 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3548,Z6500,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R Z5029 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5425 u93 93),Z1723,Z1723⟩,⟨(R Z2611 u118 118),Z5984,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3803,Z6716,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4271 u90 90),(R Z7058 u28 28),(R u65 Z65 65)⟩,⟨Z982,(R (R Z5156 u84 84) u127 127),Z982,Z982⟩,⟨(R Z1923 u117 117),(R (R Z5576 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6188,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4654,Z7400,(R u71 Z325 71)⟩,⟨Z1205,(R Z5284 u127 127),Z1205,Z1205⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨Z3357,(R Z6364 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4972 u78 78) u93 93),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5366 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2402,Z5814,Z2402,Z2402⟩,⟨Z3647,(R Z6544 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z754,(R (R Z5050 u78 78) u127 127),Z754,Z754⟩,⟨Z1754,Z5462,Z1754,Z1754⟩,⟨Z2665,Z6018,Z2665,Z2665⟩,⟨Z3839,(R Z6796 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,Z7144,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5186 u84 84) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5609,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6232,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4919 u78 78) u84 84),Z7494,(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5312 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,(R Z5737 u127 127),Z2240,Z2240⟩,⟨Z3425,Z6408,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),(R Z4994 u78 78),(R Z7763 u28 28),(R u76 Z596 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5384 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z5834 u117 117) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,Z6586,Z3712,Z3712⟩⟩,⟨⟨Z811,(R (R Z5072 u84 84) u127 127),Z811,Z811⟩,⟨Z1788,Z5491,Z1788,Z1788⟩,⟨Z2731,Z6058,Z2731,Z2731⟩,⟨Z3884,(R (R Z6858 u40 40) u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u78 78),Z6925,(R u65 Z20 65)⟩,⟨Z887,(R (R Z5105 u84 84) u93 93),Z887,Z887⟩,⟨Z1827,(R Z5525 u93 93),Z1827,Z1827⟩,⟨Z2848,Z6116,Z2848,Z2848⟩⟩,⟨⟨Z259,Z4430,(R Z7238 u28 28),Z259⟩,⟨(R u7 Z1137 7),(R Z5208 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5637 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3117 116),Z6292,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z459,(R (R Z4941 u78 78) u90 90),(R (R Z7557 u40 40) u104 104),Z459⟩,⟨Z1379,(R (R Z5334 u90 90) u93 93),Z1379,Z1379⟩,⟨(R u76 Z2278 76),Z5780,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3508,Z6460,Z3508,Z3508⟩⟩,⟨⟨Z657,(R Z5016 u78 78),(R (R Z7845 u40 40) u104 104),Z657⟩,⟨(R u1 Z1674 1),(R (R Z5412 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z6664,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4170 u84 84),(R (R Z6987 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z941,(R Z5129 u84 84),Z941,Z941⟩,⟨Z1885,(R (R Z5555 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R (R Z6152 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,Z7294,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5249,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z5673,Z2173,Z2173⟩,⟨Z3323,(R (R Z6332 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z525 76),(R Z4957 u78 78),(R (R Z7623 u40 40) u104 104),(R u76 Z525 76)⟩,⟨(R u30 Z1450 30),(R Z5353 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2342,Z5796,Z2342,Z2342⟩,⟨Z3572,Z6508,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z5034 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5429 u93 93),Z1736,Z1736⟩,⟨(R Z2634 u52 52),(R Z5992 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3820,(R Z6738 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4286 u90 90),Z7068,(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5163 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5580 u93 93) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6200,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4905 u78 78) u84 84) u90 90),Z7437,(R u71 Z329 71)⟩,⟨Z1212,(R Z5291 u127 127),Z1212,Z1212⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨Z3376,Z6372,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4976 u78 78) u93 93),(R (R Z7713 u40 40) u104 104),(R u76 Z584 76)⟩,⟨Z1560,(R Z5371 u90 90),Z1560,Z1560⟩,⟨Z2413,Z5818,Z2413,Z2413⟩,⟨Z3656,(R Z6554 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z774,(R (R Z5055 u78 78) u127 127),Z774,Z774⟩,⟨Z1758,(R Z5472 u127 127),Z1758,Z1758⟩,⟨(R u116 Z2697 116),Z6032,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3860,Z6811,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4356 u117 117),(R (R Z7163 u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5191 u84 84) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5617,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4923 u78 78) u93 93),Z7505,(R u71 Z366 71)⟩,⟨(R u30 Z1305 30),(R Z5317 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2244,(R Z5752 u127 127),Z2244,Z2244⟩,⟨Z3441,Z6416,Z3441,Z3441⟩⟩,⟨⟨Z605,(R Z4999 u78 78),(R (R Z7788 u40 40) u104 104),Z605⟩,⟨(R u30 Z1608 30),(R (R Z5389 u90 90) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2461,(R Z5842 u127 127),Z2461,Z2461⟩,⟨Z3719,(R (R Z6612 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5076 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R Z5499 u117 117),Z1792,Z1792⟩,⟨(R (R Z2741 u54 54) u61 61),Z6068,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3923,(R (R Z6874 u40 40) u104 104),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4057 u78 78) u90 90),Z6888,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5081 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z5512 u93 93),Z1799,Z1799⟩,⟨Z2827,(R (R Z6084 u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z185 76),(R Z4388 u93 93),(R (R Z7183 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1105,(R Z5197 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),(R Z6256 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4929 u78 78),Z7518,(R u1 Z392 1)⟩,⟨Z1361,(R Z5322 u90 90),Z1361,Z1361⟩,⟨Z2253,(R Z5760 u127 127),Z2253,Z2253⟩,⟨Z3470,Z6428,Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z5004 u78 78),(R (R Z7808 u40 40) u104 104),Z620⟩,⟨Z1640,(R Z5398 u90 90),Z1640,Z1640⟩,⟨Z2487,(R (R Z5849 u117 117) u127 127),Z2487,Z2487⟩,⟨Z3735,Z6632,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4116 u78 78),Z6937,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5534 u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6126,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z271,Z4478,(R Z7254 u28 28),Z271⟩,⟨(R u7 Z1146 7),(R Z5222 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z5648 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6304,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4946 u78 78) u90 90),Z7582,(R u76 Z481 76)⟩,⟨Z1388,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1388,Z1388⟩,⟨(R u76 Z2286 76),(R (R Z5785 u117 117) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3519,(R (R Z6476 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u30 Z666 30),(R Z5021 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1695 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5968,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R (R Z6680 u40 40) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),(R (R Z7017 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5562 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6172,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4610,Z7304,(R u7 Z317 7)⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨Z2185,(R Z5679 u127 127),Z2185,Z2185⟩,⟨Z3337,Z6350,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4965 u78 78) u127 127),(R (R Z7668 u40 40) u104 104),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5358 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2380 126),(R Z5801 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z6520,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z740 71),(R Z5039 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,(R Z5439 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2645 116),Z6002,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3827,Z6764,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4309 u90 90) u127 127),(R (R Z7077 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5171 u84 84) u127 127),Z1046,Z1046⟩,⟨Z1959,(R (R Z5586 u93 93) u127 127),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6212,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4910 u78 78) u84 84),(R (R Z7456 u40 40) u104 104),Z334⟩,⟨Z1228,(R Z5302 u127 127),Z1228,Z1228⟩,⟨Z2223,Z5717,Z2223,Z2223⟩,⟨Z3386,(R (R Z6384 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z589 76),(R Z4983 u78 78),(R Z7745 u28 28),(R u76 Z589 76)⟩,⟨Z1578,(R Z5376 u90 90),Z1578,Z1578⟩,⟨Z2429,(R Z5827 u127 127),Z2429,Z2429⟩,⟨Z3672,(R Z6568 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z790 76),(R Z5063 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1763,Z5481,Z1763,Z1763⟩,⟨(R u116 Z2706 116),Z6044,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3866,(R Z6829 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4065 u78 78) u93 93),(R (R Z6896 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5085 u84 84) u90 90),Z859,Z859⟩,⟨Z1814,(R Z5516 u93 93),Z1814,Z1814⟩,⟨Z2831,Z6102,Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4403 u93 93),(R (R Z7197 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5201 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,(R Z5628 u117 117),Z2083,Z2083⟩,⟨Z3071,Z6268,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4934 u78 78),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z5327 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2267 u12 12),Z5769,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3488,Z6436,Z3488,Z3488⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5009 u78 78),(R (R Z7818 u40 40) u104 104),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5403 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5858 u117 117),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3754,Z6640,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4125 u84 84) u90 90),(R (R Z6954 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R u116 Z1860 116),(R (R Z5547 u93 93) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6134,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4528,(R (R Z7278 u40 40) u104 104),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5230 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z5656,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6312 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4950 u78 78) u90 90),(R Z7596 u28 28),(R Z515 u12 12)⟩,⟨Z1392,(R Z5344 u90 90),Z1392,Z1392⟩,⟨Z2295,Z5789,Z2295,Z2295⟩,⟨Z3545,Z6490,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z5026 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5422 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),Z5976,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3787,Z6708,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4259 u90 90) u93 93),Z7054,(R u65 Z62 65)⟩,⟨Z971,(R Z5151 u84 84),Z971,Z971⟩,⟨(R Z1920 u117 117),(R (R Z5568 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R (R Z7383 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1201,Z5278,Z1201,Z1201⟩,⟨Z2189,Z5684,Z2189,Z2189⟩,⟨Z3352,Z6358,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4969 u78 78) u93 93),Z7682,(R u76 Z577 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5363 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5810 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,(R Z6536 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5046 u78 78) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z5447,Z1751,Z1751⟩,⟨Z2655,(R (R Z6012 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3833,Z6782,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4319,(R Z7129 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5182 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),Z5599,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),Z6220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4914 u78 78) u84 84),(R (R Z7474 u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R Z5308 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2237,Z5725,Z2237,Z2237⟩,⟨Z3413,Z6400,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4990 u78 78) u127 127),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u76 Z593 76)⟩,⟨(R Z1600 u93 93),(R (R Z5381 u90 90) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2448 u127 127),(R Z5831 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3707,Z6580,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z802 76),(R Z5068 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6052,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3881,(R Z6840 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4069 u78 78),Z6920,(R u1 Z17 1)⟩,⟨Z879,(R Z5096 u84 84),Z879,Z879⟩,⟨Z1818,(R (R Z5520 u93 93) u127 127),Z1818,Z1818⟩,⟨Z2839,Z6110,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4408 u93 93) u117 117),(R (R Z7210 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5205 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5633,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6278,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4938 u78 78) u90 90) u93 93),(R (R Z7547 u40 40) u104 104),Z436⟩,⟨Z1373,(R (R Z5331 u90 90) u93 93),Z1373,Z1373⟩,⟨(R u76 Z2272 76),Z5777,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3501,Z6452,Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5013 u78 78),(R (R Z7826 u40 40) u104 104),Z653⟩,⟨(R u1 Z1663 1),(R Z5409 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z5869 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R (R Z6654 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u84 84),Z6975,(R u65 Z34 65)⟩,⟨Z928,(R (R Z5126 u84 84) u127 127),Z928,Z928⟩,⟨Z1876,(R Z5552 u93 93),Z1876,Z1876⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6144,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4555,Z7287,(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5670,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3320,Z6324,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z520 76),(R Z4954 u78 78),(R (R Z7613 u40 40) u104 104),(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),(R Z5350 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5793,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6502,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z5031 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5426 u93 93),Z1724,Z1724⟩,⟨Z2613,Z5986,Z2613,Z2613⟩,⟨Z3805,(R (R Z6726 u40 40) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4276 u90 90),Z7059,(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5158 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,(R (R Z5577 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6192,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4666,(R (R Z7406 u40 40) u104 104),(R u71 Z326 71)⟩,⟨Z1206,Z5285,Z1206,Z1206⟩,⟨Z2207,(R Z5689 u117 117),Z2207,Z2207⟩,⟨Z3372,Z6366,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4973 u78 78) u93 93),(R Z7693 u28 28),(R u76 Z581 76)⟩,⟨Z1553,(R Z5367 u90 90),Z1553,Z1553⟩,⟨Z2404,(R Z5815 u127 127),Z2404,Z2404⟩,⟨Z3649,(R Z6548 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R Z5051 u78 78) u117 117),Z758,Z758⟩,⟨Z1755,(R Z5463 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2693 116),Z6020,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3854,Z6799,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4334,(R (R Z7147 u40 40) u104 104),Z141⟩,⟨Z1076,(R (R Z5187 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5610,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6234,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4920 u78 78) u84 84) u127 127),Z7495,(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z5313 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨Z3427,(R Z6410 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z597 76),(R Z4995 u78 78),(R (R Z7771 u40 40) u104 104),(R u76 Z597 76)⟩,⟨(R Z1604 u127 127),(R Z5385 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z5836 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,Z6592,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5073 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5492,Z1789,Z1789⟩,⟨Z2735,Z6060,Z2735,Z2735⟩,⟨Z3885,(R (R Z6864 u40 40) u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4094 u78 78),Z6931,(R u65 Z21 65)⟩,⟨Z897,(R (R Z5106 u84 84) u93 93),Z897,Z897⟩,⟨Z1833,(R Z5527 u93 93),Z1833,Z1833⟩,⟨Z2849,Z6118,Z2849,Z2849⟩⟩,⟨⟨Z267,Z4434,(R (R Z7243 u40 40) u104 104),Z267⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z5642 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3120 u128 128),Z6294,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z460,(R (R Z4942 u78 78) u90 90),(R (R Z7558 u40 40) u104 104),Z460⟩,⟨Z1381,(R (R Z5335 u90 90) u93 93),Z1381,Z1381⟩,⟨Z2279,Z5781,Z2279,Z2279⟩,⟨Z3509,Z6464,Z3509,Z3509⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5017 u78 78) u117 117),(R (R Z7847 u40 40) u104 104),(R u30 Z658 30)⟩,⟨(R u1 Z1675 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z5958,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z6672,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4174 u84 84) u117 117),Z6988,(R u1 Z38 1)⟩,⟨Z942,(R Z5130 u84 84),Z942,Z942⟩,⟨Z1888,(R Z5557 u93 93),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6154,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4584,(R Z7297 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5251,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,Z5674,Z2175,Z2175⟩,⟨Z3324,Z6334,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z526 76),(R Z4958 u78 78),(R (R Z7624 u40 40) u104 104),(R u76 Z526 76)⟩,⟨(R u30 Z1455 30),(R Z5354 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2344,Z5797,Z2344,Z2344⟩,⟨Z3579,Z6512,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5035 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R (R Z5430 u93 93) u127 127),Z1739,Z1739⟩,⟨(R Z2635 u52 52),Z5994,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3821,Z6741,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4295 u90 90),Z7069,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5164 u84 84) u127 127),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5581 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6202,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4906 u78 78) u84 84),(R (R Z7439 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1217,Z5292,Z1217,Z1217⟩,⟨Z2216,(R Z5703 u117 117),Z2216,Z2216⟩,⟨Z3378,Z6374,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4977 u78 78) u93 93),(R (R Z7723 u40 40) u104 104),(R u76 Z585 76)⟩,⟨Z1564,(R (R Z5372 u90 90) u127 127),Z1564,Z1564⟩,⟨Z2417,(R Z5819 u117 117),Z2417,Z2417⟩,⟨Z3658,(R Z6556 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5057 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,Z5473,Z1759,Z1759⟩,⟨(R u116 Z2698 116),Z6036,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3861,Z6812,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4362,(R (R Z7164 u40 40) u104 104),(R Z163 u12 12)⟩,⟨(R u30 Z1087 30),(R Z5193 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),Z5618,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4924 u78 78),Z7508,(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5318 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,Z5754,Z2245,Z2245⟩,⟨Z3443,Z6418,Z3443,Z3443⟩⟩,⟨⟨Z606,(R Z5000 u78 78),Z7791,Z606⟩,⟨(R u30 Z1609 30),(R Z5390 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5844,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3722,Z6614,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5077 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,Z5500,Z1793,Z1793⟩,⟨(R (R Z2743 u54 54) u61 61),Z6072,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4051 u78 78) u84 84),(R (R Z6875 u40 40) u104 104),(R (R Z4051 u78 78) u84 84),(R (R Z4051 u78 78) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4058 u78 78) u90 90),(R Z6891 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5082 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5513 u93 93),Z1805,Z1805⟩,⟨Z2828,Z6086,Z2828,Z2828⟩⟩,⟨⟨(R Z190 u84 84),(R Z4390 u93 93),(R Z7192 u28 28),(R Z190 u84 84)⟩,⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5623,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z6260,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4930 u78 78),(R Z7523 u28 28),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z5323 u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z5766,Z2254,Z2254⟩,⟨Z3471,(R (R Z6430 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z621,(R Z5005 u78 78),(R (R Z7809 u40 40) u104 104),Z621⟩,⟨Z1649,(R Z5400 u90 90),Z1649,Z1649⟩,⟨(R (R Z2501 u104 104) u128 128),Z5850,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3737,(R (R Z6634 u40 40) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4121 u84 84),Z6939,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5112 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R Z5540 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2876 u127 127),Z6128,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z286,Z4486,(R (R Z7260 u40 40) u104 104),Z286⟩,⟨(R u7 Z1148 7),(R Z5223 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R (R Z5649 u117 117) u127 127),Z2131,Z2131⟩,⟨Z3231,Z6306,Z3231,Z3231⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4947 u78 78) u90 90),Z7584,(R (R Z491 u78 78) u90 90)⟩,⟨Z1389,(R Z5341 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2287 76),Z5786,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3521,Z6478,Z3521,Z3521⟩⟩,⟨⟨(R u30 Z669 30),(R Z5022 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5970,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R (R Z6686 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R (R Z7022 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R Z5563 u93 93),Z1898,Z1898⟩,⟨(R u121 Z2951 121),Z6174,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4614,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1195,Z5272,Z1195,Z1195⟩,⟨Z2186,Z5680,Z2186,Z2186⟩,⟨Z3339,Z6352,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4966 u78 78) u93 93),Z7672,(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5360 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),Z5802,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z6524,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5040 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5441,Z1746,Z1746⟩,⟨(R u116 Z2646 116),Z6004,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3828,(R (R Z6774 u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4312 u90 90) u127 127),(R (R Z7090 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5172 u84 84),Z1047,Z1047⟩,⟨Z1968,Z5588,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6214 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4911 u78 78) u84 84),Z7461,(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5304,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2233,Z5718,Z2233,Z2233⟩,⟨Z3388,Z6386,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z590 76),(R Z4985 u78 78),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u76 Z590 76)⟩,⟨Z1579,(R Z5377 u90 90),Z1579,Z1579⟩,⟨Z2432,(R Z5828 u117 117),Z2432,Z2432⟩,⟨Z3674,Z6570,Z3674,Z3674⟩⟩,⟨⟨(R u76 Z791 76),(R Z5064 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,Z5483,Z1764,Z1764⟩,⟨(R u116 Z2709 116),Z6046,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3868,Z6832,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4066 u78 78) u93 93),(R (R Z6912 u40 40) u104 104),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5086 u84 84) u90 90),Z864,Z864⟩,⟨Z1815,(R (R Z5517 u93 93) u117 117),Z1815,Z1815⟩,⟨Z2833,Z6104,Z2833,Z2833⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4404 u93 93),Z7199,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5202 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z5629,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6272,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4935 u78 78),(R Z7527 u28 28),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R (R Z5328 u90 90) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2269,Z5771,Z2269,Z2269⟩,⟨Z3489,Z6440,Z3489,Z3489⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5010 u78 78),Z7822,(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5405 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5864 u117 117),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3756,Z6642,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u84 84) u90 90),Z6955,(R u65 Z31 65)⟩,⟨Z919,(R Z5122 u84 84),Z919,Z919⟩,⟨(R u116 Z1864 116),(R Z5549 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6136,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4548,(R (R Z7283 u40 40) u104 104),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5661,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,Z6316,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4951 u78 78) u90 90) u127 127),Z7598,(R Z517 u12 12)⟩,⟨Z1393,(R Z5346 u90 90),Z1393,Z1393⟩,⟨Z2310,Z5790,Z2310,Z2310⟩,⟨Z3546,Z6492,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R Z5027 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5423 u93 93),Z1706,Z1706⟩,⟨Z2596,Z5978,Z2596,Z2596⟩,⟨Z3789,Z6713,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4260 u90 90) u93 93),Z7055,(R u65 Z63 65)⟩,⟨Z973,(R Z5152 u84 84),Z973,Z973⟩,⟨(R Z1921 u117 117),(R Z5570 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),Z6182,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4646 u127 127),(R (R Z7388 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1202,Z5279,Z1202,Z1202⟩,⟨Z2194,Z5685,Z2194,Z2194⟩,⟨Z3353,Z6360,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4970 u78 78) u93 93),Z7686,(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5364 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2396 u78 78),(R Z5812 u117 117),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3644,(R Z6538 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5047 u78 78) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨Z2658,Z6014,Z2658,Z2658⟩,⟨Z3835,Z6786,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R Z7130 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5183 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5606,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3021 57),Z6222,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4915 u78 78) u84 84),(R (R Z7479 u40 40) u104 104),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5309 u117 117) u127 127),Z1235,Z1235⟩,⟨Z2238,Z5730,Z2238,Z2238⟩,⟨Z3422,Z6404,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z594 76),(R Z4991 u78 78),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u76 Z594 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5382 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2449,(R Z5832 u117 117),Z2449,Z2449⟩,⟨Z3708,(R (R Z6582 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5069 u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1773,(R Z5487 u127 127),Z1773,Z1773⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6054,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3882,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u78 78),(R Z6922 u28 28),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5101 u84 84) u127 127),Z882,Z882⟩,⟨Z1820,(R Z5523 u93 93),Z1820,Z1820⟩,⟨Z2840,Z6112,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4416 u93 93),(R (R Z7222 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5635,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3105 116),Z6280,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z440,(R (R Z4939 u78 78) u90 90),Z7549,Z440⟩,⟨Z1375,(R (R Z5332 u90 90) u93 93),Z1375,Z1375⟩,⟨(R u76 Z2275 76),(R Z5778 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3503,(R Z6454 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z654,(R Z5014 u78 78),(R (R Z7834 u40 40) u104 104),Z654⟩,⟨(R u1 Z1666 1),(R Z5410 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R (R Z6656 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4158 u84 84),Z6976,Z35⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨Z1877,(R Z5553 u93 93),Z1877,Z1877⟩,⟨(R u57 Z2939 57),Z6148,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4562,Z7291,(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2163,(R Z5671 u127 127),Z2163,Z2163⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R Z4955 u78 78),Z7615,(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5794,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,Z6504,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5032 u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5427 u93 93) u117 117),Z1726,Z1726⟩,⟨Z2632,Z5988,Z2632,Z2632⟩,⟨Z3806,Z6732,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u90 90),Z7061,(R u65 Z67 65)⟩,⟨(R Z993 u52 52),(R Z5159 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1931,(R Z5578 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z6194 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4716 u117 117),Z7412,(R u71 Z327 71)⟩,⟨Z1207,Z5287,Z1207,Z1207⟩,⟨Z2209,Z5691,Z2209,Z2209⟩,⟨Z3373,Z6368,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4974 u78 78) u93 93),Z7705,(R u76 Z582 76)⟩,⟨Z1554,(R Z5368 u90 90),Z1554,Z1554⟩,⟨Z2406,(R Z5816 u127 127),Z2406,Z2406⟩,⟨Z3651,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z762,(R (R Z5052 u78 78) u117 117),Z762,Z762⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R u116 Z2694 116),Z6026,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3858,(R (R Z6801 u40 40) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z157,Z4340,(R (R Z7153 u40 40) u104 104),Z157⟩,⟨Z1077,(R (R Z5188 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5615,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z6236,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4921 u78 78) u90 90),(R (R Z7496 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5315 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨Z3428,(R Z6412 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z598 76),(R Z4997 u78 78),(R (R Z7777 u40 40) u104 104),(R u76 Z598 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5387 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z5837 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3716,Z6600,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5493 u127 127),Z1790,Z1790⟩,⟨Z2738,(R Z6062 u28 28),Z2738,Z2738⟩,⟨(R Z3899 u78 78),Z6865,(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4107 u78 78) u117 117),Z6932,(R u65 Z22 65)⟩,⟨Z909,(R (R Z5107 u84 84) u93 93),Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5528 u93 93) u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2850,Z6120,Z2850,Z2850⟩⟩,⟨⟨Z268,(R Z4453 u117 117),(R Z7248 u28 28),Z268⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z5643 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6296,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4943 u78 78) u90 90),Z7571,(R Z461 u12 12)⟩,⟨Z1384,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1384,Z1384⟩,⟨(R u76 Z2281 76),(R Z5782 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3512,Z6468,Z3512,Z3512⟩⟩,⟨⟨(R u30 Z660 30),(R Z5018 u78 78),Z7850,(R u30 Z660 30)⟩,⟨(R u65 Z1689 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R (R Z6674 u40 40) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z943,(R Z5132 u84 84),Z943,Z943⟩,⟨Z1893,(R (R Z5558 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6156,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4590,Z7298,(R u7 Z314 7)⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z2177,(R Z5676 u117 117),Z2177,Z2177⟩,⟨Z3326,Z6338,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z529 76),(R Z4959 u78 78),Z7627,(R u76 Z529 76)⟩,⟨Z1461,(R Z5355 u90 90),Z1461,Z1461⟩,⟨Z2346,(R Z5798 u117 117),Z2346,Z2346⟩,⟨Z3608,(R (R Z6514 u40 40) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z733 71),(R Z5036 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5432,Z1740,Z1740⟩,⟨(R Z2637 u52 52),Z5996,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3823,(R (R Z6743 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4304 u90 90),(R Z7072 u28 28),(R u65 Z71 65)⟩,⟨Z1032,(R Z5167 u84 84),Z1032,Z1032⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5582 u93 93) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6204,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4907 u78 78) u84 84) u93 93),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u71 Z331 71)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2220,(R Z5707 u127 127),Z2220,Z2220⟩,⟨Z3382,Z6376,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4978 u78 78) u93 93) u127 127),Z7727,(R u76 Z586 76)⟩,⟨Z1566,(R Z5373 u90 90),Z1566,Z1566⟩,⟨Z2425,Z5820,Z2425,Z2425⟩,⟨Z3663,(R Z6558 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z780 u12 12),(R Z5058 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,Z5474,Z1760,Z1760⟩,⟨(R u116 Z2700 116),Z6038,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3862,(R (R Z6813 u40 40) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R Z4365 u127 127),(R (R Z7166 u40 40) u104 104),Z164⟩,⟨Z1088,(R (R Z5194 u90 90) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5619,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4925 u78 78),(R Z7512 u28 28),(R Z386 u104 104)⟩,⟨Z1341,(R Z5319 u90 90),Z1341,Z1341⟩,⟨Z2247,Z5755,Z2247,Z2247⟩,⟨Z3445,Z6420,Z3445,Z3445⟩⟩,⟨⟨Z609,(R (R Z5001 u78 78) u127 127),Z7797,Z609⟩,⟨Z1614,(R Z5395 u90 90),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),Z5845,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3725,Z6616,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5078 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5502 u127 127),Z1794,Z1794⟩,⟨(R (R Z2744 u54 54) u61 61),Z6076,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4053 u78 78),(R (R Z6877 u40 40) u104 104),(R Z4053 u78 78),(R Z4053 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34045 ok34045)
